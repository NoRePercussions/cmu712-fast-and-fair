package fastbug

import (
	"encoding/binary"
	"fmt"
	"hash/fnv"
	"math/rand"
	"os"
	"testing"
)

func TestExposeBug(t *testing.T) {
	if !ExposeBug() {
		t.Fatal("ExposeBug returned false")
	}
}

// The initial node is what Insert builds, and the writer's stores are the
// ones BadSchedule's comment describes.
func TestScheduleMatchesCode(t *testing.T) {
	m := NewMem(make([]uint64, NodeWords))
	Insert(m, 30, 130)
	Insert(m, 10, 110)
	Insert(m, 20, 120)
	init := InitialNode()
	for a := uint64(0); a < NodeWords; a++ {
		// slots past the sentinel may hold leftovers of shifts; compare the live part
		if a < keyAddr(4) && m.words[a] != init[a] {
			t.Fatalf("word %d: Insert gives %d, InitialNode %d", a, m.words[a], init[a])
		}
	}
	w := NewMem(InitialNode())
	Insert(w, 25, 555)
	Insert(w, 5, 556)
	want := [][2]uint64{
		{ptrAddr(4), 0}, {ptrAddr(3), 130}, {keyAddr(3), 30}, {ptrAddr(2), 120}, {keyAddr(2), 25},
		{ptrAddr(2), 555}, {cntAddr, 4},
		{ptrAddr(5), 0}, {ptrAddr(4), 130}, {keyAddr(4), 30}, {ptrAddr(3), 555},
	}
	for i, s := range want {
		if w.logAddr[i] != s[0] || w.logVal[i] != s[1] {
			t.Fatalf("store %d: got [%d]=%d, want [%d]=%d", i+1, w.logAddr[i], w.logVal[i], s[0], s[1])
		}
	}
	// sequentially, both searches are right
	for k, v := range map[uint64]uint64{5: 556, 10: 110, 20: 120, 25: 555, 30: 130, 7: 0} {
		if got := Search(w, k); got != v {
			t.Fatalf("Search(%d) = %d, want %d", k, got, v)
		}
		if got := SearchFixed(w, k); got != v {
			t.Fatalf("SearchFixed(%d) = %d, want %d", k, got, v)
		}
	}
}

type op struct {
	insert bool
	key    uint64
	val    uint64
}

type scenario struct {
	init []uint64 // keys; key k has value 100+k
	ops  []op
}

func (s scenario) String() string {
	str := fmt.Sprintf("init %v, ops", s.init)
	for _, o := range s.ops {
		if o.insert {
			str += fmt.Sprintf(" Insert(%d,%d)", o.key, o.val)
		} else {
			str += fmt.Sprintf(" Delete(%d)", o.key)
		}
	}
	return str
}

type violation struct {
	key, got uint64
	sched    []uint64
}

// testDelete is the delete the exploration's writer uses.
var testDelete = Delete

// explore runs search(key) against every interleaving with the writer's
// stores, and returns the runs that returned a value never associated with
// key.
func explore(s scenario, search func(*Mem, uint64) uint64, key uint64) ([]violation, int) {
	return exploreWith(s, search, key, func(v uint64, legal map[uint64]bool) bool {
		return v != 0 && !legal[v]
	})
}

// presentThroughout reports whether key is in the node before, during and
// after s's operations (it starts there and nothing deletes it).
func presentThroughout(s scenario, key uint64) bool {
	in := false
	for _, k := range s.init {
		if k == key {
			in = true
		}
	}
	for _, o := range s.ops {
		if !o.insert && o.key == key {
			return false
		}
	}
	return in
}

// exploreMisses returns the runs in which search reports key absent although
// key is present throughout s.
func exploreMisses(s scenario, search func(*Mem, uint64) uint64, key uint64) ([]violation, int) {
	if !presentThroughout(s, key) {
		return nil, 0
	}
	return exploreWith(s, search, key, func(v uint64, legal map[uint64]bool) bool {
		return v == 0
	})
}

// exploreWith runs search(key) against every interleaving with the writer's
// stores, and returns the runs whose result is bad. legal holds the values
// key has at some point.
func exploreWith(s scenario, search func(*Mem, uint64) uint64, key uint64,
	isBad func(v uint64, legal map[uint64]bool) bool) ([]violation, int) {
	start := NewMem(make([]uint64, NodeWords))
	for _, k := range s.init {
		Insert(start, k, 100+k)
	}
	init := start.words
	copyOf := func(ws []uint64) []uint64 { return append([]uint64(nil), ws...) }
	legal := map[uint64]bool{}
	for _, k := range s.init {
		if k == key {
			legal[100+k] = true
		}
	}
	w := NewMem(copyOf(init))
	for _, o := range s.ops {
		if o.insert {
			Insert(w, o.key, o.val)
			if o.key == key {
				legal[o.val] = true
			}
		} else {
			testDelete(w, o.key)
		}
	}
	total := w.nlog
	var bad []violation
	runs := 0
	seen := map[uint64]bool{}
	var dfs func(sched []uint64)
	dfs = func(sched []uint64) {
		runs++
		r := NewReplayMem(copyOf(init), w, sched)
		r.tracing = true
		v, done := func() (v uint64, done bool) {
			defer func() {
				if p := recover(); p != nil {
					if p != "fastbug: schedule exhausted" {
						panic(p)
					}
					done = false
				}
			}()
			return search(r, key), true
		}()
		if done {
			if isBad(v, legal) {
				bad = append(bad, violation{key, v, append([]uint64(nil), sched...)})
			}
			return
		}
		h := fnv.New64a()
		for _, x := range r.trace {
			binary.Write(h, binary.LittleEndian, x)
		}
		binary.Write(h, binary.LittleEndian, r.applied)
		state := h.Sum64()
		if seen[state] {
			return
		}
		seen[state] = true
		for next := r.applied; next <= total; next++ {
			dfs(append(append([]uint64(nil), sched...), next))
		}
	}
	dfs(nil)
	return bad, runs
}

// scenarios returns four hand-picked scenarios (about 20 seconds in all),
// plus a larger one and 35 random ones when FASTBUG_FULL is set (about 10
// minutes).
func scenarios() []scenario {
	ss := []scenario{
		{[]uint64{10, 20, 30}, []op{{true, 25, 555}, {true, 5, 556}}},
		{[]uint64{10, 20, 30}, []op{{true, 15, 555}, {true, 5, 556}}},
		{[]uint64{10, 20, 30}, []op{{false, 20, 0}, {true, 15, 555}}},
		{[]uint64{10, 20, 30}, []op{{true, 15, 555}, {false, 20, 0}, {true, 25, 556}}},
	}
	if os.Getenv("FASTBUG_FULL") == "" {
		return ss
	}
	ss = append(ss, scenario{[]uint64{10, 20}, []op{{false, 10, 0}, {true, 5, 555}, {false, 5, 0}, {true, 15, 556}}})
	r := rand.New(rand.NewSource(1))
	for len(ss) < 40 {
		var s scenario
		present := map[uint64]bool{}
		for _, k := range []uint64{10, 20, 30, 40} {
			if r.Intn(3) > 0 {
				s.init = append(s.init, k)
				present[k] = true
			}
		}
		n := len(s.init)
		val := uint64(500)
		for i := 0; i < 2+r.Intn(2); i++ {
			if r.Intn(2) == 0 && n < int(slots)-1 {
				k := uint64(5 + 10*r.Intn(5))
				if r.Intn(3) == 0 {
					k = uint64(10 * (1 + r.Intn(4))) // maybe an existing key
				}
				if present[k] {
					continue
				}
				val++
				s.ops = append(s.ops, op{true, k, val})
				present[k] = true
				n++
			} else if n > 0 {
				for k := range present {
					s.ops = append(s.ops, op{false, k, 0})
					delete(present, k)
					n--
					break
				}
			}
		}
		ss = append(ss, s)
	}
	return ss
}

func keysOf(s scenario) []uint64 {
	set := map[uint64]bool{}
	for _, k := range s.init {
		set[k] = true
	}
	for _, o := range s.ops {
		set[o.key] = true
	}
	var ks []uint64
	for k := range set {
		ks = append(ks, k)
	}
	return ks
}

// TestExhaustiveSearch: the paper's search returns another key's value in
// some interleaving.
func TestExhaustiveSearch(t *testing.T) {
	bad, runs := explore(scenarios()[0], Search, 30)
	if len(bad) == 0 {
		t.Fatal("expected Search(30) to return a wrong value in some schedule")
	}
	t.Logf("Search(30) vs Insert(25); Insert(5): %d of %d runs return a wrong value, e.g. %d with schedule %v",
		len(bad), runs, bad[0].got, bad[0].sched)
	total, wrong := 0, 0
	for _, s := range scenarios() {
		for _, k := range keysOf(s) {
			b, n := explore(s, Search, k)
			total += n
			if len(b) > 0 {
				wrong++
			}
		}
	}
	t.Logf("Search: wrong values in %d (scenario, key) pairs; %d runs", wrong, total)
}

// TestExhaustiveSearchFixed: reading the right pointer first never returns a
// value that the key did not have, in any interleaving of any scenario.
func TestExhaustiveSearchFixed(t *testing.T) {
	total := 0
	for _, s := range scenarios() {
		for _, k := range keysOf(s) {
			bad, n := explore(s, SearchFixed, k)
			total += n
			if len(bad) > 0 {
				t.Fatalf("%v: SearchFixed(%d) returned %d with schedule %v", s, k, bad[0].got, bad[0].sched)
			}
		}
	}
	t.Logf("SearchFixed: no wrong value in %d runs", total)
}

func TestExposeMissInsert(t *testing.T) {
	if !ExposeMissInsert() {
		t.Fatal("ExposeMissInsert returned false")
	}
}

func TestExposeMissDelete(t *testing.T) {
	if !ExposeMissDelete() {
		t.Fatal("ExposeMissDelete returned false")
	}
}

// The writers' stores are the ones the miss schedules' comments describe.
func TestMissSchedulesMatchCode(t *testing.T) {
	check := func(w *Mem, want [][2]uint64) {
		t.Helper()
		for i, s := range want {
			if w.logAddr[i] != s[0] || w.logVal[i] != s[1] {
				t.Fatalf("store %d: got [%d]=%d, want [%d]=%d", i+1, w.logAddr[i], w.logVal[i], s[0], s[1])
			}
		}
	}
	w := NewMem(InitialNode())
	Insert(w, 5, 556)
	check(w, [][2]uint64{
		{ptrAddr(4), 0},
		{ptrAddr(3), 130}, {keyAddr(3), 30},
		{ptrAddr(2), 120}, {keyAddr(2), 20},
		{ptrAddr(1), 110}, {keyAddr(1), 10},
		{ptrAddr(0), 0}, // leftmost: NULL in a leaf
	})
	w = NewMem(InitialNode())
	DeleteCntFirst(w, 10)
	check(w, [][2]uint64{{switchAddr, 1}, {cntAddr, 2}})
}

var insertOnly = []scenario{
	{[]uint64{10, 20, 30}, []op{{true, 5, 555}}},
	{[]uint64{10, 20, 30}, []op{{true, 25, 555}}},
	{[]uint64{10, 20, 30}, []op{{true, 25, 555}, {true, 15, 556}}},
	{[]uint64{10, 20, 30}, []op{{true, 15, 555}, {true, 5, 556}}},
}

var deleteOnly = []scenario{
	{[]uint64{10, 20, 30}, []op{{false, 10, 0}}},
	{[]uint64{10, 20, 30}, []op{{false, 20, 0}}},
	{[]uint64{10, 20, 30, 40}, []op{{false, 10, 0}, {false, 20, 0}}},
	{[]uint64{10, 20, 30, 40}, []op{{false, 30, 0}, {false, 10, 0}}},
}

// countMisses explores every interleaving of every scenario and key that
// stays present throughout, and returns how many (scenario, key) pairs have
// a run in which the search reports the key absent.
func countMisses(search func(*Mem, uint64) uint64, del func(*Mem, uint64) bool, ss []scenario) (int, int) {
	testDelete = del
	defer func() { testDelete = Delete }()
	pairs, runs := 0, 0
	for _, s := range ss {
		for _, k := range keysOf(s) {
			bad, n := exploreMisses(s, search, k)
			runs += n
			if len(bad) > 0 {
				pairs++
			}
		}
	}
	return pairs, runs
}

// TestExhaustiveMisses: a key present throughout must be found.
func TestExhaustiveMisses(t *testing.T) {
	if p, n := countMisses(Search, Delete, insertOnly); p == 0 {
		t.Fatal("expected Search to miss a key during an insert at the front")
	} else {
		t.Logf("Search during inserts: misses for %d (scenario, key) pairs in %d runs", p, n)
	}
	if p, n := countMisses(Search, DeleteCntFirst, deleteOnly); p == 0 {
		t.Fatal("expected Search to miss a key during DeleteCntFirst")
	} else {
		t.Logf("Search during DeleteCntFirst: misses for %d pairs in %d runs", p, n)
	}
	// Updating cnt after the shift does not miss.
	if p, n := countMisses(Search, Delete, deleteOnly); p != 0 {
		t.Fatalf("Search during Delete (cnt last): %d pairs with misses", p)
	} else {
		t.Logf("Search during Delete (cnt last): no misses in %d runs", n)
	}
}

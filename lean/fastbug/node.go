package fastbug

// Node layout (word addresses): the paper's leaf node, with the record
// array as alternating key and pointer words. As in the C++ code, entry i's
// pointer is the pointer to the right of key i, and the pointer to its left
// is entry i-1's pointer (leftmost for i = 0). A key is ignored when its left
// and right pointers are equal (a FAST shift is in progress), and a 0
// pointer ends the array. In a leaf, leftmost is 0 (NULL).
const leftmostAddr uint64 = 0
const switchAddr uint64 = 1 // even: insert last (scan left to right), odd: delete last
const cntAddr uint64 = 2
const slots uint64 = 6 // record slots; at most slots-1 entries

func keyAddr(i uint64) uint64 {
	return 3 + 2*i
}

func ptrAddr(i uint64) uint64 {
	return 4 + 2*i
}

// NodeWords is the size of a node in words.
const NodeWords uint64 = 3 + 2*slots

// leftPtr loads the pointer to the left of key i.
func leftPtr(m *Mem, i uint64) uint64 {
	if i == 0 {
		return m.Load(leftmostAddr)
	}
	return m.Load(ptrAddr(i - 1))
}

// Insert is Algorithm 1 (FAST insert) for a node with room. The paper's
// per-node lock only serializes writers; with one writer it is omitted.
// Moving the NULL sentinel first is Figure 1 step (2) (and the C++
// insert_key), which Algorithm 1 leaves out; mfence_IF_NOT_TSO is a no-op
// because Mem is sequentially consistent.
func Insert(m *Mem, key uint64, ptr uint64) {
	cnt := m.Load(cntAddr)
	if cnt+1 >= slots {
		panic("fastbug: node full (FAIR split is not modeled)")
	}
	sw := m.Load(switchAddr)
	if sw%2 == 1 {
		m.Store(switchAddr, sw+1) // Alg. 1 lines 11-16
	}
	m.Store(ptrAddr(cnt+1), m.Load(ptrAddr(cnt)))
	inserted := false
	for i := cnt; i > 0; i-- { // Alg. 1 line 17 (i = cnt-1 .. 0, as j)
		j := i - 1
		if m.Load(keyAddr(j)) > key { // line 18
			m.Store(ptrAddr(j+1), m.Load(ptrAddr(j))) // line 19
			m.Store(keyAddr(j+1), m.Load(keyAddr(j))) // line 21
		} else {
			m.Store(ptrAddr(j+1), m.Load(ptrAddr(j))) // line 27
			m.Store(keyAddr(j+1), key)                // line 29
			m.Store(ptrAddr(j+1), ptr)                // line 31: commit
			inserted = true
			break
		}
	}
	if !inserted {
		// the new key is the smallest: the same three steps at slot 0,
		// with leftmost as the pointer to its left (as the C++ code does)
		m.Store(ptrAddr(0), m.Load(leftmostAddr))
		m.Store(keyAddr(0), key)
		m.Store(ptrAddr(0), ptr)
	}
	m.Store(cntAddr, cnt+1)
}

// Delete is the FAST delete of Section 3.5 (the C++ remove_key): make the
// key's pointer equal to the pointer on its left (commit), then shift the
// following entries left, ending with the NULL sentinel. It reports whether
// key was present.
func Delete(m *Mem, key uint64) bool {
	cnt := m.Load(cntAddr)
	pos := cnt
	for i := uint64(0); i < cnt; i++ {
		if m.Load(keyAddr(i)) == key {
			pos = i
			break
		}
	}
	if pos == cnt {
		return false
	}
	sw := m.Load(switchAddr)
	if sw%2 == 0 {
		m.Store(switchAddr, sw+1)
	}
	m.Store(ptrAddr(pos), leftPtr(m, pos))
	for i := pos; i < cnt; i++ {
		m.Store(keyAddr(i), m.Load(keyAddr(i+1)))
		m.Store(ptrAddr(i), m.Load(ptrAddr(i+1)))
	}
	m.Store(cntAddr, cnt-1)
	return true
}

// DeleteCntFirst is Delete with node.cnt decremented before the shift
// instead of after it. The paper does not say when a delete updates
// node.cnt (Section 3.5 only says deletion runs "in reverse order of
// insertion"), but Algorithm 3's right-to-left scan starts at node.cnt - 1.
// With this order, a search can scan right to left from one slot too few
// while the last entry has not moved yet, and miss it (ExposeMissDelete).
func DeleteCntFirst(m *Mem, key uint64) bool {
	cnt := m.Load(cntAddr)
	pos := cnt
	for i := uint64(0); i < cnt; i++ {
		if m.Load(keyAddr(i)) == key {
			pos = i
			break
		}
	}
	if pos == cnt {
		return false
	}
	sw := m.Load(switchAddr)
	if sw%2 == 0 {
		m.Store(switchAddr, sw+1)
	}
	m.Store(cntAddr, cnt-1)
	m.Store(ptrAddr(pos), leftPtr(m, pos))
	for i := pos; i < cnt; i++ {
		m.Store(keyAddr(i), m.Load(keyAddr(i+1)))
		m.Store(ptrAddr(i), m.Load(ptrAddr(i+1)))
	}
	return true
}

// Search is Algorithm 3 (lock-free search) on a leaf: it returns the value of
// key, or 0. A key is accepted if it matches, its left and right pointers
// differ, and it still matches after the pointers were read. The left
// pointer is read before the right one, as in Algorithm 3 line 7 and the C++
// linear_search. That order is the bug: the two pointers come from
// different moments, so a stale left pointer can make a pointer that a
// concurrent shift has just copied from the key on the left look valid.
//
// As in Algorithm 3 line 6, the left-to-right scan stops at the first NULL
// pointer, starting at slot 0. Inserting a new smallest key into a leaf
// stores the leaf's leftmost pointer, NULL, into slot 0 (FAST invalidates a
// slot by copying the pointer on its left), so a concurrent search can stop
// at slot 0 and miss every key in the leaf (ExposeMissInsert).
func Search(m *Mem, key uint64) uint64 {
	for {
		prevSwitch := m.Load(switchAddr)
		var ret uint64
		if prevSwitch%2 == 0 {
			// left to right
			for i := uint64(0); i < slots; i++ {
				if m.Load(ptrAddr(i)) == 0 {
					break
				}
				k := m.Load(keyAddr(i))
				if k == key {
					left := leftPtr(m, i)
					right := m.Load(ptrAddr(i))
					if left != right && m.Load(keyAddr(i)) == k {
						ret = right
						break
					}
				}
			}
		} else {
			// right to left (Algorithm 3 omits this branch "due to symmetry")
			cnt := m.Load(cntAddr)
			for i := cnt; i > 0; i-- {
				j := i - 1
				k := m.Load(keyAddr(j))
				if k == key {
					left := leftPtr(m, j)
					right := m.Load(ptrAddr(j))
					if right != 0 && left != right && m.Load(keyAddr(j)) == k {
						ret = right
						break
					}
				}
			}
		}
		if m.Load(switchAddr) == prevSwitch {
			return ret
		}
	}
}

// SearchFixed is Search with the two pointer reads swapped: the right
// pointer (the candidate value) is read before the left one. While the
// switch counter stays even, writers only insert, and an insert's shift
// changes a key's left pointer only after it has changed the key itself. So
// when the key reads the same before and after, a left pointer read after
// the candidate is at least as new as the candidate: if the candidate is a
// copy of the left pointer, the comparison sees it. Deletes make the counter
// odd, which sends the scan right to left or makes it start over. The
// exhaustive tests check SearchFixed against every interleaving of small
// scenarios with inserts and deletes.
//
// SearchFixed fixes only the wrong-value bug: like Search, it stops at a NULL
// in slot 0, so it can still miss keys during an insert at the front.
func SearchFixed(m *Mem, key uint64) uint64 {
	for {
		prevSwitch := m.Load(switchAddr)
		var ret uint64
		if prevSwitch%2 == 0 {
			for i := uint64(0); i < slots; i++ {
				if m.Load(ptrAddr(i)) == 0 {
					break
				}
				k := m.Load(keyAddr(i))
				if k == key {
					right := m.Load(ptrAddr(i))
					left := leftPtr(m, i)
					if left != right && m.Load(keyAddr(i)) == k {
						ret = right
						break
					}
				}
			}
		} else {
			cnt := m.Load(cntAddr)
			for i := cnt; i > 0; i-- {
				j := i - 1
				k := m.Load(keyAddr(j))
				if k == key {
					right := m.Load(ptrAddr(j))
					left := leftPtr(m, j)
					if right != 0 && left != right && m.Load(keyAddr(j)) == k {
						ret = right
						break
					}
				}
			}
		}
		if m.Load(switchAddr) == prevSwitch {
			return ret
		}
	}
}

// Package fastbug reproduces a key/value mix-up in the lock-free search of
// FAST & FAIR (Hwang et al., FAST '18, Algorithm 3): a search that runs
// concurrently with inserts can return the value of a different key.
//
// The code is a single B+-tree leaf with the paper's insert (Algorithm 1),
// delete (Section 3.5) and lock-free search (Algorithm 3). To make one
// concurrent execution reproducible without goroutines, the node lives in a
// Mem that records the writer's stores and can replay them in between the
// reader's loads according to a schedule. ExposeBug runs the bad schedule.
//
// The package is written in the subset of Go that goose translates, so the
// outcome of ExposeBug can be proved with Perennial.
package fastbug

// Mem is a word-addressed memory holding one node. Every Store is appended to
// a log. A Mem in replay mode holds a writer's log and a schedule: before its
// j-th Load, it performs the writer's stores up to sched[j]. Each Load and
// Store is one atomic step, as the paper assumes of 8-byte accesses.
type Mem struct {
	words []uint64

	logAddr []uint64 // stores made to this Mem, in order (first nlog entries)
	logVal  []uint64
	nlog    uint64

	replay  bool
	srcAddr []uint64 // the writer's stores, replayed into words
	srcVal  []uint64
	sched   []uint64 // sched[j]: writer stores done before the j-th Load
	applied uint64   // writer stores done so far
	reads   uint64   // Loads done so far

	tracing bool     // for tests: record the values Loads return
	trace   []uint64 // values returned by Loads in replay mode
}

// LogCap is the number of stores a Mem can log.
const LogCap uint64 = 64

// NewMem returns a memory holding words (which it takes over).
func NewMem(words []uint64) *Mem {
	return &Mem{
		words:   words,
		logAddr: make([]uint64, LogCap),
		logVal:  make([]uint64, LogCap),
	}
}

// NewReplayMem returns a memory holding words (which it takes over) that
// replays the stores logged by writer according to sched.
func NewReplayMem(words []uint64, writer *Mem, sched []uint64) *Mem {
	m := NewMem(words)
	m.replay = true
	m.srcAddr = writer.logAddr
	m.srcVal = writer.logVal
	m.sched = sched
	return m
}

// Load reads the word at address a.
func (m *Mem) Load(a uint64) uint64 {
	if m.replay {
		if m.reads >= uint64(len(m.sched)) {
			panic("fastbug: schedule exhausted")
		}
		target := m.sched[m.reads]
		for m.applied < target {
			m.words[m.srcAddr[m.applied]] = m.srcVal[m.applied]
			m.applied++
		}
		m.reads++
	}
	v := m.words[a]
	if m.tracing {
		m.trace = append(m.trace, v)
	}
	return v
}

// Store writes v to the word at address a.
func (m *Mem) Store(a uint64, v uint64) {
	m.words[a] = v
	m.logAddr[m.nlog] = a
	m.logVal[m.nlog] = v
	m.nlog++
}

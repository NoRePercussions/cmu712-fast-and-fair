package fastbug

// InitialNode is a leaf holding 10 -> 110, 20 -> 120, 30 -> 130, as Insert
// builds it from an empty node (TestScheduleMatchesCode checks this).
func InitialNode() []uint64 {
	return []uint64{
		0,       // leftmost (NULL: a leaf)
		0,       // switch counter
		3,       // cnt
		10, 110, // key 0, ptr 0
		20, 120, // key 1, ptr 1
		30, 130, // key 2, ptr 2
		0, 0, // slot 3 (ptr 0: end of the array)
		0, 0, // slot 4
		0, 0, // slot 5
	}
}

// BadSchedule interleaves Search(30) with Insert(25, 555); Insert(5, 556).
// Entry j is the number of the writer's stores done before the reader's
// j-th load:
//
//	loads 1-6   (switch, ptr0, key0, ptr1, key1, ptr2): no stores yet
//	stores 1-5  (Insert 25: ptr4=0, ptr3=130, key3=30, ptr2=120, key2=25):
//	            30 has moved to slot 3, slot 2 holds 25 without its value
//	loads 7-10  (key2=25, ptr3=130, key3=30, then the LEFT pointer ptr2=120)
//	stores 6-11 (ptr2=555 commits 25; cnt=4; Insert 5: ptr5=0, ptr4=130,
//	            key4=30, ptr3=555): shifting 30 to slot 4 copies 25's
//	            pointer into slot 3, whose key is still 30
//	loads 11-13 (RIGHT pointer ptr3=555, key3=30 again, switch=0)
//
// The search compares 555 with the stale left pointer 120, accepts slot 3,
// and returns 555, which is 25's value. Key 30 is never associated with
// any value but 130.
func BadSchedule() []uint64 {
	return []uint64{0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 11, 11, 11}
}

// ExposeBug runs the bad schedule and reports whether Search(30) returned
// 25's value 555. It returns true.
func ExposeBug() bool {
	w := NewMem(InitialNode())
	Insert(w, 25, 555)
	Insert(w, 5, 556)
	r := NewReplayMem(InitialNode(), w, BadSchedule())
	v := Search(r, 30)
	return v == 555
}

// MissInsertSchedule interleaves Search(10) with Insert(5, 556), which
// shifts every entry right and puts 5 into slot 0:
//
//	load 1     (switch=0): scan left to right
//	stores 1-8 (ptr4=0, then 30, 20 and 10 shifted to slots 3, 2, 1, then
//	           ptr0=leftmost): slot 0's pointer is the leaf's NULL leftmost
//	loads 2-3  (ptr0=0: end of the array, switch=0: unchanged)
//
// The search returns 0 (not found), although 10 is in the leaf before,
// during and after the insert.
func MissInsertSchedule() []uint64 {
	return []uint64{0, 8, 8}
}

// ExposeMissInsert runs MissInsertSchedule and reports whether Search(10)
// missed key 10. It returns true.
func ExposeMissInsert() bool {
	w := NewMem(InitialNode())
	Insert(w, 5, 556)
	r := NewReplayMem(InitialNode(), w, MissInsertSchedule())
	v := Search(r, 10)
	return v == 0
}

// MissDeleteSchedule interleaves Search(30) with DeleteCntFirst(10):
//
//	store 1   (switch=1: a delete)
//	load 1    (switch=1): scan right to left
//	store 2   (cnt=2, before any entry has moved)
//	loads 2-5 (cnt=2, so start at slot 1: key1=20, key0=10; switch=1:
//	          unchanged)
//
// The scan never reaches slot 2, where 30 still is, and the search returns
// 0 (not found), although 30 is in the leaf before, during and after the
// delete.
func MissDeleteSchedule() []uint64 {
	return []uint64{1, 2, 2, 2, 2}
}

// ExposeMissDelete runs MissDeleteSchedule and reports whether Search(30)
// missed key 30. It returns true.
func ExposeMissDelete() bool {
	w := NewMem(InitialNode())
	DeleteCntFirst(w, 10)
	r := NewReplayMem(InitialNode(), w, MissDeleteSchedule())
	v := Search(r, 30)
	return v == 0
}

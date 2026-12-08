/* fast.go is a Go implementation of the FAST algorithm described in
 * "Endurable Transient Inconsistency in Byte-Addressable Persistent B+-Tree"
 * by Deukyeon Hwang, Wook-Hee Kim, Youjip Won, and Beomseok Nam (FAST 2018)!
 * this is an attempt to reconcile paper descriptions with paper pseudocode by Rena Feng + ChatGPT!
*/
package fast // this file belongs to the fast package
import (
    "sync/atomic"
    "unsafe"
    "sync"
    "math"
) // import sync std lib pkg for mutexes and concurrent goroutines, math pkg
// logical structs for records: representation choices: keys are 8 bytes, pointers are 8 bytes
// we assume that the records are laid out in memory such that every 4th record starts a new cache line
// this alignment is not enforced by the implementation!!
type Record struct {
    Key uint64
    Ptr *byte
}
// NOT EXPLICITLY IN THE PSEUDOCODE: representation support for insertion at the first position
// there are no unsupported unsafe allocation/address checks!
// we just assume the alignment is correct and that the node capacity is a positive number less than 2^63-1
type Node struct {
    LeftmostPtr *byte // pointer preceding the first key. A leaf reserves a non-nil marker here.
    Lock sync.Mutex // serializes writers and searches after the direction counter is exhausted
    SiblingPtr *Node // points to the right sibling node (nil if there is none)
    Records []Record // stores the key-pointer pairs, with an extra slot for the nil pointer sentinel
    Cnt int64 // number of entries, excluding the sentinel; signed so the descending loop can reach -1
    NodeCapacity int64 // maximum number of entries, excluding the sentinel
    SearchDirFlag uint64 // even scans forward, odd scans backward, MaxUint64 uses the lock
}
// Allocate a non-nil marker backed by a word containing the maximum int.
func newLeftmostMarker() *byte {
    marker := new(int)
    *marker = math.MaxInt
    return (*byte)(unsafe.Pointer(marker))
}

// creates a new node
// input: nodeCapacity is the maximum number of entries (excluding the sentinel) that this node can hold
// output: a pointer to the newly created node
func NewNode(nodeCapacity int64) *Node {
    if nodeCapacity <= 0 || nodeCapacity >= math.MaxInt64 {
        panic("invalid node capacity")
    }
    // Fixes 1–3: reserve a distinct leftmost pointer to mask slot zero during a shift.
    // A nil right pointer always marks the end of the records.
    return &Node{LeftmostPtr: newLeftmostMarker(), Records: make([]Record, nodeCapacity+1), NodeCapacity: nodeCapacity}
}
// Concurrent-search fix: the caller holds node.Lock. At the nil sentinel,
// initialize the key before installing a non-nil masking pointer. Forward
// search stops at nil, so it cannot sample the stale key in the new slot.
// An occupied slot still needs its masking pointer before its key changes.
func writeInsertKeyAndMask(dst *Record, predecessor *byte, key uint64) {
    if dst.Ptr == nil {
        atomic.StoreUint64(&dst.Key, key)
        mfenceIfNotTSO()
        atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&dst.Ptr)), unsafe.Pointer(predecessor))
    } else {
        atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&dst.Ptr)), unsafe.Pointer(predecessor))
        mfenceIfNotTSO()
        atomic.StoreUint64(&dst.Key, key)
    }
}

// FASTInsert follows Algorithm 1, with the nil-slot ordering above.
// NOT EXPLICITLY IN THE PSEUDOCODE:
// - sentinel move: move the trailing nil pointer one slot right before shifting
//   entries (described in Section 3.3/Figure 1)
// - stopping behavior: break after installing the new pointer, which completes
//   insertion in the paper's description (Algorithm 1 omits an explicit break)
// - empty/front insertion: if the loop finds no smaller/equal predecessor,
//   insert at index 0 (handles an empty node or a new smallest key)
// - Cnt bookkeeping: increment Cnt after insertion (NOT specified by the paper)
// IMPLEMENTATION LIMITATIONS:
// - mfenceIfNotTSO is a no-op for the intended x86 TSO target
// - clflushWithMfence is a no-op for the current no-crash proof scope
// - full nodes reject insertion; FAIR splitting is not implemented
// - this code does not yet establish anything abt persistence or crash consistency!
// input: node has a clean record prefix and the non-nil marker installed by NewNode;
// key is the key to insert, and ptr is a non-nil value pointer distinct from LeftmostPtr
// output: true if insertion completes, false if the destination node is full
func FASTInsert(node *Node, key uint64, ptr *byte) bool {
    node.Lock.Lock() // PSEUDOCODE (1): node.lock.acquire()
    // FASTRecover(node)
    sibling := node.SiblingPtr
    if sibling != nil {
    // PSEUDOCODE (2): if (sibling ← node.sibling_ptr) != NULL then
        if sibling.Records[0].Key < key {
        // PSEUDOCODE (3): if sibling.records[0].key < key then
            // PSEUDOCODE (4): – previous write thread has split this node
            node.Lock.Unlock() // PSEUDOCODE (5): node.lock.release()
            return FASTInsert(sibling, key, ptr) // PSEUDOCODE (6)-(7): insert in sibling and return its result
        } // PSEUDOCODE (8): end if
    } // PSEUDOCODE (9): end if
    if node.Cnt < node.NodeCapacity {
    // PSEUDOCODE (10): if node.cnt < node_capacity then
        // Fix 4: keep the counter saturated. Searches at this value hold the lock.
        if node.SearchDirFlag%2 == 1 && node.SearchDirFlag != math.MaxUint64 {
        // PSEUDOCODE (11): if node.search_dir_flag is odd then
            // PSEUDOCODE (12): – if this node was updated by a delete thread, we
            // PSEUDOCODE (13): – increase this flag to make it even so that
            // PSEUDOCODE (14): – lock-free search scans from left to right
            atomic.AddUint64(&node.SearchDirFlag, 1) // PSEUDOCODE (15): node.search_dir_flag++;
        } // PSEUDOCODE (16): end if
        // NOT EXPLICITLY IN THE PSEUDOCODE: Algorithm 1 does not move the sentinel, BUT Section 3.3/
        // Figure 1 step (2) explicitly moves the trailing NULL pointer right before shifting the entries!!
        // this keeps the end marker after the entries when insertion adds another entry in this representation,
        // Cnt excludes the sentinel, so it moves from Records[Cnt].Ptr to Records[Cnt+1].Ptr
        atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[node.Cnt+1].Ptr)), unsafe.Pointer(node.Records[node.Cnt].Ptr))
        mfenceIfNotTSO()
        // NOT EXPLICITLY IN THE PSEUDOCODE: (Section 3.1's boundary flushing):
        // persist/flush the new sentinel line if this write crosses into a new cache line
        if recordAtCachelineBoundary(node.Cnt + 1) {
            clflushWithMfence(&node.Records[node.Cnt+1])
        }
        // NOT EXPLICITLY IN THE PSEUDOCODE: remember whether the existing insertion branch ran:
        // this makes the prose's insertion behavior cover an empty node and
        // a new smallest key, cases omitted from Algorithm 1's explicit code
        inserted := false
        for i := node.Cnt - 1; i >= 0; i-- { // PSEUDOCODE (17): for i ← node.cnt − 1; i ≥ 0; i−− do
            if node.Records[i].Key > key {
            // PSEUDOCODE (18): if node.records[i].key > key then
                writeInsertKeyAndMask(&node.Records[i+1], node.Records[i].Ptr, node.Records[i].Key) // PSEUDOCODE (19)–(21), with nil-slot ordering.
                mfenceIfNotTSO() // PSEUDOCODE (22): mfence_IF_NOT_TSO();
                if recordAtCachelineBoundary(i + 1) {
                // PSEUDOCODE (23): if &(node.records[i+1]) is at cacheline boundary then
                    clflushWithMfence(&node.Records[i+1]) // PSEUDOCODE (24): clflush_with_mfence(&node.records[i+1]);
                } // PSEUDOCODE (25): end if
            } else { // PSEUDOCODE (26): else
                writeInsertKeyAndMask(&node.Records[i+1], node.Records[i].Ptr, key) // PSEUDOCODE (27)–(29), with nil-slot ordering.
                mfenceIfNotTSO() // PSEUDOCODE (30): mfence_IF_NOT_TSO();
                atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[i+1].Ptr)), unsafe.Pointer(ptr)) // PSEUDOCODE (31): node.records[i+1].ptr ← ptr;
                clflushWithMfence(&node.Records[i+1]) // PSEUDOCODE (32): clflush_with_mfence(&node.records[i+1]);
                // NOT EXPLICITLY IN THE PSEUDOCODE: mark that the loop inserted the entry, so the later index-0 insertion is skipped
                inserted = true
                // NOT EXPLICITLY IN THE PSEUDOCODE: stop the loop because insertion is complete, as described in Section 3.3 after installing Ptr
                break
            } // PSEUDOCODE (33): end if
        } // PSEUDOCODE (34): end for
        // NOT EXPLICITLY IN THE PSEUDOCODE: (Section 3's insertion operation):
        // when no smaller/equal predecessor was found, install the key in slot zero
        if !inserted {
            // Use the marker to mask slot zero. An empty node gets the new key
            // before the marker makes the slot visible to the forward scan.
            writeInsertKeyAndMask(&node.Records[0], node.LeftmostPtr, key)
            mfenceIfNotTSO()
            atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[0].Ptr)), unsafe.Pointer(ptr))
            clflushWithMfence(&node.Records[0])
        }
        // NOT EXPLICITLY IN THE PSEUDOCODE: increment Cnt to include the new entry
        // the paper does not specify this update's placement or persistence/recovery policy.
        atomic.AddInt64(&node.Cnt, 1)
        node.Lock.Unlock() // PSEUDOCODE (35): node.lock.release()
        // NOT EXPLICITLY IN THE PSEUDOCODE: report successful insertion
        return true
    } else { // PSEUDOCODE (36): else
        node.Lock.Unlock() // PSEUDOCODE (37): node.lock.release()
        // NOT EXPLICITLY IN THE PSEUDOCODE: reject insertion when the node is full
        // PSEUDOCODE (38): FAIRsplit(node, key, ptr);
        // NOT EXPLICITLY IN THE PSEUDOCODE: return false instead of calling FAIRsplit
        // splitting is not implemented yet, so reject insertion when the node is full
        return false
    } // PSEUDOCODE (39): end if
}

// FASTDelete follows Section 3.5 and Figure 1 in reverse.
// NOT EXPLICITLY IN THE PSEUDOCODE:
// - target lookup: find the key's index and left pointer from the node, since
//   our function accepts key rather than index/leftPtr (Section 3.5 gives no pseudocode)
// - stopping behavior: return after shifting the nil sentinel left, completing deletion
// - Cnt bookkeeping: decrement Cnt after deletion (NOT specified by the paper)
// IMPLEMENTATION LIMITATIONS:
// - assumes a physically consistent starting node with a trailing nil pointer sentinel
// - no cleanup of partial shifts from previous crashes; no sibling traversal or FAIR merge
// - mfenceIfNotTSO is a no-op for the intended x86 TSO target
// - clflushWithMfence is a no-op for the current no-crash proof scope
// - Cnt and SearchDirFlag persistence/recovery is not specified by the paper
// input: node is the node to delete from, key is the key to delete
// output: true if the key was deleted, false if it was not found in this node
func FASTDelete(node *Node, key uint64) bool {
    node.Lock.Lock() // PAPER (Section 5): serialize writer updates to the node
    // FASTRecover(node)

    // NOT EXPLICITLY IN THE PSEUDOCODE: find the index of the key to delete
    // Section 3.5 assumes the target (25, Ptr) has already been identified
    index := int64(-1) // initialize index to -1 to indicate not found
    for i := int64(0); i < node.Cnt; i++ { // iterate over the records in the node
        if node.Records[i].Key == key { 
            index = i // found the key, set index to i
            break
        }
    }
    if index == -1 {
        node.Lock.Unlock() // key not found, release the lock and return false
        return false
    }

    // NOT EXPLICITLY IN THE PSEUDOCODE: get the pointer to the left of the deleted key
    // in our representation each record stores its right pointer
    leftPtr := node.LeftmostPtr
    if index > 0 {
        leftPtr = node.Records[index-1].Ptr // index-1 is the record to the left of the deleted key, so its Ptr is the left pointer of the deleted key (right pointer of the record to its left)
    }

    // PAPER (Section 5): deletion shifts left, so concurrent searches must scan right to left
    if node.SearchDirFlag%2 == 0 {
        atomic.AddUint64(&node.SearchDirFlag, 1) // set to odd for right-to-left search
    }

    // PAPER (Section 3.5): overwrite Ptr with P3, invalidating the key to delete
    // Fix 2: recovery supplies a non-nil leftmost marker before a first-slot deletion.
    // This store masks the removed key while keeping later pairs visible.
    atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[index].Ptr)), unsafe.Pointer(leftPtr))
    mfenceIfNotTSO()

    // PAPER (Section 3.5/Figure 1): shift the remaining keys and pointers left
    for i := index; ; i++ {
        if node.Records[i+1].Ptr == nil { // terminate when the next record's pointer is the nil sentinel
            // PAPER (Section 3.5): finally shift the NULL sentinel left
            atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[i].Ptr)), nil) // move the nil sentinel left to mark the new end of the records
            mfenceIfNotTSO()
            clflushWithMfence(&node.Records[i]) // flush the final dirty cache line

            // NOT EXPLICITLY IN THE PSEUDOCODE: reflect removal in Cnt
            atomic.AddInt64(&node.Cnt, -1)
            node.Lock.Unlock() // PAPER (Section 5): release the writer lock
            return true
        }

        // PAPER (Figure 1 reversed): overwrite the old key before shifting its right pointer
        atomic.StoreUint64(&node.Records[i].Key, node.Records[i+1].Key)
        mfenceIfNotTSO()
        atomic.StorePointer((*unsafe.Pointer)(unsafe.Pointer(&node.Records[i].Ptr)), unsafe.Pointer(node.Records[i+1].Ptr))
        mfenceIfNotTSO()

        // PAPER (Section 3.5): flush the current dirty line before dirtying the next
        if recordAtCachelineBoundary(i + 1) {
            clflushWithMfence(&node.Records[i])
        }
    }
}

// FASTRecover follows the lazy recovery procedure described in Section 5.2.
// NOT EXPLICITLY IN THE PSEUDOCODE:
// - Section 5.2 describes recovery in prose but does not give pseudocode
// - sentinel lookup: locate the trailing nil pointer without relying solely on Cnt,
//   since Cnt may not reflect a completed or interrupted update after a crash
// - Cnt bookkeeping: update Cnt to match the final sentinel position
// - search direction: set SearchDirFlag to odd before shifting records left
// IMPLEMENTATION LIMITATIONS:
// - assumes a trailing nil pointer sentinel exists within Records
// - assumes the inconsistency is caused by an interrupted FAST insertion/deletion
// - does not repair dangling sibling nodes from interrupted FAIR splits
// - mfenceIfNotTSO is a no-op for the intended x86 TSO target
// - clflushWithMfence is a no-op for the current no-crash proof scope
// - this code does not yet establish crash consistency or metadata persistence!
// - caller must already hold node.Lock, since recovery is performed by write threads
// input: node is the node to recover
// output: removes invalid keys between duplicate pointers and updates Cnt
func FASTRecover(node *Node) {
    // Fixes 1–3: also install the marker for leaves created with a nil leftmost pointer.
    // A fresh marker differs from every live record pointer, so this preserves the decoded pairs.
    if node.LeftmostPtr == nil {
        node.LeftmostPtr = newLeftmostMarker()
    }

    // Locate the trailing nil sentinel. Cnt may be stale after an interrupted update.
    sentinel := int64(0)
    for node.Records[sentinel].Ptr != nil {
        sentinel++
    } // current physical array length

    // PAPER (Section 5.2): fix inconsistent tree nodes by removing the
    // garbage key between duplicate pointers, shifting the array left
    for i := int64(0); i < sentinel; {
        // NOT EXPLICITLY IN THE PSEUDOCODE: adapt pointer indexing to our
        // representation, where Records[i].Ptr is the right pointer
        leftPtr := node.LeftmostPtr
        if i > 0 {
            leftPtr = node.Records[i-1].Ptr
        }

        // PAPER (Section 3.2): a key between duplicate pointers is invalid
        if node.Records[i].Ptr != leftPtr {
            i++
            continue // skip to the next record if the current key is valid
        } // invalid key found, proceed to remove it

        // NOT EXPLICITLY IN THE PSEUDOCODE: recovery shifts left, so searches
        // must scan right to left as described in Section 5
        if node.SearchDirFlag%2 == 0 {
            node.SearchDirFlag++ // set to odd for right-to-left search
        }

        // PAPER (Section 5.2): remove the garbage key by shifting left
        // use the same store ordering as FAST deletion in Section 3.5
        for j := i; j < sentinel; j++ {
            if j+1 == sentinel {
                // PAPER (Section 3.5): shift the NULL sentinel left last
                node.Records[j].Ptr = nil
                mfenceIfNotTSO()
                clflushWithMfence(&node.Records[j])
                break
            }

            // PAPER (Section 3.5/Figure 1 reversed): shift key then pointer
            node.Records[j].Key = node.Records[j+1].Key
            mfenceIfNotTSO()
            node.Records[j].Ptr = node.Records[j+1].Ptr
            mfenceIfNotTSO()

            // PAPER (Section 3.5): flush the current dirty cache line
            // before making the next cache line dirty
            if recordAtCachelineBoundary(j + 1) {
                clflushWithMfence(&node.Records[j])
            }
        }

        // NOT EXPLICITLY IN THE PSEUDOCODE: the sentinel moved left one slot
        // check the current index again in case another invalid entry remains
        sentinel--
    }

    // NOT EXPLICITLY IN THE PSEUDOCODE: synchronize Cnt with the sentinel
    // the paper does not specify persistence of this metadata
    node.Cnt = sentinel
}

// Keep each record pointer load independent of the other words read by the scan.
func loadRecordPtr(record *Record) *byte {
    return (*byte)(atomic.LoadPointer((*unsafe.Pointer)(unsafe.Pointer(&record.Ptr))))
}

// LockFreeSearch adapts Algorithm 3 to our node representation.
// NOT EXPLICITLY IN THE PSEUDOCODE:
// - pointer indexing: use Records[i].Ptr as the right pointer and the preceding record's Ptr (or LeftmostPtr at index 0) as the left pointer
// - backward scan: fill in the omitted body using Section 5's description and checks symmetric to the forward scan
// input: node is the node to search, key is the key to search for
// output: the pointer associated with the key if found in this node, a sibling node pointer if the search should continue there, or nil if neither applies
func LockFreeSearch(node *Node, key uint64) (ptr *byte, sibling *Node) {
    var ret *byte // declare ret as a pointer to byte
    for {
    // PSEUDOCODE (1): repeat
        ret = nil // PSEUDOCODE (2): ret ← NULL;
        prevSwitch := atomic.LoadUint64(&node.SearchDirFlag) // PSEUDOCODE (3): prev_switch ← node.switch;
        // Fix 4: the saturated counter can no longer announce changes in scan direction.
        // Search forward under the writer mutex once that value has been published.
        if prevSwitch == math.MaxUint64 {
            node.Lock.Lock()
        }
        if prevSwitch%2 == 0 || prevSwitch == math.MaxUint64 {
        // PSEUDOCODE (4): if prev_switch is even then
            // PSEUDOCODE (5): – we scan this node from left to right
            for i := int64(0); loadRecordPtr(&node.Records[i]) != nil; i++ {
            // PSEUDOCODE (6): for i ← 0; records[i].ptr != NULL; i++ do
                k := atomic.LoadUint64(&node.Records[i].Key)
                if k == key {
                // PSEUDOCODE (7), key comparison: (k ← records[i].key) = key
                    // NOT EXPLICITLY IN THE PSEUDOCODE: Algorithms 1 and 3 use different pointer indexing
                    // Algorithm 1, and our layout, pairs each key with its right pointer, while Algorithm 3 uses its left
                    // we obtain the left pointer from the preceding record, or LeftmostPtr at index 0
                    var left, right *byte
                    if i == 0 {
                        // Fix 3: read slot zero first so a newly installed marker is compared
                        // against the current leftmost pointer. Equal pointers mask the slot.
                        right = loadRecordPtr(&node.Records[0])
                        left = node.LeftmostPtr
                    } else {
                        // Previous order read the left neighbor before the right pointer.
                        // left = loadRecordPtr(&node.Records[i-1])
                        // right = loadRecordPtr(&node.Records[i])
                        // Read right first so the later left read can check whether that pointer is masked.
                        right = loadRecordPtr(&node.Records[i])
                        left = loadRecordPtr(&node.Records[i-1])
                    }
                    if right != nil && left != right { // a live pair has distinct left and right pointers
                    // PSEUDOCODE (7), pointer comparison: records[i].ptr != (t ← records[i+1].ptr)
                        if k == atomic.LoadUint64(&node.Records[i].Key) { // recheck the key to ensure it is still valid after reading the pointers
                        // PSEUDOCODE (8): if (k = records[i].key) then
                            ret = right // PSEUDOCODE (9): ret ← t;
                            break // PSEUDOCODE (10): break;
                        } // PSEUDOCODE (11): end if
                    }
                } // PSEUDOCODE (12): end if
            } // PSEUDOCODE (13): end for
        } else { // PSEUDOCODE (14): else
            // PSEUDOCODE (15): – this node was accessed by a delete query
            // PSEUDOCODE (16): – we have to scan this node from right to left
            for i := atomic.LoadInt64(&node.Cnt) - 1; i >= 0; i-- {
            // PSEUDOCODE (17): for i ← node.cnt − 1; i >= 0; i−− do
                // PSEUDOCODE (18): – omitted due to symmetry and lack of space
                // NOT EXPLICITLY IN THE PSEUDOCODE: backward-scan body applies the forward scan's checks symmetrically
                k := atomic.LoadUint64(&node.Records[i].Key)
                if k == key {
                    // NOT EXPLICITLY IN THE PSEUDOCODE: read the right pointer before the left pointer for this reverse-direction scan
                    // as in the forward scan, adapt pointer indexing to our layout, using LeftmostPtr at index 0
                    right := loadRecordPtr(&node.Records[i])
                    left := node.LeftmostPtr
                    if i > 0 {
                        left = loadRecordPtr(&node.Records[i-1])
                    }
                    if right != nil && left != right {
                    // NOT EXPLICITLY IN THE PSEUDOCODE: reject the nil sentinel and keys between duplicate pointers
                        if k == atomic.LoadUint64(&node.Records[i].Key) {
                        // NOT EXPLICITLY IN THE PSEUDOCODE: recheck the key to ensure it is still valid after reading the pointers
                            ret = right
                            break
                        }
                    }
                }
            } // PSEUDOCODE (19): end for
        } // PSEUDOCODE (20): end if
        if prevSwitch == math.MaxUint64 {
            node.Lock.Unlock()
            break // the mutex protected the scan while the counter was saturated
        }
        if prevSwitch == atomic.LoadUint64(&node.SearchDirFlag) { // if different, a writer changed the insertion/ deletion direction during the scan, so the search may have missed the key
        // PSEUDOCODE (21): until prev_switch = node.switch
            break
        }
    }
    if ret == nil {
    // PSEUDOCODE (22), result check: if ret = NULL
        sibling := node.SiblingPtr
        if sibling != nil {
        // PSEUDOCODE (22), sibling check: && (t ← node.sibling_ptr) then
            if atomic.LoadUint64(&sibling.Records[0].Key) <= key { // if the right sibling's first key is less than or equal to the search key, then the key may be in the sibling
            // PSEUDOCODE (23): if t.records[0].key ≤ key then
                // PSEUDOCODE (24): return t;
                return nil, sibling
            } // PSEUDOCODE (25): end if
        }
    } // PSEUDOCODE (26): end if
    return ret, nil // PSEUDOCODE (27): return ret;
}


// recordAtCachelineBoundary checks whether a record starts a cache line
// assumes 16-byte records and an array starting at a 64-byte cache-line boundary!!
// input: index is the record's index in node.Records
// output: true for indices 0, 4, 8, ... and false otherwise
func recordAtCachelineBoundary(index int64) bool {
    return (index % 4 == 0)
}

// mfenceIfNotTSO is called between stores to preserve the paper's required write order
// no-op for the intended x86 TSO target; other memory models may require a fence here
// this helper does not flush cache lines or guarantee persistence!!
func mfenceIfNotTSO() {}

// NOT EXPLICITLY IN THE PSEUDOCODE: no-op for single-threaded correctness proofs without crashes
// the paper requires a cache-line flush followed by a memory fence here
// this placeholder leaves memory unchanged and does not guarantee persistence!!
func clflushWithMfence(record *Record) {}

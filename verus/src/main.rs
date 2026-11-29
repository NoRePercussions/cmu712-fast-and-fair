mod fast;
use fast::{FastNode, Record};
use std::collections::BTreeMap;

fn main() {
    assert_eq!(std::mem::size_of::<Record>(), 16);
    assert_eq!(std::mem::align_of::<Record>(), 16);
    let mut checks = 0;
    for capacity in [0usize, 1, 4, 17, 64] {
        let mut node = FastNode::new(capacity, u64::MAX);
        let mut reference = BTreeMap::new();
        let mut state = 0x123456789abcdefu64;
        for step in 0..4000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let key = if step % 31 == 0 { u64::MAX } else { state % 80 };
            // Distinct values, all nonzero and different from the header pointer.
            let value = if key == u64::MAX { 1000 } else { key + 1 };
            if state & 1 == 0 {
                let expected = !reference.contains_key(&key) && reference.len() < capacity;
                assert_eq!(node.insert(key, value), expected);
                if expected { reference.insert(key, value); }
            } else {
                assert_eq!(node.delete(key), reference.remove(&key).is_some());
            }
            for query in [key, 0, 30, 79, u64::MAX] {
                let expected = reference.get(&query).copied().unwrap_or(0);
                assert_eq!(node.search(query), expected);
                assert_eq!(node.get(query), expected);
                assert_eq!(node.get_forward(query), expected);
                assert_eq!(node.get_backward(query), expected);
                checks += 4;
            }
        }
    }
    let mut node = FastNode::new(8, u64::MAX);
    for key in [10, 20, 30, 40, 25] { assert!(node.insert(key, key + 100)); }
    assert!(!node.insert(50, 0));
    assert!(!node.insert(50, u64::MAX));
    assert!(!node.insert(50, 110));
    assert!(!node.insert(25, 500));
    for key in [10, 25, 40, 20, 30] {
        assert!(node.delete(key));
        assert_eq!(node.get(key), 0);
    }
    println!("FAST node: {checks} differential lookup checks passed; record size/alignment 16 bytes");
}

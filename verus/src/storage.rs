//! Trusted TSO atomic stores and aligned 64-byte persistence primitives.
use vstd::prelude::*;
use super::durability::Image;
#[cfg(verus_keep_ghost)]
use super::durability::{well_formed, record_line, same_outside_line, power_crash, store_event};
use std::sync::atomic::{AtomicU64, Ordering};

#[repr(C, align(16))]
pub struct Record { pub key: AtomicU64, pub value: AtomicU64 }
const MAGIC: u64 = 0x464153545f4e4f44;
const CACHE_LINE: usize = 64;
pub type PersistFn = unsafe fn(*const u8, usize);
verus! { pub enum RegionError { InvalidRegion, InvalidHeader } }
impl std::fmt::Debug for RegionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self { Self::InvalidRegion => "InvalidRegion", Self::InvalidHeader => "InvalidHeader" })
    }
}
verus! { #[verifier::external_body] pub struct Persistence { callback: PersistFn } }
impl Persistence {
    /// The callback must complete persistence of the aligned 64-byte line.
    pub unsafe fn new(callback: PersistFn) -> Self { Self { callback } }
    #[cfg(target_arch = "x86_64")]
    pub fn x86_pmem() -> Self {
        unsafe fn persist(address: *const u8, _: usize) {
            unsafe {
                std::arch::x86_64::_mm_clflush(address);
                std::arch::x86_64::_mm_mfence();
            }
        }
        Self { callback: persist }
    }
}
enum Backend {
    Mock(Vec<Record>),
    Native { base: *mut u8, persistence: Persistence },
}

verus! {
#[verifier::external_body]
pub struct Storage {
    backend: Backend, slots: usize, left: u64,
    direction: AtomicU64,
    dirty: Option<usize>,
    fail_after: Option<usize>, writes: usize,
}
impl Storage {
    pub uninterp spec fn view(&self) -> Image;
    pub uninterp spec fn epoch(&self) -> u64;
    pub uninterp spec fn id(&self) -> int;
    pub uninterp spec fn durable_view(&self) -> Image;
    pub uninterp spec fn dirty_record(&self) -> Option<usize>;
    pub open spec fn clean(&self) -> bool { self.dirty_record().is_none() }
    pub open spec fn inv(&self) -> bool {
        &&& well_formed(self@)
        &&& match self.dirty_record() {
            None => self.durable_view() == self@,
            Some(i) => i < self@.keys.len()
                && same_outside_line(self.durable_view(), self@, record_line(i as int)),
        }
    }

    #[verifier::external_body]
    pub fn new_mock(capacity: usize, leftmost: u64) -> (out: Self)
        requires capacity < usize::MAX, leftmost != 0,
        ensures out.inv(), out.clean(), out.epoch() == 0, out@.keys.len() == capacity + 1,
            out@.keys == Seq::new((capacity+1) as nat, |i: int| u64::MAX as int),
            out@.ptrs == seq![leftmost as int] + Seq::new((capacity+1) as nat, |i: int| 0int),
    {
        let slots = capacity + 1;
        let mut records = Vec::with_capacity(slots);
        for _ in 0..slots { records.push(Record { key: AtomicU64::new(u64::MAX), value: AtomicU64::new(0) }); }
        Self { backend: Backend::Mock(records), slots, left: leftmost, direction: AtomicU64::new(0), dirty: None, fail_after: None, writes: 0 }
    }
    #[verifier::external_body]
    pub fn from_words(leftmost: u64, words: &[(u64,u64)]) -> (out: Self)
        requires leftmost != 0, words.len() > 0,
        ensures out.inv(), out.clean(), out.epoch() == 0, out@.keys.len() == words.len(),
            out@.keys == Seq::new(words@.len(), |i: int| words@[i].0 as int),
            out@.ptrs == seq![leftmost as int]
                + Seq::new(words@.len(), |i: int| words@[i].1 as int),
    {
        if leftmost == 0 || words.is_empty() { std::process::abort(); }
        let mut records = Vec::with_capacity(words.len());
        for &(key,value) in words { records.push(Record { key: AtomicU64::new(key), value: AtomicU64::new(value) }); }
        Self { backend: Backend::Mock(records), slots: words.len(), left: leftmost, direction: AtomicU64::new(0), dirty: None, fail_after: None, writes: 0 }
    }

    /// The mapping must remain valid, exclusive and genuinely persistent for
    /// this handle's lifetime. It is owned/freed by the caller, not by Storage.
    #[verifier::external_body]
    pub unsafe fn format_region(base: *mut u8, bytes: usize, capacity: usize,
        leftmost: u64, persistence: Persistence) -> (out: Result<Self,RegionError>)
        requires capacity < usize::MAX, leftmost != 0,
        ensures match out {
            Ok(region) => region.inv() && region.clean() && region.epoch() == 0 && region@.keys.len() == capacity + 1
                && region@.keys == Seq::new((capacity+1) as nat, |i: int| u64::MAX as int)
                && region@.ptrs == seq![leftmost as int] + Seq::new((capacity+1) as nat, |i: int| 0int),
            Err(_) => true,
        },
    {
        let slots = match capacity.checked_add(1) { Some(n) => n, None => return Err(RegionError::InvalidRegion) };
        let need = match region_bytes(slots) { Some(n) => n, None => return Err(RegionError::InvalidRegion) };
        if base.is_null() || (base as usize) % CACHE_LINE != 0 || need > bytes || leftmost == 0 {
            return Err(RegionError::InvalidRegion);
        }
        unsafe {
            // Invalidate first; a valid header is committed only after all
            // immutable metadata, records, and the end sentinel are durable.
            write_persistent(base,0,0,&persistence);
            for offset in (8..CACHE_LINE).step_by(8) { write_persistent(base,offset,0,&persistence); }
            for offset in (CACHE_LINE..need).step_by(16) {
                write_persistent(base,offset,u64::MAX,&persistence);
                write_persistent(base,offset+8,0,&persistence);
            }
            write_persistent(base,8,capacity as u64,&persistence);
            write_persistent(base,16,leftmost,&persistence);
            write_persistent(base,24,1,&persistence);
            write_persistent(base,0,MAGIC,&persistence);
        }
        Ok(Self { backend: Backend::Native { base, persistence }, slots, left: leftmost,
            direction: AtomicU64::new(0), dirty: None, fail_after: None, writes: 0 })
    }

    /// Reopen a previously formatted, exclusively mapped FAST region. Header
    /// checks are runtime checks; records are normalized by FastNode recovery.
    #[verifier::external_body]
    pub unsafe fn restore_region(base: *mut u8, bytes: usize, persistence: Persistence)
        -> (out: Result<Self,RegionError>)
        ensures match out { Ok(region) => region.inv() && region.clean() && region.epoch() == 0, Err(_) => true },
    {
        if base.is_null() || (base as usize) % CACHE_LINE != 0 || bytes < CACHE_LINE {
            return Err(RegionError::InvalidRegion);
        }
        let magic = unsafe { (&*(base as *const AtomicU64)).load(Ordering::SeqCst) };
        let capacity = unsafe { (&*(base.add(8) as *const AtomicU64)).load(Ordering::SeqCst) };
        let leftmost = unsafe { (&*(base.add(16) as *const AtomicU64)).load(Ordering::SeqCst) };
        let version = unsafe { (&*(base.add(24) as *const AtomicU64)).load(Ordering::SeqCst) };
        if magic != MAGIC || version != 1 || leftmost == 0 || capacity >= usize::MAX as u64 {
            return Err(RegionError::InvalidHeader);
        }
        let slots = capacity as usize + 1;
        if region_bytes(slots).map_or(true, |need| need > bytes) { return Err(RegionError::InvalidHeader); }
        Ok(Self { backend: Backend::Native { base, persistence }, slots, left: leftmost,
            direction: AtomicU64::new(0), dirty: None, fail_after: None, writes: 0 })
    }

    // Volatile metadata. A newly attached or exclusively recovered node starts at zero.
    #[verifier::external_body]
    pub fn read_epoch(&self) -> (epoch: u64)
        ensures epoch == self.epoch(),
    { self.direction.load(Ordering::SeqCst) }

    #[verifier::external_body]
    pub(crate) fn advance_epoch(&mut self) -> (epoch: u64)
        requires old(self).inv(), old(self).epoch() < u64::MAX,
        ensures self.inv(), self@ == old(self)@, self.id() == old(self).id(),
            self.durable_view() == old(self).durable_view(), self.dirty_record() == old(self).dirty_record(),
            epoch == self.epoch(), epoch == old(self).epoch() + 1,
    {
        let epoch = self.direction.load(Ordering::SeqCst).checked_add(1).unwrap();
        self.direction.store(epoch, Ordering::SeqCst);
        epoch
    }

    #[verifier::external_body]
    pub(crate) fn reset_epoch(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self@ == old(self)@, self.id() == old(self).id(),
            self.durable_view() == old(self).durable_view(), self.dirty_record() == old(self).dirty_record(),
            self.epoch() == 0,
    { self.direction.store(0, Ordering::SeqCst); }

    #[verifier::external_body]
    pub fn len(&self) -> (n: usize)
        requires self.inv(),
        ensures n == self@.keys.len(), n > 0,
    { self.slots }
    #[verifier::external_body]
    pub fn leftmost(&self) -> (p: u64)
        requires self.inv(),
        ensures p == self@.ptrs[0], p != 0,
    { self.left }
    #[verifier::external_body]
    pub fn read_key(&self, i: usize) -> (value: u64)
        requires self.inv(), i < self@.keys.len(),
        ensures value == self@.keys[i as int],
    { self.load(i, true) }
    #[verifier::external_body]
    pub fn read_value(&self, i: usize) -> (value: u64)
        requires self.inv(), i < self@.keys.len(),
        ensures value == self@.ptrs[i as int + 1],
    { self.load(i, false) }
    #[verifier::external_body]
    pub(crate) fn pending_record(&self) -> (out: Option<usize>)
        ensures out == self.dirty_record(),
    { self.dirty }

    pub(crate) fn on_record_line(&self, a: usize, b: usize) -> (out: bool)
        ensures out == (record_line(a as int) == record_line(b as int)),
    { a / 4 == b / 4 }

    pub(crate) fn flush_pending(&mut self)
        requires old(self).inv(),
        ensures self.inv(), self.clean(), self@ == old(self)@,
            self.durable_view() == old(self).durable_view(),
            self.id() == old(self).id(), self.epoch() == old(self).epoch(),
    {
        if let Some(i) = self.pending_record() {
            self.flush_record(i);
        }
    }

    // Stores become visible in TSO order. The durable line can retain its
    // previous version or advance to the latest visible version.
    #[verifier::external_body]
    pub(crate) fn write_word(&mut self, i: usize, key: bool, value: u64,
        Ghost(permitted): Ghost<Set<Image>>)
        requires old(self).inv(), i < old(self)@.keys.len(),
            match old(self).dirty_record() {
                None => true,
                Some(j) => record_line(j as int) == record_line(i as int),
            },
            forall |s: Image| power_crash(
                old(self).durable_view(), store_event(old(self)@, i as int, key, value as int), s)
                ==> #[trigger] permitted.contains(s),
        ensures self.inv(), self.id() == old(self).id(), self.epoch() == old(self).epoch(),
            self@ == store_event(old(self)@, i as int, key, value as int).after,
            self.dirty_record() == Some(i), permitted.contains(self.durable_view()),
            power_crash(
                old(self).durable_view(), store_event(old(self)@, i as int, key, value as int),
                self.durable_view()),
    {
        self.store(i, key, value);
        self.dirty = Some(i);
    }

    // Reaching the end of a flush confirms that the prophecy kept the line.
    #[verifier::external_body]
    pub(crate) fn flush_record(&mut self, i: usize)
        requires old(self).inv(), old(self).dirty_record() == Some(i),
        ensures self.inv(), self.clean(), self@ == old(self)@,
            self.durable_view() == old(self).durable_view(),
            self.id() == old(self).id(), self.epoch() == old(self).epoch(),
    {
        if i >= self.slots { std::process::abort(); }
        if let Backend::Native { base, persistence } = &self.backend {
            unsafe {
                let offset = CACHE_LINE + 16 * i;
                (persistence.callback)((*base).add(offset & !(CACHE_LINE - 1)), CACHE_LINE);
            }
        }
        self.dirty = None;
    }
}
}

// Native implementation of the trusted words. Private, so unverified safe
// callers cannot bypass range checks or create aliased native regions.
impl Storage {
    fn load(&self, i: usize, key: bool) -> u64 {
        if i >= self.slots { std::process::abort(); }
        match &self.backend {
            Backend::Mock(records) => {
                if key { records[i].key.load(Ordering::SeqCst) }
                else { records[i].value.load(Ordering::SeqCst) }
            }
            Backend::Native { base, .. } => unsafe {
                let offset = CACHE_LINE + 16 * i + if key { 0 } else { 8 };
                (&*((*base).add(offset) as *const AtomicU64)).load(Ordering::SeqCst)
            },
        }
    }
    fn store(&mut self, i: usize, key: bool, value: u64) {
        if i >= self.slots { std::process::abort(); }
        if self.fail_after == Some(0) { std::panic::panic_any("simulated crash"); }
        match &self.backend {
            Backend::Mock(records) => {
                if key { records[i].key.store(value, Ordering::SeqCst); }
                else { records[i].value.store(value, Ordering::SeqCst); }
            }
            Backend::Native { base, .. } => unsafe {
                let address = (*base).add(CACHE_LINE + 16 * i + if key { 0 } else { 8 });
                (&*(address as *const AtomicU64)).store(value, Ordering::SeqCst);
            },
        }
        self.writes = self.writes.saturating_add(1);
        if self.fail_after == Some(self.writes) { std::panic::panic_any("simulated crash"); }
    }
    pub fn snapshot(&self) -> Vec<(u64,u64)> {
        let mut words = Vec::with_capacity(self.slots);
        for i in 0..self.slots { words.push((self.load(i,true), self.load(i,false))); }
        words
    }
    pub fn inject_crash(&mut self, after: Option<usize>) { self.fail_after = after; self.writes = 0; }
    pub fn write_count(&self) -> usize { self.writes }
}

fn region_bytes(slots: usize) -> Option<usize> {
    slots.checked_mul(16).and_then(|n| n.checked_add(CACHE_LINE))
        .and_then(|n| n.checked_add(CACHE_LINE - 1)).map(|n| n & !(CACHE_LINE - 1))
}
unsafe fn write_persistent(base: *mut u8, offset: usize, value: u64, persistence: &Persistence) {
    unsafe {
        let p = base.add(offset);
        (&*(p as *const AtomicU64)).store(value, Ordering::SeqCst);
        (persistence.callback)(base.add(offset & !(CACHE_LINE - 1)), CACHE_LINE);
    }
}

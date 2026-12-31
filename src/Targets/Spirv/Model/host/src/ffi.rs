//! The machine of a pair for a host in another language: ../../host.ts calls it. Each machine has a thread and a
//! device of its own, so that its step comes back at once and its end waits for nothing else.
use crate::gpu::Gpu;
use crate::machine::{Kind, Machine, Options, Range, Stop};
use std::sync::{atomic::{AtomicBool, Ordering}, Arc, Condvar, Mutex};
use std::time::Duration;

/// What spv_wait gives. READY: it is loaded, or stopped for no reason yet. The others are how its last step ended.
const READY: u32 = 0;
const REQUEST: u32 = 1;
const HALT: u32 = 2;
const OUT_OF_MEMORY: u32 = 3;
const NO_RESULT: u32 = 4;
const REFUSED: u32 = 5;
const UNSUPPORTED: u32 = 6;
const LOST: u32 = 7;
const ERROR: u32 = 8;

/// A part of an input, which stays where it is until the step has ended.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Part { at: *const u8, size: u64 }

struct Parts(Vec<Part>);
unsafe impl Send for Parts {}

/// The machine is used by one thread at a time: its own during a step, and that of the host between two.
struct Resident(Option<Machine>);
unsafe impl Send for Resident {}

/// open: whether there is a device, when that is known. next: the step to do. bytes: what the last step gave, or why it failed.
struct State { open: Option<bool>, busy: bool, over: bool, next: Option<Parts>, status: u32, bytes: Vec<u8>, dispatches: u64, machine: Resident }

pub struct Slot { state: Arc<(Mutex<State>, Condvar)>, over: Arc<AtomicBool>, thread: Option<std::thread::JoinHandle<()>> }

fn status(k: Kind) -> u32 {
    match k { Kind::Refused => REFUSED, Kind::Unsupported => UNSUPPORTED, Kind::Lost => LOST, Kind::Limit | Kind::Error => ERROR }
}

unsafe fn step(m: &mut Machine, ps: &Parts) -> (u32, Vec<u8>) {
    match m.run(Some(ps.0.iter().map(|p| if p.size == 0 { &[][..] } else { std::slice::from_raw_parts(p.at, p.size as usize) }).collect())) {
        Ok(Stop::Request(q)) => (REQUEST, q),
        Ok(Stop::Halt(b)) => (HALT, b),
        Ok(Stop::OutOfMemory) => (OUT_OF_MEMORY, vec![]),
        Ok(Stop::NoResult) => (NO_RESULT, vec![]),
        // a step has one input, and the program asks for a second one before it answers
        Ok(Stop::Want) => (UNSUPPORTED, vec![]),
        Err(f) => (status(f.kind), f.text.into_bytes()),
    }
}

unsafe fn serve(state: &(Mutex<State>, Condvar), over: Arc<AtomicBool>, o: Options, program: Vec<u8>) {
    let (lock, bell) = state;
    let gpu = Gpu::open(&o.icd, &o.device);
    { let mut s = lock.lock().unwrap(); s.open = Some(gpu.is_ok()); bell.notify_all(); }
    // a machine that the driver refuses stays so: each step of it ends in the same way
    let mut fault = None;
    let mut machine = match gpu {
        Err(text) => { fault = Some((LOST, text.into_bytes())); None }
        Ok(g) => Machine::load(g, &o, &program).map_err(|f| fault = Some((status(f.kind), f.text.into_bytes()))).ok(),
    };
    drop(program);
    if let Some(m) = &mut machine { m.over = over }
    loop {
        let mut s = lock.lock().unwrap();
        s.machine = Resident(machine.take());
        s.busy = s.next.is_some();
        if !s.busy { bell.notify_all() }
        while s.next.is_none() && !s.over { s = bell.wait(s).unwrap() }
        machine = s.machine.0.take();
        let Some(parts) = s.next.take() else { break };
        drop(s);
        let end = match (&mut machine, &fault) { (Some(m), None) => step(m, &parts), (_, Some(f)) => f.clone(), (None, None) => (ERROR, vec![]) };
        if end.0 != REQUEST { fault.get_or_insert_with(|| end.clone()); }
        let mut s = lock.lock().unwrap();
        (s.status, s.bytes) = end;
        s.dispatches = machine.as_ref().map_or(0, |m| m.tally.dispatches);
    }
    if let Some(m) = machine { m.free() }
}

/// A machine for the program on the first device with this in its name. lose: so many dispatches until the device counts as lost,
/// or -1. max_pages: 0 for no limit but that of the device.
#[no_mangle]
pub unsafe extern "C" fn spv_new(program: *const u8, size: u64, device: *const u8, device_size: u64, max_pages: u64, lose: i64) -> *mut Slot {
    std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~");
    let bytes = |at, n: u64| if n == 0 { vec![] } else { std::slice::from_raw_parts(at, n as usize).to_vec() };
    let o = Options {
        device: String::from_utf8_lossy(&bytes(device, device_size)).into_owned(),
        max_pages: (max_pages > 0).then_some(max_pages),
        lose: u64::try_from(lose).ok(),
        ..Options::default()
    };
    let program = bytes(program, size);
    let state = Arc::new((Mutex::new(State { open: None, busy: true, over: false, next: None, status: READY, bytes: vec![], dispatches: 0, machine: Resident(None) }), Condvar::new()));
    let (its, over) = (state.clone(), Arc::new(AtomicBool::new(false)));
    let its_over = over.clone();
    Box::into_raw(Box::new(Slot { state, over, thread: Some(std::thread::spawn(move || serve(&its, its_over, o, program))) }))
}

/// Whether there is such a device.
#[no_mangle]
pub unsafe extern "C" fn spv_is_open(slot: &Slot) -> bool {
    let (lock, bell) = &*slot.state;
    bell.wait_while(lock.lock().unwrap(), |s| s.open.is_none()).unwrap().open == Some(true)
}

/// Starts a step with the parts as its input, and comes back at once.
#[no_mangle]
pub unsafe extern "C" fn spv_step(slot: &Slot, parts: *const Part, count: u64) {
    let (lock, bell) = &*slot.state;
    let mut s = lock.lock().unwrap();
    s.next = Some(Parts(if count == 0 { vec![] } else { std::slice::from_raw_parts(parts, count as usize).to_vec() }));
    s.busy = true;
    bell.notify_all()
}

/// Waits at most so many microseconds for the end of the step, and gives whether it has ended.
#[no_mangle]
pub unsafe extern "C" fn spv_is_done(slot: &Slot, limit: u64) -> bool {
    let (lock, bell) = &*slot.state;
    !bell.wait_timeout_while(lock.lock().unwrap(), Duration::from_micros(limit), |s| s.busy).unwrap().1.timed_out()
}

/// Waits for the end of the step, and gives how it ended. to: gets the address and the number of the bytes that it gave, which
/// stay until the next step, and how many dispatches the machine did so far.
#[no_mangle]
pub unsafe extern "C" fn spv_wait(slot: &Slot, to: *mut u64) -> u32 {
    let (lock, bell) = &*slot.state;
    let s = bell.wait_while(lock.lock().unwrap(), |s| s.busy).unwrap();
    *to = s.bytes.as_ptr() as u64;
    *to.add(1) = s.bytes.len() as u64;
    *to.add(2) = s.dispatches;
    s.status
}

/// Copies ranges of its memory between two steps. 0: done. 1: one is outside, and it copied nothing. 2: the memory cannot be read.
#[no_mangle]
pub unsafe extern "C" fn spv_read(slot: &Slot, ranges: *const Range, count: u64) -> u32 {
    let s = slot.state.0.lock().unwrap();
    if s.busy { return 2 }
    match &s.machine.0 { None => 2, Some(m) => match m.fetch(std::slice::from_raw_parts(ranges, count as usize)) { Ok(true) => 0, Ok(false) => 1, Err(_) => 2 } }
}

/// Ends the machine after the dispatch that runs, and gives its memory back. Nobody can collect its step any more.
#[no_mangle]
pub unsafe extern "C" fn spv_stop(slot: *mut Slot) {
    let mut slot = Box::from_raw(slot);
    slot.over.store(true, Ordering::Relaxed);
    { let (lock, bell) = &*slot.state; lock.lock().unwrap().over = true; bell.notify_all(); }
    if let Some(t) = slot.thread.take() { let _ = t.join(); }
}

//! A program of our SPIR-V target on one Vulkan device, from one stop to the next. ../../impl.bend is its contract.
//! It never asks the driver for more than it can stop: a dispatch aims at Options::ms, and memory grows by copies up to a limit.
use crate::{gpu, module};
use ash::vk;
use std::sync::{atomic::{AtomicBool, Ordering}, Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub const PAGE: u64 = 65536;
pub const MOST_TURNS: u32 = 1 << 22;
/// The most groups and pages of the contract.
pub const MOST_GROUPS: u32 = 65536;
const MOST_PAGES: u64 = 65535;
/// The words of control that belong to the host, and those that it reads: the others are the program's own, and nothing but the
/// choice of lanes and --stats uses them. OFFER: for how many lanes the program has work. OWN: how often the first lane collected
/// alone, STOPS: how often all lanes stopped, USEFUL: the turns that did work, all from the start of the run and modulo 2^32.
/// HELPERS: the place in control of the same number as OWN for each other lane, and how many they are.
const HOST_WORDS: usize = 5;
const SEEN_WORDS: usize = 16;
const OFFER: usize = 5;
const OWN: usize = 11;
const STOPS: usize = 12;
const USEFUL: usize = 13;
const HELPERS: [usize; 2] = [14, 15];
/// From this dispatch on, a later module that the program asks for is built. Before it the answer is that it is not ready: a build costs as much as
/// many dispatches, and a short run would only pay for it.
const BUILDS_FROM: u64 = 64;
/// How often a wait for a module looks whether the machine is over.
const LOOK: Duration = Duration::from_millis(10);

struct Buf { b: vk::Buffer, m: vk::DeviceMemory, pages: u64 }

/// The pipeline of a module, or the call that failed.
type Built = Result<vk::Pipeline, (&'static str, vk::Result)>;

#[derive(Clone, Copy)]
enum Build { Idle, Runs, Done(Built) }

/// The device, with what a thread that builds a module needs of it. The machine never waits for such a thread at its end: the
/// last of them that lets the device go destroys it.
struct Device { g: gpu::Gpu, set_layout: vk::DescriptorSetLayout, layout: vk::PipelineLayout, builds: Mutex<Vec<Build>>, bell: Condvar }

impl Device {
    // no check that it is valid: the proof a_run_is_in_the_subset (../../../Link/spec.bend) says so of what our compiler makes
    unsafe fn build(&self, words: &[u32], how: vk::PipelineCreateFlags) -> Built {
        let d = &self.g.d;
        let m = d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(words), None).map_err(|x| ("shader module", x))?;
        let st = vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main");
        let made = d.create_compute_pipelines(vk::PipelineCache::null(), &[vk::ComputePipelineCreateInfo::default().stage(st).layout(self.layout).flags(how)], None);
        d.destroy_shader_module(m, None);
        made.map(|ps| ps[0]).map_err(|x| ("pipeline", x.1))
    }

    /// Takes the module k from the cache of the driver, or builds it beside the run.
    unsafe fn start(self: &Arc<Self>, k: usize, words: Vec<u32>) -> R<()> {
        if self.g.tells_cache {
            let built = self.build(&words, vk::PipelineCreateFlags::FAIL_ON_PIPELINE_COMPILE_REQUIRED);
            if !matches!(built, Err((_, vk::Result::PIPELINE_COMPILE_REQUIRED))) { self.builds.lock().unwrap()[k] = Build::Done(built); return Ok(()) }
        }
        self.builds.lock().unwrap()[k] = Build::Runs;
        let its = self.clone();
        std::thread::Builder::new().spawn(move || unsafe {
            let built = its.build(&words, Default::default());
            its.builds.lock().unwrap()[k] = Build::Done(built);
            its.bell.notify_all();
            its.release()
        }).map_err(|x| format!("thread: {x}"))?;
        Ok(())
    }

    unsafe fn release(self: Arc<Self>) {
        let Some(Device { g, set_layout, layout, builds, .. }) = Arc::into_inner(self) else { return };
        for b in builds.into_inner().unwrap() { if let Build::Done(Ok(p)) = b { g.d.destroy_pipeline(p, None) } }
        g.d.destroy_pipeline_layout(layout, None);
        g.d.destroy_descriptor_set_layout(set_layout, None);
        g.free()
    }
}

struct Host { v: Arc<Device>, bufs: Vec<Buf>, stage: vk::Buffer, stage_memory: vk::DeviceMemory, at: *mut u8, stage_size: u64, sets: vk::DescriptorPool, set: vk::DescriptorSet, cb: vk::CommandBuffer, fence: vk::Fence, max_pages: u64, stamps: Option<vk::QueryPool> }

/// Why there is no outcome. Error: of the tool or the driver. Limit: the device allows less than an option or a module needs.
/// Refused: the driver or its limits do not take the program. Unsupported: the program does what the contract does not have.
#[derive(Clone, Copy, PartialEq)]
pub enum Kind { Error, Limit, Refused, Unsupported, Lost }

pub struct Fault { pub kind: Kind, pub text: String }
impl<T: Into<String>> From<T> for Fault { fn from(text: T) -> Fault { Fault { kind: Kind::Error, text: text.into() } } }
pub fn unsupported<T>(text: String) -> R<T> { Err(Fault { kind: Kind::Unsupported, text: format!("unsupported: {text}") }) }

pub type R<T> = Result<T, Fault>;
fn e<T>(what: &str, r: Result<T, vk::Result>) -> R<T> {
    r.map_err(|x| Fault { kind: if x == vk::Result::ERROR_DEVICE_LOST { Kind::Lost } else { Kind::Error }, text: format!("{what}: {x:?}") })
}

/// An error when the program or an option needs more than the device allows.
pub fn within(what: &str, needs: u64, allows: u64) -> R<()> {
    if needs <= allows { Ok(()) } else { Err(Fault { kind: Kind::Limit, text: format!("the device allows {allows} {what}, and this needs {needs}") }) }
}

/// Nothing when there is no memory left. Each other failure is an error.
fn room<T>(what: &str, r: Result<T, vk::Result>) -> R<Option<T>> {
    match r {
        Ok(x) => Ok(Some(x)),
        Err(vk::Result::ERROR_OUT_OF_DEVICE_MEMORY | vk::Result::ERROR_OUT_OF_HOST_MEMORY) => Ok(None),
        Err(x) => e(what, Err(x)),
    }
}

/// The driver may refuse a program, and may not have memory for it. A lost device is an error and no refusal.
fn taken<T>(what: &str, r: Result<T, vk::Result>) -> R<T> {
    match r {
        Err(vk::Result::ERROR_DEVICE_LOST) => e(what, r),
        r => r.map_err(|x| Fault { kind: Kind::Refused, text: format!("refused: {what}: {x:?}") }),
    }
}

/// Later commands see what the earlier ones in the stages a wrote.
unsafe fn bar(d: &ash::Device, cb: vk::CommandBuffer, a: vk::PipelineStageFlags, b: vk::PipelineStageFlags, x: vk::AccessFlags, y: vk::AccessFlags) {
    d.cmd_pipeline_barrier(cb, a, b, Default::default(), &[vk::MemoryBarrier::default().src_access_mask(x).dst_access_mask(y)], &[], &[])
}

unsafe fn make(g: &gpu::Gpu, size: u64, usage: vk::BufferUsageFlags, want: vk::MemoryPropertyFlags, must: vk::MemoryPropertyFlags) -> R<Option<(vk::Buffer, vk::DeviceMemory)>> {
    let Some(b) = room("buffer", g.d.create_buffer(&vk::BufferCreateInfo::default().size(size).usage(usage), None))? else { return Ok(None) };
    let r = g.d.get_buffer_memory_requirements(b);
    let find = |f: vk::MemoryPropertyFlags| (0..g.mem.memory_type_count).find(|k| r.memory_type_bits >> k & 1 != 0 && g.mem.memory_types[*k as usize].property_flags.contains(f));
    let k = find(want).or(find(must)).ok_or("no memory type")?;
    match room("memory", g.d.allocate_memory(&vk::MemoryAllocateInfo::default().allocation_size(r.size).memory_type_index(k), None))? {
        Some(m) => { e("bind", g.d.bind_buffer_memory(b, m, 0))?; Ok(Some((b, m))) }
        None => { g.d.destroy_buffer(b, None); Ok(None) }
    }
}

impl Host {
    unsafe fn new(g: gpu::Gpu, max_pages: u64, stats: bool) -> R<Host> {
        let d = &g.d;
        let stage_size = 4 << 20;
        let host = vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT;
        let (stage, sm) = make(&g, stage_size, vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST, host | vk::MemoryPropertyFlags::HOST_CACHED, host)?.ok_or("no memory for the host")?;
        let at = e("map", d.map_memory(sm, 0, vk::WHOLE_SIZE, Default::default()))? as *mut u8;
        let bs: Vec<_> = (0..4).map(|k| vk::DescriptorSetLayoutBinding::default().binding(k).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(1).stage_flags(vk::ShaderStageFlags::COMPUTE)).collect();
        let sl = e("set layout", d.create_descriptor_set_layout(&vk::DescriptorSetLayoutCreateInfo::default().bindings(&bs), None))?;
        let layout = e("layout", d.create_pipeline_layout(&vk::PipelineLayoutCreateInfo::default().set_layouts(&[sl]), None))?;
        let ps = [vk::DescriptorPoolSize::default().ty(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(4)];
        let pool = e("pool", d.create_descriptor_pool(&vk::DescriptorPoolCreateInfo::default().max_sets(1).pool_sizes(&ps), None))?;
        let set = e("set", d.allocate_descriptor_sets(&vk::DescriptorSetAllocateInfo::default().descriptor_pool(pool).set_layouts(&[sl])))?[0];
        let cb = e("commands", d.allocate_command_buffers(&vk::CommandBufferAllocateInfo::default().command_pool(g.pool).command_buffer_count(1)))?[0];
        let fence = e("fence", d.create_fence(&Default::default(), None))?;
        let stamps = if stats && g.stamp_bits > 0 {
            Some(e("clock", d.create_query_pool(&vk::QueryPoolCreateInfo::default().query_type(vk::QueryType::TIMESTAMP).query_count(2), None))?)
        } else { None };
        Ok(Host { v: Arc::new(Device { g, set_layout: sl, layout, builds: Mutex::default(), bell: Condvar::new() }), bufs: vec![], stage, stage_memory: sm, at, stage_size, sets: pool, set, cb, fence, max_pages, stamps })
    }

    /// Records commands, and waits for their end.
    unsafe fn submit(&self, f: impl FnOnce(&ash::Device, vk::CommandBuffer)) -> R<()> {
        self.submit_for(1_500_000_000, f)
    }

    /// Runs the module of the pipeline on no lane at all. A driver may build a module only when it first runs, and that can take longer than
    /// a dispatch may: here it has the time, and it touches no word. A GPU has built it before, so it does nothing.
    unsafe fn warm(&self, pipe: vk::Pipeline) -> R<()> {
        self.submit_for(120_000_000_000, |d, cb| {
            d.cmd_bind_pipeline(cb, vk::PipelineBindPoint::COMPUTE, pipe);
            d.cmd_bind_descriptor_sets(cb, vk::PipelineBindPoint::COMPUTE, self.v.layout, 0, &[self.set], &[]);
            d.cmd_dispatch(cb, 0, 1, 1);
        })
    }

    /// Records commands, and waits for their end for so many nanoseconds.
    unsafe fn submit_for(&self, limit: u64, f: impl FnOnce(&ash::Device, vk::CommandBuffer)) -> R<()> {
        let d = &self.v.g.d;
        e("begin", d.begin_command_buffer(self.cb, &vk::CommandBufferBeginInfo::default().flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT)))?;
        f(d, self.cb);
        e("end", d.end_command_buffer(self.cb))?;
        e("submit", d.queue_submit(self.v.g.q, &[vk::SubmitInfo::default().command_buffers(&[self.cb])], self.fence))?;
        // a dispatch that does not end is an error of the tool, and never an outcome
        e("the driver did not end the dispatch in time", d.wait_for_fences(&[self.fence], true, limit))?;
        e("reset", d.reset_fences(&[self.fence]))
    }

    /// A buffer of so many pages of zeros, or nothing when there is no memory for it.
    unsafe fn buffer(&self, pages: u64) -> R<Option<Buf>> {
        use vk::{AccessFlags as A, PipelineStageFlags as S};
        let u = vk::BufferUsageFlags::STORAGE_BUFFER | vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        let Some((b, m)) = make(&self.v.g, (pages * PAGE).max(PAGE), u, vk::MemoryPropertyFlags::DEVICE_LOCAL, vk::MemoryPropertyFlags::empty())? else { return Ok(None) };
        self.submit(|d, c| {
            d.cmd_fill_buffer(c, b, 0, vk::WHOLE_SIZE, 0);
            bar(d, c, S::TRANSFER, S::TRANSFER, A::TRANSFER_WRITE, A::TRANSFER_READ | A::TRANSFER_WRITE);
        })?;
        Ok(Some(Buf { b, m, pages }))
    }

    unsafe fn bind(&self) {
        for (k, b) in self.bufs.iter().enumerate() {
            let bi = [vk::DescriptorBufferInfo::default().buffer(b.b).range(vk::WHOLE_SIZE)];
            self.v.g.d.update_descriptor_sets(&[vk::WriteDescriptorSet::default().dst_set(self.set).dst_binding(k as u32).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).buffer_info(&bi)], &[]);
        }
    }

    /// Writes the parts one after the other, and zeros up to the end of the last word.
    unsafe fn write(&self, k: usize, at: u64, parts: &[&[u8]]) -> R<()> {
        let all: usize = parts.iter().map(|p| p.len()).sum();
        let (mut done, mut part, mut from) = (0, 0, 0);
        while done < all {
            let size = (all - done).min(self.stage_size as usize);
            let mut have = 0;
            while have < size {
                let n = (parts[part].len() - from).min(size - have);
                std::ptr::copy_nonoverlapping(parts[part].as_ptr().add(from), self.at.add(have), n);
                (have, from) = (have + n, from + n);
                if from == parts[part].len() { (part, from) = (part + 1, 0) }
            }
            let whole = size.next_multiple_of(4);
            std::ptr::write_bytes(self.at.add(size), 0, whole - size);
            self.submit(|d, cb| d.cmd_copy_buffer(cb, self.stage, self.bufs[k].b, &[vk::BufferCopy::default().dst_offset(at + done as u64).size(whole as u64)]))?;
            done += size;
        }
        Ok(())
    }

    /// The place of n bytes in the memory of the program, when they are in it and start a word.
    fn place(&self, a: u32, n: u64) -> R<u64> {
        if a % 4 == 0 && a as u64 + n <= self.bufs[1].pages * PAGE { Ok(a as u64) }
        else { unsupported(format!("{n} bytes at {a}, in a memory of {} pages", self.bufs[1].pages)) }
    }

    unsafe fn read(&self, k: usize, at: u64, n: u64) -> R<Vec<u8>> {
        use vk::{AccessFlags as A, PipelineStageFlags as S};
        let mut out = vec![];
        while (out.len() as u64) < n {
            let m = (n - out.len() as u64).min(self.stage_size);
            self.submit(|d, cb| {
                d.cmd_copy_buffer(cb, self.bufs[k].b, self.stage, &[vk::BufferCopy::default().src_offset(at + out.len() as u64).size(m.next_multiple_of(4))]);
                bar(d, cb, S::TRANSFER, S::HOST, A::TRANSFER_WRITE, A::HOST_READ);
            })?;
            out.extend_from_slice(std::slice::from_raw_parts(self.at, m as usize));
        }
        Ok(out)
    }

    /// n more pages for the buffer k, or as many as twice what it has; the pages that it has then. Without memory for the first,
    /// it gives what the program needs, and without memory for that nothing.
    unsafe fn grow(&mut self, k: usize, n: u64) -> R<u64> {
        let (old, need) = (self.bufs[k].pages, self.bufs[k].pages + n);
        if need > self.max_pages { return Ok(old) }
        let most = need.max(old * 2).min(self.max_pages);
        let new = match self.buffer(most)? { None if most > need => self.buffer(need)?, new => new };
        let Some(new) = new else { return Ok(old) };
        let was = std::mem::replace(&mut self.bufs[k], new);
        if old > 0 { let to = self.bufs[k].b; self.submit(|d, c| d.cmd_copy_buffer(c, was.b, to, &[vk::BufferCopy::default().size(old * PAGE)]))? }
        self.v.g.d.destroy_buffer(was.b, None);
        self.v.g.d.free_memory(was.m, None);
        self.bind();
        Ok(self.bufs[k].pages)
    }

    /// Copies ranges of the memory of the program to their places here, a range at any byte. False when one is not inside of the
    /// memory and of its 32 bit addresses, and then it copies nothing.
    unsafe fn fetch(&self, ranges: &[Range]) -> R<bool> {
        let end = (self.bufs[1].pages * PAGE).min(1 << 32);
        if !ranges.iter().all(|r| r.at.checked_add(r.size).is_some_and(|x| x <= end)) { return Ok(false) }
        let (mut regions, mut places, mut used) = (vec![], vec![], 0u64);
        for r in ranges {
            let mut done = 0;
            while done < r.size {
                if self.stage_size - used < 8 { self.gather(&regions, &places)?; regions.clear(); places.clear(); used = 0 }
                let (from, skip) = ((r.at + done) & !3, (r.at + done) & 3);
                let n = (r.size - done).min(self.stage_size - used - skip);
                let whole = (skip + n).next_multiple_of(4).min(self.stage_size - used);
                regions.push(vk::BufferCopy::default().src_offset(from).dst_offset(used).size(whole));
                places.push((used + skip, n, r.to.add(done as usize)));
                (done, used) = (done + n, used + whole);
            }
        }
        if !regions.is_empty() { self.gather(&regions, &places)? }
        Ok(true)
    }

    unsafe fn gather(&self, regions: &[vk::BufferCopy], places: &[(u64, u64, *mut u8)]) -> R<()> {
        use vk::{AccessFlags as A, PipelineStageFlags as S};
        self.submit(|d, cb| {
            d.cmd_copy_buffer(cb, self.bufs[1].b, self.stage, regions);
            bar(d, cb, S::TRANSFER, S::HOST, A::TRANSFER_WRITE, A::HOST_READ);
        })?;
        for (from, n, to) in places { std::ptr::copy_nonoverlapping(self.at.add(*from as usize), *to, *n as usize) }
        Ok(())
    }

    /// Gives back all that the device holds for it, but for a module that is still being built.
    unsafe fn free(self) {
        let d = &self.v.g.d;
        // after a loss there is nothing to wait for
        let _ = d.device_wait_idle();
        for b in &self.bufs { d.destroy_buffer(b.b, None); d.free_memory(b.m, None) }
        d.destroy_buffer(self.stage, None);
        d.free_memory(self.stage_memory, None);
        if let Some(q) = self.stamps { d.destroy_query_pool(q, None) }
        d.destroy_fence(self.fence, None);
        d.destroy_descriptor_pool(self.sets, None);
        self.v.release()
    }
}

/// size bytes at the byte at of the memory of the program, and where they go.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Range { pub at: u64, pub size: u64, pub to: *mut u8 }

/// How many turns and groups a dispatch has.
#[derive(Clone, Copy)]
pub struct Round { pub turns: u32, pub groups: u32 }

/// groups, turns, rounds, ms, max_pages, stats: as the options of main.rs. lose: from this dispatch on, the device counts as lost.
#[derive(Clone)]
pub struct Options { pub icd: Option<String>, pub device: String, pub groups: Option<u32>, pub turns: Option<u32>, pub rounds: Vec<Round>, pub ms: f64, pub max_pages: Option<u64>, pub stats: bool, pub lose: Option<u64> }

impl Default for Options {
    fn default() -> Options { Options { icd: None, device: String::new(), groups: None, turns: None, rounds: vec![], ms: 20.0, max_pages: None, stats: false, lose: None } }
}

/// Where a program stops. Want: it asks for an input, and there is none.
pub enum Stop { Want, Halt(Vec<u8>), Request(Vec<u8>), OutOfMemory, NoResult }

/// What the dispatches did, for --stats.
#[derive(Default)]
pub struct Tally { pub dispatches: u64, pub full_turns: u64, pub busy: f64, ticks: u64, useful: u64, offered: bool, pub rounds: Vec<Round>, pub ran: Duration }

/// Bytes that stay where they are until the machine has read them.
pub type Input<'a> = Vec<&'a [u8]>;

/// over: whoever sets it wants no more of the machine, and no dispatch starts after that. pipes: of the modules that are ready.
/// later: the words of the modules that nobody builds yet.
pub struct Machine { pub over: Arc<AtomicBool>, h: Host, o: Options, pipes: Vec<Option<vk::Pipeline>>, later: Vec<Vec<u32>>, c: [u32; SEEN_WORDS], most_groups: u32, turns: u32, pub compile: Duration, pub tally: Tally }

fn quoted(s: &str) -> String {
    let inner: String = s.chars().map(|c| match c { '"' => "\\\"".into(), '\\' => "\\\\".into(), c if c < ' ' => format!("\\u{:04x}", c as u32), c => c.to_string() }).collect();
    format!("\"{inner}\"")
}

/// The bytes, as words of 32 bits.
fn words(p: &[u8]) -> R<Vec<u32>> {
    if p.len() % 4 != 0 { return unsupported("a program that is not of whole words".into()) }
    Ok(p.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
}

/// The modules of a program and its code.
fn parts(w: &[u32]) -> R<(Vec<&[u32]>, &[u32])> {
    let short = || Fault { kind: Kind::Unsupported, text: "unsupported: a program that ends before its code".into() };
    let (&k, rest) = w.split_first().ok_or_else(short)?;
    let (sizes, mut rest) = rest.split_at_checked(k as usize).ok_or_else(short)?;
    let mut modules = vec![];
    for n in sizes {
        let (m, after) = rest.split_at_checked(*n as usize).ok_or_else(short)?;
        modules.push(m);
        rest = after;
    }
    Ok((modules, rest))
}

impl Machine {
    /// Loads a program: words of 32 bits, as Link/impl.bend of the target writes them.
    pub unsafe fn load(g: gpu::Gpu, o: &Options, p: &[u8]) -> R<Machine> {
        let w = words(p)?;
        let (modules, code) = parts(&w)?;
        // the contract counts the groups of a dispatch in 16 bits, and the pages of a buffer up to MOST_PAGES
        let most_groups = g.limits.max_compute_work_group_count[0].min(MOST_GROUPS);
        let most_pages = (g.limits.max_storage_buffer_range as u64 / PAGE).min(MOST_PAGES);
        for k in o.rounds.iter().map(|r| r.groups).chain(o.groups) { within("groups in a dispatch", k as u64, most_groups as u64)? }
        if let Some(n) = o.max_pages { within("pages in a buffer", n, most_pages)? }
        let code_pages = (code.len() as u64 * 4).div_ceil(PAGE);
        within("pages of code", code_pages, most_pages).map_err(|x| Fault { kind: Kind::Refused, text: format!("refused: {}", x.text) })?;
        for m in &modules { module::check(m, &g.limits)? }
        let t0 = Instant::now();
        let mut h = Host::new(g, o.max_pages.unwrap_or(8192).min(most_pages), o.stats)?;
        let (mut pipes, mut later) = (vec![None; modules.len()], vec![vec![]; modules.len()]);
        *h.v.builds.lock().unwrap() = vec![Build::Idle; modules.len()];
        for (k, words) in modules.into_iter().enumerate() {
            if k > 0 { later[k] = words.to_vec(); continue }
            let built = h.v.build(words, Default::default());
            h.v.builds.lock().unwrap()[k] = Build::Done(built);
            pipes[k] = Some(built.or_else(|(what, x)| taken(what, Err(x)))?);
        }
        let compile = t0.elapsed();
        for pages in [1, 0, 0, code_pages] { let b = taken("the first pages and the code", h.buffer(pages)?.ok_or(vk::Result::ERROR_OUT_OF_DEVICE_MEMORY))?; h.bufs.push(b) }
        h.bind();
        h.write(3, 0, &[&p[p.len() - code.len() * 4..]])?;
        Ok(Machine { over: Arc::default(), h, o: o.clone(), pipes, later, c: [0; SEEN_WORDS], most_groups, turns: o.turns.unwrap_or(2000), compile, tally: Tally::default() })
    }

    /// Goes on to the next stop, with the input that the program asks for on its way there.
    pub unsafe fn run(&mut self, mut input: Option<Input>) -> R<Stop> {
        let start = Instant::now();
        let stop = self.go(&mut input);
        self.tally.ran += start.elapsed();
        stop
    }

    unsafe fn go(&mut self, input: &mut Option<Input>) -> R<Stop> {
        loop {
            let [_, _, _, at, n, ..] = self.c;
            // what the program stopped for. The dispatch after it clears the status
            match self.c[0] {
                0 => (),
                1 => {
                    let Some(parts) = input.as_ref() else { return Ok(Stop::Want) };
                    // no word can say the length of a longer one
                    let Ok(size) = u32::try_from(parts.iter().map(|p| p.len() as u64).sum::<u64>()) else { return Ok(Stop::OutOfMemory) };
                    if size <= n {
                        let at = self.h.place(at, (size as u64).next_multiple_of(4))?;
                        self.h.write(1, at, parts)?;
                        *input = None;
                    }
                    self.c[4] = size;
                }
                2 => return Ok(Stop::Halt(self.h.read(1, self.h.place(at, n as u64)?, n as u64)?)),
                3 => {
                    self.c[0] = 0;
                    return Ok(Stop::Request(self.h.read(1, self.h.place(at, n as u64)?, n as u64)?));
                }
                4 if at < 3 => self.c[4] = self.h.grow(at as usize, n as u64)? as u32,
                5 => return Ok(Stop::OutOfMemory),
                6 => return Ok(Stop::NoResult),
                7 => self.c[4] = self.is_ready(at as usize)? as u32,
                s => return unsupported(format!("status {s}")),
            }
            self.dispatch()?
        }
    }

    /// How far the module k is. The first time, it begins.
    unsafe fn build(&mut self, k: usize) -> R<Build> {
        let look = |v: &Device| v.builds.lock().unwrap()[k];
        if let Build::Idle = look(&self.h.v) { self.h.v.start(k, std::mem::take(&mut self.later[k]))? }
        let now = look(&self.h.v);
        if let Build::Done(Ok(p)) = now {
            self.h.warm(p)?;
            self.pipes[k] = Some(p)
        }
        Ok(now)
    }

    unsafe fn is_ready(&mut self, k: usize) -> R<bool> {
        Ok(self.tally.dispatches >= BUILDS_FROM && k < self.pipes.len() && (self.pipes[k].is_some() || matches!(self.build(k)?, Build::Done(Ok(_)))))
    }

    /// The pipeline of the module k, when it is ready.
    unsafe fn pipe(&mut self, k: usize) -> R<vk::Pipeline> {
        loop {
            if self.over.load(Ordering::Relaxed) { return Err("stopped".into()) }
            if let Some(p) = *self.pipes.get(k).ok_or("no such module")? { return Ok(p) }
            if let Build::Done(Err((what, x))) = self.build(k)? { return taken(what, Err(x)) }
            let v = &self.h.v;
            drop(v.bell.wait_timeout_while(v.builds.lock().unwrap(), LOOK, |b| !matches!(b[k], Build::Done(_))).unwrap())
        }
    }

    unsafe fn dispatch(&mut self) -> R<()> {
        let pipe = self.pipe(self.c[1] as usize)?;
        let Machine { h, o, c, tally, .. } = self;
        let round = match o.rounds.len() {
            0 => Round { turns: self.turns, groups: o.groups.unwrap_or(c[OFFER].clamp(1, self.most_groups)) },
            n => o.rounds[(tally.dispatches % n as u64) as usize],
        };
        if o.lose.is_some_and(|n| tally.dispatches >= n) { return e("the dispatch", Err(vk::Result::ERROR_DEVICE_LOST)) }
        c[0] = 0;
        c[2] = round.turns - 1;
        std::ptr::copy_nonoverlapping(c.as_ptr() as *const u8, h.at, HOST_WORDS * 4);
        let t = Instant::now();
        h.submit(|d, cb| {
            use vk::{AccessFlags as A, PipelineStageFlags as S};
            bar(d, cb, S::TRANSFER | S::COMPUTE_SHADER, S::TRANSFER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.stage, h.bufs[0].b, &[vk::BufferCopy::default().size(HOST_WORDS as u64 * 4)]);
            bar(d, cb, S::TRANSFER | S::COMPUTE_SHADER, S::COMPUTE_SHADER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::SHADER_READ | A::SHADER_WRITE);
            d.cmd_bind_pipeline(cb, vk::PipelineBindPoint::COMPUTE, pipe);
            d.cmd_bind_descriptor_sets(cb, vk::PipelineBindPoint::COMPUTE, h.v.layout, 0, &[h.set], &[]);
            if let Some(q) = h.stamps { d.cmd_reset_query_pool(cb, q, 0, 2); d.cmd_write_timestamp(cb, S::COMPUTE_SHADER, q, 0) }
            d.cmd_dispatch(cb, round.groups, 1, 1);
            if let Some(q) = h.stamps { d.cmd_write_timestamp(cb, S::COMPUTE_SHADER, q, 1) }
            bar(d, cb, S::COMPUTE_SHADER, S::TRANSFER, A::SHADER_WRITE, A::TRANSFER_READ | A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.bufs[0].b, h.stage, &[vk::BufferCopy::default().size(SEEN_WORDS as u64 * 4)]);
            bar(d, cb, S::TRANSFER, S::HOST | S::TRANSFER, A::TRANSFER_WRITE, A::HOST_READ | A::TRANSFER_READ);
        })?;
        let was = c[USEFUL];
        std::ptr::copy_nonoverlapping(h.at, c.as_mut_ptr() as *mut u8, SEEN_WORDS * 4);
        let ms = t.elapsed().as_secs_f64() * 1e3;
        tally.dispatches += 1;
        tally.busy += ms;
        tally.offered |= c[OFFER] != 0;
        if o.stats {
            tally.rounds.push(round);
            tally.useful += c[USEFUL].wrapping_sub(was) as u64;
            if let Some(q) = h.stamps {
                let mut at = [0u64; 2];
                e("clock", h.v.g.d.get_query_pool_results(q, 0, &mut at, vk::QueryResultFlags::TYPE_64 | vk::QueryResultFlags::WAIT))?;
                tally.ticks += at[1].wrapping_sub(at[0]) & (u64::MAX >> (64 - h.v.g.stamp_bits));
            }
        }
        if c[0] == 0 {
            tally.full_turns += round.turns as u64;
            // towards Options::ms for each dispatch, at most twice as many turns as before
            if o.turns.is_none() { self.turns = ((self.turns as f64 * (o.ms / ms).clamp(0.25, 2.0)) as u32).clamp(500, MOST_TURNS) }
        }
        Ok(())
    }

    /// What it did, for a run that ended so: a line, or JSON.
    pub unsafe fn report(&self, end: &str, json: bool) -> R<String> {
        let Machine { h, tally: t, .. } = self;
        let (name, compile, ran, pages) = (&h.v.g.name, self.compile.as_secs_f64() * 1e3, t.ran.as_secs_f64() * 1e3, h.bufs.iter().map(|b| b.pages).collect::<Vec<_>>());
        if !json {
            return Ok(format!("{end}: {name} | compile {compile:.0} ms, run {ran:.0} ms, {} dispatches (busy {:.0} ms), {:.2} M turns in full ones, last {} | pages {pages:?}", t.dispatches, t.busy, t.full_turns as f64 / 1e6, self.turns));
        }
        let rounds: Vec<_> = t.rounds.iter().map(|r| format!(r#"{{"turns":{},"groups":{}}}"#, r.turns, r.groups)).collect();
        let gpu = h.stamps.map_or("null".into(), |_| format!("{:.3}", t.ticks as f64 * h.v.g.limits.timestamp_period as f64 / 1e6));
        Ok(format!(r#"{{"end":"{end}","device":{},"compileMs":{compile:.3},"ms":{ran:.3},"busyMs":{:.3},"gpuMs":{gpu},"pages":{pages:?},"maxPages":{},"maxGroups":{},{},"dispatches":[{}]}}"#,
            quoted(name), t.busy, h.max_pages, self.most_groups, self.lanes()?, rounds.join(",")))
    }

    /// What the last dispatch says of the lanes in the words of control that it left, as JSON: nothing when the program never
    /// offered work to other lanes.
    unsafe fn lanes(&self) -> R<String> {
        let Machine { h, c, tally, .. } = self;
        if !tally.offered { return Ok(r#""collections":null,"stops":null,"usefulTurns":null"#.into()) }
        let [at, n] = HELPERS.map(|k| c[k] as u64 * 4);
        if at + n > h.bufs[0].pages * PAGE { return Err(format!("the counts of {} lanes at the word {} are not in control", n / 4, at / 4).into()) }
        let helpers: u64 = h.read(0, at, n)?.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as u64).sum();
        Ok(format!(r#""collections":{},"stops":{},"usefulTurns":{}"#, c[OWN] as u64 + helpers, c[STOPS], tally.useful))
    }

    /// Copies ranges of its memory to their places. False when one is outside, and then it copies nothing.
    pub unsafe fn fetch(&self, ranges: &[Range]) -> R<bool> { self.h.fetch(ranges) }

    /// Gives back all that the device holds for it.
    pub unsafe fn free(self) {
        self.h.free()
    }
}

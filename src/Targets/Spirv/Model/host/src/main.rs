//! spvhost: runs a program of our SPIR-V target on one Vulkan driver, on Windows and on Linux. ../../impl.bend is its contract.
//! It never asks the driver for more than it can stop: a dispatch aims at 20 ms, and memory grows by copies up to a limit.
//!
//!   spvhost [--icd DRIVER.so] [--device NAME] [--groups K] [--turns N] [--rounds N:K,...] [--batch N] [--ms 20] [--max-pages N]
//!     [--stats] PROGRAM [INPUT] > OUTPUT
//! INPUT: a file with the input, or nothing. A response to a request is a line of standard input.
//! --groups: so many lanes in each dispatch. Without it, as many as the program offers work for (OFFER), up to what the device
//! allows, and one when it offers none. --turns: so many turns for each lane in each dispatch, and no aim at a time.
//! --rounds: the turns and the lanes of one dispatch after another, from the start again at the end of the list.
//! --batch: so many dispatches in one submission, for a program that offers work to other lanes. Without it, as many as take
//! about --ms together, and one with --turns or --rounds. Its lanes do nothing in a dispatch that finds a status in control, so
//! those after the end of a submission's work change nothing.
//! --stats: the last line of standard error is JSON.
//! It exits with 0 at the end, 3 when no response is left, 4 out of memory, 5 with no result, 6 when the device allows less than
//! the program or an option needs, 7 when the driver refuses the program, 1 for an error.
mod gpu;
mod module;
use ash::vk;
use std::io::{BufRead, Read, Write};
use std::time::Instant;

const PAGE: u64 = 65536;
const MOST_TURNS: u32 = 1 << 22;
/// The turns of a dispatch of many lanes, which exchange work between two of them, and the most dispatches in a submission.
const LANE_TURNS: u32 = 1000;
const MOST_BATCH: u32 = 1024;
/// The most groups and pages of the contract.
const MOST_GROUPS: u32 = 65536;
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

struct Buf { b: vk::Buffer, m: vk::DeviceMemory, pages: u64 }

struct Host<'a> { g: &'a gpu::Gpu, bufs: Vec<Buf>, stage: vk::Buffer, at: *mut u8, stage_size: u64, layout: vk::PipelineLayout, set: vk::DescriptorSet, cb: vk::CommandBuffer, fence: vk::Fence, max_pages: u64, stamps: Option<vk::QueryPool> }

/// Why there is no outcome, and the exit code that says it.
pub struct Fault { code: i32, text: String }
impl<T: Into<String>> From<T> for Fault { fn from(text: T) -> Fault { Fault { code: 1, text: text.into() } } }

pub type R<T> = Result<T, Fault>;
fn e<T>(what: &str, r: Result<T, vk::Result>) -> R<T> { r.map_err(|x| format!("{what}: {x:?}").into()) }

/// An error when the program or an option needs more than the device allows.
pub fn within(what: &str, needs: u64, allows: u64) -> R<()> {
    if needs <= allows { Ok(()) } else { Err(Fault { code: 6, text: format!("the device allows {allows} {what}, and this needs {needs}") }) }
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
        r => r.map_err(|x| Fault { code: 7, text: format!("refused: {what}: {x:?}") }),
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

impl<'a> Host<'a> {
    unsafe fn new(g: &'a gpu::Gpu, max_pages: u64, stats: bool) -> R<Host<'a>> {
        let d = &g.d;
        let stage_size = 4 << 20;
        let host = vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT;
        let (stage, sm) = make(g, stage_size, vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST, host | vk::MemoryPropertyFlags::HOST_CACHED, host)?.ok_or("no memory for the host")?;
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
        Ok(Host { g, bufs: vec![], stage, at, stage_size, layout, set, cb, fence, max_pages, stamps })
    }

    /// Records commands, and waits for their end.
    unsafe fn submit(&self, f: impl FnOnce(&ash::Device, vk::CommandBuffer)) -> R<()> {
        let d = &self.g.d;
        e("begin", d.begin_command_buffer(self.cb, &vk::CommandBufferBeginInfo::default().flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT)))?;
        f(d, self.cb);
        e("end", d.end_command_buffer(self.cb))?;
        e("submit", d.queue_submit(self.g.q, &[vk::SubmitInfo::default().command_buffers(&[self.cb])], self.fence))?;
        // a dispatch that does not end is an error of the tool, and never an outcome
        e("the driver did not end the dispatch in time", d.wait_for_fences(&[self.fence], true, 1_500_000_000))?;
        e("reset", d.reset_fences(&[self.fence]))
    }

    /// A buffer of so many pages of zeros, or nothing when there is no memory for it.
    unsafe fn buffer(&self, pages: u64) -> R<Option<Buf>> {
        use vk::{AccessFlags as A, PipelineStageFlags as S};
        let u = vk::BufferUsageFlags::STORAGE_BUFFER | vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        let Some((b, m)) = make(self.g, (pages * PAGE).max(PAGE), u, vk::MemoryPropertyFlags::DEVICE_LOCAL, vk::MemoryPropertyFlags::empty())? else { return Ok(None) };
        self.submit(|d, c| {
            d.cmd_fill_buffer(c, b, 0, vk::WHOLE_SIZE, 0);
            bar(d, c, S::TRANSFER, S::TRANSFER, A::TRANSFER_WRITE, A::TRANSFER_READ | A::TRANSFER_WRITE);
        })?;
        Ok(Some(Buf { b, m, pages }))
    }

    unsafe fn bind(&self) {
        for (k, b) in self.bufs.iter().enumerate() {
            let bi = [vk::DescriptorBufferInfo::default().buffer(b.b).range(vk::WHOLE_SIZE)];
            self.g.d.update_descriptor_sets(&[vk::WriteDescriptorSet::default().dst_set(self.set).dst_binding(k as u32).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).buffer_info(&bi)], &[]);
        }
    }

    unsafe fn write(&self, k: usize, at: u64, bytes: &[u8]) -> R<()> {
        for (i, c) in bytes.chunks(self.stage_size as usize).enumerate() {
            let n = c.len().next_multiple_of(4);
            std::ptr::write_bytes(self.at, 0, n);
            std::ptr::copy_nonoverlapping(c.as_ptr(), self.at, c.len());
            self.submit(|d, cb| d.cmd_copy_buffer(cb, self.stage, self.bufs[k].b, &[vk::BufferCopy::default().dst_offset(at + i as u64 * self.stage_size).size(n as u64)]))?;
        }
        Ok(())
    }

    /// The place of n bytes in the memory of the program, when they are in it and start a word.
    fn place(&self, a: u32, n: u64) -> R<u64> {
        if a % 4 == 0 && a as u64 + n <= self.bufs[1].pages * PAGE { Ok(a as u64) }
        else { Err(format!("unsupported: {n} bytes at {a}, in a memory of {} pages", self.bufs[1].pages).into()) }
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
        self.g.d.destroy_buffer(was.b, None);
        self.g.d.free_memory(was.m, None);
        self.bind();
        Ok(self.bufs[k].pages)
    }
}

/// How many turns and groups a dispatch has.
#[derive(Clone, Copy)]
struct Round { turns: u32, groups: u32 }

struct Args { icd: Option<String>, device: String, groups: Option<u32>, turns: Option<u32>, rounds: Vec<Round>, batch: Option<u32>, ms: f64, max_pages: Option<u64>, stats: bool, framed: bool, files: Vec<String> }

/// What the last dispatch says of the lanes in the words of control that it left, as JSON: nothing when the program never
/// offered work to other lanes.
unsafe fn lanes(h: &Host, seen: &[u32; SEEN_WORDS], offered: bool, useful: u64) -> R<String> {
    if !offered { return Ok(r#""collections":null,"stops":null,"usefulTurns":null"#.into()) }
    let [at, n] = HELPERS.map(|k| seen[k] as u64 * 4);
    if at + n > h.bufs[0].pages * PAGE { return Err(format!("the counts of {} lanes at the word {} are not in control", n / 4, at / 4).into()) }
    let helpers: u64 = h.read(0, at, n)?.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) as u64).sum();
    Ok(format!(r#""collections":{},"stops":{},"usefulTurns":{useful}"#, seen[OWN] as u64 + helpers, seen[STOPS]))
}

fn quoted(s: &str) -> String {
    let inner: String = s.chars().map(|c| match c { '"' => "\\\"".into(), '\\' => "\\\\".into(), c if c < ' ' => format!("\\u{:04x}", c as u32), c => c.to_string() }).collect();
    format!("\"{inner}\"")
}

/// The bytes, as words of 32 bits.
fn words(p: &[u8]) -> R<Vec<u32>> {
    if p.len() % 4 != 0 { return Err("unsupported: a program that is not of whole words".into()) }
    Ok(p.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect())
}

/// The modules of a program and its code.
fn parts(w: &[u32]) -> R<(Vec<&[u32]>, &[u32])> {
    let short = "unsupported: a program that ends before its code";
    let (&k, rest) = w.split_first().ok_or(short)?;
    let (sizes, mut rest) = rest.split_at_checked(k as usize).ok_or(short)?;
    let mut modules = vec![];
    for n in sizes {
        let (m, after) = rest.split_at_checked(*n as usize).ok_or(short)?;
        modules.push(m);
        rest = after;
    }
    Ok((modules, rest))
}

unsafe fn run(a: &Args) -> R<i32> {
    let read = |f: &String| std::fs::read(f).map_err(|x| format!("{f}: {x}"));
    let p = read(a.files.first().ok_or("no program")?)?;
    let mut input = Some(match a.files.get(1) { Some(f) => read(f)?, None => vec![] });
    let w = words(&p)?;
    let (modules, code) = parts(&w)?;
    let g = gpu::Gpu::open(&a.icd, &a.device)?;
    // the contract counts the groups of a dispatch in 16 bits, and the pages of a buffer up to MOST_PAGES
    let most_groups = g.limits.max_compute_work_group_count[0].min(MOST_GROUPS);
    let most_pages = (g.limits.max_storage_buffer_range as u64 / PAGE).min(MOST_PAGES);
    for k in a.rounds.iter().map(|r| r.groups).chain(a.groups) { within("groups in a dispatch", k as u64, most_groups as u64)? }
    if let Some(n) = a.max_pages { within("pages in a buffer", n, most_pages)? }
    let code_pages = (code.len() as u64 * 4).div_ceil(PAGE);
    within("pages of code", code_pages, most_pages)?;
    for m in &modules { module::check(m, &g.limits)? }
    let t0 = Instant::now();
    let mut h = Host::new(&g, a.max_pages.unwrap_or(8192).min(most_pages), a.stats)?;
    let mut pipes = vec![];
    // no check that they are valid: the proof a_run_is_in_the_subset (../../../Link/spec.bend) says so of what our compiler makes
    for words in modules {
        let m = taken("shader module", g.d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(words), None))?;
        let st = vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main");
        pipes.push(taken("pipeline", g.d.create_compute_pipelines(vk::PipelineCache::null(), &[vk::ComputePipelineCreateInfo::default().stage(st).layout(h.layout)], None).map_err(|x| x.1))?[0]);
    }
    let compile = t0.elapsed();
    for pages in [1, 0, 0, code_pages] { let b = taken("the first pages and the code", h.buffer(pages)?.ok_or(vk::Result::ERROR_OUT_OF_DEVICE_MEMORY))?; h.bufs.push(b) }
    h.bind();
    h.write(3, 0, &p[p.len() - code.len() * 4..])?;
    let (mut turns, mut c, mut out, mut n_disp, mut total) = (a.turns.unwrap_or(2000), [0u32; SEEN_WORDS], std::io::stdout().lock(), 0u64, 0u64);
    let (mut busy, mut ticks, mut useful, mut offered, mut said) = (0f64, 0u64, 0u64, false, vec![]);
    let is_free = a.turns.is_none() && a.rounds.is_empty();
    let mut fill = 1u32;
    let t1 = Instant::now();
    let end = loop {
        // only a program that offers work says that its dispatches do nothing once there is a status
        let is_many = c[OFFER] > 0;
        let batch = if !is_many { 1 } else { a.batch.unwrap_or(if is_free { fill } else { 1 }) };
        let round = match a.rounds.len() {
            0 => Round { turns: if is_many && is_free { LANE_TURNS } else { turns }, groups: a.groups.unwrap_or(c[OFFER].clamp(1, most_groups)) },
            n => a.rounds[(n_disp % n as u64) as usize],
        };
        c[0] = 0;
        c[2] = round.turns - 1;
        std::ptr::copy_nonoverlapping(c.as_ptr() as *const u8, h.at, HOST_WORDS * 4);
        let t = Instant::now();
        let pipe = *pipes.get(c[1] as usize).ok_or("no such module")?;
        h.submit(|d, cb| {
            use vk::{AccessFlags as A, PipelineStageFlags as S};
            bar(d, cb, S::TRANSFER | S::COMPUTE_SHADER, S::TRANSFER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.stage, h.bufs[0].b, &[vk::BufferCopy::default().size(HOST_WORDS as u64 * 4)]);
            bar(d, cb, S::TRANSFER | S::COMPUTE_SHADER, S::COMPUTE_SHADER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::SHADER_READ | A::SHADER_WRITE);
            d.cmd_bind_pipeline(cb, vk::PipelineBindPoint::COMPUTE, pipe);
            d.cmd_bind_descriptor_sets(cb, vk::PipelineBindPoint::COMPUTE, h.layout, 0, &[h.set], &[]);
            if let Some(q) = h.stamps { d.cmd_reset_query_pool(cb, q, 0, 2); d.cmd_write_timestamp(cb, S::COMPUTE_SHADER, q, 0) }
            for k in 0..batch {
                if k > 0 { bar(d, cb, S::COMPUTE_SHADER, S::COMPUTE_SHADER, A::SHADER_WRITE, A::SHADER_READ | A::SHADER_WRITE) }
                d.cmd_dispatch(cb, round.groups, 1, 1);
            }
            if let Some(q) = h.stamps { d.cmd_write_timestamp(cb, S::COMPUTE_SHADER, q, 1) }
            bar(d, cb, S::COMPUTE_SHADER, S::TRANSFER, A::SHADER_WRITE, A::TRANSFER_READ | A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.bufs[0].b, h.stage, &[vk::BufferCopy::default().size(SEEN_WORDS as u64 * 4)]);
            bar(d, cb, S::TRANSFER, S::HOST | S::TRANSFER, A::TRANSFER_WRITE, A::HOST_READ | A::TRANSFER_READ);
        })?;
        let was = c[USEFUL];
        std::ptr::copy_nonoverlapping(h.at, c.as_mut_ptr() as *mut u8, SEEN_WORDS * 4);
        let ms = t.elapsed().as_secs_f64() * 1e3;
        n_disp += batch as u64;
        busy += ms;
        offered |= c[OFFER] != 0;
        if a.stats {
            said.extend(std::iter::repeat_n(round, batch as usize));
            useful += c[USEFUL].wrapping_sub(was) as u64;
            if let Some(q) = h.stamps {
                let mut at = [0u64; 2];
                e("clock", g.d.get_query_pool_results(q, 0, &mut at, vk::QueryResultFlags::TYPE_64 | vk::QueryResultFlags::WAIT))?;
                ticks += at[1].wrapping_sub(at[0]) & (u64::MAX >> (64 - g.stamp_bits));
            }
        }
        if c[0] == 0 {
            total += round.turns as u64 * batch as u64;
            // towards a.ms for each dispatch, at most twice as many turns as before
            let scale = (a.ms / ms).clamp(0.25, 2.0);
            if is_many { fill = ((fill as f64 * scale) as u32).clamp(1, MOST_BATCH) }
            else if a.turns.is_none() { turns = ((turns as f64 * scale) as u32).clamp(500, MOST_TURNS) }
        }
        match c[0] {
            0 => (),
            1 => {
                if input.is_none() {
                    if a.framed {
                        let mut len = [0u8; 4];
                        let mut stdin = std::io::stdin().lock();
                        let mut got = 0;
                        while got < 4 {
                            let k = stdin.read(&mut len[got..]).map_err(|x| x.to_string())?;
                            if k == 0 { break }
                            got += k;
                        }
                        if got == 0 { break "yield" }
                        if got < 4 { return Err("short framed input length".into()) }
                        let mut buf = vec![0u8; u32::from_le_bytes(len) as usize];
                        stdin.read_exact(&mut buf).map_err(|x| x.to_string())?;
                        input = Some(buf);
                    } else {
                        let mut l = String::new();
                        if std::io::stdin().lock().read_line(&mut l).map_err(|x| x.to_string())? == 0 { break "yield" }
                        input = Some(l.trim_end_matches(['\r', '\n']).as_bytes().to_vec());
                    }
                }
                // no word can say the length of a longer one
                let Ok(n) = u32::try_from(input.as_ref().unwrap().len()) else { break "out of memory" };
                if n <= c[4] {
                    let at = h.place(c[3], (n as u64).next_multiple_of(4))?;
                    h.write(1, at, &input.take().unwrap())?
                }
                c[4] = n;
            }
            2 => {
                let b = h.read(1, h.place(c[3], c[4] as u64)?, c[4] as u64)?;
                if a.framed {
                    out.write_all(&[2]).and_then(|_| out.write_all(&(b.len() as u32).to_le_bytes())).and_then(|_| out.write_all(&b)).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                } else {
                    out.write_all(&b).map_err(|x| x.to_string())?;
                }
                break "halt"
            }
            3 => {
                let q = h.read(1, h.place(c[3], c[4] as u64)?, c[4] as u64)?;
                if a.framed {
                    out.write_all(&[3]).and_then(|_| out.write_all(&(q.len() as u32).to_le_bytes())).and_then(|_| out.write_all(&q)).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                } else {
                    out.write_all(&q).and_then(|_| out.write_all(b"\n")).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                }
            }
            4 if c[3] < 3 => c[4] = h.grow(c[3] as usize, c[4] as u64)? as u32,
            5 => break "out of memory",
            6 => break "no result",
            s => return Err(format!("unsupported: status {s}").into()),
        }
    };
    let ran = t1.elapsed().as_secs_f64() * 1e3;
    out.flush().map_err(|x| x.to_string())?;
    let pages = h.bufs.iter().map(|b| b.pages).collect::<Vec<_>>();
    if a.stats {
        let rounds: Vec<_> = said.iter().map(|r| format!(r#"{{"turns":{},"groups":{}}}"#, r.turns, r.groups)).collect();
        let gpu = h.stamps.map_or("null".into(), |_| format!("{:.3}", ticks as f64 * g.limits.timestamp_period as f64 / 1e6));
        eprintln!(r#"{{"end":"{end}","device":{},"compileMs":{:.3},"ms":{ran:.3},"busyMs":{busy:.3},"gpuMs":{gpu},"pages":{pages:?},"maxPages":{},"maxGroups":{most_groups},{},"dispatches":[{}]}}"#,
            quoted(&g.name), compile.as_secs_f64() * 1e3, h.max_pages, lanes(&h, &c, offered, useful)?, rounds.join(","));
    } else if end != "halt" {
        eprintln!("{end}: {} | compile {:.0} ms, run {ran:.0} ms, {n_disp} dispatches (busy {busy:.0} ms), {:.2} M turns in full ones, last {turns} | pages {pages:?}", g.name, compile.as_secs_f64() * 1e3, total as f64 / 1e6);
    }
    Ok(match end { "halt" => 0, "yield" => 3, "out of memory" => 4, _ => 5 })
}

fn args() -> R<Args> {
    let mut a = Args { icd: None, device: String::new(), groups: None, turns: None, rounds: vec![], batch: None, ms: 20.0, max_pages: None, stats: false, framed: false, files: vec![] };
    let mut it = std::env::args().skip(1);
    // a number from 1 to most
    let count = |what: &str, x: &str, most: u32| x.parse().ok().filter(|n| (1..=most).contains(n)).ok_or(format!("{what} takes 1 to {most}, not {x}"));
    while let Some(x) = it.next() {
        let mut v = || it.next().ok_or(format!("{x} takes a value"));
        match x.as_str() {
            "--icd" => a.icd = Some(v()?),
            "--device" => a.device = v()?,
            "--groups" => a.groups = Some(count("--groups", &v()?, MOST_GROUPS)?),
            "--turns" => a.turns = Some(count("--turns", &v()?, MOST_TURNS)?),
            "--rounds" => for r in v()?.split(',') {
                let (n, k) = r.split_once(':').ok_or(format!("--rounds takes turns:groups, not {r}"))?;
                a.rounds.push(Round { turns: count("--rounds", n, MOST_TURNS)?, groups: count("--rounds", k, MOST_GROUPS)? })
            },
            "--batch" => a.batch = Some(count("--batch", &v()?, MOST_BATCH)?),
            "--ms" => a.ms = v()?.parse::<f64>().map_err(|e| format!("--ms: {e}"))?.clamp(1.0, 200.0),
            "--max-pages" => a.max_pages = Some(v()?.parse().map_err(|e| format!("--max-pages: {e}"))?),
            "--stats" => a.stats = true,
            "--framed" => a.framed = true,
            _ => a.files.push(x),
        }
    }
    if !a.rounds.is_empty() && (a.turns.is_some() || a.groups.is_some()) { return Err("--rounds says the turns and the groups, so it goes without --turns and --groups".into()) }
    Ok(a)
}

fn main() {
    // an overlay or a capture layer must not stand between us and the driver
    std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~");
    let code = match args().and_then(|a| unsafe { run(&a) }) { Ok(c) => c, Err(m) => { eprintln!("spvhost: {}", m.text); m.code } };
    std::io::stdout().flush().ok();
    gpu::die(code)
}

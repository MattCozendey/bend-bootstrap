//! spvhost: runs a program of our SPIR-V target on one Vulkan driver, on Windows and on Linux. ../../impl.bend is its contract.
//! It never asks the driver for more than it can stop: a dispatch aims at 20 ms, and memory grows by copies up to a limit.
//!
//!   spvhost [--icd DRIVER.so] [--device NAME] [--groups K] [--ms 20] [--max-pages N] [--stats] PROGRAM [INPUT] > OUTPUT
//! INPUT: a file with the input, or nothing. A response to a request is a line of standard input.
//! It exits with 0 at the end, 3 when no response is left, 4 out of memory, 5 with no result, 1 for an error.
mod gpu;
use ash::vk;
use std::io::{BufRead, Read, Write};
use std::time::Instant;

const PAGE: u64 = 65536;
const MOST_TURNS: u32 = 1 << 22;

struct Buf { b: vk::Buffer, m: vk::DeviceMemory, pages: u64 }

struct Host<'a> { g: &'a gpu::Gpu, bufs: Vec<Buf>, stage: vk::Buffer, at: *mut u8, stage_size: u64, layout: vk::PipelineLayout, set: vk::DescriptorSet, cb: vk::CommandBuffer, fence: vk::Fence, max_pages: u64 }

type R<T> = Result<T, String>;
fn e<T>(what: &str, r: Result<T, vk::Result>) -> R<T> { r.map_err(|x| format!("{what}: {x:?}")) }

unsafe fn make(g: &gpu::Gpu, size: u64, usage: vk::BufferUsageFlags, want: vk::MemoryPropertyFlags, must: vk::MemoryPropertyFlags) -> R<(vk::Buffer, vk::DeviceMemory)> {
    let b = e("buffer", g.d.create_buffer(&vk::BufferCreateInfo::default().size(size).usage(usage), None))?;
    let r = g.d.get_buffer_memory_requirements(b);
    let find = |f: vk::MemoryPropertyFlags| (0..g.mem.memory_type_count).find(|k| r.memory_type_bits >> k & 1 != 0 && g.mem.memory_types[*k as usize].property_flags.contains(f));
    let k = find(want).or(find(must)).ok_or("no memory type")?;
    match g.d.allocate_memory(&vk::MemoryAllocateInfo::default().allocation_size(r.size).memory_type_index(k), None) {
        Ok(m) => { e("bind", g.d.bind_buffer_memory(b, m, 0))?; Ok((b, m)) }
        Err(x) => { g.d.destroy_buffer(b, None); Err(format!("memory: {x:?}")) }
    }
}

impl<'a> Host<'a> {
    unsafe fn new(g: &'a gpu::Gpu, max_pages: u64) -> R<Host<'a>> {
        let d = &g.d;
        let stage_size = 4 << 20;
        let host = vk::MemoryPropertyFlags::HOST_VISIBLE | vk::MemoryPropertyFlags::HOST_COHERENT;
        let (stage, sm) = make(g, stage_size, vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST, host | vk::MemoryPropertyFlags::HOST_CACHED, host)?;
        let at = e("map", d.map_memory(sm, 0, vk::WHOLE_SIZE, Default::default()))? as *mut u8;
        let bs: Vec<_> = (0..4).map(|k| vk::DescriptorSetLayoutBinding::default().binding(k).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(1).stage_flags(vk::ShaderStageFlags::COMPUTE)).collect();
        let sl = e("set layout", d.create_descriptor_set_layout(&vk::DescriptorSetLayoutCreateInfo::default().bindings(&bs), None))?;
        let layout = e("layout", d.create_pipeline_layout(&vk::PipelineLayoutCreateInfo::default().set_layouts(&[sl]), None))?;
        let ps = [vk::DescriptorPoolSize::default().ty(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(4)];
        let pool = e("pool", d.create_descriptor_pool(&vk::DescriptorPoolCreateInfo::default().max_sets(1).pool_sizes(&ps), None))?;
        let set = e("set", d.allocate_descriptor_sets(&vk::DescriptorSetAllocateInfo::default().descriptor_pool(pool).set_layouts(&[sl])))?[0];
        let cb = e("commands", d.allocate_command_buffers(&vk::CommandBufferAllocateInfo::default().command_pool(g.pool).command_buffer_count(1)))?[0];
        let fence = e("fence", d.create_fence(&Default::default(), None))?;
        Ok(Host { g, bufs: vec![], stage, at, stage_size, layout, set, cb, fence, max_pages })
    }

    /// Records commands, and waits for their end.
    unsafe fn submit(&self, f: impl FnOnce(&ash::Device, vk::CommandBuffer)) -> R<()> {
        let d = &self.g.d;
        e("begin", d.begin_command_buffer(self.cb, &vk::CommandBufferBeginInfo::default().flags(vk::CommandBufferUsageFlags::ONE_TIME_SUBMIT)))?;
        f(d, self.cb);
        e("end", d.end_command_buffer(self.cb))?;
        e("submit", d.queue_submit(self.g.q, &[vk::SubmitInfo::default().command_buffers(&[self.cb])], self.fence))?;
        e("the driver did not end the dispatch in time", d.wait_for_fences(&[self.fence], true, 1_500_000_000))?;
        e("reset", d.reset_fences(&[self.fence]))
    }

    unsafe fn buffer(&self, pages: u64) -> R<Buf> {
        let u = vk::BufferUsageFlags::STORAGE_BUFFER | vk::BufferUsageFlags::TRANSFER_SRC | vk::BufferUsageFlags::TRANSFER_DST;
        let (b, m) = make(self.g, (pages * PAGE).max(PAGE), u, vk::MemoryPropertyFlags::DEVICE_LOCAL, vk::MemoryPropertyFlags::empty())?;
        self.submit(|d, c| d.cmd_fill_buffer(c, b, 0, vk::WHOLE_SIZE, 0))?;
        Ok(Buf { b, m, pages })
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

    unsafe fn read(&self, k: usize, at: u64, n: u64) -> R<Vec<u8>> {
        let mut out = vec![];
        while (out.len() as u64) < n {
            let m = (n - out.len() as u64).min(self.stage_size);
            self.submit(|d, cb| d.cmd_copy_buffer(cb, self.bufs[k].b, self.stage, &[vk::BufferCopy::default().src_offset(at + out.len() as u64).size(m.next_multiple_of(4))]))?;
            out.extend_from_slice(std::slice::from_raw_parts(self.at, m as usize));
        }
        Ok(out)
    }

    /// n more pages for the buffer k, or as many as twice what it has; the pages that it has then.
    unsafe fn grow(&mut self, k: usize, n: u64) -> R<u64> {
        let (old, need) = (self.bufs[k].pages, self.bufs[k].pages + n);
        if need > self.max_pages { return Ok(old) }
        let Some(new) = [need.max(old * 2).min(self.max_pages), need].into_iter().find_map(|p| self.buffer(p).ok()) else { return Ok(old) };
        let was = std::mem::replace(&mut self.bufs[k], new);
        if old > 0 { let to = self.bufs[k].b; self.submit(|d, c| d.cmd_copy_buffer(c, was.b, to, &[vk::BufferCopy::default().size(old * PAGE)]))? }
        self.g.d.destroy_buffer(was.b, None);
        self.g.d.free_memory(was.m, None);
        self.bind();
        Ok(self.bufs[k].pages)
    }
}

struct Args { icd: Option<String>, device: String, groups: u32, ms: f64, max_pages: u64, stats: bool, framed: bool, files: Vec<String> }

unsafe fn run(a: &Args) -> R<i32> {
    let p = std::fs::read(&a.files[0]).map_err(|x| x.to_string())?;
    let mut input = Some(match a.files.get(1) { Some(f) => std::fs::read(f).map_err(|x| x.to_string())?, None => vec![] });
    let w: Vec<u32> = p.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    let g = gpu::Gpu::open(&a.icd, &a.device)?;
    let t0 = Instant::now();
    let mut h = Host::new(&g, a.max_pages.min(65535).min(g.most_range / PAGE))?;
    let k = w[0] as usize;
    let mut at = 1 + k;
    let mut pipes = vec![];
    for n in &w[1..1 + k] {
        let m = e("shader module", g.d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(&w[at..at + *n as usize]), None))?;
        let st = vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main");
        pipes.push(g.d.create_compute_pipelines(vk::PipelineCache::null(), &[vk::ComputePipelineCreateInfo::default().stage(st).layout(h.layout)], None).map_err(|x| format!("pipeline: {:?}", x.1))?[0]);
        at += *n as usize;
    }
    let compile = t0.elapsed();
    let code = &p[at * 4..];
    if code.len() as u64 > g.most_range { return Err("the driver takes no code of this size".into()) }
    for pages in [1, 0, 0, (code.len() as u64).div_ceil(PAGE)] { let b = h.buffer(pages)?; h.bufs.push(b) }
    h.bind();
    h.write(3, 0, code)?;
    let (mut turns, mut c, mut out, mut n_disp, mut total) = (2000u32, [0u32; 5], std::io::stdout().lock(), 0u64, 0u64);
    let mut busy = 0f64;
    let t1 = Instant::now();
    let end = loop {
        c[0] = 0;
        c[2] = turns - 1;
        std::ptr::copy_nonoverlapping(c.as_ptr() as *const u8, h.at, 20);
        let t = Instant::now();
        let pipe = *pipes.get(c[1] as usize).ok_or("no such module")?;
        h.submit(|d, cb| {
            use vk::{AccessFlags as A, PipelineStageFlags as S};
            let bar = |a: S, b: S, x: A, y: A| d.cmd_pipeline_barrier(cb, a, b, Default::default(), &[vk::MemoryBarrier::default().src_access_mask(x).dst_access_mask(y)], &[], &[]);
            bar(S::TRANSFER | S::COMPUTE_SHADER, S::TRANSFER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.stage, h.bufs[0].b, &[vk::BufferCopy::default().size(20)]);
            bar(S::TRANSFER | S::COMPUTE_SHADER, S::COMPUTE_SHADER, A::TRANSFER_WRITE | A::SHADER_WRITE, A::SHADER_READ | A::SHADER_WRITE);
            d.cmd_bind_pipeline(cb, vk::PipelineBindPoint::COMPUTE, pipe);
            d.cmd_bind_descriptor_sets(cb, vk::PipelineBindPoint::COMPUTE, h.layout, 0, &[h.set], &[]);
            d.cmd_dispatch(cb, a.groups, 1, 1);
            bar(S::COMPUTE_SHADER, S::TRANSFER, A::SHADER_WRITE, A::TRANSFER_READ | A::TRANSFER_WRITE);
            d.cmd_copy_buffer(cb, h.bufs[0].b, h.stage, &[vk::BufferCopy::default().size(20)]);
            bar(S::TRANSFER, S::HOST | S::TRANSFER, A::TRANSFER_WRITE, A::HOST_READ | A::TRANSFER_READ);
        })?;
        std::ptr::copy_nonoverlapping(h.at, c.as_mut_ptr() as *mut u8, 20);
        let ms = t.elapsed().as_secs_f64() * 1e3;
        n_disp += 1;
        busy += ms;
        if c[0] == 0 {
            total += turns as u64;
            // towards a.ms for each dispatch, at most twice as many turns as before
            turns = ((turns as f64 * (a.ms / ms).clamp(0.25, 2.0)) as u32).clamp(500, MOST_TURNS);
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
                let n = input.as_ref().unwrap().len() as u32;
                if n <= c[4] { let b = input.take().unwrap(); h.write(1, c[3] as u64, &b)? }
                c[4] = n;
            }
            2 => {
                let b = h.read(1, c[3] as u64, c[4] as u64)?;
                if a.framed {
                    out.write_all(&[2]).and_then(|_| out.write_all(&(b.len() as u32).to_le_bytes())).and_then(|_| out.write_all(&b)).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                } else {
                    out.write_all(&b).map_err(|x| x.to_string())?;
                }
                break "halt"
            }
            3 => {
                let q = h.read(1, c[3] as u64, c[4] as u64)?;
                if a.framed {
                    out.write_all(&[3]).and_then(|_| out.write_all(&(q.len() as u32).to_le_bytes())).and_then(|_| out.write_all(&q)).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                } else {
                    out.write_all(&q).and_then(|_| out.write_all(b"\n")).and_then(|_| out.flush()).map_err(|x| x.to_string())?;
                }
            }
            4 => c[4] = h.grow(c[3] as usize, c[4] as u64)? as u32,
            5 => break "out of memory",
            6 => break "no result",
            s => return Err(format!("unsupported: status {s}")),
        }
    };
    out.flush().ok();
    if a.stats || end != "halt" {
        eprintln!("{end}: {} | compile {:.0} ms, run {:.0} ms, {n_disp} dispatches (busy {busy:.0} ms), {:.2} M turns in full ones, last {turns} | pages {:?}", g.name, compile.as_secs_f64() * 1e3, t1.elapsed().as_secs_f64() * 1e3, total as f64 / 1e6, h.bufs.iter().map(|b| b.pages).collect::<Vec<_>>());
    }
    Ok(match end { "halt" => 0, "yield" => 3, "out of memory" => 4, _ => 5 })
}

fn main() {
    // an overlay or a capture layer must not stand between us and the driver
    std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~");
    let mut a = Args { icd: None, device: String::new(), groups: 1, ms: 20.0, max_pages: 8192, stats: false, framed: false, files: vec![] };
    let mut it = std::env::args().skip(1);
    while let Some(x) = it.next() {
        let mut v = || it.next().expect("a value");
        match x.as_str() {
            "--icd" => a.icd = Some(v()),
            "--device" => a.device = v(),
            "--groups" => a.groups = v().parse().unwrap(),
            "--ms" => a.ms = v().parse::<f64>().unwrap().clamp(1.0, 200.0),
            "--max-pages" => a.max_pages = v().parse().unwrap(),
            "--stats" => a.stats = true,
            "--framed" => a.framed = true,
            _ => a.files.push(x),
        }
    }
    let code = match unsafe { run(&a) } { Ok(c) => c, Err(m) => { eprintln!("spvhost: {m}"); 1 } };
    std::io::stdout().flush().ok();
    gpu::die(code)
}

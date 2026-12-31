mod gpu; use ash::vk; use std::time::Instant;
// probe DEVICE MODULE MODE..: builds the module in one process, in each mode: f = fail when a compile is required, n = as it is
unsafe fn go() { let a: Vec<String> = std::env::args().collect(); let g = gpu::Gpu::open(&None, &a[1]).unwrap(); let d = &g.d;
  let b = std::fs::read(&a[2]).unwrap(); let w: Vec<u32> = b.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
  let bs: Vec<_> = (0..4).map(|k| vk::DescriptorSetLayoutBinding::default().binding(k).descriptor_type(vk::DescriptorType::STORAGE_BUFFER).descriptor_count(1).stage_flags(vk::ShaderStageFlags::COMPUTE)).collect();
  let sl = d.create_descriptor_set_layout(&vk::DescriptorSetLayoutCreateInfo::default().bindings(&bs), None).unwrap();
  let layout = d.create_pipeline_layout(&vk::PipelineLayoutCreateInfo::default().set_layouts(&[sl]), None).unwrap();
  for mode in &a[3..] { let t = Instant::now(); let m = d.create_shader_module(&vk::ShaderModuleCreateInfo::default().code(&w), None).unwrap(); let t1 = t.elapsed();
    let st = vk::PipelineShaderStageCreateInfo::default().stage(vk::ShaderStageFlags::COMPUTE).module(m).name(c"main");
    let f = if mode == "f" { vk::PipelineCreateFlags::FAIL_ON_PIPELINE_COMPILE_REQUIRED } else { Default::default() };
    let r = d.create_compute_pipelines(vk::PipelineCache::null(), &[vk::ComputePipelineCreateInfo::default().stage(st).layout(layout).flags(f)], None);
    let said = match r { Ok(_) => "ready".to_string(), Err((_, x)) => format!("{x:?}") };
    println!("  {mode}: {said} module {:.2} ms, all {:.2} ms", t1.as_secs_f64() * 1e3, t.elapsed().as_secs_f64() * 1e3); }
  use std::io::Write; std::io::stdout().flush().unwrap(); gpu::die(0) }
fn main() { std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~"); unsafe { go() } }

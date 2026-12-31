// opens and closes only the device, so many times, and prints the memory and the handles of this process
use spvmachine::gpu::Gpu;
fn state() -> String { let id = std::process::id(); let o = std::process::Command::new("pwsh").args(["-NoProfile", "-Command", &format!("$p=Get-Process -Id {id}; \"$([math]::Round($p.PrivateMemorySize64/1MB)) MB, $($p.HandleCount) handles\"")]).output().unwrap(); String::from_utf8_lossy(&o.stdout).trim().into() }
fn main() { let d = std::env::args().nth(1).unwrap(); std::env::set_var("VK_LOADER_LAYERS_DISABLE", "~implicit~");
  for k in 1..=90 { unsafe { match Gpu::open(&None, &d) { Ok(g) => g.free(), Err(_) => panic!("no device") } } if k == 1 || k % 30 == 0 { println!("{d} {k}: {}", state()) } } }

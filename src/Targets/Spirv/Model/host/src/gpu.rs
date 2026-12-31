//! One Vulkan device, with what our programs ask of it.
use ash::vk;
use std::ffi::{c_char, CStr};

/// Ends the process without the drivers' own ends, which can hang.
pub fn die(code: i32) -> ! {
    #[cfg(windows)]
    {
        #[link(name = "kernel32")]
        extern "system" { fn GetCurrentProcess() -> isize; fn TerminateProcess(p: isize, code: u32) -> i32; }
        unsafe { TerminateProcess(GetCurrentProcess(), code as u32) };
    }
    #[cfg(unix)]
    {
        extern "C" { fn _exit(code: i32) -> !; }
        unsafe { _exit(code) }
    }
    #[allow(unreachable_code)]
    std::process::exit(code)
}

type Gipa = unsafe extern "system" fn(vk::Instance, *const c_char) -> vk::PFN_vkVoidFunction;

/// The Vulkan loader of the system, or the driver file itself with no loader.
unsafe fn entry(icd: &Option<String>) -> Result<ash::Entry, String> {
    let Some(p) = icd else { return ash::Entry::load().map_err(|e| e.to_string()) };
    let l: &'static _ = Box::leak(Box::new(libloading::Library::new(p).map_err(|e| e.to_string())?));
    if let Ok(f) = l.get::<unsafe extern "system" fn(*mut u32) -> vk::Result>(b"vk_icdNegotiateLoaderICDInterfaceVersion\0") {
        let mut v = 5;
        let _ = f(&mut v);
    }
    let g = l.get::<Gipa>(b"vk_icdGetInstanceProcAddr\0").or_else(|_| l.get::<Gipa>(b"vkGetInstanceProcAddr\0")).map_err(|e| e.to_string())?;
    Ok(ash::Entry::from_static_fn(ash::StaticFn { get_instance_proc_addr: *g }))
}

/// tells_cache: whether the driver can say that a pipeline is not in its cache, and then builds none.
pub struct Gpu { pub d: ash::Device, pub mem: vk::PhysicalDeviceMemoryProperties, pub q: vk::Queue, pub pool: vk::CommandPool, pub name: String, pub limits: vk::PhysicalDeviceLimits, pub stamp_bits: u32, pub tells_cache: bool, i: ash::Instance, _e: ash::Entry }

impl Gpu {
    /// The first device with this in its name.
    pub unsafe fn open(icd: &Option<String>, name: &str) -> Result<Gpu, String> {
        let e = entry(icd)?;
        // our modules are of SPIR-V 1.5, which came with Vulkan 1.2
        let app = vk::ApplicationInfo::default().application_name(c"spvhost").api_version(vk::API_VERSION_1_2);
        let i = e.create_instance(&vk::InstanceCreateInfo::default().application_info(&app), None).map_err(|e| format!("vkCreateInstance: {e}"))?;
        let text = |p: &vk::PhysicalDeviceProperties| CStr::from_ptr(p.device_name.as_ptr()).to_string_lossy().into_owned();
        let ds = i.enumerate_physical_devices().map_err(|e| e.to_string())?;
        let (pd, p) = ds.into_iter().map(|d| (d, i.get_physical_device_properties(d))).find(|(_, p)| text(p).contains(name)).ok_or(format!("no device with '{name}' in its name"))?;
        if p.api_version < vk::API_VERSION_1_2 { return Err(format!("{} has no Vulkan 1.2", text(&p))) }
        let mut has = vk::PhysicalDeviceVulkan12Features::default();
        i.get_physical_device_features2(pd, &mut vk::PhysicalDeviceFeatures2::default().push_next(&mut has));
        if has.vulkan_memory_model == 0 { return Err(format!("{} does not have the memory model of Vulkan", text(&p))) }
        let fams = i.get_physical_device_queue_family_properties(pd);
        let fam = fams.iter().position(|q| q.queue_flags.contains(vk::QueueFlags::COMPUTE)).ok_or("no compute queue")? as u32;
        let qs = [vk::DeviceQueueCreateInfo::default().queue_family_index(fam).queue_priorities(&[0.0])];
        let control = vk::EXT_PIPELINE_CREATION_CACHE_CONTROL_NAME;
        let tells_cache = i.enumerate_device_extension_properties(pd).map_err(|e| e.to_string())?.iter().any(|x| x.extension_name_as_c_str() == Ok(control));
        let names = if tells_cache { vec![control.as_ptr()] } else { vec![] };
        let mut cache = vk::PhysicalDevicePipelineCreationCacheControlFeatures::default().pipeline_creation_cache_control(true);
        let mut on = vk::PhysicalDeviceVulkan12Features::default().vulkan_memory_model(true);
        let info = vk::DeviceCreateInfo::default().queue_create_infos(&qs).enabled_extension_names(&names).push_next(&mut on);
        let info = if tells_cache { info.push_next(&mut cache) } else { info };
        let d = i.create_device(pd, &info, None).map_err(|e| format!("vkCreateDevice: {e}"))?;
        let pool = d.create_command_pool(&vk::CommandPoolCreateInfo::default().queue_family_index(fam), None).map_err(|e| e.to_string())?;
        Ok(Gpu { q: d.get_device_queue(fam, 0), mem: i.get_physical_device_memory_properties(pd), name: text(&p), limits: p.limits, stamp_bits: fams[fam as usize].timestamp_valid_bits, tells_cache, d, pool, i, _e: e })
    }

    pub unsafe fn free(self) {
        self.d.destroy_command_pool(self.pool, None);
        self.d.destroy_device(None);
        self.i.destroy_instance(None)
    }
}

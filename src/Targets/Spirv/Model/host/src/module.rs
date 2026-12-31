//! What a module needs of the device, read from its words.
use crate::machine::{unsupported, within, Fault, Kind, R};
use ash::vk;
use std::collections::HashMap;

const MAGIC: u32 = 0x0723_0203;
/// Workgroup, the storage class of memory that the lanes of a group share.
const SHARED: u32 = 4;
/// The execution mode LocalSize, and the decoration of the constant that goes before it.
const LOCAL_SIZE: u32 = 17;
const BUILT_IN: u32 = 11;
const WORKGROUP_SIZE: u32 = 25;

/// The bytes of a type, by the sizes of the types and the constants before it.
fn size(op: u32, xs: &[u32], sizes: &HashMap<u32, u64>, consts: &HashMap<u32, u32>) -> u64 {
    let of = |id: &u32| sizes.get(id).copied().unwrap_or(0);
    match (op, xs) {
        (20, _) => 4,
        (21 | 22, [bits, ..]) => *bits as u64 / 8,
        (23 | 24, [part, n]) => of(part).saturating_mul(*n as u64),
        (28, [part, n]) => of(part).saturating_mul(consts.get(n).copied().unwrap_or(0) as u64),
        (30, parts) => parts.iter().map(of).fold(0, u64::saturating_add),
        _ => 0,
    }
}

/// An error when the device allows smaller groups, or less memory that a group shares, than the module has.
pub fn check(ws: &[u32], l: &vk::PhysicalDeviceLimits) -> R<()> {
    if ws.len() < 5 || ws[0] != MAGIC { return unsupported("a module that is not SPIR-V".into()) }
    let (mut sizes, mut consts, mut targets, mut group, mut sized, mut shared) = (HashMap::new(), HashMap::new(), HashMap::new(), [1u32; 3], None, 0u64);
    let mut at = 5;
    while at < ws.len() {
        let (n, op) = ((ws[at] >> 16) as usize, ws[at] & 0xffff);
        let xs = ws.get(at + 1..at + n).ok_or_else(|| Fault { kind: Kind::Unsupported, text: "unsupported: an instruction that goes past its module".into() })?;
        match (op, xs) {
            (16, [_, LOCAL_SIZE, x, y, z]) => group = [*x, *y, *z],
            (71, [id, BUILT_IN, WORKGROUP_SIZE]) => sized = Some(*id),
            (43 | 50, [_, id, x, ..]) => { consts.insert(*id, *x); }
            (44 | 51, [_, id, parts @ ..]) if sized == Some(*id) && parts.len() == 3 => group = std::array::from_fn(|k| consts.get(&parts[k]).copied().unwrap_or(1)),
            (32, [id, _, of]) => { targets.insert(*id, *of); }
            (19..=31, [id, rest @ ..]) => { let bytes = size(op, rest, &sizes, &consts); sizes.insert(*id, bytes); }
            (59, [ty, _, SHARED, ..]) => shared = shared.saturating_add(targets.get(ty).and_then(|of| sizes.get(of)).copied().unwrap_or(0)),
            // the first function: no size comes after it
            (54, _) => break,
            _ => (),
        }
        at += n;
    }
    for (k, axis) in ["x", "y", "z"].iter().enumerate() { within(&format!("lanes in a group along {axis}"), group[k] as u64, l.max_compute_work_group_size[k] as u64)? }
    within("lanes in a group", group.iter().map(|n| *n as u64).fold(1, u64::saturating_mul), l.max_compute_work_group_invocations as u64)?;
    within("bytes that a group shares", shared, l.max_compute_shared_memory_size as u64)
}

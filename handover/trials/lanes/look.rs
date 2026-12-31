thread_local! { static SEEN: std::cell::RefCell<std::collections::BTreeMap<String, u64>> = Default::default(); static DONE: std::cell::Cell<bool> = Default::default(); }
/// Reads the slices of all lanes after a dispatch. CHECK: counts the states (CASE, COUNT) and the clauses that one of them breaks (FALSE). POKE=NAME: changes one word once,
/// after the dispatch AFTER, where the text of the state does not name this word: when the text is right, no such change is possible and the output stays right.
/// A new clause: one more call of `is`. The numbers are those of Machine/group.bend: m(l, i) is the word i behind the machine of the lane l, c(l, i) the word i of its slice.
unsafe fn look(h: &Host, n: u64, groups: u64, st: u32) -> R<()> {
    let one = |b: usize, w: u64| -> R<u32> { let x = h.read(b, w * 4, 4)?; Ok(u32::from_le_bytes(x[..4].try_into().unwrap())) };
    let two = one(3, 4)? as u64;
    let (pitch, rel) = (256 + 32 * two, 128 + 32 * two);
    let lanes = (h.bufs[0].pages * 16384 / pitch).min(64);
    let raw = h.read(0, 0, lanes * pitch * 4)?;
    let c = |l: u64, i: u64| -> u32 { let k = ((l * pitch + i) * 4) as usize; u32::from_le_bytes(raw[k..k + 4].try_into().unwrap()) };
    let m = |l: u64, i: u64| c(l, rel + i);
    let hit = |k: &str, s: String| SEEN.with(|x| { let mut x = x.borrow_mut(); let e = x.entry(k.into()).or_insert(0); *e += 1; if *e <= 2 { eprintln!("CASE {k} | dispatch {n} of {groups} lanes: {s}") } });
    let is = |k: &str, ok: bool, s: String| { hit(&format!("asked: {k}"), String::new()); if !ok { hit(&format!("FALSE {k}"), s) } };
    let (mode, epoch, next) = (m(0, 49), m(0, 47), m(0, 48));
    let mut w = groups.min(64).next_power_of_two(); if w > groups { w /= 2 }
    let poke = std::env::var("POKE").unwrap_or_default();
    let put = |l: u64, i: u64, x: u32| -> R<()> {
        use vk::{AccessFlags as A, PipelineStageFlags as S};
        *(h.at as *mut u32) = x;
        h.submit(|d, cb| {
            d.cmd_copy_buffer(cb, h.stage, h.bufs[0].b, &[vk::BufferCopy::default().dst_offset((l * pitch + i) * 4).size(4)]);
            bar(d, cb, S::TRANSFER, S::COMPUTE_SHADER | S::TRANSFER, A::TRANSFER_WRITE, A::SHADER_READ | A::SHADER_WRITE | A::TRANSFER_READ);
        })?;
        DONE.with(|d| d.set(true));
        eprintln!("POKE {poke} dispatch {n}: lane {l} word {i} (link {}) from {} to {x}", i as i64 - rel as i64, c(l, i));
        Ok(())
    };
    let after: u64 = std::env::var("AFTER").ok().and_then(|x| x.parse().ok()).unwrap_or(0);
    let may = !DONE.with(|d| d.get()) && !poke.is_empty() && n > after && st == 0;
    hit("dispatches", String::new());
    hit(["mode none", "mode asked", "mode many", "mode off", "mode stop"][mode.min(4) as usize], String::new());
    // what stands for all lanes
    is("the class is below 4", m(0, 100) < 4, format!("{}", m(0, 100)));
    is("asks is 0, 1 or 2", m(0, 123) < 3, format!("{}", m(0, 123)));
    let echoes: Vec<u32> = (0..lanes).filter(|&l| m(l, 47) == epoch).map(|l| m(l, 104)).collect();
    for l in 0..lanes {
        // a lane of an older epoch forgets all
        if l > 0 && m(l, 47) != epoch { is("no lane knows a later epoch", m(l, 47) < epoch, format!("lane {l}: {} of {epoch}", m(l, 47))); continue }
        let (ent, fc, ripe, doing, park) = (m(l, 20) as u64, m(l, 44) as u64, m(l, 45) as u64, m(l, 17), m(0, 119));
        let program = l == 0 && park == 0;
        let runs = program || doing == 1;
        let own = if program { 0 } else { 1 };
        let (rec, phase) = (|i: u64| m(l, 64 + 2 * i), |i: u64| m(l, 65 + 2 * i));
        let scan = m(l, 96) != 0 || m(l, 97) != 0;
        is("17 is 0, 1 or 4", matches!(doing, 0 | 1 | 4), format!("lane {l}: {doing}"));
        is("words 96, 97: only in the runtime", !scan || c(l, 9) > 1, format!("lane {l}: {} {}", m(l, 96), m(l, 97)));
        if scan && l < w {
            hit("a dispatch ended in the middle of Bulk", format!("lane {l} mode {mode}: 96 = {}, 97 = {}, pc {}", m(l, 96), m(l, 97), c(l, 6)));
            let t = (c(l, 24) - 8) as u64 / 4; let (lo, hi) = (one(1, t)?, one(1, t + 1)?);
            if m(l, 96) != 0 && hi & 32 != 0 && lo >= c(l, 20) && lo < c(l, 22) { hit("the last word of the old space points into from .. to", format!("lane {l} mode {mode}: at {:#x} is {lo:#x}, from {:#x} to {:#x}", t * 4, c(l, 20), c(l, 22))) }
        }
        if program { is("119 is 0 when the first lane runs the program", park == 0, String::new()) }
        if l == 0 && !program && doing == 0 { hit("the first lane has parked and is idle", format!("start {:#x} lim {:#x} old {:#x} base {:#x}", c(0, 40), c(0, 50), c(0, 42), c(0, 54))) }
        if m(l, 104) != 0 { hit(if l == 0 { "an echo of the first lane" } else { "an echo of another lane" }, format!("lane {l}")) }
        if mode == 2 && runs {
            hit("a lane runs", String::new());
            let open = |i: u64| rec(i) != 0 && phase(i) == 0;
            is("44 is the number of all entries of es", fc == ripe, format!("lane {l}: 44 = {fc}, 45 = {ripe}, 20 = {ent}, own {own}"));
            is("44 <= 45 <= 20 <= 24", fc <= ripe && ripe <= ent && ent <= 24, format!("lane {l}: {fc} {ripe} {ent}"));
            is("before 44 no entry is open", !(own..fc.min(8)).any(open), format!("lane {l}: {fc} {ripe}"));
            is("from 44 to 45 each entry is open or closed", (fc..ripe.min(8)).all(|i| open(i) || rec(i) == 0 && phase(i) == 4), format!("lane {l}: {fc} {ripe} {:?}", (fc..ripe.min(8)).map(|i| (rec(i), phase(i))).collect::<Vec<_>>()));
            for i in 0..8 { if m(l, 103) >> i & 1 == 1 {
                hit("a result is noted (103)", format!("lane {l} entry {i}"));
                let r = rec(i) as u64 / 4;
                is("a noted result is there", i < ripe && rec(i) != 0 && (one(1, r + 2)? == 2 || one(1, r + 3)? == 2), format!("lane {l} entry {i} of {ripe}"))
            } }
            if m(l, 21) != 0 { hit("on the way to the call beside (21)", format!("lane {l}")) }
            if m(l, 22) != 0 { hit("runs the call beside itself (22)", format!("lane {l}")) }
            // the value of a given entry is in both banks, or a lane has still to write one of them
            for i in own..fc.min(8) { if phase(i) == 1 {
                let r = rec(i); let (a, b) = (one(1, r as u64 / 4 + 2)?, one(1, r as u64 / 4 + 3)?);
                if a == 2 || b == 2 { hit("an entry has its value", String::new()) }
                if a != b { is("a bank that lacks what the other one says has its echo", echoes.contains(&(r + if a == 0 { 8 } else { 12 })), format!("lane {l} entry {i}: banks {a} {b}, next dispatch reads {next}")) }
            } }
            let count = one(1, c(l, 54) as u64 / 4 - 1920)? as u64;
            // the watched frames are in the order of the chain: from each one the walk down comes to the one before it, after one step or more
            if c(l, 9) == 1 && !scan && ent < 25 {
                let root = |i: u64| c(l, 54) as u64 / 4 - 1918 + 2 * i;
                let mut f = Vec::new(); for i in 0..ent { f.push((one(1, root(i))?, one(1, root(i) + 1)?)) }
                hit(&format!("lanes with {} watched frames", ent.min(9)), String::new());
                for i in 0..ent as usize { is("a watched word points to a frame", f[i].1 >> 7 == 12, format!("lane {l} entry {i} of {ent}, 45 = {ripe}: {:#x} {:#x}", f[i].0, f[i].1)) }
                for i in 1..ent as usize {
                    let (mut at, mut steps) = (f[i], 0u32);
                    while at.1 >> 7 == 12 && steps < 5000 && (steps == 0 || at.0 != f[i - 1].0) { let k = at.0 as u64 / 4 + 2; at = (one(1, k)?, one(1, k + 1)?); steps += 1 }
                    let k = if i as u64 >= ripe { "a noted frame is above the one before it" } else { "an entry is above the one before it" };
                    if steps < 5000 { is(k, at.0 == f[i - 1].0 && steps > 0, format!("lane {l} entry {i} of {ent}, 45 = {ripe}, 21 = {}: {:x?}, {steps} steps", m(l, 21), f)) } else { hit("a walk of 5000 steps", String::new()) }
                }
            }
            is("the word before the watched frames is 20", count == ent, format!("lane {l}: {count} {ent}"));
        }
        // the board for the next dispatch
        if mode == 2 && l < w {
            let b = m(l, 109 + 5 * next as u64); let shown = (b >> 2 & 7) as u64;
            is("a board has the epoch of the lane", b >> 16 == epoch & 65535, format!("lane {l}: {b:#x} {epoch}"));
            is("who shows an offer runs", shown == 0 || runs, format!("lane {l}: {b:#x} 17 = {doing}"));
            is("a free lane has no work", b & 1 == 0 || doing == 0 && !program, format!("lane {l}: {b:#x} 17 = {doing}"));
            is("the board shows the entries from 44 on", (0..shown).all(|i| fc + i < ripe && m(l, 110 + 5 * next as u64 + i) == rec(fc + i)), format!("lane {l}: {b:#x} {fc} {ripe}"));
            if l > 0 && m(l, 86) == epoch + 1 {
                let piece = 64u32 >> (m(0, 52 + next as u64) >> 24 & 31); let lo = ((m(0, 52 + next as u64) & 65535) + (l as u32 - 1) * piece) << 16;
                is("a board says all pages that the lane used before its old space", (b >> 5 & 2047) << 16 >= c(l, 42).wrapping_sub(lo), format!("lane {l}: {} pages, {:#x} bytes", b >> 5 & 2047, c(l, 42).wrapping_sub(lo)))
            }
        }
        if may && !DONE.with(|d| d.get()) && l < w {
            let given = |k: u64| m(k, 47) == epoch && m(k, 20) > 0 && m(k, 44) == m(k, 20) && m(k, 63 + 2 * m(k, 20) as u64) == 1;
            let none = |k: u64| -> R<bool> { let r = m(k, 62 + 2 * m(k, 20) as u64) as u64 / 4; Ok(one(1, r + 2)? == 0 && one(1, r + 3)? == 0) };
            match poke.as_str() {
                "ready" if mode == 2 && runs && given(l) && ent > own => if none(l)? { put(l, rel + 103, m(l, 103) | 1 << (ent - 1))? },
                "ripe" if mode == 2 && runs && ripe < ent && ent <= 8 && (ripe..ent).any(|i| rec(i) != 0) => put(l, rel + 45, ent as u32)?,
                "park" if program && c(0, 9) == 1 => put(0, rel + 119, 8)?,
                "start" if l == 0 && !program && doing == 0 => put(0, 40, c(0, 40) - 4096)?,
                "class" if l == 0 && mode == 0 => put(0, rel + 100, 7)?,
                "asks" if l == 0 && mode == 2 => put(0, rel + 123, (2 * c(0, 7) + 2 - 30) / 4)?,
                "copy" if l == 0 && mode == 0 && c(0, 9) == 1 => { put(0, rel + 98, c(0, 20))?; put(0, rel + 99, c(0, 24))?; put(0, rel + 97, 8)? }
                "echo0" if l == 0 && mode == 2 && m(0, 104) == 0 => for k in 0..w {
                    if (k > 0 || program) && given(k) && none(k)? { put(0, rel + 105, 2)?; put(0, rel + 104, m(k, 62 + 2 * m(k, 20) as u64) + 4 * (3 - next))?; break }
                },
                _ => {}
            }
        }
    }
    if st != 0 { SEEN.with(|x| for (k, v) in x.borrow().iter() { eprintln!("COUNT dispatch {n}: {v} {k}") }) }
    Ok(())
}

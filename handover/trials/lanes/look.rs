thread_local! { static SEEN: std::cell::RefCell<std::collections::BTreeMap<String, u64>> = Default::default(); static DONE: std::cell::Cell<bool> = Default::default(); }
/// Reads the slices of all lanes after a dispatch. CHECK: counts the states (CASE, COUNT) and the clauses that one of them breaks (FALSE). POKE=NAME: changes one word once,
/// after the dispatch AFTER, where the text of the state does not name this word: when the text is right, no such change is possible and the output stays right.
/// A new clause: one more call of `is`. The numbers are those of Machine/group.bend: m(l, i) is the word i behind the machine of the lane l, c(l, i) the word i of its slice.
unsafe fn look(h: &Host, n: u64, groups: u64, st: u32) -> R<()> {
    let one = |b: usize, w: u64| -> R<u32> { let x = h.read(b, w * 4, 4)?; Ok(u32::from_le_bytes(x[..4].try_into().unwrap())) };
    let two = one(3, 4)? as u64;
    let (pitch, rel) = (256 + 32 * two, 128 + 32 * two);
    let lanes = (h.bufs[0].pages * 16384 / pitch).min(64);
    if lanes == 0 { return Ok(()) }
    let raw = h.read(0, 0, lanes * pitch * 4)?;
    let c = |l: u64, i: u64| -> u32 { let k = ((l * pitch + i) * 4) as usize; u32::from_le_bytes(raw[k..k + 4].try_into().unwrap()) };
    let m = |l: u64, i: u64| c(l, rel + i);
    let hit = |k: &str, s: String| SEEN.with(|x| { let mut x = x.borrow_mut(); let e = x.entry(k.into()).or_insert(0); *e += 1; if *e <= 2 { eprintln!("CASE {k} | dispatch {n} of {groups} lanes: {s}") } });
    let is = |k: &str, ok: bool, s: String| { hit(&format!("asked: {k}"), String::new()); if !ok { hit(&format!("FALSE {k}"), s) } };
    let (mode, epoch, next) = ([5u32, 3, 0, 1, 2, 4, 9, 9][m(0, 49).min(7) as usize], m(0, 47), m(0, 48));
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
    if mode < 3 && st == 0 && c(0, 9) == 1 && m(0, 124) != 0 {
        // the chain of frames of the first lane, from the last one that it watches, or from the words of its locals
        let g0 = m(0, 124); let (start, old, top, hp) = (c(0, 40), c(0, 42), c(0, 24), c(0, 16));
        if m(0, 20) > 0 && m(0, 119) == 0 { let mut a = one(1, c(0, 54) as u64 / 4 - 1918 + 2 * (m(0, 20) as u64 - 1))?; let (mut low, mut high) = (0, 0);
            for _ in 0..400 { if a < 0x2000 { break } if a < g0 { low += 1 } else { high += 1 } a = one(1, a as u64 / 4 + 2)?; }
            hit(&format!("MAKE mode {mode}, a checkpoint{}", if m(0, 86) == 0 && epoch < 2 { ", first" } else { "" }), format!("epoch {epoch} frames before it {low}, behind it {high}, start {start:#x} hp {hp:#x} old {old:#x} top {top:#x} ground {g0:#x}"));
            if low > 0 { hit(&format!("MAKE mode {mode}: frames before the checkpoint"), format!("epoch {epoch}: {low} before, {high} behind")) } } }
    if st == 0 { for l in 1..lanes { if m(l, 47) == epoch && m(l, 17) == 0 { is("FREE a free lane has 44 = 45 = 0", m(l, 44) == 0 && m(l, 45) == 0, format!("lane {l} of {w}: 20 {} 44 {} 45 {} 21 {} mode {mode}", m(l, 20), m(l, 44), m(l, 45), m(l, 21))) } }
        for l in 0..lanes { if c(l, 40) != 0 && c(l, 54) != 0 && (l == 0 || m(l, 47) == epoch && m(l, 86) == epoch + 1) && mode == 2 { is("FREE base of lane 0, whole pages", (l > 0 || c(l, 54) == 0x2000) && c(l, 28) & 0xffff == 0, format!("lane {l}: base {:#x} end {:#x}", c(l, 54), c(l, 28))) } } }
    thread_local! { static WAS: std::cell::Cell<u32> = std::cell::Cell::new(9); }
    if std::env::var("STEP").is_ok() && mode == 5 && c(0, 9) == 1 { let p = c(0, 6) as u64; eprintln!("STEP {n}: status {st} pc {p} code {:x?} hp {:#x} fp {} bottom {:x?} locals {:x?}", (0..4).map(|i| one(3, p + i)).collect::<R<Vec<_>>>()?, c(0, 16), c(0, 7), (0..4).map(|i| one(1, i + c(0, 54) as u64 / 4 - 1924)).collect::<R<Vec<_>>>()?, (0..12).map(|i| c(0, 2 * c(0, 7) as u64 + i)).collect::<Vec<_>>()) }
    if WAS.with(|x| x.replace(mode)) == 5 && mode != 5 { eprintln!("LEARNT {n}: mode {mode} entries {} pc {} fp {} status {st} hp {:#x} start {:#x} turns done {} locals {:x?}", m(0, 20), c(0, 6), c(0, 7), c(0, 16), c(0, 40), c(0, 13), (0..12).map(|i| c(0, 2 * c(0, 7) as u64 + i)).collect::<Vec<_>>()) }
    if mode != 5 && h.bufs[2].pages > 0 && one(2, 0)? != 0 { hit("ARR arrays are there", format!("mode {mode} 17 {} 119 {:#x} words {} {} {}", m(0, 17), m(0, 119), one(2, 0)?, one(2, 1)?, one(2, 2)?));
        if mode == 2 { hit("ARR in mode many", format!("17 {} 119 {:#x} entries {} given {}", m(0, 17), m(0, 119), m(0, 20), m(0, 44)));
            if m(0, 119) != 0 { hit("ARR the first lane is parked", format!("17 {} entries {}", m(0, 17), m(0, 20))); if m(0, 17) == 1 { hit("ARR the first lane is parked and works for an offer", format!("own {:#x} entries {}", m(0, 102), m(0, 20))) } } } }
    if mode == 2 && st == 0 {
        let run = |k: u64| m(k, 47) == epoch && (m(k, 17) == 1 || m(k, 17) == 4) && (k > 0 || m(0, 119) != 0);
        let mut want: Vec<u32> = vec![];
        if m(0, 119) == 0 { for i in 0..m(0, 20).min(8) as u64 { want.push(m(0, 64 + 2 * i)) } }
        else { let p = m(0, 119) as u64 / 4 + 2 * two as u64; let k = one(1, p + 32)?.min(8) as u64; for i in 0..k { want.push(one(1, p + 2 * i)?) } }
        for k in 0..lanes { if run(k) { for i in 1..m(k, 20).min(8) as u64 { want.push(m(k, 64 + 2 * i)) }
            let mut r = m(k, 64); let mut c2 = 0;
            while r != 0 && c2 < 64 { c2 += 1; let q = r as u64 / 4; if one(1, q + 6)? == 0 && one(1, q + 7)? == 0 { break }
                want.push(r); let p = one(1, q + 8)? as u64 / 4; let e = one(1, p)?.min(8) as u64; for i in 0..e { want.push(one(1, p + 6 + 4 * i)?) } r = one(1, p + 6)?; if one(1, p + 7)? != 3 { break } } } }
        if std::env::var("TREE").is_ok() && n < 45 { let p = m(0, 119) as u64 / 4 + 2 * two as u64; let mut xs = vec![]; if m(0, 119) != 0 { for i in 0..40 { xs.push(one(1, p + i)?) } }
            eprintln!("TREE {n}: lane 0 17 {} 20 {} 119 {:#x} 120 {:#x} place {xs:x?} program {:x?} works {:x?}", m(0, 17), m(0, 20), m(0, 119), m(0, 120), (0..m(0, 20).min(8) as u64).map(|i| (m(0, 64 + 2 * i), m(0, 65 + 2 * i))).collect::<Vec<_>>(), (1..w).filter(|&k| run(k)).map(|k| m(k, 64)).collect::<Vec<_>>()) }
        for k in 0..lanes { if run(k) && !want.contains(&m(k, 64)) { let r = m(k, 64); let q = r as u64 / 4;
            hit(if one(1, q + 9)? | one(1, q + 10)? != 0 { "DROP a worker that nobody wants, and its record says so" } else { "DROP a worker that nobody wants, and its record does not say so" },
                format!("lane {k} works for {r:#x} entries {} | lanes 20/44/45 {:?} want {want:x?}", m(k, 20), (0..w).map(|j| (m(j, 17), m(j, 20), m(j, 44), (0..m(j, 20).min(8) as u64).map(|i| (m(j, 64 + 2 * i), m(j, 65 + 2 * i))).collect::<Vec<_>>())).collect::<Vec<_>>())) } }
    }
    // SAVE=FOLDER: the buffers after a dispatch in which the first lane is parked, idle, and what it waits for has come
    if let (Ok(dir), true) = (std::env::var("SAVE"), st == 0 && mode == 2 && m(0, 119) != 0 && !DONE.with(|d| d.get())) {
        let wt = m(0, 120) as u64 / 4;
        if m(0, 17) == 0 && wt != 0 && one(1, wt + 2 + next as u64)? != 0 {
            for b in 0..4usize { let size = h.bufs[b].pages * 65536; let mut out = vec![]; let mut at = 0;
                while at < size { let k = (size - at).min(65536); out.extend(h.read(b, at, k)?); at += k }
                std::fs::write(format!("{dir}/b{b}"), out).unwrap(); }
            std::fs::write(format!("{dir}/info"), format!("{n} {groups} {two}")).unwrap(); DONE.with(|d| d.set(true));
            eprintln!("SAVE dispatch {n} two {two}");
        }
    }
    if std::env::var("DUMP").is_ok() && n <= 9 { eprintln!("DUMP {n}: status {:?} pc {} sp {} turns {} regs {:x?} mode {mode} epoch {epoch} next bank {next} width {} {}", (c(0, 0), c(0, 1), c(0, 2), c(0, 3), c(0, 4)), c(0, 6), c(0, 9), c(0, 2), (16..56).step_by(2).map(|i| c(0, i)).collect::<Vec<_>>(), m(0, 82), m(0, 83)) }
    let (n0, r0) = LEFT.with(|d| d.get());
    if r0 > 0 && n < n0 + 12 { let mut xs = vec![]; for i in 0..12 { xs.push(one(1, r0 + i)?) } eprintln!("AFTER {n}: record {xs:x?} works for it: {:?} fails {:?}", (0..lanes).filter(|&l| m(l, 17) == 1 && m(l, 102) as u64 == r0 * 4).map(|l| (l, m(l, 20))).collect::<Vec<_>>(), mode) }
    if std::env::var("BOOT").is_ok() && (mode == 0 || mode > 2) {
        let base = c(0, 54) as u64 / 4; let mem = |i: u64| if base > 2000 { one(1, base - i).map(|x| x as i64).unwrap_or(-1) } else { -2 };
        let ls: Vec<_> = [17u64, 20, 21, 22, 44, 45, 119, 123, 89, 104, 122, 124, 127].iter().map(|&i| (i, m(0, i))).filter(|x| x.1 != 0).collect();
        eprintln!("BOOT {n}: w {} mode {mode} epoch {epoch} status {} words1-5 {:?} pc {} sp {} | 34 {} 38 {} | start {:#x} hp {:#x} base {:#x} count {} kept {} | links {ls:?} bulk {:?}", if next == 0 { m(0, 82) } else { m(0, 83) }, c(0, 0), (1..6).map(|i| c(0, i)).collect::<Vec<_>>(), c(0, 6), c(0, 9), c(0, 34), c(0, 38), c(0, 40), c(0, 16), c(0, 54), mem(1920), mem(2), (96..100).map(|i| m(0, i)).collect::<Vec<_>>());
    }
    hit("dispatches", String::new()); if !poke.is_empty() && DONE.with(|d| d.get()) { hit(&format!("epoch {epoch}"), String::new()) }
    hit(["mode none", "mode asked", "mode many", "mode off", "mode stop", "mode new", "mode wrong"][mode.min(6) as usize], String::new());
    // what stands for all lanes
    is("the class is below 4", m(0, 100) < 4, format!("{}", m(0, 100)));
    is("asks is 0, 1 or 2", m(0, 123) < 3, format!("{}", m(0, 123)));
    let on = m(0, 82) + m(0, 83) > 0; let (q, a, sh, sp, en) = (c(0, 0), m(0, 123), m(0, 89), m(0, 22), m(0, 20));
    if on {
        let say = format!("status {q} words 3-5 {} {} {} asks {a} short {sh} mode {mode}", c(0, 3), c(0, 4), c(0, 5));
        is("ASK asks: status 4 and word 3", a == 0 || q == 4 && c(0, 3) == a && sh != 2 && mode != 1, say.clone());
        if sh == 2 { is("ASK short 2: status 4, word 3 is 1", q == 4 && c(0, 3) == 1 && a == 0 && mode != 1, say.clone()) }
        if mode == 1 { is("ASK mode asked: status 4, word 3 is 1", q == 4 && c(0, 3) == 1 && a == 0, say.clone()) }
        if q == 4 { is("ASK status 4: one of the three", a != 0 || sh == 2 || mode == 1, say.clone()) }
        if q != 0 { is("ASK word 5 is 0 with a status", c(0, 5) == 0, say.clone()) }
        if mode == 5 { is("NEW no entry, no checkpoint, no piece, one lane", en == 0 && m(0, 21) == 0 && m(0, 124) == 0 && m(0, 86) == 0 && m(0, 44) == 0 && m(0, 45) == 0, format!("20 {en} 124 {} 86 {} 44 {} 45 {}", m(0, 124), m(0, 86), m(0, 44), m(0, 45))) }
        let (g0, hole, last) = (m(0, 124), m(0, 125), m(0, 127));
        let ck = format!("mode {mode} 124 {g0:#x} 125 {hole:#x} 127 {last} pc {} 40 {:#x} 42 {:#x} 44 {:#x} 50 {:#x} 54 {:#x} 56 {:#x} regs {:x?} epoch {epoch} status {q}", c(0, 6), c(0, 40), c(0, 42), c(0, 44), c(0, 50), c(0, 54), c(0, 56), (16..32).step_by(2).map(|i| c(0, i)).collect::<Vec<_>>());
        if mode != 4 { is("CK 127 is 0 while the lanes work", last == 0, ck.clone()); is("CK hole only in mode many", hole == 0 || mode == 2, ck.clone()) }
        if mode == 2 { is("CK many has a checkpoint", g0 != 0, ck.clone());
            for l in 0..lanes { if (m(l, 47) == epoch) && (l == 0 || m(l, 86) == epoch + 1) { is("CK start and old past the ground and the hole", c(l, 40) as u64 >= g0 as u64 + hole as u64 && c(l, 42) as u64 >= g0 as u64 + hole as u64, format!("lane {l} start {:#x} old {:#x} 17 {} 86 {} 87 {} | {ck}", c(l, 40), c(l, 42), m(l, 17), m(l, 86), m(l, 87))) } } }
        if mode == 0 && g0 != 0 { is("CK none keeps the ground", c(0, 40) >= g0 && c(0, 42) >= g0, ck.clone()) }
        if mode == 4 { hit(&format!("STOP 127 {last} ground {}", g0 != 0), ck.clone());
            is("CK stop: where it starts", if g0 == 0 { last == 0 } else if last == 1 { c(0, 42) == 0x2000 && c(0, 56) == 0x202000 } else { c(0, 42) == g0 && c(0, 56) > g0 }, ck.clone()) }
        if mode == 3 || mode == 5 { is("CK off or new: no checkpoint", g0 == 0 && hole == 0, ck.clone()) }
        if mode == 3 { is("OFF no entry", en == 0, format!("20 {en}")) }
        if matches!(q, 1 | 2 | 3 | 6) { is("ASK status 1 2 3 6 only in mode none", (mode == 0 || mode == 5) && en == 0, say.clone()) }
        is("22 <= 20", sp <= en, format!("{sp} {en}"));
    }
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
                if a == 3 || b == 3 { hit("the worker of an entry failed", format!("lane {l} entry {i} of {ent}")) }
                if a == 2 || b == 2 { hit("an entry has its value", String::new()) }
                if a != b { is("a bank that lacks what the other one says has its echo", echoes.contains(&(r + if a == 0 { 8 } else { 12 })), format!("lane {l} entry {i}: banks {a} {b}, next dispatch reads {next}")) }
            } }
            // premises of the laws of lanes_jumps
            let who = if l == 0 { if own == 1 { "first lane away" } else { "first lane" } } else { "helper" };
            if c(l, 9) == 1 {
                hit(&format!("J {who}: a state at a call"), String::new());
                if fc != ripe.min(8) { hit(&format!("J {who}: 44 is not the count of all entries"), format!("{fc} of {ripe}, {ent} watched, own {own}")) }
                if fc < ripe.min(8) && ent > ripe { hit(&format!("J {who}: open entries and noted ones"), format!("{fc} {ripe} {ent}")) }
                if fc < ripe.min(8) && ripe == ent && (fc..ripe).all(|i| rec(i) == 0) { hit(&format!("J {who}: only closed ones from 44 on"), format!("{fc} {ripe} {ent}")) }
                is("J control 44 45 are 0", c(l, 44) == 0 && c(l, 45) == 0, format!("lane {l}: {} {}", c(l, 44), c(l, 45)));
                let kept = one(1, c(l, 54) as u64 / 4 - 2)?;
                is("J the kept word", kept == 0, format!("lane {l}: {kept}"));
                for i in own..fc.min(8) { if phase(i) == 1 && m(l, 103) >> i & 1 == 1 {
                    let r = rec(i) as u64 / 4; if one(1, r + 2 + next as u64)? != 2 { hit(&format!("J {who}: a result was heard, and the bank of the next dispatch lacks it"), format!("lane {l} entry {i} of {ent}")) } } }
                for i in own..fc.min(8) { if phase(i) == 2 { hit(&format!("J {who}: runs the call beside itself"), format!("entry {i}, solo {}, arrays {}", m(0, 122), if h.bufs[2].pages > 0 { one(2, 0)? } else { 0 })) } }
            }
            let count = one(1, c(l, 54) as u64 / 4 - 1920)? as u64;
            is("the word before the watched frames is 20", count == ent, format!("lane {l}: {count} {ent}"));
        }
        if doing == 4 && l < w || l == 0 && park != 0 {
            let r = (if doing == 4 { m(l, 62 + 2 * ent) } else { m(0, 120) }) as u64 / 4; let who = if doing == 4 { "leaves" } else { "is parked and" };
            hit(&format!("a lane {who} waits"), String::new());
            let (now, other) = (one(1, r + 2 + next as u64)?, one(1, r + 3 - next as u64)?);
            if now == 3 { hit(&format!("a lane {who} waits, and the worker failed"), format!("lane {l}: record {:#x} mode {mode} banks {now} {other}", r * 4)) }
            if now == 2 { hit(&format!("a lane {who} waits, and the value is there"), format!("lane {l}: record {:#x}", r * 4)) }
        }
// Clauses of the text of lanes_now.bend, for look.rs of wip/trials 81bda305: they stand before "// the board for the next dispatch". None is false on cfc3a0b5 in work_even, work8, keep, keep11,
// work_chain, work_four with 500:8, 300:8, 40:8, 300:8,500:2, 60:8,300:3
        if mode == 2 {
            let w2 = |r: u32, i: u64| one(1, r as u64 / 4 + i);
            if runs {
                is("45 is at most 20", ripe <= ent, format!("lane {l}: 45 = {ripe}, 20 = {ent}"));
                is("44 is at most 8", fc <= 8, format!("lane {l}: {fc}"));
                let kept = one(1, c(l, 54) as u64 / 4 - 2)?; is("the kept word is at most 24", kept <= 24, format!("lane {l}: {kept}"));
                for i in own as u64..fc.min(8) { is("Offers.at: who runs has the phase 1 or 2 before 44, or 4 without a record", if rec(i) != 0 { matches!(phase(i), 1 | 2) } else { phase(i) == 4 }, format!("lane {l} entry {i} of {ent}: record {:#x} phase {}, 21 = {}, 119 = {park}", rec(i), phase(i), m(l, 21))) }
                for i in fc.min(8)..ripe.min(8) { if rec(i) != 0 && phase(i) == 0 {
                    let r = rec(i);
                    is("an open offer has no value and no flag", w2(r, 2)? != 2 && w2(r, 3)? != 2 && w2(r, 6)? == 0 && w2(r, 7)? == 0 && w2(r, 9)? == 0 && w2(r, 10)? == 0, format!("lane {l} entry {i}: {} {} {} {} {} {}", w2(r, 2)?, w2(r, 3)?, w2(r, 6)?, w2(r, 7)?, w2(r, 9)?, w2(r, 10)?));
                    is("nobody works for an open offer", !(0..lanes).any(|k| m(k, 47) == epoch && (k > 0 || park != 0) && (m(k, 17) == 1 || m(k, 17) == 4) && m(k, 64) == r), format!("lane {l} entry {i}"));
                    is("no echo is of an open offer", !echoes.iter().any(|&x| x == r + 8 || x == r + 12), format!("lane {l} entry {i}"));
                } }
                if !program { let r = rec(0); let (a, b) = (w2(r, 6)?, w2(r, 7)?);
                    is("the flags of a record are 0 or 1", a < 2 && b < 2, format!("lane {l}: {a} {b}"));
                    let waits = (0..lanes).any(|k| m(k, 47) == epoch && m(k, 17) == 4 && m(k, 62 + 2 * m(k, 20) as u64) == r);
                    if a != b { is("one flag alone is of a lane that leaves", waits, format!("lane {l}: {a} {b}")) }
                    if a == 1 { let p = w2(r, 8)?; let n = w2(p, 0)?; is("a place that is left has 1 to 8 entries", n >= 1 && n <= 8, format!("lane {l}: {n}"));
                        is("a task that is left has no open entry", { let mut k = true; for i in 1..n.min(8) as u64 { if w2(p, 6 + 4 * i)? != 0 && w2(p, 7 + 4 * i)? == 0 { k = false } } k }, format!("lane {l}: {n}")) }
                }
            }
            if doing == 4 {
                let r = m(l, 62 + 2 * ent); let (a, b) = (w2(r, 6)?, w2(r, 7)?);
                is("who leaves has given all its offers", fc == ripe && ripe == ent && ent <= 8, format!("lane {l}: {fc} {ripe} {ent}"));
                is("who leaves waits with the phase 5, and 21", m(l, 63 + 2 * ent) == 5 && m(l, 21) == 1, format!("lane {l}: {} {}", m(l, 63 + 2 * ent), m(l, 21)));
                is("Task.away: who leaves and was here said it in the next bank", l >= w || (if next == 1 { b } else { a }) == 1, format!("lane {l} of {w}: {a} {b}, next {next}"));
                let took = (0..lanes).find(|&k| k != l && m(k, 47) == epoch && (k > 0 || park != 0) && m(k, 17) == 1 && m(k, 64) == m(l, 64));
                if took.is_some() { is("SEEN another lane has taken the task of a lane that leaves", true, String::new()) }
                is("Lane.gone: a lane whose task another one took was away", l >= w || took.is_none(), format!("lane {l} of {w}: now the lane {took:?} has the work {:#x}, waited for {r:#x}, said {a} {b}, next {next}", m(l, 64)));
                is("who leaves said it in one bank", a + b == 1, format!("lane {l} of {w}: {a} {b}, next {next}"));
                let kept = one(1, c(l, 54) as u64 / 4 - 2)?; let count = one(1, c(l, 54) as u64 / 4 - 1920)? as u64;
                is("who leaves: the count of the watched frames is 20", count == ent && kept <= 24, format!("lane {l}: {count} {ent} {kept}"));
            }
            if l == 0 && !program {
                let at = park as u64 / 4 + 2 * two; let (n, f, q) = (one(1, at + 32)?, one(1, at + 33)?, one(1, at + 34)?);
                is("the parked place has given all its offers", n == f && f == q && n >= 1 && n <= 8, format!("{n} {f} {q}"));
                is("the parked place waits with the phase 5", one(1, at + 2 * n as u64 - 1)? == 5 && one(1, at + 2 * n as u64 - 2)? == m(0, 120), format!("{n}"));
            }
            if m(l, 104) != 0 { is("an echo says 2 or 3", matches!(m(l, 105), 2 | 3), format!("lane {l}: {}", m(l, 105))) }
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
                "left" if mode == 2 && doing == 1 && c(l, 9) == 1 && m(l, 21) == 0 && ent == 1 => {
                    let r = rec(0) as u64 / 4;
                    if one(1, r + 6)? == 0 && one(1, r + 7)? == 0 && one(1, r + 2)? == 0 {
                        for i in [6u64, 7, 8] {
                            *(h.at as *mut u32) = if i == 8 { rec(0) } else { 1 };
                            h.submit(|d, cb| {
                                use vk::{AccessFlags as A, PipelineStageFlags as S};
                                d.cmd_copy_buffer(cb, h.stage, h.bufs[1].b, &[vk::BufferCopy::default().dst_offset((r + i) * 4).size(4)]);
                                bar(d, cb, S::TRANSFER, S::COMPUTE_SHADER | S::TRANSFER, A::TRANSFER_WRITE, A::SHADER_READ | A::SHADER_WRITE | A::TRANSFER_READ);
                            })?;
                        }
                        DONE.with(|d| d.set(true)); LEFT.with(|d| d.set((n, r)));
                        eprintln!("POKE left dispatch {n}: the words 6 and 7 of the record {:#x}, for which lane {l} works, from 0 to 1", r * 4);
                    }
                }
                "park" if program && c(0, 9) == 1 => put(0, rel + 119, 8)?,
                "start" if l == 0 && !program && doing == 0 => put(0, 40, c(0, 40) - 4096)?,
                "epoch" if l == 0 && mode == 2 && (0..lanes).all(|k| m(k, 47) == epoch || k >= w) && m(0, 50) == epoch && m(0, 51) == epoch => {
                    let e: u32 = std::env::var("EPOCH").unwrap().parse().unwrap(); let d = e.wrapping_sub(epoch);
                    for k in 0..lanes { if m(k, 47) != epoch { continue }
                        put(k, rel + 47, e)?; if m(k, 86) == epoch + 1 { put(k, rel + 86, e.wrapping_add(1))? }
                        for b in [109u64, 114] { let x = m(k, b); if x >> 16 == epoch & 65535 { put(k, rel + b, x.wrapping_add(d << 16))? } } }
                    put(0, rel + 50, e)?; put(0, rel + 51, e)?;
                }
                "class" if l == 0 && (mode == 0 || mode == 5) => put(0, rel + 100, 7)?,
                "asks" if l == 0 && mode == 2 => put(0, rel + 123, (2 * c(0, 7) + 2 - 30) / 4)?,
                "copy" if l == 0 && (mode == 0 || mode == 5) && c(0, 9) == 1 => { put(0, rel + 98, c(0, 20))?; put(0, rel + 99, c(0, 24))?; put(0, rel + 97, 8)? }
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

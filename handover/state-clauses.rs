// Clauses of the text of lanes_now.bend, for look.rs of wip/trials 81bda305: they stand before "// the board for the next dispatch". None is false on cfc3a0b5 in work_even, work8, keep, keep11,
// work_chain, work_four with 500:8, 300:8, 40:8, 300:8,500:2, 60:8,300:3
        if mode == 2 {
            let w2 = |r: u32, i: u64| one(1, r as u64 / 4 + i);
            if runs {
                is("45 is at most 8", ripe <= 8, format!("lane {l}: 45 = {ripe}, 20 = {ent}"));
                is("44 is at most 8", fc <= 8, format!("lane {l}: {fc}"));
                let kept = one(1, c(l, 54) as u64 / 4 - 2)?; is("the kept word is at most 24", kept <= 24, format!("lane {l}: {kept}"));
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
// Check.now, Hole.now and the start of a stop: these stand before "for l in 0..lanes". const OLD: u32 = 8192 + 262144 * 8; None is false on 385d4080 in the same runs
    // the checkpoint
    {
        let (g, hole, last, top) = (m(0, 124), m(0, 125), m(0, 127), m(0, 62));
        if g != 0 { hit(["checkpoint, mode none", "checkpoint, mode asked", "checkpoint, mode many", "checkpoint, mode off", "checkpoint, mode stop"][mode.min(4) as usize], format!("ground {g:#x} hole {hole:#x} last {last} top {top:#x}")); }
        is("with pieces there is a checkpoint", mode != 2 || g != 0, String::new());
        is("no checkpoint: hole and last are 0", g != 0 || (hole == 0 && last == 0), format!("{hole} {last}"));
        is("last is 0, but in a stop", mode == 4 || last == 0, format!("mode {mode}: {last}"));
        is("the checkpoint ends before the ground", g == 0 || top <= g, format!("{top:#x} {g:#x}"));
        is("the hole is there only with pieces", mode == 4 || hole == 0 || mode == 2, format!("mode {mode}: {hole:#x}"));
        if g != 0 && mode != 4 { for l in 0..lanes { if m(l, 47) == epoch && (l == 0 || m(l, 48 + 0) != 0 || c(l, 40) != 0) && c(l, 40) != 0 && (l == 0 || m(l, 17) != 0) {
            is("no lane writes before the ground and the hole", c(l, 40) >= g + hole && c(l, 42) >= g + hole, format!("lane {l}: {:#x} {:#x}, ground {g:#x} hole {hole:#x}", c(l, 40), c(l, 42))); } } }
        if mode == 4 { is("a stop: the watched words are before the start of one lane", c(0, 54) <= 8192, format!("{:#x}", c(0, 54)));
            hit(["stop, last 0", "stop, last 1", "stop, last 2"][last.min(2) as usize], format!("ground {g:#x}, 40 = {:#x} 42 = {:#x} 44 = {:#x} 50 = {:#x} 56 = {:#x} 24 = {:#x} top {top:#x}", c(0, 40), c(0, 42), c(0, 44), c(0, 50), c(0, 56), c(0, 24)));
            is("a stop: the new old space is behind a room", if g != 0 && last != 1 { c(0, 56) >= g + 512 } else { c(0, 56) == OLD }, format!("ground {g:#x} last {last}: {:#x}", c(0, 56))); }
        if g != 0 && last != 1 && top > OLD {
            let x = h.read(1, OLD as u64, (top - OLD) as u64)?; let mut a: u64 = 1469598103934665603; for y in x.iter() { a = (a ^ *y as u64).wrapping_mul(1099511628211) }
            let k = format!("sum of the checkpoint {g:#x} {top:#x} {:#x} {:#x}", m(0, 58), m(0, 59)); let old = SEEN.with(|x| *x.borrow_mut().entry(k.clone()).or_insert(a));
            is("nobody writes into the checkpoint", old == a, format!("mode {mode} last {last}: {k}"));
        }
    }

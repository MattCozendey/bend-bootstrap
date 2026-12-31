// E2 and E3 on real states, for look.rs of wip/trials 81bda305: before "for l in 0..lanes". The mode is mapped to the old numbers: [0, 3, 0, 1, 2, 4][m(0, 49)]. None is false on 9523abe41 in work_even, work8, work_four, work_chain, keep, keep11
    {
        const OLD: u32 = 8192 + 262144 * 8;
        let (g, last, top, a, f) = (m(0, 124), m(0, 127), m(0, 62), m(0, 58), m(0, 59));
        if g != 0 && last != 1 {
            hit(["E2 with mode none", "E2 with mode asked", "E2 with mode many", "E2 with mode off", "E2 with mode stop"][mode.min(4) as usize], format!("ground {g:#x} top {top:#x} at {a:#x}"));
            let k = one(3, f as u64)?;
            is("E2 the words of the call are in the checkpoint", OLD <= a && a + 8 * k <= top && top <= g, format!("{a:#x} {k} {top:#x} {g:#x}"));
            let mut h1: u64 = 1469598103934665603;
            for (lo, n) in [(16u64, 16u64), (OLD as u64, (top - OLD) as u64)] { if n > 0 { for y in h.read(1, lo, n)?.iter() { h1 = (h1 ^ *y as u64).wrapping_mul(1099511628211) } } }
            for i in 124..125 { h1 = (h1 ^ m(0, i) as u64).wrapping_mul(1099511628211) } for i in 58..64 { h1 = (h1 ^ m(0, i) as u64).wrapping_mul(1099511628211) }
            let key = format!("E2 sum {} {g:#x} {top:#x} {a:#x} {f:#x}", m(0, 47) * 0); let was = SEEN.with(|x| *x.borrow_mut().entry(key.clone()).or_insert(h1));
            is("E2 the checkpoint and the bottom frame stay", was == h1, format!("mode {mode}: {key}"));
            if mode != 4 { for l in 0..lanes { if l == 0 || m(l, 47) == epoch && m(l, 17) != 0 {
                let base = c(l, 54);
                is("E2 the nursery and the old space are past the ground", c(l, 40) >= g && c(l, 42) >= g, format!("lane {l}: {:#x} {:#x} {g:#x}", c(l, 40), c(l, 42)));
                is("E2 the watched frames are apart from the checkpoint", base <= OLD || base - 7680 >= g, format!("lane {l}: {base:#x} {g:#x}"));
                for i in 0..m(l, 20).min(8) as u64 { let r = m(l, 64 + 2 * i); if r != 0 && (i > 0 || l == 0) { is("E2 the records are past the ground", r >= g, format!("lane {l} entry {i}: {r:#x} {g:#x}")) } }
                if m(l, 104) != 0 { is("E2 an echo is past the ground", m(l, 104) >= g, format!("lane {l}: {:#x} {g:#x}", m(l, 104))) } } }
              let p = m(0, 119); if p != 0 { is("E2 the parked place is past the ground", p >= g, format!("{p:#x} {g:#x}")) } }
        }
        let was = SEEN.with(|x| { let mut x = x.borrow_mut(); let w = *x.get("E2 ground before").unwrap_or(&0); x.insert("E2 ground before".into(), g as u64); let e = *x.get("E2 mode before").unwrap_or(&0); x.insert("E2 mode before".into(), m(0, 49) as u64); (w, e) });
        if was.0 != 0 && g == 0 { hit(&format!("E2 the checkpoint went: mode {} to {}", was.1, m(0, 49)), format!("ground {:#x}", was.0)) }
        if g == 0 { hit("E2 no checkpoint", format!("mode {mode}")) }
        if g == 0 && mode != 4 && c(0, 42) != 0 { is("without a checkpoint the old space is that of one lane", c(0, 42) == OLD && c(0, 43) == 0, format!("mode {mode}: {:#x}", c(0, 42))) }
        if g == 0 && mode != 4 && c(0, 42) == 0 { hit("without a checkpoint, before the first lane has its memory", format!("mode {mode} status {st}")) }
        is("E3 status 5 has no checkpoint", st != 5 || g == 0, format!("{g:#x}"));
    }

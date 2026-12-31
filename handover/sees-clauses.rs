// The clauses of lanes_sees.bend for look.rs of wip/trials 81bda305: before "if st != 0" at its end. None is false in 12 runs on 141bdb0d1 (work_even, work_chain, work_four, keep, keep11, work8).
// Rounds 8, 2, 8, 2 never have a lane with a memory that is away. These do: keep11 300:8,300:8,300:8,300:8,500:2 and work_even 60:8,60:8,60:8,60:8,60:3 (3531 times)
    // lanes_sees.bend: what a lane sees of the memory. Nobody else writes there. They stand after the loop over all lanes, before the counts
    {
        type Seen = (u32, std::collections::BTreeMap<u64, (u64, Vec<u32>)>, std::collections::BTreeMap<u64, Vec<u32>>, Vec<u8>);
        thread_local! { static OLD: std::cell::RefCell<Seen> = Default::default(); }
        let size = h.bufs[1].pages * 65536;
        let bottom = h.read(1, 16, 16)?;
        let sum = |a: u64, z: u64| -> R<u64> { let z = z.min(size); if z <= a { return Ok(0) } let mut s = 0xcbf29ce484222325u64; for b in h.read(1, a, z - a)?.chunks(4) { s = (s ^ u32::from_le_bytes(b.try_into().unwrap()) as u64).wrapping_mul(0x100000001b3) } Ok(s) };
        let mut now: Seen = (epoch, Default::default(), Default::default(), bottom.clone());
        let mut old = OLD.with(|x| std::mem::take(&mut *x.borrow_mut()));
        if old.3.iter().any(|&b| b != 0) { is("sees: the bottom frame is as in the dispatch before", old.3 == bottom, format!("{:?} {bottom:?}", old.3)) }
        if mode == 4 {
            let same = old.0 == epoch;
            for l in 0..lanes { if m(l, 47) == epoch && c(l, 54) != 0 {
                let (base, start, lim, back, end) = (c(l, 54) as u64, c(l, 40) as u64, c(l, 50) as u64, c(l, 42) as u64, c(l, 28) as u64);
                // the three spans of the lane, as S.Space.spans has them; the last one as far as it is used
                let s = if l == 0 { 0 } else { sum(base - 7680, base)? ^ sum(start, lim)?.rotate_left(21) ^ sum(back, (c(l, 24) as u64).min(end))?.rotate_left(42) };
                let regs: Vec<u32> = (16..128).map(|i| c(l, i)).collect();
                if same && l > 0 && l < w { if let Some((t, _)) = old.1.get(&l) { hit(if *t == s { "sees, control: a lane that ran has the same places" } else { "sees, control: a lane that ran has other places" }, String::new()) } }
                if same && l >= w { if let Some((t, r)) = old.1.get(&l) {
                    hit("sees: a lane was away", String::new());
                    is("sees: the places of a lane that was away are as before", *t == s, format!("lane {l}: {start:#x} {lim:#x} {base:#x} {back:#x} {end:#x}"));
                    is("sees: and its registers", *r == regs, format!("lane {l}"));
                } }
                now.1.insert(l, (s, regs));
                if l > 0 {
                    is("sees: all that another lane has is before the old space of the first lane", base.max(lim).max(end) <= c(0, 42) as u64, format!("lane {l}: {base:#x} {lim:#x} {end:#x}, {:#x}", c(0, 42)));
                }
                // the frames that a record shows, down to the bottom: a word of 64 bits is the header, the next one the frame below
                let own = if l == 0 && m(0, 119) == 0 { 0 } else { 1 };
                if l == 0 && m(0, 119) == 0 || m(l, 17) == 1 || m(l, 17) == 4 { for i in own..(m(l, 45) as u64).min(8) { let r = m(l, 64 + 2 * i) as u64 / 4; if r != 0 {
                    is("sees: a record of an offer is before the old space of the first lane", 4 * r < c(0, 42) as u64, format!("lane {l} entry {i}: {:#x}", 4 * r));
                    let mut at = (one(1, r)?, one(1, r + 1)?); let mut steps = 0;
                    while at.1 >> 7 == 12 && steps < 200 && !now.2.contains_key(&(at.0 as u64)) {
                        let k = at.0 as u64; let v = vec![one(1, k / 4)?, one(1, k / 4 + 1)? & !63, one(1, k / 4 + 2)?, one(1, k / 4 + 3)?];
                        at = (v[2], v[3]); now.2.insert(k, v); steps += 1
                    }
                } } }
            } }
            if same { for (k, v) in old.2.iter().rev().take(40) {
                let v2 = vec![one(1, k / 4)?, one(1, k / 4 + 1)? & !63, one(1, k / 4 + 2)?, one(1, k / 4 + 3)?];
                is("sees: a frame that was shown is as it was, in the same epoch", *v == v2, format!("{k:#x}: {v:x?} {v2:x?}"));
                now.2.insert(*k, v2);
            } }
        } else { old.1.clear() }
        OLD.with(|x| *x.borrow_mut() = now);
    }

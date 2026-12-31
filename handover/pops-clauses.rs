// Clauses for look.rs of wip/trials 81bda305 (with the mode numbers of today: 0 new, 1 off, 2 none, 3 asked, 4 many, 5 stop): the premises of Back.pops.law of lanes_jumps.bend that speak of words.
// They stand after the clause "the word before the watched frames is 20". None is false on 9a3ec30e in work_even and work8 with 500:8, work_chain, work_four, keep, keep11 with 300:8, keep11 with 300:8,500:2
            // the premises of Back.pops.law of lanes_jumps.bend that speak of words
            let kept = one(1, c(l, 54) as u64 / 4 - 2)?;
            is("pops: a collection may keep at most 24 words", kept <= 24, format!("lane {l}: {kept}"));
            is("pops: the bank is 0 or 1", next < 2, format!("{next}"));
            for i in own..ripe.min(8) { if rec(i) != 0 {
                let r = rec(i) as u64;
                is("pops: a record starts at a word of 64 bits", r % 8 == 0, format!("lane {l} entry {i}: {r:#x}"));
                is("pops: the buffer reaches the record", r + 48 <= h.bufs[1].pages * 65536, format!("lane {l} entry {i}: {r:#x}"));
                for k in 0..lanes { if m(k, 47) == epoch {
                    let base = c(k, 54) as u64;
                    let out = |a: u64, z: u64| r + 48 <= a || z <= r;
                    is("pops: a record is not in the watched frames of a lane", out(base - 7680, base), format!("lane {l} entry {i}: {r:#x}, lane {k}: {base:#x}"));
                    is("pops: nor in its nursery", out(c(k, 40) as u64, c(k, 50) as u64), format!("lane {l} entry {i}: {r:#x}, lane {k}: {:#x} {:#x}", c(k, 40), c(k, 50)));
                    is("pops: nor in its old space", out(c(k, 42) as u64, c(k, 28) as u64), format!("lane {l} entry {i}: {r:#x}, lane {k}: {:#x} {:#x}", c(k, 42), c(k, 28)));
                } }
                is("pops: a record is behind the bottom frame", r >= 32, format!("lane {l} entry {i}: {r:#x}"));
            } }

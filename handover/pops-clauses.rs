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
// Tracks of lanes_jumps.bend, at the same place. None is false in 12 runs on 4f8f42c5: the seven above, and work_even 7:8, work_chain 11:8, work_four 13:8, keep 40:8, work8 60:8 (500 s). The OLD TEXT is false in most
            // Tracks of lanes_jumps.bend. es: the entries from own to 45, at most 8; ds: those before 44; os: the rest; xs: from there to 20
            let all = ripe.min(8);
            hit(if fc == all { "tracks: 44 is all offers" } else { "tracks: 44 is less than all offers" }, String::new());
            is("tracks, OLD TEXT: 44 is own + all offers", fc == all, format!("lane {l}: {fc} {ripe}"));
            is("tracks: own <= 44 <= all offers", own <= fc && fc <= all, format!("lane {l}: own {own} 44 {fc} 45 {ripe} 20 {ent}"));
            is("tracks: 45 is all offers, or 8 .. 20 when there are 8", ripe == all || all == 8 && 8 <= ripe && ripe <= ent, format!("lane {l}: {ripe} {ent}"));
            is("tracks: no open one in ds", (own..fc).all(|i| !open(i)), format!("lane {l}: {fc}"));
            is("tracks: each of os is open or closed", (fc..all).all(|i| open(i) || rec(i) == 0 && phase(i) == 4), format!("lane {l}: {fc} {all}"));
            is("tracks: each of ds has a record and the phase 1 or 2, or is closed", (own..fc).all(|i| rec(i) != 0 && matches!(phase(i), 1 | 2) || rec(i) == 0 && phase(i) == 4), format!("lane {l}: {:?}", (own..fc).map(|i| (rec(i), phase(i))).collect::<Vec<_>>()));
            if own == 1 { is("tracks: the own work has the phase 3, and its record is the word 102", phase(0) == 3 && rec(0) == m(l, 102), format!("lane {l}: {} {:#x} {:#x}", phase(0), rec(0), m(l, 102))) }
            is("tracks: 21 is 0 or 1", m(l, 21) < 2, format!("lane {l}: {}", m(l, 21)));
            is("tracks: at most 24 entries", ent <= 24, format!("lane {l}: {ent}"));
            // Tracks of lanes_jumps.bend. es: the entries from own to 45, at most 8; ds: those before 44; os: the rest; xs: from there to 20
            let all = ripe.min(8);

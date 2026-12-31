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

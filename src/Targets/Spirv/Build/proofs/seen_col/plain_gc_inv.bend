# gc_inv.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_words.bend as W

def Zone.fine(+own9: Gv9.Low, z: Me0.Zone) -> Data:
  match z:
    case Me0.Zone{+lo, +hi, +at, +base, +ens, +new, +old, _, +fl, _}:
      Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), lo), Sp.Le(Lws.Low.over(fl), lo)), Sp.And(Sp.Spots.fit(new, lo, hi), Sp.And(Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), Sp.Le(at, base))))

def order(+own9: Gv9.Low, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +i: Nat, +j: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Sp.Le(Gv9.Lo(own9), lo), f: Sp.Spots.fit(new, lo, hi), +g: Sp.And(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens)), +e: {Nat.add(j, at) == i : Nat}) ->
  Sp.And(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i))):
  +b = Wr.fit.le(new, lo, hi, f)
  +c = L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), g)
  +d = {(%e : Sp.Le(at, _); L.le.up(j, at)) : Sp.Le(at, i)}
  (K.le.trans(Gv9.Lo(own9), lo, i, a, K.le.trans(lo, hi, i, b, K.le.trans(hi, at, i, c, d))), (K.le.trans(hi, at, i, c, d), d))

def early(+own9: Gv9.Low, z: Me0.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +fine: Zone.fine(own9, z), +inv: Me0.Inv(z, Me0.Phase{h, m, top, ns, i, j, q, es, zs}), +v: Nt.Wd,
  +lt: Sp.Le(1n+Nat.add(c, i), top), +w: So.Early(Me0.Zone.lo(z), Me0.Zone.hi(z), m, Nt.Mem.get(h, Nat.add(c, i)), v)) -> Me0.Inv(z, Me0.Phase{h, Nt.Wds.set(m, Nat.add(c, i), v), top, ns, i, j, q, So.Flags.set(es, c), zs}):
  match z fine inv:
    case Me0.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, ov}, Tuple{fn, Tuple{fo, _}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, rest}}}}}}}}:
      +b = Nat.add(c, i)
      +m2 = Nt.Wds.set(m, b, v)
      +ord = order(own9, lo, hi, at, ens, i, j, new, old, four, fn, fo, e)
      +ib = L.le.up(c, i)
      +o1 = K.le.trans(Gv9.Lo(own9), i, b, L.fst(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord), ib)
      +o2 = K.le.trans(hi, i, b, L.fst(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)), ib)
      +o3 = K.le.trans(at, i, b, L.snd(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)), ib)
      +bt = K.le.trans(b, 1n+b, top, K.le.succ(b, b, K.le.refl(b)), lt)
      +to = {(%Equal.sym(Nat, Nat.add(j, at), i, e) : Sp.Le(_, b); ib) : Sp.Le(Nat.add(j, at), b)}
      +mv2 = W.moves.words(j, lo, hi, m2, h, at, m, at, h, at, m2, at, {==}, M.words.low(j, m, b, v, at, to), Mk.moves.put(j, lo, hi, m, h, at, m, at, [v], b, o2, mv))
      (Mk.cells.put(new, lo, hi, m, h, ns, [v], b, Nil{}, base, top, ns, fn, o2, K.le.trans(hi, b, top, o2, bt), fit, Kp.more.refl(ns), cells),
        (Me0.kept.past(lo, hi, at, ens, h, m, old, fl, km, [v], b, fo, Gv9.four(own9, b, o1), o3, K.le.trans(1n+b, top, ens, lt, K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left)), K.le.trans(Lws.Low.over(fl), lo, b, ov, K.le.trans(lo, hi, b, Wr.fit.le(new, lo, hi, fn), o2)), keeps),
          (mv2,
            (So.soon.early(q, es, c, lo, hi, m2, h, m, i, v, So.early.put(lo, hi, m, Nt.Mem.get(h, b), v, [v], b, o2, w), So.soon.put(q, es, lo, hi, m, h, m, i, [v], b, o2, same)),
              (fit, ((%Equal.sym(Nat, Mk.Left(new, m2), Mk.Left(new, m), Mk.left.put(new, lo, hi, m, [v], b, fn, o2)) : Sp.Le(Nat.add(_, top), ens); left : Sp.Le(Nat.add(Mk.Left(new, m2), top), ens)),
                  (e, (n, rest))))))))

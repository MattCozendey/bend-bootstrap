# gc_fresh.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_inv.bend as In0
import ../../../../../Compiler/Runtime/proofs/gc_fresh.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_soon.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def fresh(+own9: Gv9.Low, z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +i: Nat, +j: Nat, +q: Sp.Tree, +es: List<&2, Bool>, +zs: Sp.Tree, +c: Nat, +lc: Sp.Le(1n+c, Sp.Tree.count(q)), +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, i, j, q, es, zs}),
  +a: Nat, +ks: Sp.Tree, +cell: Me0.Cell.fine(z, h, m, a, ks), +t0: Nt.Cell, +d0: Bool, +ex: {So.Tree.at(q, c) == Sp.Tree.cell{t0, d0, ks} : Sp.Tree}) ->
  In.Inv(z, In.Phase{Cp.Copied(Sp.Tree.count(ks), h, a, top), Mv.Mem.moved(Sp.Tree.count(ks), m, a, top), Nat.add(Sp.Tree.count(ks), top), Con{Sp.Spot{top, Sp.Tree.count(ks)}, ns}, i, j, Li.Tree.app(q, ks), So.Flags.app(es, So.Flags.no(Sp.Tree.count(ks))), Li.Tree.app(zs, ks)}):
  match z fine inv cell:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, ov}, Tuple{fn, Tuple{fo, _}}} Tuple{cells, Tuple{keeps, Tuple{mv, Tuple{same, Tuple{fit, Tuple{left, Tuple{e, Tuple{n, Tuple{all, Tuple{r, Tuple{hq, Tuple{hz, Tuple{hx, Tuple{pq, Tuple{pz, Tuple{kk, wk}}}}}}}}}}}}}}}}
      Tuple{has, Tuple{some, Tuple{ws, Tuple{quiet, kids}}}}:
      +k = Sp.Tree.count(ks)
      +us = Hp.Mem.words(k, h, a)
      +h2 = Cp.Copied(k, h, a, top)
      +cq = Sp.Tree.count(q)
      +pk = {(%ex : In.Parts(_, xs); In.parts.at(q, c, xs, lc, pq)) : In.Parts(ks, xs)}
      +ord = In0.order(own9, lo, hi, at, ens, i, j, new, old, four, fn, fo, e)
      +o1 = L.fst(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord)
      +o2 = L.fst(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +o3 = L.snd(Sp.Le(hi, i), Sp.Le(at, i), L.snd(Sp.Le(Gv9.Lo(own9), i), Sp.And(Sp.Le(hi, i), Sp.Le(at, i)), ord))
      +it = {(%n : Sp.Le(i, _); L.le.up(cq, i)) : Sp.Le(i, top)}
      +lt = Wr.has.below(new, lo, hi, a, k, fn, has)
      +ha = L.fst(Sp.Le(hi, at), Sm.Spots.far(old, lo, hi, at, ens), fo)
      +la = K.le.trans(Gv9.Lo(own9), lo, a, four, Wr.has.start(new, lo, hi, a, k, fn, has))
      +ht = K.le.trans(hi, i, top, o2, it)
      +xl = Mk.Left(new, Mv.Mem.moved(k, m, a, top))
      +lt2 = {(%Equal.sym(Nat, Nat.add(xl, Nat.add(k, top)), Nat.add(Mk.Left(new, m), top), Me0.left.move(new, lo, hi, m, a, k, top, fn, has, ht, quiet)) : Sp.Le(_, ens); left : Sp.Le(Nat.add(xl, Nat.add(k, top)), ens)) : Sp.Le(Nat.add(xl, Nat.add(k, top)), ens)}
      +up = K.le.trans(Nat.add(k, top), Nat.add(xl, Nat.add(k, top)), ens, L.le.up(xl, Nat.add(k, top)), lt2)
      +kp = Me0.keeps.shadow(lo, hi, at, ens, new, old, h, us, top, fn, fo, Gv9.four(own9, top, K.le.trans(Gv9.Lo(own9), i, top, o1, it)), ht, K.le.trans(at, i, top, o3, it), Me0.words.up(k, h, a, top, ens, up))
      +hk = Li.list.put(ks, h, new, old, a, h2, new, old, top, kp, Li.words.put(k, h, a, h, top), kids)
      +end = {(%Equal.sym(Nat, Nat.add(cq, i), top, n) : Sp.Le(_, top); K.le.refl(top)) : Sp.Le(Nat.add(cq, i), top)}
      +lz = {(%Equal.sym(Nat, Nat.add(Sp.Tree.count(zs), at), top, all) : Sp.Le(_, top); K.le.refl(top)) : Sp.Le(Nat.add(Sp.Tree.count(zs), at), top)}
      +lx = K.le.trans(Nat.add(Sp.Tree.count(xs), at), base, top, r, Wr.fit.le(ns, base, top, fit))
      (Me0.cells.move(new, lo, hi, m, h, ns, base, top, a, k, fn, fit, ht, has, some, cells),
        (Me0.kept.move(lo, hi, at, ens, old, h, m, fl, km, a, k, top, fo, up, Gv9.four(own9, a, la), Wr.has.start(new, lo, hi, a, k, fn, has), lt, K.le.trans(at, i, top, o3, it), ha, K.le.trans(Lws.Low.over(fl), lo, a, ov, Wr.has.start(new, lo, hi, a, k, fn, has)), keeps),
          (Me0.moves.move(j, lo, hi, at, h, m, a, k, top, lt, ha, (%Equal.sym(Nat, Nat.add(j, at), i, e) : Sp.Le(_, top); it : Sp.Le(Nat.add(j, at), top)), quiet, mv),
            (Me0.soon.move(q, es, ks, lo, hi, i, h, m, a, top, K.le.trans(1n+a, hi, i, lt, o2), ht, n, quiet, ws, same),
              ((some, (K.le.refl(Nat.add(k, top)), fit)),
                ((%Equal.sym(Nat, Nat.add(Mk.Left(new, Mv.Mem.moved(k, m, a, top)), Nat.add(k, top)), Nat.add(Mk.Left(new, m), top), Me0.left.move(new, lo, hi, m, a, k, top, fn, has, ht, quiet)) : Sp.Le(_, ens); left
                    : Sp.Le(Nat.add(Mk.Left(new, Mv.Mem.moved(k, m, a, top)), Nat.add(k, top)), ens)),
                  (e, (Me0.count.up(cq, k, i, top, Sp.Tree.count(Li.Tree.app(q, ks)), Li.count.app(q, ks), n),
                    (Me0.count.up(Sp.Tree.count(zs), k, at, top, Sp.Tree.count(Li.Tree.app(zs, ks)), Li.count.app(zs, ks), all),
                      (r, (Li.holds.app(q, ks, h2, new, old, i, top, n, Hp.keep.list(q, h, new, old, h2, new, old, kp, i, M.put.low(us, cq, h, top, i, end), hq), hk),
                        (Li.holds.app(zs, ks, h2, new, old, at, top, all, Hp.keep.list(zs, h, new, old, h2, new, old, kp, at, M.put.low(us, Sp.Tree.count(zs), h, top, at, lz), hz), hk),
                          (Hp.keep.list(xs, h, new, old, h2, new, old, kp, at, M.put.low(us, Sp.Tree.count(xs), h, top, at, lx), hx), (Me0.parts.app(q, ks, xs, pq, pk), (Me0.parts.app(zs, ks, xs, pz, pk), (Hp.keeps.trans(km, new, old, h, new, old, h2, new, old, kk, kp), Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(Sp.Tree.count(xs), h2, at), Hp.Mem.words(Sp.Tree.count(xs), h, at), Hp.Mem.words(Sp.Tree.count(xs), km, at), M.put.low(us, Sp.Tree.count(xs), h, top, at, lx), wk)))))))))))))))))

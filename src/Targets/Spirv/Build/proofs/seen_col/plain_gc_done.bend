# gc_done.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_inv.bend as In0
import ../../../../../Compiler/Runtime/proofs/gc_done.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_words.bend as W
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def scan.end(+own9: Gv9.Low, z: In.Zone, +h: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +j: Nat, +zs: Sp.Tree, +fine: In0.Zone.fine(own9, z), +inv: In.Inv(z, In.Phase{h, m, top, ns, top, j, Sp.Tree.nil{}, Nil{}, zs})) -> Me0.Heap.new(z, m, top, ns, zs):
  match z fine inv:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} Tuple{Tuple{four, _}, Tuple{fn, Tuple{Tuple{_, fo}, ab}}} Tuple{cells, Tuple{Tuple{keeps, Tuple{fk, sk}}, Tuple{mv, Tuple{_, Tuple{fit, Tuple{left, Tuple{e, Tuple{_, Tuple{all, Tuple{r, Tuple{_, Tuple{hz, Tuple{hx, Tuple{_, Tuple{pz, Tuple{kk, wk}}}}}}}}}}}}}}}}:
      +cs = Kp.app(ns, old)
      +sim = {(Gv9.four(own9, lo, four), (fn, (Sm.off.far(old, lo, hi, at, ens, fo), (Me0.places.of(new, lo, hi, lo, hi, h, m, at, base, top, j, ns, old, fn, ens, fo, ab, fit, mv, e, cells), Me0.keeps.wide(ns, old, h, m, keeps))))) : Sm.Sim(lo, hi, at, m, h, m, new, old, cs)}
      +bt = Wr.fit.le(ns, base, top, fit)
      +ej = L.le.eq(Nat.add(j, at), top, e)
      +tj = L.eq.le(top, Nat.add(j, at), e)
      +cx = Sp.Tree.count(xs)
      +cz = Sp.Tree.count(zs)
      +mx = {W.moves.take(j, cx, lo, hi, m, h, at, m, at,
          L.le.less(at, cx, j, L.lin([at, cx, j, base, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.V{4n}}, L.F{L.V{4n}, L.P{L.V{2n}, L.V{0n}}}], (r, (bt, (tj, Unit{}))), {==})), mv) : Sm.Moves(cx, lo, hi, m, h, at, m, at)}
      (fk, (Sm.sim.at(xs, lo, hi, at, m, h, m, new, old, cs, sim, Sp.At.list{at}, Sp.At.list{at}, mx, hx),
        (Sm.sim.at(zs, lo, hi, at, m, h, m, new, old, cs, sim, Sp.At.list{at}, Sp.At.list{at}, W.moves.take(j, cz, lo, hi, m, h, at, m, at,
            L.le.less(at, cz, j, L.lin([at, cz, j, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (L.le.eq(Nat.add(cz, at), top, all), (tj, Unit{})), {==})), mv), hz),
          (fit, (all, (K.le.trans(top, Nat.add(Mk.Left(new, m), top), ens, L.le.up(Mk.Left(new, m), top), left), (pz, (sk, Me0.went.first(xs, lo, hi, at, km, m, h, new, old, cs, sim, kk, wk, mx, hx)))))))))

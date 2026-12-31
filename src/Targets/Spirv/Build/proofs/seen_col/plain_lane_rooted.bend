# lane_rooted.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/lane_rooted.bend as Me0
import ../../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr

def Nums(+own9: Gv9.Low, +w: Nat, +start: Nat, +hp: Nat, +o: Nat, +at: Nat, +n: Nat, +j: Nat, +hi: Nat) -> Data:
  Sp.And(Sp.Le(Gv9.Lo(own9), w), Sp.And(Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), start), Sp.Le(Nat.add(Rl.Watch.back(), w), o)), Sp.And(Sp.And(Sp.Le(start, at), Sp.Le(hp, at)), Sp.And(Sp.Le(o, at), Sp.And(Sp.Le(j, 64n), Sp.Le(Nat.add(j, Nat.add(n, at)), hi))))))

def rooted.same(+own9: Gv9.Low, +new: Me0.Spots(), +old: Me0.Spots(), +ks: Me0.Spots(), +ws: Me0.Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Me0.Words(), +w: Nat, +j: Nat, +at: Nat, +start: Nat, +hp: Nat, +o: Nat, +b: Nat, +hi: Nat, +nums: Nums(own9, w, start, hp, o, at, n, j, hi), +cells: Me0.Cells(new, old, ks, w, start, hp, o, at, b, hi)) ->
  H.Same(new, old, ks, m, Me0.Mem(ws, n, m, w, j, at)):
  (+four, ((+base, +bo), ((+sa, +ha), (+oa, (_, +top))))) = nums
  (+fn, (+fo, (+aw, +fk))) = cells
  +m1 = Nt.Wds.set(m, w, Nt.Wd.num{j})
  +mp = Nt.Mem.put(ws, m1, at)
  +vs = Hp.Mem.words(j, mp, 1n+w)
  +ws1 = {K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), start, L.le.right(1n, Rl.Watch.back(), w, {==}), base) : Sp.Le(1n+w, start)}
  +wo = {K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), o, L.le.right(1n, Rl.Watch.back(), w, {==}), bo) : Sp.Le(1n+w, o)}
  +wa = K.le.trans(1n+w, start, at, ws1, sa)
  +fa = K.le.trans(Gv9.Lo(own9), w, at, four, K.le.trans(w, 1n+w, at, K.le.succ(w, w, K.le.refl(w)), wa))
  +na = Nat.add(n, at)
  +an = L.le.up(n, at)
  +up1 = K.le.trans(na, Nat.add(j, na), hi, L.le.up(j, na), top)
  +el = Li.len.words(j, mp, 1n+w)
  Me0.same.trans(new, old, ks, m, m1, Me0.Mem(ws, n, m, w, j, at),
    Me0.same.put(m, new, old, ks, [Nt.Wd.num{j}], w, Gv9.four(own9, w, four), Hp.apart.below(new, start, hp, fn, w, 1n, ws1), Me0.aged.below(old, o, at, b, fo, w, 1n, wo), Me0.apart.part(ks, w, Rl.Watch.back(), w, 1n, aw, K.le.refl(w), L.le.right(1n, Rl.Watch.back(), w, {==}))),
    Me0.same.trans(new, old, ks, m1, mp, Me0.Mem(ws, n, m, w, j, at),
      Me0.same.put(m1, new, old, ks, ws, at, Gv9.four(own9, at, fa), Hp.apart.above(new, start, hp, fn, at, Nv.Wds.length(ws), ha), Wr.aged.above(old, o, at, b, fo, at, Nv.Wds.length(ws), K.le.refl(at)), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Hp.Spots.apart(ks, at, _); Me0.far.apart(ks, start, o, hi, fk, at, n, oa, up1))),
      Me0.same.put(mp, new, old, ks, vs, na, Gv9.four(own9, na, K.le.trans(Gv9.Lo(own9), at, na, fa, an)), Hp.apart.above(new, start, hp, fn, na, Nv.Wds.length(vs), K.le.trans(hp, at, na, ha, an)), Wr.aged.above(old, o, at, b, fo, na, Nv.Wds.length(vs), an), (%Equal.sym(Nat, Nv.Wds.length(vs), j, el) : Hp.Spots.apart(ks, na, _); Me0.far.apart(ks, start, o, hi, fk, na, j, K.le.trans(o, at, na, oa, an), top)))))

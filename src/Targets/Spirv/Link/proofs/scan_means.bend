# What a look leaves for the next one
# ===================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../../../Compiler/Runtime/proofs/scan_code.bend as Co
import ../../Code/impl.bend as Cd
import ./slide_word.bend as Sw
import ./scan_spec.bend as Sp



# Where a look leaves the old space
# ---------------------------------

def inv.at(+ws: S.Ws(), +a: Nat, +top: Nat, +x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +end: Nat, +la: Li.Le(base, a), +lt: Li.Le(1n+a, top), +te: Li.Le(top, end), +bx: Li.Le(base, x), +xt: Li.Le(x, top), fine: S.Word.fine(Nt.Mem.get(ws, a), ws, top, lo, hi, end)) ->
  Sp.Inv(S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), base, end):
  match fine:
    case Inl{+no}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, Co.at.plain(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi, no)) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inl{(_, +out)})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{ws, top, x, False{}}, (%Equal.sym(Nt.Wd, Nt.Mem.get(ws, a), Nt.Wd.ptr{t, d, b, o}, ew) : {S.Pass.at(_, ws, a, top, x, lo, hi) == S.Pass{ws, top, x, False{}} : S.Pass}; Co.at.past(t, d, b, o, ws, a, top, x, lo, hi, out))) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inl{(+c, (+ef, _))})})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(ws, a, Nt.Wd.ptr{t, d, c, o}), top, x, False{}}, Co.at.old(Nt.Mem.get(ws, a), t, d, b, o, c, ws, a, top, x, lo, hi, ew, lb, hb, ef)) : Sp.Inv(_, base, end)
      ((bx, xt), (te, Unit{}))
    case Inr{(+t, (+d, (+b, (+o, (+ew, Inr{((+lb, +hb), Inr{(+k, ((+ef, +ez), (_, (_, (_, +le)))))})})))))}:
      %Equal.sym(S.Pass, S.Pass.at(Nt.Mem.get(ws, a), ws, a, top, x, lo, hi), S.Pass{Nt.Wds.set(Mv.Mem.moved(k, ws, b, top), a, Nt.Wd.ptr{t, d, top, o}), Nat.add(k, top), x, True{}}, Co.at.new(Nt.Mem.get(ws, a), t, d, b, o, k, ws, a, top, x, lo, hi, ew, lb, hb, ef, ez)) : Sp.Inv(_, base, end)
      ((bx, K.le.trans(x, top, Nat.add(k, top), xt, K.le.right(k, top))), (le, K.le.trans(1n+base, 1n+a, Nat.add(k, top), la, K.le.trans(1n+a, top, Nat.add(k, top), lt, K.le.right(k, top)))))

def back(+y: Nat) -> {U32.sub(Cd.Low8(1n+y), 8) == Cd.Low8(y) : U32}:
  Equal.trans(U32, U32.sub(Cd.Low8(1n+y), 8), Cd.Low8(Nat.sub(1n+y, 1n)), Cd.Low8(y), Sw.low8.sub(1n+y, 1n, K.le.of_zero(y)), Equal.cong(Nat, U32, z => Cd.Low8(z), Nat.sub(y, 0n), y, K.sub.zero(y)))

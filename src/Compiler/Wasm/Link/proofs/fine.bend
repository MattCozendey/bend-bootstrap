# Link: the module of a valid program is fine
# ===========================================
#
# A module that is linked from a valid program (Sl.Good) fulfils all that the facts about
# Wasm ask of a module (In.Mod.fine): the decoder reads its bytes, and the validator
# accepts it.

import Base
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/sections.bend as Sc
import ../../shared/proofs/module.bend as M
import ../../shared/proofs/modvalid.bend as Mv
import ../../shared/proofs/inst.bend as In
import ./nums.bend as Nu
import ./adds.bend as Ad
import ./fits.bend as Fi
import ./slots.bend as Sl
import ./valid.bend as Va
import ./sizes.bend as Si
import ../../../../Shared/proofs/u32.bend as U321

def Bs() -> Data:
  List<&2, Word(8n)>

def fns.len(ss: List<&2, Sl.Slot>, +n: Nu.Nums) -> {List.length(&2, F.Fn, Sl.Slots.fns(ss, n)) == List.length(&2, Sl.Slot, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, F.Fn, Sl.Slots.fns(rest, n)), List.length(&2, Sl.Slot, rest), fns.len(rest, n))

# the types of i words, i + 1, and so on
def words.ok(n: Nat, +i: Nat, +x: Nat, +h: {Nat.is_le(Nat.add(n, i), x) == True{} : Bool}, +f: {N.fits(32n, x) == True{} : Bool}) -> {It.Tys.ok(Mp.Types.words(n, i)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(N.fits(32n, i), It.Tys.ok(Mp.Types.words(p, 1n+i)), N.fits.le(32n, i, x, K.le.trans(i, Nat.add(1n+p, i), x, (%K.add.comm(i, 1n+p) : {Nat.is_le(i, _) == True{} : Bool}; K.le.add(i, 1n+p) : {Nat.is_le(i, Nat.add(1n+p, i)) == True{} : Bool}), h), f),
        words.ok(p, 1n+i, x, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {Nat.is_le(_, x) == True{} : Bool}; h : {Nat.is_le(Nat.add(p, 1n+i), x) == True{} : Bool}), f))

def export.lt(+x: Nat, +m: Nat, +h: {Nat.is_lt(x, m) == True{} : Bool}, +f: {N.fits(27n, m) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.from_nat(x)), m) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, U321.to.from(x, N.fits.le(32n, x, m, K.lt.weak(x, m, h), N.fits.more(27n, 5n, m, f)))) : {Nat.is_lt(_, m) == True{} : Bool}
  h

# The module of a program
# -----------------------

# the program fs is valid, and has the functions that the exports call
def Valid(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  K.P2({Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool}, K.P2({Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n) == True{} : Bool}, {Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n) == True{} : Bool}))

# a linked module of a valid program is fine
def fine(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h: Sl.Good(l, fs), v: Valid(fs, ds)) -> {In.Mod.fine(Sl.Linked.mod(l)) == True{} : Bool}:
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (h1, k2) = h
      (h2, k3) = k2
      (h3, k4) = k3
      (h4, k5) = k4
      (h5, k6) = k5
      (+h6, k7) = k6
      (+h7, k8) = k7
      (+h8, k9) = k8
      (+h9, k10) = k9
      (h10, +h11) = k10
      %Sl.mod.is(ss, n, w, a, r, ns) : {In.Mod.fine(_) == True{} : Bool}
      {\{Tuple: v1 => \{Tuple: v3 => v4 => (+gs = Sl.Slots.fns(ss, n); +cn = Va.Cn(w, gs, a, r, ns); +cx = {Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}} : Ad.Cx}; +ht = Va.types(w, gs, a, r, ns, n, h8); +fu = Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6); +j = List.length(&2, Sl.Slot, ss); +e = fns.len(ss, n); +hc = N.fits.part(5n, 32n, F.len(F.Fns.bytes(gs, Nil{})), h9); {\{Tuple: h12 => h22 => (+m = Mp.Mod(w, gs, a, r, ns); +rg = Mp.Regs(Md.Regs.start(Rt.Layout.main())); +xs2 = Mp.Exports(a, r); +ok = {K.and.i(It.Tys.ok(Mp.Types(w)), F.Fns.ok(gs) && (It.Gls.ok(rg) && It.Xps.ok(xs2)), words.ok(w, 0n, Nt.Fun.limit(), (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : {Nat.is_le(_, Nt.Fun.limit()) == True{} : Bool}; h8 : {Nat.is_le(Nat.add(w, 0n), Nt.Fun.limit()) == True{} : Bool}), N.fits.pred(32n, Nt.Fun.limit(), N.fits.pred(32n, 1n+Nt.Fun.limit(), Va.limit.fits()))), K.and.i(F.Fns.ok(gs), It.Gls.ok(rg) && It.Xps.ok(xs2), h22, {==})) : {M.Mod.ok(m) == True{} : Bool}}; +va = {K.and.i(Mv.Fns.valid(gs, Mv.Mod.cn(m)), Mv.Gls.const(rg) && (U32.is_le(U32.from_nat(Rt.Start.pages()), 65536) && Mv.Xps.valid(xs2, List.length(&2, F.Fn, gs))), h12, (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : {Mv.Xps.valid(Mp.Exports(a, r), _) == True{} : Bool}; (+hs = K.lt.pred(1n+r, j, Va.at.lt(ss, 2n+r, Sl.Slot.load{}, h11)); +hr = K.lt.pred(r, j, hs); +xa = Nat.is_lt(U32.to_nat(U32.from_nat(a)), j); +xr = Nat.is_lt(U32.to_nat(U32.from_nat(r)), j); +xs = Nat.is_lt(U32.to_nat(U32.from_nat(1n+r)), j); +xl = Nat.is_lt(U32.to_nat(U32.from_nat(2n+r)), j); K.and.i(xa, xr && (xs && (xl && True{})), export.lt(a, j, Va.at.lt(ss, a, Sl.Slot.alloc{}, h4), h6), K.and.i(xr, xs && (xl && True{}), export.lt(r, j, hr, h6), K.and.i(xs, xl && True{}, export.lt(1n+r, j, hs, h6), K.and.i(xl, True{}, export.lt(2n+r, j, Va.at.lt(ss, 2n+r, Sl.Slot.load{}, h11), h6), {==}))))) : {Mv.Xps.valid(Mp.Exports(a, r), List.length(&2, F.Fn, gs)) == True{} : Bool})) : {Mv.Mod.valid(m) == True{} : Bool}}; K.and.i(M.Mod.ok(m), Mv.Mod.valid(m) && Sc.Secs.fit(M.Mod.secs(m)), ok, K.and.i(Mv.Mod.valid(m), Sc.Secs.fit(M.Mod.secs(m)), va, Si.fit(w, gs, a, r, ns, h8, (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : {N.fits(27n, _) == True{} : Bool}; h6 : {N.fits(27n, List.length(&2, F.Fn, gs)) == True{} : Bool}), h9, h10)))); \{}} : @h13: Va.Fine(gs, Va.Cn(w, gs, a, r, ns)) -> {In.Mod.fine(Mp.Mod(w, gs, a, r, ns)) == True{} : Bool}}(Va.slots(ss, fs, cn, n, ds, w, h3, (h1, (Va.cn.regs(w, gs, a, r, ns), (fu, (ht, h7)))), v1, h7, Va.alloc.fine(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, cx, fu, v3)), Va.run.fine(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, cx, fu, v4)), Va.save.fine(w, gs, a, r, ns, n), Va.load.fine(w, gs, a, r, ns, n), Va.empty.fine(w, gs, a, r, ns, n), hc))); \{}}; \{}} : @v5: Valid(fs, ds) -> {In.Mod.fine(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)) == True{} : Bool}}(v)

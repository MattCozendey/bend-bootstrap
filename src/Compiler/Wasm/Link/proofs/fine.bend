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
import ../../../../Shared/shared.bend as Sd
import ../../shared/proofs/code.bend as Cod
import ../../shared/proofs/valid.bend as Val
import ../../shared/proofs/typed.bend as Typ
import ./low.bend as Low
import ../../../Spirv/Link/proofs/terms.bend as Te

def Bs() -> Data:
  List<&2, Word(8n)>

def fns.len(ss: List<&2, Sl.Slot>, +n: Nu.Nums) -> {List.length(&2, F.Fn, Sl.Slots.fns(ss, n)) == List.length(&2, Sl.Slot, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %fns.len(rest, n) : {1n+List.length(&2, F.Fn, Sl.Slots.fns(rest, n)) == 1n+_ : Nat}
      {==}

# the types of i words, i + 1, and so on
def words.ok(n: Nat, +i: Nat, +x: Nat, +h: K.Yes.of6(n, i, x), +f: K.Yes(N.fits(32n, x))) -> K.Yes(It.Tys.ok(Mp.Types.words(n, i))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(N.fits(32n, i), It.Tys.ok(Mp.Types.words(p, 1n+i)), N.fits.le(32n, i, x, K.le.trans(i, Nat.add(1n+p, i), x, (%K.add.comm(i, 1n+p) : K.Yes(Nat.is_le(i, _)); K.le.add(i, 1n+p) : K.Yes(Nat.is_le(i, Nat.add(1n+p, i)))), h), f),
        words.ok(p, 1n+i, x, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : K.Yes(Nat.is_le(_, x)); h : K.Yes(Nat.is_le(Nat.add(p, 1n+i), x))), f))

def export.lt(+x: Nat, +m: Nat, +h: K.Yes(Nat.is_lt(x, m)), +f: K.Yes(N.fits(27n, m))) -> K.Yes(Nat.is_lt(U32.to_nat(U32.from_nat(x)), m)):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, U321.to.from(x, N.fits.le(32n, x, m, K.lt.weak(x, m, h), N.fits.more(27n, 5n, m, f)))) : K.Yes(Nat.is_lt(_, m))
  h

# The module of a program
# -----------------------

# the program fs is valid, and has the functions that the exports call
def Valid(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  K.P2(K.Yes(Nt.Fun.all_valid(fs, fs, ds)), K.P2(K.Yes(Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n)), K.Yes(Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n))))

# a linked module of a valid program is fine
def fine(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h: Sl.Good(l, fs), v: Valid(fs, ds)) -> K.Yes(In.Mod.fine(Sl.Linked.mod(l))):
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
      %Sl.mod.is(ss, n, w, a, r, ns) : K.Yes(In.Mod.fine(_))
      {\{Tuple: v1 => \{Tuple: v3 => v4 => (+gs = Sl.Slots.fns(ss, n); +cn = Va.Cn(w, gs, a, r, ns); +cx = {Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}} : Ad.Cx}; +ht = Va.types(w, gs, a, r, ns, n, h8); +fu = Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6); +j = List.length(&2, Sl.Slot, ss); +e = fns.len(ss, n); +hc = N.fits.part(5n, 32n, Sd.Name.len(F.Fns.bytes(gs, Nil{})), h9); {\{Tuple: h12 => h22 => (+m = Mp.Mod(w, gs, a, r, ns); +rg = Mp.Regs(Md.Regs.start(Rt.Layout.main())); +xs2 = Mp.Exports(a, r); +ok = {K.and.i(It.Tys.ok(Mp.Types(w)), F.Fns.ok(gs) && (It.Gls.ok(rg) && It.Xps.ok(xs2)), words.ok(w, 0n, Nt.Fun.limit(), (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : K.Yes(Nat.is_le(_, Nt.Fun.limit())); h8 : K.Yes(Nat.is_le(Nat.add(w, 0n), Nt.Fun.limit()))), N.fits.pred(32n, Nt.Fun.limit(), N.fits.pred(32n, 1n+Nt.Fun.limit(), Va.limit.fits()))), K.and.i(F.Fns.ok(gs), It.Gls.ok(rg) && It.Xps.ok(xs2), h22, {==})) : K.Yes(M.Mod.ok(m))}; +va = {K.and.i(Mv.Fns.valid(gs, Mv.Mod.cn(m)), Mv.Gls.const(rg) && (U32.is_le(U32.from_nat(Rt.Start.pages()), 65536) && Mv.Xps.valid(xs2, List.length(&2, F.Fn, gs))), h12, (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : K.Yes(Mv.Xps.valid(Mp.Exports(a, r), _)); (+hs = K.lt.pred(1n+r, j, Va.at.lt(ss, 2n+r, Sl.Slot.load{}, h11)); +hr = K.lt.pred(r, j, hs); +xa = Nat.is_lt(U32.to_nat(U32.from_nat(a)), j); +xr = Nat.is_lt(U32.to_nat(U32.from_nat(r)), j); +xs = Nat.is_lt(U32.to_nat(U32.from_nat(1n+r)), j); +xl = Nat.is_lt(U32.to_nat(U32.from_nat(2n+r)), j); K.and.i(xa, xr && (xs && (xl && True{})), export.lt(a, j, Va.at.lt(ss, a, Sl.Slot.alloc{}, h4), h6), K.and.i(xr, xs && (xl && True{}), export.lt(r, j, hr, h6), K.and.i(xs, xl && True{}, export.lt(1n+r, j, hs, h6), K.and.i(xl, True{}, export.lt(2n+r, j, Va.at.lt(ss, 2n+r, Sl.Slot.load{}, h11), h6), {==}))))) : K.Yes(Mv.Xps.valid(Mp.Exports(a, r), List.length(&2, F.Fn, gs))))) : K.Yes(Mv.Mod.valid(m))}; K.and.i(M.Mod.ok(m), Mv.Mod.valid(m) && Sc.Secs.fit(M.Mod.secs(m)), ok, K.and.i(Mv.Mod.valid(m), Sc.Secs.fit(M.Mod.secs(m)), va, (+n = List.length(&2, F.Fn, gs); +rg = Mp.Regs(Md.Regs.start(Rt.Layout.main())); +c1 = Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{})); +c3 = Sc.List.of(n, It.Nums.bytes(F.Fns.types(gs), Nil{})); +c4 = Sc.Table.bytes(U32.from_nat(n)); +c5 = Sc.Mem.bytes(U32.from_nat(Rt.Start.pages())); +c6 = Sc.List.of(List.length(&2, List<&2, Cod.As>, rg), It.Gls.bytes(rg, Nil{})); +c7 = Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})); +c9 = Sc.Elem.bytes(M.Upto(n, 0n)); +c10 = Sc.List.of(n, F.Fns.bytes(gs, Nil{})); +c0 = F.Sized(M.Name.names(), Mp.Names(ns)); +f0 = {K.and.i(N.fits(32n, Sd.Name.len(c0)), True{}, Si.names.fit(ns, h10), {==}) : K.Yes(Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})))}; +f10 = K.and.i(N.fits(32n, Sd.Name.len(c10)), Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})), Si.code.fit(n, F.Fns.bytes(gs, Nil{}), h9), f0); +f9 = K.and.i(N.fits(32n, Sd.Name.len(c9)), N.fits(32n, Sd.Name.len(c10)) && Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)})), Si.elem.fit(n, (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : K.Yes(N.fits(27n, _)); h6 : K.Yes(N.fits(27n, List.length(&2, F.Fn, gs))))), f10); +t9 = N.fits(32n, Sd.Name.len(c9)) && (N.fits(32n, Sd.Name.len(c10)) && Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)}))); +f7 = K.and.i(N.fits(32n, Sd.Name.len(c7)), t9, Si.exports.fit(a, r), f9); +t7 = N.fits(32n, Sd.Name.len(c7)) && t9; +f6 = K.and.i(N.fits(32n, Sd.Name.len(c6)), t7, Si.regs.fit(), f7); +t6 = N.fits(32n, Sd.Name.len(c6)) && t7; +f5 = K.and.i(N.fits(32n, Sd.Name.len(c5)), t6, {==}, f6); +t5 = N.fits(32n, Sd.Name.len(c5)) && t6; +f4 = K.and.i(N.fits(32n, Sd.Name.len(c4)), t5, Si.table.fit(U32.from_nat(n)), f5); +t4 = N.fits(32n, Sd.Name.len(c4)) && t5; +f3 = K.and.i(N.fits(32n, Sd.Name.len(c3)), t4, Si.funcs.fit(n, F.Fns.types(gs), M.types.len(gs), (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : K.Yes(N.fits(27n, _)); h6 : K.Yes(N.fits(27n, List.length(&2, F.Fn, gs))))), f4); %{{==} : {M.Mod{Mp.Types(w), gs, U32.from_nat(Rt.Start.pages()), Mp.Regs(Md.Regs.start(Rt.Layout.main())), Mp.Exports(a, r), Some{Mp.Names(ns)}} == Mp.Mod(w, gs, a, r, ns) : M.Mod}} : K.Yes(Sc.Secs.fit(M.Mod.secs(_))); %{{==} : {N.fits(32n, Sd.Name.len(Sc.List.of(List.length(&2, It.Ty, Mp.Types(w)), It.Tys.bytes(Mp.Types(w), Nil{})))) && (N.fits(32n, Sd.Name.len(Sc.List.of(List.length(&2, F.Fn, gs), It.Nums.bytes(F.Fns.types(gs), Nil{})))) && (N.fits(32n, Sd.Name.len(Sc.Table.bytes(U32.from_nat(List.length(&2, F.Fn, gs))))) && (N.fits(32n, Sd.Name.len(Sc.Mem.bytes(U32.from_nat(Rt.Start.pages())))) && (N.fits(32n, Sd.Name.len(Sc.List.of(List.length(&2, List<&2, Cod.As>, rg), It.Gls.bytes(rg, Nil{})))) && (N.fits(32n, Sd.Name.len(Sc.List.of(List.length(&2, It.Xp, Mp.Exports(a, r)), It.Xps.bytes(Mp.Exports(a, r), Nil{})))) && (N.fits(32n, Sd.Name.len(Sc.Elem.bytes(M.Upto(List.length(&2, F.Fn, gs), 0n)))) && (N.fits(32n, Sd.Name.len(Sc.List.of(List.length(&2, F.Fn, gs), F.Fns.bytes(gs, Nil{})))) && Sc.Secs.fit(M.names.secs(Some{Mp.Names(ns)}))))))))) == Sc.Secs.fit(M.Mod.secs(M.Mod{Mp.Types(w), gs, U32.from_nat(Rt.Start.pages()), rg, Mp.Exports(a, r), Some{Mp.Names(ns)}})) : Bool}} : K.Yes(_); K.and.i(N.fits(32n, Sd.Name.len(c1)), N.fits(32n, Sd.Name.len(c3)) && t4, Si.types.fit(w, h8), f3))))); \{}} : @h13: Va.Fine(gs, Va.Cn(w, gs, a, r, ns)) -> K.Yes(In.Mod.fine(Mp.Mod(w, gs, a, r, ns)))}(Va.slots(ss, fs, cn, n, ds, w, h3, (h1, (Va.cn.regs(w, gs, a, r, ns), (fu, (ht, h7)))), v1, h7, ((%Equal.sym(Maybe<&2, It.Ty>, Val.Cn.sig(Va.Cn(w, gs, a, r, ns), U32.from_nat(Rt.Rt.alloc())), Some{It.Ty{1n, True{}}}, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, cx, fu, v3)) : {Bool.and(Typ.Ends.one(Typ.Call.typed(_, [True{}], us => Typ.As.typed([Cod.As.op{Cod.Op.wrap{}}], Va.Cn(w, gs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : K.Yes(Mv.Fn.valid(Low.Low.fn(Md.Export.alloc(), n), Va.Cn(w, gs, a, r, ns)))), {==}), ((%Equal.sym(Maybe<&2, It.Ty>, Val.Cn.sig(Va.Cn(w, gs, a, r, ns), U32.from_nat(Rt.Rt.run())), Some{It.Ty{2n, True{}}}, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, cx, fu, v4)) : {Bool.and(Typ.Ends.one(Typ.Call.typed(_, [True{}, True{}], us => Typ.As.typed([Cod.As.op{Cod.Op.wrap{}}], Va.Cn(w, gs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : K.Yes(Mv.Fn.valid(Low.Low.fn(Md.Export.run(), n), Va.Cn(w, gs, a, r, ns)))), {==}), ({==}, {==}), ({==}, {==}), ({==}, {==}), hc))); \{}}; \{}} : @v5: Valid(fs, ds) -> K.Yes(In.Mod.fine(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)))}(v)

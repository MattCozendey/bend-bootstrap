# Link: the module of a valid program is fine
# ===========================================
#
# A module that is linked from a valid program (Sl.Good) fulfils all that the facts about
# Wasm ask of a module (In.Mod.fine): the decoder reads its bytes, and the validator
# accepts it.

import Base
import ../../tuning.bend as Tune
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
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
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

def fns.len(ss: List<&2, Sl.Slot>, +n: Nu.Nums) -> {List.length(&2, F.Fn, Sl.Slots.fns(ss, n)) == List.length(&2, Sl.Slot, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, F.Fn, Sl.Slots.fns(rest, n)), List.length(&2, Sl.Slot, rest), fns.len(rest, n))

# the types of i words, i + 1, and so on
def words.ok(n: Nat, +i: Nat, +x: Nat, +h: {Nat.is_le(Nat.add(n, i), x) == True{} : Bool}, +f: {N.fits(Nms.n32(), x) == True{} : Bool}) -> {It.Tys.ok(Mp.Types.words(n, i)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.and.i(N.fits(Nms.n32(), i), It.Tys.ok(Mp.Types.words(p, 1n+i)), N.fits.le(Nms.n32(), i, x, K.le.trans(i, Nat.add(1n+p, i), x, (%K.add.comm(i, 1n+p) : {Nat.is_le(i, _) == True{} : Bool}; K.le.add(i, 1n+p) : {Nat.is_le(i, Nat.add(1n+p, i)) == True{} : Bool}), h), f),
        words.ok(p, 1n+i, x, (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), K.add.succ(p, i)) : {Nat.is_le(_, x) == True{} : Bool}; h : {Nat.is_le(Nat.add(p, 1n+i), x) == True{} : Bool}), f))

def limit.fits() -> {N.fits(Nms.n32(), Nt.Fun.limit()) == True{} : Bool}:
  N.fits.pred(Nms.n32(), Nt.Fun.limit(), N.fits.pred(Nms.n32(), 1n+Nt.Fun.limit(), Va.limit.fits()))

def types.ok(+w: Nat, +h: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}) -> {It.Tys.ok(Mp.Types(w)) == True{} : Bool}:
  words.ok(w, 0n, Nt.Fun.limit(), (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add.zero(w)) : {Nat.is_le(_, Nt.Fun.limit()) == True{} : Bool}; h : {Nat.is_le(Nat.add(w, 0n), Nt.Fun.limit()) == True{} : Bool}), limit.fits())

def export.lt(+x: Nat, +m: Nat, +h: {Nat.is_lt(x, m) == True{} : Bool}, +f: {N.fits(Nms.n27(), m) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(U32.from_nat(x)), m) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, U321.to.from(x, N.fits.le(Nms.n32(), x, m, K.lt.weak(x, m, h), N.fits.more(Nms.n27(), 5n, m, f)))) : {Nat.is_lt(_, m) == True{} : Bool}
  h

# the exports a, r and the two after r are among the m functions
def exports.valid(+a: Nat, +r: Nat, +m: Nat, +ha: {Nat.is_lt(a, m) == True{} : Bool}, +hl: {Nat.is_lt(2n+r, m) == True{} : Bool}, +f: {N.fits(Nms.n27(), m) == True{} : Bool}) -> {Mv.Xps.valid(Mp.Exports(a, r), m) == True{} : Bool}:
  +hs = K.lt.pred(1n+r, m, hl)
  +hr = K.lt.pred(r, m, hs)
  +xa = Nat.is_lt(U32.to_nat(U32.from_nat(a)), m)
  +xr = Nat.is_lt(U32.to_nat(U32.from_nat(r)), m)
  +xs = Nat.is_lt(U32.to_nat(U32.from_nat(1n+r)), m)
  +xl = Nat.is_lt(U32.to_nat(U32.from_nat(2n+r)), m)
  K.and.i(xa, xr && (xs && (xl && True{})), export.lt(a, m, ha, f), K.and.i(xr, xs && (xl && True{}), export.lt(r, m, hr, f), K.and.i(xs, xl && True{}, export.lt(1n+r, m, hs, f), K.and.i(xl, True{}, export.lt(2n+r, m, hl, f), {==}))))

def fine.of(-m: M.Mod, h: {(M.Mod.ok(m) && (Mv.Mod.valid(m) && Sc.Secs.fit(M.Mod.secs(m)))) == True{} : Bool}) -> {In.Mod.fine(m) == True{} : Bool}:
  h

# the numbers of a module that has the functions of the program fs, all of them fine
def join(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), h: Va.Fine(fs, Va.Cn(w, fs, a, r, ns)), +hw: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}, +hn: {N.fits(Nms.n27(), List.length(&2, F.Fn, fs)) == True{} : Bool},
  +hx: {Mv.Xps.valid(Mp.Exports(a, r), List.length(&2, F.Fn, fs)) == True{} : Bool}, +hc: {N.fits(Nms.n32(), 5n+F.len(F.Fns.bytes(fs, Nil{}))) == True{} : Bool}, +hs: {N.fits(Nms.n32(), 11n+F.len(ns)) == True{} : Bool}) -> {In.Mod.fine(Mp.Mod(w, fs, a, r, ns)) == True{} : Bool}:
  (h1, h2) = h
  +m = Mp.Mod(w, fs, a, r, ns)
  +rg = Mp.Regs(Md.Regs.start(Tune.layout()))
  +xs = Mp.Exports(a, r)
  +ok = {K.and.i(It.Tys.ok(Mp.Types(w)), F.Fns.ok(fs) && (It.Gls.ok(rg) && It.Xps.ok(xs)), types.ok(w, hw), K.and.i(F.Fns.ok(fs), It.Gls.ok(rg) && It.Xps.ok(xs), h2, {==})) : {M.Mod.ok(m) == True{} : Bool}}
  +va = {K.and.i(Mv.Fns.valid(fs, Mv.Mod.cn(m)), Mv.Gls.const(rg) && (U32.is_le(U32.from_nat(Rt.Start.pages(~Tune.layout())), 65536) && Mv.Xps.valid(xs, List.length(&2, F.Fn, fs))), h1, hx) : {Mv.Mod.valid(m) == True{} : Bool}}
  fine.of(m, K.and.i(M.Mod.ok(m), Mv.Mod.valid(m) && Sc.Secs.fit(M.Mod.secs(m)), ok, K.and.i(Mv.Mod.valid(m), Sc.Secs.fit(M.Mod.secs(m)), va, Si.fit(w, fs, a, r, ns, hw, hn, hc, hs))))

# The module of a program
# -----------------------

# the program fs is valid, and has the functions that the exports call
def Valid(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) -> Data:
  K.P2({Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool}, K.P2({Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n) == True{} : Bool}, {Nt.Fun.is_in(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n) == True{} : Bool}))

def made(+ss: List<&2, Sl.Slot>, +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h1: Nu.Made(n), h2: Sl.Placed(fs, ss, n), h3: Sl.From(ss, fs),
  h4: {Sl.At(ss, a) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}, +h6: {N.fits(Nms.n27(), List.length(&2, Sl.Slot, ss)) == True{} : Bool},
  +h7: {Fi.Below(fs, w) == True{} : Bool}, +h8: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}, +h9: {N.fits(Nms.n32(), 5n+F.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))) == True{} : Bool}, +h10: {N.fits(Nms.n32(), 11n+F.len(ns)) == True{} : Bool}, +h11: {Sl.At(ss, 2n+r) == Some{Sl.Slot.load{}} : Maybe<&2, Sl.Slot>},
  v: Valid(fs, ds)) -> {In.Mod.fine(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns)) == True{} : Bool}:
  (v1, v2) = v
  (v3, v4) = v2
  +gs = Sl.Slots.fns(ss, n)
  +cn = Va.Cn(w, gs, a, r, ns)
  +cx = {Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}} : Ad.Cx}
  +ht = Va.types(w, gs, a, r, ns, n, h8)
  +fu = Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6)
  +j = List.length(&2, Sl.Slot, ss)
  +e = fns.len(ss, n)
  +hc = N.fits.part(5n, Nms.n32(), F.len(F.Fns.bytes(gs, Nil{})), h9)
  join(w, gs, a, r, ns, Va.slots(ss, fs, cn, n, ds, w, h3, (h1, (Va.cn.regs(w, gs, a, r, ns), (fu, (ht, h7)))), v1, h7,
      Va.alloc.fine(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.alloc()}, 1n, cx, fu, v3)), Va.run.fine(w, gs, a, r, ns, n, Fi.funs(fs, Nt.Fn.rt{Rt.Rt.run()}, 2n, cx, fu, v4)), Va.save.fine(w, gs, a, r, ns, n), Va.load.fine(w, gs, a, r, ns, n), Va.empty.fine(w, gs, a, r, ns, n), hc), h8,
    (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : {N.fits(Nms.n27(), _) == True{} : Bool}; h6 : {N.fits(Nms.n27(), List.length(&2, F.Fn, gs)) == True{} : Bool}),
    (%Equal.sym(Nat, List.length(&2, F.Fn, gs), j, e) : {Mv.Xps.valid(Mp.Exports(a, r), _) == True{} : Bool}; exports.valid(a, r, j, Va.at.lt(ss, a, Sl.Slot.alloc{}, h4), Va.at.lt(ss, 2n+r, Sl.Slot.load{}, h11), h6) : {Mv.Xps.valid(Mp.Exports(a, r), List.length(&2, F.Fn, gs)) == True{} : Bool}),
    h9, h10)

# a linked module of a valid program is fine
def fine(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, h: Sl.Good(l, fs), v: Valid(fs, ds)) -> {In.Mod.fine(Sl.Linked.mod(l)) == True{} : Bool}:
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (h1, k2) = h
      (h2, k3) = k2
      (h3, k4) = k3
      (h4, k5) = k4
      (h5, k6) = k5
      (h6, k7) = k6
      (h7, k8) = k7
      (h8, k9) = k8
      (h9, k10) = k9
      (h10, h11) = k10
      %Sl.mod.is(ss, n, w, a, r, ns) : {In.Mod.fine(_) == True{} : Bool}
      made(ss, n, w, a, r, ns, fs, ds, h1, h2, h3, h4, h6, h7, h8, h9, h10, h11, v)

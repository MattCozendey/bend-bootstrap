# Link: the world of a linked module
# ==================================
#
# linked: the module of a linked program (Sl.Good) has each function of the program at its
# number, as the simulation asks (Wl.World). Labs: the program uses the labels of its code.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/inst.bend as In
import ../../shared/proofs/funs.bend as Fu
import ./nums.bend as Nu
import ./low.bend as Lo
import ./adds.bend as Ad
import ./rel.bend as Re
import ./fits.bend as Fi
import ./codes.bend as Cd
import ./bodies.bend as Bo
import ./slots.bend as Sl
import ./valid.bend as Va
import ./fine.bend as Fn
import ./world.bend as Wl
import ./host.bend as Ho
import ./subset.bend as Su
import ./arity.bend as Ar
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as Su1
import ../../shared/proofs/module.bend as Mod
import ../../../../Wasm/shared/exec.bend as Exe
import ../../../../Wasm/shared/shared/syntax.bend as Syn
import ../../shared/proofs/valid.bend as Val
import ../../shared/proofs/table.bend as Tab
import ../../shared/proofs/memstep.bend as Mem
import ../../../../Shared/proofs/half.bend as Hal
import ../../../../Shared/proofs/numop.bend as Num

def Bs() -> Data:
  List<&2, Word(8n)>

def Labs(gs: List<&2, Nt.Fun>, +n: Nu.Nums) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{_, _, c}, rest}:
      K.P2(Wl.Ins.labs(c, n), Labs(rest, n))

# Numbers
# -------

def cut.bits(w: Word(27n)) -> {Fx.Cut(U32{Sd.Word.pad(27n, 5n, w)}) == U32{Sd.Word.pad(27n, 5n, w)} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Functions
# ---------

# 32 bits hold the size of each function
def size(ss: Ho.Ss(), i: Nat, +s: Sl.Slot, +n: Nu.Nums, +e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}, +h: K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))))) -> K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(s), n), Nil{})))):
  match ss i:
    case Nil{} _:
      K.none.some(Sl.Slot, K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(s), n), ss)))), s, e)
    case Con{+t, +rest} 0n:
      +f = Lo.Low.fn(Sl.Slot.body(t), n)
      +fs = Sl.Slots.fns(rest, n)
      %K.some.inj(Sl.Slot, t, s, e) : K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(Lo.Low.fn(Sl.Slot.body(_), n), Nil{}))))
      K.p2.fst(K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(f, Nil{})))), K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(fs, Nil{})))), Va.size.one(f, fs, h))
    case Con{+t, +rest} 1n+j:
      +f = Lo.Low.fn(Sl.Slot.body(t), n)
      +fs = Sl.Slots.fns(rest, n)
      size(rest, j, s, n, e, Va.snd.Yes(f, fs, h))

# what each part of Good gives: the program is fs, and all its functions are in the module
def Of(+fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs()) -> Data:
  K.P2(K.Yes(N.fits(27n, List.length(&2, Sl.Slot, ss))), K.P2(K.Yes(Fi.Below(fs, w)), K.P2(K.Yes(Nat.is_le(w, Nt.Fun.limit())),
    K.P2(K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{})))), Bo.Here(Va.Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, fs, w)))))

# all of them
def world(gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +ss: Ho.Ss(), +n: Nu.Nums, +w: Nat, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(64n), +bits: List<&2, Bool>, +h: Of(fs, ds, ss, n, w, a, r, ns), hp: Sl.Placed(gs, ss, n),
  +hv: K.Yes(Nt.Fun.all_valid(gs, fs, ds)), +hb: K.Yes(Fi.Below(gs, w)), lb: Labs(gs, n)) -> Wl.World(gs, In.Fx(Sl.Mod.fns(w, ss, n, a, r, ns), lim, bits), In.Out(Sl.Mod.fns(w, ss, n, a, r, ns), bits), n, fs, ds):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{+f, +k, +c}, +rest}:
      (+p1, p2) = hp
      (l1, l2) = lb
      +t3 = K.and.l(Nat.is_lt(k, w), Fi.Below(rest, w), hb)
      +t1 = Em.Type.words(k)
      +x = Nat.is_lt(k, Nt.Fun.limit())
      +y = Nt.Ins.is_valid(c, k, fs, ds, Nt.Fn.depth(f, ds))
      +z = Nt.Fun.all_valid(rest, fs, ds)
      +xy = K.and.l(x && y, z, hv)
      ({\{Tuple: +h1 => \{Tuple: h2 => \{Tuple: h3 => \{Tuple: h4 => h5 => (+i = Sl.Num(n, f); -t4 = List.get(&2, F.Fn, Sl.Slots.fns(ss, n), i); +d = {Nt.Fun{f, k, c} : Nt.Fun}; +s = {Sl.Slot.fun{d} : Sl.Slot}; +gs2 = Sl.Slots.fns(ss, n); +m = Mp.Mod(w, gs2, a, r, ns); +cn = Va.Cn(w, gs2, a, r, ns); +j = List.length(&2, Sl.Slot, ss); +lt = {Va.at.lt(ss, i, s, p1) : K.Yes(Nat.is_lt(i, j))}; +fi = {Su.number.fits(ss, i, s, h1, p1) : K.Yes(N.fits(32n, i))}; +ht = {Va.types(w, gs2, a, r, ns, n, h3) : Fi.Types(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w)}; +fw = {K.p2.snd({Fi.Cn.ts(cn) == Mp.Types(w) : List<&2, It.Ty>}, K.Yes(N.fits(32n, 2n+w)), ht) : K.Yes(N.fits(32n, 2n+w))}; ((Fu.func(m, lim, bits, i, F.Fn{t1, Wl.Body.ls(Em.Fun.put(d)), Wl.Code(d, n)}, fi, (+d2 = {Nt.Fun{f, k, c} : Nt.Fun}; +b = Em.Fun.put(d2); %Va.put.type(f, k, c) : {t4 == Some{F.Fn{_, Wl.Body.ls(b), Wl.Code(d2, n)}} : Maybe<&2, F.Fn>}; %{\{Em.Body: _ => _ => _ => {==}; \{}} : @b2: Em.Body -> {Lo.Low.fn(b2, n) == F.Fn{Va.Body.t(b2), Wl.Body.ls(b2), Lo.Low.code(Bo.Body.xs(b2), n)} : F.Fn}}(b) : {t4 == Some{_} : Maybe<&2, F.Fn>}; Ho.fns.at(ss, i, n, Sl.Slot.fun{d2}, p1))), {\{Mod.Mod: +ts => _ => _ => _ => _ => _ => h2 => (-t2 = Exe.Wasm.at(Syn.Wasm.Functype, It.Tys.types(ts), t1); (%h2 : {t2 == Val.Type.of(_) : Maybe<&2, Syn.Wasm.Functype>}; %Val.types.at(ts, t1) : {t2 == _ : Maybe<&2, Syn.Wasm.Functype>}; Fu.at.same(Syn.Wasm.Functype, It.Tys.types(ts), t1))); \{}} : @m2: Mod.Mod -> @+h2: Fu.Types(m2, t1, It.Ty{k, True{}}) -> {Exe.Wasm.at(Syn.Wasm.Functype, Exe.Wasm.Fixed.types(In.Fx(m2, lim, bits)), t1) == Some{It.Ty.type(It.Ty{k, True{}})} : Maybe<&2, Syn.Wasm.Functype>}}(m, Fi.type.at(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w, k, ht, t3))), ((Tab.entry(In.Mod.count(m), i, Su.count(w, ss, n, a, r, ns, h1), (%Equal.sym(Nat, List.length(&2, F.Fn, gs2), j, Fn.fns.len(ss, n)) : K.Yes(Nat.is_lt(i, _)); lt : K.Yes(Nat.is_lt(i, In.Mod.count(m))))), {\{Nt.Fn.def: s2 => k2 => u => h6 => (+x2 = Nu.Fun(n, s2, k2, u); (%Equal.sym(U32, U32.from_nat(U32.to_nat(x2)), x2, U321.back(x2)) : {Fx.Cut(x2) == _ : U32}; (+i2 = U32.to_nat(x2); %U321.back(x2) : {Fx.Cut(_) == _ : U32}; %Equal.sym(U32, U32.from_nat(i2), U32{N.from(32n, i2)}, N.u32.from(i2)) : {Fx.Cut(_) == _ : U32}; %N.pad(i2, 27n, 5n, h6) : {Fx.Cut(U32{_}) == U32{_} : U32}; cut.bits(N.from(27n, i2))))); \{Nt.Fn.rt: _ => h6 => {==}; \{}}} : @f2: Nt.Fn -> @+h6: K.Yes(N.fits(27n, Sl.Num(n, f2))) -> {Re.Lw(n, Nt.Wd.fun{f2}) == U32.from_nat(Sl.Num(n, f2)) : U32}}(f, N.fits.le(27n, i, j, K.lt.weak(i, j, lt), h1))), (Ar.kinds(fs, w, gs2, a, r, ns, lim, bits, k, fw, t3, h2), (K.and.r(x, y, xy), (Su1.fits.sum(Cd.Ins.binds(c), 2n+k, 31n, Bo.few(f, c, k, cn, n, fs, ds, Nt.Fn.depth(f, ds), w, h5, K.and.r(x, y, xy), size(ss, i, s, n, p1, h4)), Bo.words.fit(k, K.and.l(x, y, xy))), l1)))))); \{}}; \{}}; \{}}; \{}} : @h7: Of(fs, ds, ss, n, w, a, r, ns) -> Wl.Here(Nt.Fun{f, k, c}, In.Fx(Sl.Mod.fns(w, ss, n, a, r, ns), lim, bits), In.Out(Sl.Mod.fns(w, ss, n, a, r, ns), bits), n, fs, ds)}(h),
        world(rest, fs, ds, ss, n, w, a, r, ns, lim, bits, h, p2, K.and.r(x && y, z, hv), K.and.r(Nat.is_lt(k, w), Fi.Below(rest, w), hb), l2))

# A linked program
# ----------------

def Nums(l: Sl.Linked) -> Nu.Nums:
  match l:
    case Sl.Linked{_, n, _, _, _, _}:
      n

def linked(l: Sl.Linked, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, -lim: Word(64n), +bits: List<&2, Bool>, h: Sl.Good(l, fs), v: Fn.Valid(fs, ds), lb: Labs(fs, Nums(l))) -> Wl.World(fs, In.Fx(Sl.Linked.mod(l), lim, bits), In.Out(Sl.Linked.mod(l), bits), Nums(l), fs, ds):
  match l:
    case Sl.Linked{+ss, +n, +w, +a, +r, +ns}:
      (h1, k2) = h
      (+h2, k3) = k2
      (_, k4) = k3
      (_, k5) = k4
      (_, k6) = k5
      (+h6, k7) = k6
      (+h7, k8) = k7
      (+h8, k9) = k8
      (h9, _) = k9
      (v1, _) = v
      +gs = Sl.Slots.fns(ss, n)
      +cn = Va.Cn(w, gs, a, r, ns)
      +ht = {Va.types(w, gs, a, r, ns, n, h8) : Fi.Types(Ad.Cx{cn, n, Ad.Lim.none{}, Nil{}}, w)}
      +o = {(h6, (h7, (h8, (N.fits.part(5n, 32n, Sd.Name.len(F.Fns.bytes(gs, Nil{})), h9), (h1, (Va.cn.regs(w, gs, a, r, ns), (Va.placed(fs, w, ss, a, r, ns, n, ht, h2, h7, h6), (ht, h7)))))))) : Of(fs, ds, ss, n, w, a, r, ns)}
      world(fs, fs, ds, ss, n, w, a, r, ns, lim, bits, o, h2, v1, h7, lb)

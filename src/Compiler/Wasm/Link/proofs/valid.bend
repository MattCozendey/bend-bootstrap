# Link: the module of a valid program is valid
# ============================================
#
# funs: each function of a linked module (Sl.Good) is valid when the program is.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/valid.bend as Vd
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/head.bend as Nh
import ../../../Runtime/impl.bend as Rt
import ../../Emit/impl.bend as Em
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/index.bend as I
import ../../shared/proofs/fixed.bend as Fx
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/valid.bend as V
import ../../shared/proofs/typed.bend as T
import ../../shared/proofs/modvalid.bend as Mv
import ./nums.bend as Nu
import ./low.bend as Lo
import ./object.bend as Oj
import ./adds.bend as Ad
import ./exprs.bend as Ex
import ./fits.bend as Fi
import ./bodies.bend as Bo
import ./slots.bend as Sl
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou

def Ss() -> Data:
  List<&2, Sl.Slot>

def Bs() -> Data:
  List<&2, Word(8n)>

# What the validator knows
# ------------------------

def Cn(w: Nat, fs: List<&2, F.Fn>, a: Nat, r: Nat, ns: Bs()) -> V.Cn:
  Mv.Mod.cn(Mp.Mod(w, fs, a, r, ns))

def cn.regs(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs()) -> {Ex.Cn.regs(Cn(w, fs, a, r, ns)) == 8n : Nat}:
  {==}

# Types of functions
# ------------------

def Body.t(b: Em.Body) -> U32:
  match b:
    case Em.Body{t, _, _}:
      t

def low.type(b: Em.Body, -n: Nu.Nums) -> {F.Fn.type(Lo.Low.fn(b, n)) == Body.t(b) : U32}:
  match b:
    case Em.Body{_, _, _}:
      {==}

# the type of a function of m words
def put.type(+f: Nt.Fn, +m: Nat, +c: Nt.Ins) -> {Body.t(Em.Fun.put(Nt.Fun{f, m, c})) == Em.Type.words(m) : U32}:
  %Bo.shape(f, m, c) : {Body.t(Em.Fun.put(Nt.Fun{f, m, c})) == Body.t(_) : U32}
  {==}

def get.type(ss: Ss(), i: Nat, +n: Nu.Nums, +s: Sl.Slot, e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), i) == Some{Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {List.get(&2, U32, ss, j) == Some{Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}, s, e)
    case Con{+t, _} 0n:
      %K.some.inj(Sl.Slot, t, s, e) : {Some{F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), n))} == Some{Body.t(Sl.Slot.body(_))} : Maybe<&2, U32>}
      %low.type(Sl.Slot.body(t), n) : {Some{F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), n))} == Some{_} : Maybe<&2, U32>}
      {==}
    case Con{_, rest} 1n+j:
      get.type(rest, j, n, s, e)

def at.lt(ss: Ss(), i: Nat, +s: Sl.Slot, e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> K.Yes(Nat.is_lt(i, List.length(&2, Sl.Slot, ss))):
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, K.Yes(Nat.is_lt(j, 0n)), s, e)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      at.lt(rest, j, s, e)

# Functions of the program
# ------------------------

def small.bits(w: Word(27n)) -> K.Yes(Fx.small(U32{Sd.Word.pad(27n, 5n, w)})):
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def limit.fits() -> K.Yes(N.fits(32n, 2n+Nt.Fun.limit())):
  %{{==} : {Nat.add(16n, 16n) == 32n : Nat}} : K.Yes(N.fits(_, 2n+Nt.Fun.limit()))
  Nh.limit.fits.at(16n)

# the types of a module, as a code sees them
def types(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: K.Yes(Nat.is_le(w, Nt.Fun.limit()))) -> Fi.Types(Ad.Cx{Cn(w, fs, a, r, ns), n, Ad.Lim.none{}, Nil{}}, w):
  ({==}, N.fits.le(32n, 2n+w, 2n+Nt.Fun.limit(), K.le.both(1n+w, 1n+Nt.Fun.limit(), K.le.both(w, Nt.Fun.limit(), h)), limit.fits()))

# x is the number of a function of m words
def sig(+w: Nat, +ss: Ss(), +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, +x: U32, +f: Nt.Fn, +m: Nat, +c: Nt.Ins, ht: Fi.Types(Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}, w),
  +hm: K.Yes(Nat.is_lt(m, w)), +e: {Sl.At(ss, U32.to_nat(x)) == Some{Sl.Slot.fun{Nt.Fun{f, m, c}}} : Maybe<&2, Sl.Slot>}) ->
  {V.Cn.sig(Cn(w, Sl.Slots.fns(ss, n), a, r, ns), x) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}:
  -t1 = Em.Type.words(m)
  +fs = Sl.Slots.fns(ss, n)
  +ts = F.Fns.types(fs)
  -t3 = Vd.Wasm.at(U32, ts, U32.from_nat(U32.to_nat(x)))
  -t2 = Vd.Wasm.at(U32, ts, x)
  %Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), x), V.Sig.of(Mp.Types(w), t2), {==}) : {_ == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}
  +d = {Nt.Fun{f, m, c} : Nt.Fun}
  +q = {(%U321.back(x) : {Vd.Wasm.at(U32, ts, _) == Some{t1} : Maybe<&2, U32>};
    %put.type(f, m, c) : {t3 == Some{_} : Maybe<&2, U32>}
    %get.type(ss, U32.to_nat(x), n, Sl.Slot.fun{d}, e) : {t3 == _ : Maybe<&2, U32>}
    I.vat(U32, ts, U32.to_nat(x), Dou.fits.u32(x))
      : {t2 == Some{t1} : Maybe<&2, U32>}) : {t2 == Some{t1} : Maybe<&2, U32>}}
  %Equal.sym(Maybe<&2, U32>, t2, Some{t1}, q) : {V.Sig.of(Mp.Types(w), _) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}
  %Fi.type.at(Ad.Cx{Cn(w, fs, a, r, ns), n, Ad.Lim.none{}, Nil{}}, w, m, ht, hm) : {Vd.Wasm.at(It.Ty, Mp.Types(w), t1) == _ : Maybe<&2, It.Ty>}
  Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(Cn(w, fs, a, r, ns), t1), Vd.Wasm.at(It.Ty, Mp.Types(w), t1), {==})

# the code of a function finds each one of the program
def placed(fs: List<&2, Nt.Fun>, +w: Nat, +ss: Ss(), +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, +ht: Fi.Types(Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}, w),
  h: Sl.Placed(fs, ss, n), +b: K.Yes(Fi.Below(fs, w)), +l: K.Yes(N.fits(27n, List.length(&2, Sl.Slot, ss)))) -> Fi.Funs(fs, Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +u}, +m, +c}, +rest}:
      (+h1, h2) = h
      +x = Nu.Fun(n, s, k, u)
      +g = {Nt.Fn.def{s, k, u} : Nt.Fn}
      ((sig(w, ss, a, r, ns, n, x, g, m, c, ht, K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), b), h1), (+i = U32.to_nat(x); %U321.back(x) : K.Yes(Fx.small(_)); %Equal.sym(U32, U32.from_nat(i), U32{N.from(32n, i)}, N.u32.from(i)) : K.Yes(Fx.small(_)); %N.pad(i, 27n, 5n, N.fits.le(27n, i, List.length(&2, Sl.Slot, ss), K.lt.weak(i, List.length(&2, Sl.Slot, ss), at.lt(ss, U32.to_nat(x), Sl.Slot.fun{Nt.Fun{g, m, c}}, h1)), l)) : K.Yes(Fx.small(U32{_})); small.bits(N.from(27n, i)))),
        placed(rest, w, ss, a, r, ns, n, ht, h2, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), b), l))
    case Con{Nt.Fun{Nt.Fn.rt{+u}, +m, +c}, +rest}:
      (+h1, h2) = h
      +g = {Nt.Fn.rt{u} : Nt.Fn}
      +t1: Sl.Slot = Sl.Slot.fun{Nt.Fun{g, m, c}}
      +j = List.length(&2, Sl.Slot, ss)
      +fu = N.fits.more(27n, 5n, u, N.fits.le(27n, u, j, K.lt.weak(u, j, at.lt(ss, u, t1, h1)), l))
      (sig(w, ss, a, r, ns, n, U32.from_nat(u), g, m, c, ht, K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), b),
          (%Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, U321.to.from(u, fu)) : {Sl.At(ss, _) == Some{t1} : Maybe<&2, Sl.Slot>}; h1 : {Sl.At(ss, U32.to_nat(U32.from_nat(u))) == Some{t1} : Maybe<&2, Sl.Slot>})),
        placed(rest, w, ss, a, r, ns, n, ht, h2, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), b), l))

# All functions
# -------------

def all.at(gs: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Nat, e: {List.get(&2, Nt.Fun, gs, i) == Some{d} : Maybe<&2, Nt.Fun>}, +h: K.Yes(Nt.Fun.all_valid(gs, fs, ds)), +b: K.Yes(Fi.Below(gs, w))) ->
  K.P2(K.Yes(Nt.Fun.all_valid([d], fs, ds)), K.Yes(Fi.Below([d], w))):
  match gs i:
    case Nil{} +j:
      K.none.some(Nt.Fun, K.P2(K.Yes(Nt.Fun.all_valid([d], fs, ds)), K.Yes(Fi.Below([d], w))), d, e)
    case Con{Nt.Fun{+f, +n, +c}, +rest} 0n:
      +g = {Nt.Fun{f, n, c} : Nt.Fun}
      +v = Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
      %K.some.inj(Nt.Fun, g, d, e) : K.P2(K.Yes(Nt.Fun.all_valid([_], fs, ds)), K.Yes(Fi.Below([_], w)))
      +no = Nt.Fun.all_valid(Nil{}, fs, ds)
      +h2 = {(%Nh.all.con(f, n, c, rest, fs, ds) : K.Yes(_); h) : K.Yes(v && Nt.Fun.all_valid(rest, fs, ds))}
      ((%Equal.sym(Bool, Nt.Fun.all_valid([g], fs, ds), v && no, Nh.all.con(f, n, c, Nil{}, fs, ds)) : K.Yes(_); K.and.i(v, no, K.and.l(v, Nt.Fun.all_valid(rest, fs, ds), h2), {==})), K.and.i(Nat.is_lt(n, w), True{}, K.and.l(Nat.is_lt(n, w), Fi.Below(rest, w), b), {==}))
    case Con{Nt.Fun{+f, +n, +c}, +rest} 1n+j:
      all.at(rest, j, d, fs, ds, w, e, K.and.r(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), (%Nh.all.con(f, n, c, rest, fs, ds) : K.Yes(_); h)), K.and.r(Nat.is_lt(n, w), Fi.Below(rest, w), b))

# what one function takes of the bytes of all
def size.one(+f: F.Fn, +rest: List<&2, F.Fn>, +h: K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(Con{f, rest}, Nil{}))))) ->
  K.P2(K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(f, Nil{})))), K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(rest, Nil{}))))):
  +b = F.Fn.body(f, Nil{})
  +m = F.Fns.bytes(rest, Nil{})
  +e = F.fn.sized(f, m)
  +g = {(%e : K.Yes(N.fits(32n, Sd.Name.len(_))); h : K.Yes(N.fits(32n, Sd.Name.len(F.Sized(b, m))))) : K.Yes(N.fits(32n, Sd.Name.len(F.Sized(b, m))))}
  (N.fits.le(32n, Sd.Name.len(b), Sd.Name.len(F.Sized(b, m)), F.sized.le(b, m), g), N.fits.le(32n, Sd.Name.len(m), Sd.Name.len(F.Sized(b, m)), F.sized.le.r(b, m), g))

def snd.Yes(f: F.Fn, fs: List<&2, F.Fn>, h: K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(Con{f, fs}, Nil{}))))) ->  K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(fs, Nil{})))):
  K.p2.snd(K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(f, Nil{})))), K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(fs, Nil{})))), size.one(f, fs, h))


# all functions of a list are fine
def Fine(fs: List<&2, F.Fn>, +cn: V.Cn) -> Data:
  K.P2(K.Yes(Mv.Fns.valid(fs, cn)), K.Yes(F.Fns.ok(fs)))

def fine.con(+f: F.Fn, +rest: List<&2, F.Fn>, +cn: V.Cn, h: Bo.Fine(f, cn), g: Fine(rest, cn)) -> Fine(Con{f, rest}, cn):
  (h1, h2) = h
  (g1, g2) = g
  (K.and.i(Mv.Fn.valid(f, cn), Mv.Fns.valid(rest, cn), h1, g1), K.and.i(F.Fn.ok(f), F.Fns.ok(rest), h2, g2))

def slots(ss: Ss(), +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat, hf: Sl.From(ss, fs), +hh: Bo.Here(cn, n, fs, w), +hv: K.Yes(Nt.Fun.all_valid(fs, fs, ds)), +hb: K.Yes(Fi.Below(fs, w)),
  +ha: Bo.Fine(Lo.Low.fn(Md.Export.alloc(), n), cn), +hr: Bo.Fine(Lo.Low.fn(Md.Export.run(), n), cn), +hs: Bo.Fine(Lo.Low.fn(Md.Export.save(), n), cn), +hl: Bo.Fine(Lo.Low.fn(Md.Export.load(), n), cn), +he: Bo.Fine(Lo.Low.fn(Oj.Filler(), n), cn),
  +s: K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))))) -> Fine(Sl.Slots.fns(ss, n), cn):
  match ss:
    case Nil{}:
      ({==}, {==})
    case Con{Sl.Slot.fun{+d}, +rest}:
      (h1, h2) = hf
      +t3 = Lo.Low.fn(Em.Fun.put(d), n)
      +f = t3
      -t2 = K.Yes(N.fits(32n, Sd.Name.len(F.Fn.body(f, Nil{}))))
      +fs2 = Sl.Slots.fns(rest, n)
      -t1 = K.Yes(N.fits(32n, Sd.Name.len(F.Fns.bytes(fs2, Nil{}))))
      +z = size.one(f, fs2, s)
      fine.con(f, fs2, cn, {\{Tuple: i => e => {\{Tuple: h12 => h22 => Bo.fun(d, cn, n, fs, ds, w, hh, h12, h22, K.p2.fst(t2, t1, z)); \{}} : @h3: K.P2(K.Yes(Nt.Fun.all_valid([d], fs, ds)), K.Yes(Fi.Below([d], w))) -> Bo.Fine(t3, cn)}(all.at(fs, i, d, fs, ds, w, e, hv, hb)); \{}} : @hi2: Sl.In(d, fs) -> Bo.Fine(t3, cn)}(h1),
        slots(rest, fs, cn, n, ds, w, h2, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd(t2, t1, z)))
    case Con{Sl.Slot.alloc{}, +rest}:
      +f = Lo.Low.fn(Md.Export.alloc(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, ha, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, snd.Yes(f, fs2, s)))
    case Con{Sl.Slot.run{}, +rest}:
      +f = Lo.Low.fn(Md.Export.run(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hr, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, snd.Yes(f, fs2, s)))
    case Con{Sl.Slot.save{}, +rest}:
      +f = Lo.Low.fn(Md.Export.save(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hs, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, snd.Yes(f, fs2, s)))
    case Con{Sl.Slot.load{}, +rest}:
      +f = Lo.Low.fn(Md.Export.load(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hl, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, snd.Yes(f, fs2, s)))
    case Con{Sl.Slot.empty{}, +rest}:
      +f = Lo.Low.fn(Oj.Filler(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, he, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, snd.Yes(f, fs2, s)))

def empty.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Oj.Filler(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

def load.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Md.Export.load(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

# the code of save and load names no function
def save.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Md.Export.save(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

def run.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: {V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.run())) == Some{It.Ty{2n, True{}}} : Maybe<&2, It.Ty>}) -> Bo.Fine(Lo.Low.fn(Md.Export.run(), n), Cn(w, fs, a, r, ns)):
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.run())), Some{It.Ty{2n, True{}}}, h) :
      {Bool.and(T.Ends.one(T.Call.typed(_, [True{}, True{}], us => T.As.typed([C.As.op{C.Op.wrap{}}], Cn(w, fs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : {Mv.Fn.valid(Lo.Low.fn(Md.Export.run(), n), Cn(w, fs, a, r, ns)) == True{} : Bool}), {==})

# the code of alloc and run
def alloc.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: {V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.alloc())) == Some{It.Ty{1n, True{}}} : Maybe<&2, It.Ty>}) -> Bo.Fine(Lo.Low.fn(Md.Export.alloc(), n), Cn(w, fs, a, r, ns)):
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.alloc())), Some{It.Ty{1n, True{}}}, h) :
      {Bool.and(T.Ends.one(T.Call.typed(_, [True{}], us => T.As.typed([C.As.op{C.Op.wrap{}}], Cn(w, fs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : {Mv.Fn.valid(Lo.Low.fn(Md.Export.alloc(), n), Cn(w, fs, a, r, ns)) == True{} : Bool}), {==})

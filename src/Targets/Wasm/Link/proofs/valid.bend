# Link: the module of a valid program is valid
# ============================================
#
# funs: each function of a linked module (Sl.Good) is valid when the program is.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../Model/shared/valid.bend as Vd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Runtime/impl.bend as Rt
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
import ../../../../Shared/proofs/nums.bend as Nms

def Ss() -> Data:
  List<&2, Sl.Slot>

def Bs() -> Data:
  List<&2, Word(8n)>

# What the validator knows
# ------------------------

def Cn(w: Nat, fs: List<&2, F.Fn>, a: Nat, r: Nat, ns: Bs()) -> V.Cn:
  Mv.Mod.cn(Mp.Mod(w, fs, a, r, ns))

def cn.sig(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +x: U32) -> {V.Cn.sig(Cn(w, fs, a, r, ns), x) == V.Sig.of(Mp.Types(w), Vd.Wasm.at(U32, F.Fns.types(fs), x)) : Maybe<&2, It.Ty>}:
  {==}

def cn.type(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +x: U32) -> {V.Cn.type(Cn(w, fs, a, r, ns), x) == Vd.Wasm.at(It.Ty, Mp.Types(w), x) : Maybe<&2, It.Ty>}:
  {==}

def cn.ts(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs()) -> {Fi.Cn.ts(Cn(w, fs, a, r, ns)) == Mp.Types(w) : List<&2, It.Ty>}:
  {==}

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
  Equal.cong(Em.Body, U32, b => Body.t(b), Em.Fun.put(Nt.Fun{f, m, c}), Bo.Shape(Bo.IsLoop(f, m, c), Em.Ins.seen(c, U32.from_nat(m), Em.Seen{0, False{}}), f, m, U32.from_nat(m), c), Bo.shape(f, m, c))

def get.type(ss: Ss(), i: Nat, +n: Nu.Nums, +s: Sl.Slot, e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {List.get(&2, U32, F.Fns.types(Sl.Slots.fns(ss, n)), i) == Some{Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {List.get(&2, U32, Nil{}, j) == Some{Body.t(Sl.Slot.body(s))} : Maybe<&2, U32>}, s, e)
    case Con{+t, _} 0n:
      %K.some.inj(Sl.Slot, t, s, e) : {Some{F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), n))} == Some{Body.t(Sl.Slot.body(_))} : Maybe<&2, U32>}
      Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), n)), Body.t(Sl.Slot.body(t)), low.type(Sl.Slot.body(t), n))
    case Con{_, rest} 1n+j:
      get.type(rest, j, n, s, e)

def at.lt(ss: Ss(), i: Nat, +s: Sl.Slot, e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {Nat.is_lt(i, List.length(&2, Sl.Slot, ss)) == True{} : Bool}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {Nat.is_lt(j, 0n) == True{} : Bool}, s, e)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      at.lt(rest, j, s, e)

# Functions of the program
# ------------------------

def small.bits(w: Word(Nms.n27())) -> {Fx.small(U32{Sd.Word.pad(Nms.n27(), 5n, w)}) == True{} : Bool}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# a number below 2^27
def small(+x: U32, +m: Nat, h: {Nat.is_lt(U32.to_nat(x), m) == True{} : Bool}, f: {N.fits(Nms.n27(), m) == True{} : Bool}) -> {Fx.small(x) == True{} : Bool}:
  +i = U32.to_nat(x)
  %U321.back(x) : {Fx.small(_) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(i), U32{N.from(Nms.n32(), i)}, N.u32.from(i)) : {Fx.small(_) == True{} : Bool}
  %N.pad(i, Nms.n27(), 5n, N.fits.le(Nms.n27(), i, m, K.lt.weak(i, m, h), f)) : {Fx.small(U32{_}) == True{} : Bool}
  small.bits(N.from(Nms.n27(), i))

def limit.fits() -> {N.fits(Nms.n32(), 2n+Nt.Fun.limit()) == True{} : Bool}:
  %{{==} : {Nat.add(Nms.n16(), Nms.n16()) == Nms.n32() : Nat}} : {N.fits(_, 2n+Nt.Fun.limit()) == True{} : Bool}
  Nh.limit.fits.at(Nms.n16())

# the types of a module, as a code sees them
def types(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: {Nat.is_le(w, Nt.Fun.limit()) == True{} : Bool}) -> Fi.Types(Ad.Cx{Cn(w, fs, a, r, ns), n, Ad.Lim.none{}, Nil{}}, w):
  (cn.ts(w, fs, a, r, ns), N.fits.le(Nms.n32(), 2n+w, 2n+Nt.Fun.limit(), K.le.both(1n+w, 1n+Nt.Fun.limit(), K.le.both(w, Nt.Fun.limit(), h)), limit.fits()))

# x is the number of a function of m words
def sig(+w: Nat, +ss: Ss(), +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, +x: U32, +f: Nt.Fn, +m: Nat, +c: Nt.Ins, ht: Fi.Types(Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}, w),
  +hm: {Nat.is_lt(m, w) == True{} : Bool}, +e: {Sl.At(ss, U32.to_nat(x)) == Some{Sl.Slot.fun{Nt.Fun{f, m, c}}} : Maybe<&2, Sl.Slot>}) ->
  {V.Cn.sig(Cn(w, Sl.Slots.fns(ss, n), a, r, ns), x) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}:
  +fs = Sl.Slots.fns(ss, n)
  +ts = F.Fns.types(fs)
  %Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), x), V.Sig.of(Mp.Types(w), Vd.Wasm.at(U32, ts, x)), cn.sig(w, fs, a, r, ns, x)) : {_ == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}
  +d = {Nt.Fun{f, m, c} : Nt.Fun}
  +q = {(%U321.back(x) : {Vd.Wasm.at(U32, ts, _) == Some{Em.Type.words(m)} : Maybe<&2, U32>};
    Equal.trans(Maybe<&2, U32>, Vd.Wasm.at(U32, ts, U32.from_nat(U32.to_nat(x))), List.get(&2, U32, ts, U32.to_nat(x)), Some{Em.Type.words(m)}, I.vat(U32, ts, U32.to_nat(x), Dou.fits.u32(x)),
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, ts, U32.to_nat(x)), Some{Body.t(Em.Fun.put(d))}, Some{Em.Type.words(m)}, get.type(ss, U32.to_nat(x), n, Sl.Slot.fun{d}, e), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Body.t(Em.Fun.put(d)), Em.Type.words(m), put.type(f, m, c))))
      : {Vd.Wasm.at(U32, ts, x) == Some{Em.Type.words(m)} : Maybe<&2, U32>}) : {Vd.Wasm.at(U32, ts, x) == Some{Em.Type.words(m)} : Maybe<&2, U32>}}
  %Equal.sym(Maybe<&2, U32>, Vd.Wasm.at(U32, ts, x), Some{Em.Type.words(m)}, q) : {V.Sig.of(Mp.Types(w), _) == Some{It.Ty{m, True{}}} : Maybe<&2, It.Ty>}
  Equal.trans(Maybe<&2, It.Ty>, Vd.Wasm.at(It.Ty, Mp.Types(w), Em.Type.words(m)), V.Cn.type(Cn(w, fs, a, r, ns), Em.Type.words(m)), Some{It.Ty{m, True{}}},
    Equal.sym(Maybe<&2, It.Ty>, V.Cn.type(Cn(w, fs, a, r, ns), Em.Type.words(m)), Vd.Wasm.at(It.Ty, Mp.Types(w), Em.Type.words(m)), cn.type(w, fs, a, r, ns, Em.Type.words(m))), Fi.type.at(Ad.Cx{Cn(w, fs, a, r, ns), n, Ad.Lim.none{}, Nil{}}, w, m, ht, hm))

# the code of a function finds each one of the program
def placed(fs: List<&2, Nt.Fun>, +w: Nat, +ss: Ss(), +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, +ht: Fi.Types(Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}, w),
  h: Sl.Placed(fs, ss, n), +b: {Fi.Below(fs, w) == True{} : Bool}, +l: {N.fits(Nms.n27(), List.length(&2, Sl.Slot, ss)) == True{} : Bool}) -> Fi.Funs(fs, Ad.Cx{Cn(w, Sl.Slots.fns(ss, n), a, r, ns), n, Ad.Lim.none{}, Nil{}}):
  match fs:
    case Nil{}:
      Unit{}
    case Con{Nt.Fun{Nt.Fn.def{+s, +k, +u}, +m, +c}, +rest}:
      (+h1, h2) = h
      +x = Nu.Fun(n, s, k, u)
      +g = {Nt.Fn.def{s, k, u} : Nt.Fn}
      ((sig(w, ss, a, r, ns, n, x, g, m, c, ht, K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), b), h1), small(x, List.length(&2, Sl.Slot, ss), at.lt(ss, U32.to_nat(x), Sl.Slot.fun{Nt.Fun{g, m, c}}, h1), l)),
        placed(rest, w, ss, a, r, ns, n, ht, h2, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), b), l))
    case Con{Nt.Fun{Nt.Fn.rt{+u}, +m, +c}, +rest}:
      (+h1, h2) = h
      +g = {Nt.Fn.rt{u} : Nt.Fn}
      +j = List.length(&2, Sl.Slot, ss)
      +fu = N.fits.more(Nms.n27(), 5n, u, N.fits.le(Nms.n27(), u, j, K.lt.weak(u, j, at.lt(ss, u, Sl.Slot.fun{Nt.Fun{g, m, c}}, h1)), l))
      (sig(w, ss, a, r, ns, n, U32.from_nat(u), g, m, c, ht, K.and.l(Nat.is_lt(m, w), Fi.Below(rest, w), b),
          (%Equal.sym(Nat, U32.to_nat(U32.from_nat(u)), u, U321.to.from(u, fu)) : {Sl.At(ss, _) == Some{Sl.Slot.fun{Nt.Fun{g, m, c}}} : Maybe<&2, Sl.Slot>}; h1 : {Sl.At(ss, U32.to_nat(U32.from_nat(u))) == Some{Sl.Slot.fun{Nt.Fun{g, m, c}}} : Maybe<&2, Sl.Slot>})),
        placed(rest, w, ss, a, r, ns, n, ht, h2, K.and.r(Nat.is_lt(m, w), Fi.Below(rest, w), b), l))

# All functions
# -------------

def all.at(gs: List<&2, Nt.Fun>, i: Nat, +d: Nt.Fun, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>, +w: Nat, e: {List.get(&2, Nt.Fun, gs, i) == Some{d} : Maybe<&2, Nt.Fun>}, +h: {Nt.Fun.all_valid(gs, fs, ds) == True{} : Bool}, +b: {Fi.Below(gs, w) == True{} : Bool}) ->
  K.P2({Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, {Fi.Below([d], w) == True{} : Bool}):
  match gs i:
    case Nil{} +j:
      K.none.some(Nt.Fun, K.P2({Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, {Fi.Below([d], w) == True{} : Bool}), d, e)
    case Con{Nt.Fun{+f, +n, +c}, +rest} 0n:
      +g = {Nt.Fun{f, n, c} : Nt.Fun}
      +v = Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
      %K.some.inj(Nt.Fun, g, d, e) : K.P2({Nt.Fun.all_valid([_], fs, ds) == True{} : Bool}, {Fi.Below([_], w) == True{} : Bool})
      +no = Nt.Fun.all_valid(Nil{}, fs, ds)
      +h2 = {(%Nh.all.con(f, n, c, rest, fs, ds) : {_ == True{} : Bool}; h) : {v && Nt.Fun.all_valid(rest, fs, ds) == True{} : Bool}}
      ((%Equal.sym(Bool, Nt.Fun.all_valid([g], fs, ds), v && no, Nh.all.con(f, n, c, Nil{}, fs, ds)) : {_ == True{} : Bool}; K.and.i(v, no, K.and.l(v, Nt.Fun.all_valid(rest, fs, ds), h2), {==})), K.and.i(Nat.is_lt(n, w), True{}, K.and.l(Nat.is_lt(n, w), Fi.Below(rest, w), b), {==}))
    case Con{Nt.Fun{+f, +n, +c}, +rest} 1n+j:
      all.at(rest, j, d, fs, ds, w, e, K.and.r(Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)), Nt.Fun.all_valid(rest, fs, ds), (%Nh.all.con(f, n, c, rest, fs, ds) : {_ == True{} : Bool}; h)), K.and.r(Nat.is_lt(n, w), Fi.Below(rest, w), b))

# the code of alloc and run
def alloc.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: {V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.alloc())) == Some{It.Ty{1n, True{}}} : Maybe<&2, It.Ty>}) -> Bo.Fine(Lo.Low.fn(Md.Export.alloc(), n), Cn(w, fs, a, r, ns)):
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.alloc())), Some{It.Ty{1n, True{}}}, h) :
      {Bool.and(T.Ends.one(T.Call.typed(_, [True{}], us => T.As.typed([C.As.op{C.Op.wrap{}}], Cn(w, fs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : {Mv.Fn.valid(Lo.Low.fn(Md.Export.alloc(), n), Cn(w, fs, a, r, ns)) == True{} : Bool}), {==})

def run.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums, h: {V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.run())) == Some{It.Ty{2n, True{}}} : Maybe<&2, It.Ty>}) -> Bo.Fine(Lo.Low.fn(Md.Export.run(), n), Cn(w, fs, a, r, ns)):
  ((%Equal.sym(Maybe<&2, It.Ty>, V.Cn.sig(Cn(w, fs, a, r, ns), U32.from_nat(Rt.Rt.run())), Some{It.Ty{2n, True{}}}, h) :
      {Bool.and(T.Ends.one(T.Call.typed(_, [True{}, True{}], us => T.As.typed([C.As.op{C.Op.wrap{}}], Cn(w, fs, a, r, ns), False{}, [[It.Width.type(False{})]], us)), False{}), True{}) == True{} : Bool}; {==} : {Mv.Fn.valid(Lo.Low.fn(Md.Export.run(), n), Cn(w, fs, a, r, ns)) == True{} : Bool}), {==})

# the code of save and load names no function
def save.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Md.Export.save(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

def load.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Md.Export.load(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

def empty.fine(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), +n: Nu.Nums) -> Bo.Fine(Lo.Low.fn(Oj.Filler(), n), Cn(w, fs, a, r, ns)):
  ({==}, {==})

# what one function takes of the bytes of all
def size.one(+f: F.Fn, +rest: List<&2, F.Fn>, +h: {N.fits(Nms.n32(), F.len(F.Fns.bytes(Con{f, rest}, Nil{}))) == True{} : Bool}) ->
  K.P2({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(rest, Nil{}))) == True{} : Bool}):
  +b = F.Fn.body(f, Nil{})
  +m = F.Fns.bytes(rest, Nil{})
  +e = F.fn.sized(f, m)
  +g = {(%e : {N.fits(Nms.n32(), F.len(_)) == True{} : Bool}; h : {N.fits(Nms.n32(), F.len(F.Sized(b, m))) == True{} : Bool}) : {N.fits(Nms.n32(), F.len(F.Sized(b, m))) == True{} : Bool}}
  (N.fits.le(Nms.n32(), F.len(b), F.len(F.Sized(b, m)), F.sized.le(b, m), g), N.fits.le(Nms.n32(), F.len(m), F.len(F.Sized(b, m)), F.sized.le.r(b, m), g))

# all functions of a list are fine
def Fine(fs: List<&2, F.Fn>, +cn: V.Cn) -> Data:
  K.P2({Mv.Fns.valid(fs, cn) == True{} : Bool}, {F.Fns.ok(fs) == True{} : Bool})

def fine.con(+f: F.Fn, +rest: List<&2, F.Fn>, +cn: V.Cn, h: Bo.Fine(f, cn), g: Fine(rest, cn)) -> Fine(Con{f, rest}, cn):
  (h1, h2) = h
  (g1, g2) = g
  (K.and.i(Mv.Fn.valid(f, cn), Mv.Fns.valid(rest, cn), h1, g1), K.and.i(F.Fn.ok(f), F.Fns.ok(rest), h2, g2))

def one.at(+d: Nt.Fun, +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat, +hh: Bo.Here(cn, n, fs, w), h: K.P2({Nt.Fun.all_valid([d], fs, ds) == True{} : Bool}, {Fi.Below([d], w) == True{} : Bool}),
  +s: {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Em.Fun.put(d), n), Nil{}))) == True{} : Bool}) -> Bo.Fine(Lo.Low.fn(Em.Fun.put(d), n), cn):
  (h1, h2) = h
  Bo.fun(d, cn, n, fs, ds, w, hh, h1, h2, s)

def one.fun(+d: Nt.Fun, +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat, hi: Sl.In(d, fs), +hh: Bo.Here(cn, n, fs, w), +hv: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool}, +hb: {Fi.Below(fs, w) == True{} : Bool},
  +s: {N.fits(Nms.n32(), F.len(F.Fn.body(Lo.Low.fn(Em.Fun.put(d), n), Nil{}))) == True{} : Bool}) -> Bo.Fine(Lo.Low.fn(Em.Fun.put(d), n), cn):
  (+i, e) = hi
  one.at(d, fs, cn, n, ds, w, hh, all.at(fs, i, d, fs, ds, w, e, hv, hb), s)

def slots(ss: Ss(), +fs: List<&2, Nt.Fun>, +cn: V.Cn, +n: Nu.Nums, +ds: List<&2, Nat>, +w: Nat, hf: Sl.From(ss, fs), +hh: Bo.Here(cn, n, fs, w), +hv: {Nt.Fun.all_valid(fs, fs, ds) == True{} : Bool}, +hb: {Fi.Below(fs, w) == True{} : Bool},
  +ha: Bo.Fine(Lo.Low.fn(Md.Export.alloc(), n), cn), +hr: Bo.Fine(Lo.Low.fn(Md.Export.run(), n), cn), +hs: Bo.Fine(Lo.Low.fn(Md.Export.save(), n), cn), +hl: Bo.Fine(Lo.Low.fn(Md.Export.load(), n), cn), +he: Bo.Fine(Lo.Low.fn(Oj.Filler(), n), cn),
  +s: {N.fits(Nms.n32(), F.len(F.Fns.bytes(Sl.Slots.fns(ss, n), Nil{}))) == True{} : Bool}) -> Fine(Sl.Slots.fns(ss, n), cn):
  match ss:
    case Nil{}:
      ({==}, {==})
    case Con{Sl.Slot.fun{+d}, +rest}:
      (h1, h2) = hf
      +f = Lo.Low.fn(Em.Fun.put(d), n)
      +fs2 = Sl.Slots.fns(rest, n)
      +z = size.one(f, fs2, s)
      fine.con(f, fs2, cn, one.fun(d, fs, cn, n, ds, w, h1, hh, hv, hb, K.p2.fst({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, z)),
        slots(rest, fs, cn, n, ds, w, h2, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, z)))
    case Con{Sl.Slot.alloc{}, +rest}:
      +f = Lo.Low.fn(Md.Export.alloc(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, ha, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, size.one(f, fs2, s))))
    case Con{Sl.Slot.run{}, +rest}:
      +f = Lo.Low.fn(Md.Export.run(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hr, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, size.one(f, fs2, s))))
    case Con{Sl.Slot.save{}, +rest}:
      +f = Lo.Low.fn(Md.Export.save(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hs, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, size.one(f, fs2, s))))
    case Con{Sl.Slot.load{}, +rest}:
      +f = Lo.Low.fn(Md.Export.load(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, hl, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, size.one(f, fs2, s))))
    case Con{Sl.Slot.empty{}, +rest}:
      +f = Lo.Low.fn(Oj.Filler(), n)
      +fs2 = Sl.Slots.fns(rest, n)
      fine.con(f, fs2, cn, he, slots(rest, fs, cn, n, ds, w, hf, hh, hv, hb, ha, hr, hs, hl, he, K.p2.snd({N.fits(Nms.n32(), F.len(F.Fn.body(f, Nil{}))) == True{} : Bool}, {N.fits(Nms.n32(), F.len(F.Fns.bytes(fs2, Nil{}))) == True{} : Bool}, size.one(f, fs2, s))))

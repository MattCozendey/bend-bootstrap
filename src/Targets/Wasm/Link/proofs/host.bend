# Link: the exports of a linked module
# ====================================
#
# The host finds the memory and the two functions that it calls (Host), and a call of one
# of them is a call of its code (alloc, run).

import Base
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../../Model/impl.bend as Wm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Module/impl.bend as Md
import ../../Module/proof.bend as Mp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../shared/proofs/code.bend as C
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../shared/proofs/run.bend as R
import ../../shared/proofs/model.bend as Ml
import ../../shared/proofs/calls.bend as Ca
import ../../shared/proofs/inst.bend as In
import ../../shared/proofs/funs.bend as Fu
import ./nums.bend as Nu
import ./low.bend as Lo
import ./slots.bend as Sl
import ../../../../Shared/proofs/nums.bend as Nms

def Bs() -> Data:
  List<&2, Word(8n)>

def Ss() -> Data:
  List<&2, Sl.Slot>

# Functions
# ---------

def fns.at(ss: Ss(), i: Nat, +n: Nu.Nums, +s: Sl.Slot, e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) -> {List.get(&2, F.Fn, Sl.Slots.fns(ss, n), i) == Some{Lo.Low.fn(Sl.Slot.body(s), n)} : Maybe<&2, F.Fn>}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {List.get(&2, F.Fn, Nil{}, j) == Some{Lo.Low.fn(Sl.Slot.body(s), n)} : Maybe<&2, F.Fn>}, s, e)
    case Con{+t, _} 0n:
      Equal.cong(Sl.Slot, Maybe<&2, F.Fn>, x => Some{Lo.Low.fn(Sl.Slot.body(x), n)}, t, s, K.some.inj(Sl.Slot, t, s, e))
    case Con{_, rest} 1n+j:
      fns.at(rest, j, n, s, e)

# what stays the same through the runs of a module
def Fx(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), lim: Word(Nms.n64()), bits: List<&2, Bool>) -> Ex.Wasm.Fixed:
  In.Fx(Mp.Mod(w, fs, a, r, ns), lim, bits)

def func(+w: Nat, +ss: Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>, +i: Nat, +s: Sl.Slot, +hi: {N.fits(Nms.n32(), i) == True{} : Bool}, +e: {Sl.At(ss, i) == Some{s} : Maybe<&2, Sl.Slot>}) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits)), U32.from_nat(i)) == Some{F.Fn.func(Lo.Low.fn(Sl.Slot.body(s), n))} : Maybe<&2, Sx.Wasm.Func>}:
  Fu.func(Mp.Mod(w, Sl.Slots.fns(ss, n), a, r, ns), lim, bits, i, Lo.Low.fn(Sl.Slot.body(s), n), hi, fns.at(ss, i, n, s, e))

def type0(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>) ->
  {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(Fx(w, fs, a, r, ns, lim, bits)), 0) == Some{It.Ty.type(It.Ty{1n, False{}})} : Maybe<&2, Sx.Wasm.Functype>}:
  {==}

def type1(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>) ->
  {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(Fx(w, fs, a, r, ns, lim, bits)), 1) == Some{It.Ty.type(It.Ty{2n, False{}})} : Maybe<&2, Sx.Wasm.Functype>}:
  {==}

# Exports
# -------

def export.alloc(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>) ->
  {Wm.Wasm.export(Wm.Wasm.fixed.exports(Fx(w, fs, a, r, ns, lim, bits)), Wm.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{U32.from_nat(a)}} : Maybe<&2, Sx.Wasm.Externidx>}:
  {==}

def export.run(+w: Nat, +fs: List<&2, F.Fn>, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>) ->
  {Wm.Wasm.export(Wm.Wasm.fixed.exports(Fx(w, fs, a, r, ns, lim, bits)), Wm.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{U32.from_nat(r)}} : Maybe<&2, Sx.Wasm.Externidx>}:
  {==}

# the code of alloc and of run
def Alloc.xs() -> List<&2, C.As>:
  [C.As.get{0}, C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.alloc())}, C.As.op{C.Op.wrap{}}]

def Run.xs() -> List<&2, C.As>:
  [C.As.get{0}, C.As.op{C.Op.extend{False{}}}, C.As.get{1}, C.As.op{C.Op.extend{False{}}}, C.As.call{U32.from_nat(Rt.Rt.run())}, C.As.op{C.Op.wrap{}}]

def alloc.func(+n: Nu.Nums) -> {F.Fn.func(Lo.Low.fn(Md.Export.alloc(), n)) == Sx.Wasm.Func{0, Nil{}, C.As.code(Alloc.xs(), Nil{})} : Sx.Wasm.Func}:
  {==}

def run.func(+n: Nu.Nums) -> {F.Fn.func(Lo.Low.fn(Md.Export.run(), n)) == Sx.Wasm.Func{1, Nil{}, C.As.code(Run.xs(), Nil{})} : Sx.Wasm.Func}:
  {==}

def alloc.at(+w: Nat, +ss: Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>, +hi: {N.fits(Nms.n32(), a) == True{} : Bool}, +e: {Sl.At(ss, a) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits)), U32.from_nat(a)) == Some{Sx.Wasm.Func{0, Nil{}, C.As.code(Alloc.xs(), Nil{})}} : Maybe<&2, Sx.Wasm.Func>}:
  %alloc.func(n) : {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits)), U32.from_nat(a)) == Some{_} : Maybe<&2, Sx.Wasm.Func>}
  func(w, ss, n, a, r, ns, lim, bits, a, Sl.Slot.alloc{}, hi, e)

def run.at(+w: Nat, +ss: Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), -lim: Word(Nms.n64()), -bits: List<&2, Bool>, +hi: {N.fits(Nms.n32(), r) == True{} : Bool}, +e: {Sl.At(ss, r) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>}) ->
  {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits)), U32.from_nat(r)) == Some{Sx.Wasm.Func{1, Nil{}, C.As.code(Run.xs(), Nil{})}} : Maybe<&2, Sx.Wasm.Func>}:
  %run.func(n) : {Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits)), U32.from_nat(r)) == Some{_} : Maybe<&2, Sx.Wasm.Func>}
  func(w, ss, n, a, r, ns, lim, bits, r, Sl.Slot.run{}, hi, e)

# What the host finds
# -------------------

# the export nm is the function x, with arguments of the types ps and the code xs. t: the
# index of its type
def Found(-fx: Ex.Wasm.Fixed, -nm: Bs(), -x: U32, -t: U32, -ps: List<&2, Sx.Wasm.Valtype>, -xs: List<&2, C.As>) -> Data:
  K.P2({Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm) == Some{Sx.Wasm.Externidx.func{x}} : Maybe<&2, Sx.Wasm.Externidx>},
    K.P2({Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x) == Some{Sx.Wasm.Func{t, Nil{}, C.As.code(xs, Nil{})}} : Maybe<&2, Sx.Wasm.Func>},
      {Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t) == Some{Sx.Wasm.Functype{ps, [It.Width.type(False{})]}} : Maybe<&2, Sx.Wasm.Functype>}))

# the exports of fx are its memory, alloc as the function a, and run as the function r
def Host(-fx: Ex.Wasm.Fixed, -a: U32, -r: U32) -> Data:
  K.P2({Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.memory()) == Some{Sx.Wasm.Externidx.memory{0}} : Maybe<&2, Sx.Wasm.Externidx>},
    K.P2(Found(fx, Wm.Wasm.name.alloc(), a, 0, [It.Width.type(False{})], Alloc.xs()), Found(fx, Wm.Wasm.name.run(), r, 1, [It.Width.type(False{}), It.Width.type(False{})], Run.xs())))

def host(+w: Nat, +ss: Ss(), +n: Nu.Nums, +a: Nat, +r: Nat, +ns: Bs(), +lim: Word(Nms.n64()), +bits: List<&2, Bool>, +ha: {N.fits(Nms.n32(), a) == True{} : Bool}, +hr: {N.fits(Nms.n32(), r) == True{} : Bool},
  +ea: {Sl.At(ss, a) == Some{Sl.Slot.alloc{}} : Maybe<&2, Sl.Slot>}, +er: {Sl.At(ss, r) == Some{Sl.Slot.run{}} : Maybe<&2, Sl.Slot>}) -> Host(Fx(w, Sl.Slots.fns(ss, n), a, r, ns, lim, bits), U32.from_nat(a), U32.from_nat(r)):
  +fs = Sl.Slots.fns(ss, n)
  ({==}, ((export.alloc(w, fs, a, r, ns, lim, bits), (alloc.at(w, ss, n, a, r, ns, lim, bits, ha, ea), type0(w, fs, a, r, ns, lim, bits))),
    (export.run(w, fs, a, r, ns, lim, bits), (run.at(w, ss, n, a, r, ns, lim, bits, hr, er), type1(w, fs, a, r, ns, lim, bits)))))

def func.found(+fx: Ex.Wasm.Fixed, +nm: Bs(), +x: U32, +t: U32, +xs: List<&2, C.As>, +ps: List<&2, Sx.Wasm.Valtype>, +p: Nat, h: Found(fx, nm, x, t, ps, xs), +e: {Wm.Wasm.is_i32s(ps, p) == True{} : Bool}) -> {Wm.Wasm.host.func(fx, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm), p, 1n) == True{} : Bool}:
  (h1, h2) = h
  (h3, h4) = h2
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), nm), Some{Sx.Wasm.Externidx.func{x}}, h1) : {Wm.Wasm.host.func(fx, _, p, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), Some{Sx.Wasm.Func{t, Nil{}, C.As.code(xs, Nil{})}}, h3) : {Wm.Wasm.host.type(_, fx, p, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), t), Some{Sx.Wasm.Functype{ps, [It.Width.type(False{})]}}, h4) : {Wm.Wasm.host.functype(_, p, 1n) == True{} : Bool}
  %Equal.sym(Bool, Wm.Wasm.is_i32s(ps, p), True{}, e) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def is_host(+fx: Ex.Wasm.Fixed, +a: U32, +r: U32, h: Host(fx, a, r), -s: Ex.Wasm.Store, -cs: List<&2, Nat>) -> {Wm.Wasm.run.is_host(Wm.Wasm.Instance{fx, s, cs}) == True{} : Bool}:
  (h1, h2) = h
  (ha, hr) = h2
  +fa = Wm.Wasm.host.func(fx, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.alloc()), 1n, 1n)
  +fr = Wm.Wasm.host.func(fx, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.run()), 2n, 1n)
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wm.Wasm.export(Wm.Wasm.fixed.exports(fx), Wm.Wasm.name.memory()), Some{Sx.Wasm.Externidx.memory{0}}, h1) :
    {(Maybe.is_some(&2, U32, Wm.Wasm.host.memory(_)) && fa && fr) == True{} : Bool}
  K.and.i(fa, fr, func.found(fx, Wm.Wasm.name.alloc(), a, 0, Alloc.xs(), [It.Width.type(False{})], 1n, ha, {==}), func.found(fx, Wm.Wasm.name.run(), r, 1, Run.xs(), [It.Width.type(False{}), It.Width.type(False{})], 2n, hr, {==}))

# Calls by the host
# -----------------

# the call of the code xs with the arguments vs
def Called(fuel: Nat, +fx: Ex.Wasm.Fixed, xs: List<&2, C.As>, vs: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store, +cs: List<&2, Nat>) -> Wm.Wasm.Invoked:
  Wm.Wasm.invoked(Ml.resume(fuel, 0n, fx, Fu.Begin(Ca.Callee(C.As.code(xs, Nil{}), Ca.Locals(vs, Nil{})), s, cs)), fx)

def alloc(-fuel: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, h: Host(fx, a, r), -s: Ex.Wasm.Store, +cs: List<&2, Nat>, +k: U32) ->
  {Wm.Wasm.invoke(fuel, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]) == Called(fuel, fx, Alloc.xs(), [Sx.Wasm.Value.i32{k}], s, cs) : Wm.Wasm.Invoked}:
  (_, h2) = h
  (ha, _) = h2
  (h1, h3) = ha
  (h4, h5) = h3
  Fu.invoked(fuel, fx, s, cs, Wm.Wasm.name.alloc(), a, 0, [It.Width.type(False{})], It.Width.type(False{}), Nil{}, C.As.code(Alloc.xs(), Nil{}), [Sx.Wasm.Value.i32{k}], h1, h4, h5, {==})

def run(-fuel: Nat, +fx: Ex.Wasm.Fixed, +a: U32, +r: U32, h: Host(fx, a, r), -s: Ex.Wasm.Store, +cs: List<&2, Nat>, +x: U32, +k: U32) ->
  {Wm.Wasm.invoke(fuel, Wm.Wasm.Instance{fx, s, cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}]) == Called(fuel, fx, Run.xs(), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], s, cs) : Wm.Wasm.Invoked}:
  (_, h2) = h
  (_, hr) = h2
  (h1, h3) = hr
  (h4, h5) = h3
  Fu.invoked(fuel, fx, s, cs, Wm.Wasm.name.run(), r, 1, [It.Width.type(False{}), It.Width.type(False{})], It.Width.type(False{}), Nil{}, C.As.code(Run.xs(), Nil{}), [Sx.Wasm.Value.i32{x}, Sx.Wasm.Value.i32{k}], h1, h4, h5, {==})

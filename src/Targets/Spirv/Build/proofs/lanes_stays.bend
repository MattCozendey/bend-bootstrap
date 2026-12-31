# A code that changes nothing says what the variables are
# =======================================================
#
# Known, Fresh and Loaded of ./lanes_lane.bend say of a code that it changes nothing when it is run once more. When the code only sets variables, each of them once, then each variable has the value of its expression already: `says`.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L

def Us() -> Data:
  List<&2, U32>

# the variables that the code sets
def Outs(c: Sh.Code) -> Us():
  match c:
    case Sh.Code.set{v, _, d}:
      Con{v, Outs(d)}
    case _:
      Nil{}

# it only sets variables, and each one once
def Plain(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+v, _, +d}:
      L.Ok(v) && (Bool.not(Bt.Numbers.has(Outs(d), v)) && Plain(d))
    case _:
      False{}

# each has the value of its expression
def Says(c: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers) -> Data:
  match c:
    case Sh.Code.end{}:
      Unit
    case Sh.Code.set{+v, +e, d}:
      Gc.And(Hp.Ex(U32, x => Gc.And({Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, Bt.Vars.has(vs, v, x))), Says(d, n, vs, bs))
    case _:
      Empty

def Runs(+c: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(c, n, 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}

# one step
def step(m: Maybe<&2, U32>, +v: U32, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, h: {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, n, 0, 0, Me.With(U32, vs, v, 0, x), bs)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Hp.Ex(U32, x => Gc.And({m == Some{x} : Maybe<&2, U32>}, Runs(d, n, Me.With(U32, vs, v, 0, x), bs, ws, cs))):
  match m:
    case None{}:
      K.none.some(Me.St, Hp.Ex(U32, x => Gc.And({None{} == Some{x} : Maybe<&2, U32>}, Runs(d, n, Me.With(U32, vs, v, 0, x), bs, ws, cs))), Me.St{ws, cs}, h)
    case Some{+x}:
      (x, ({==}, h))

def and.l(a: Bool, b: Bool, h: {a && b == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, +b: Bool, h: {a && b == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, h)

def or.f(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> Gc.And({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(Gc.And({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

# A variable that the code does not set stays, and so do the buffers
# ------------------------------------------------------------------

def keep.step(+v: U32, +k: U32, +vs: Us(), +ws: Us(), +ne: {U32.is_eq(v, k) == False{} : Bool}, +bs: Mm.Buffers, +cs: Mm.Buffers, +d: Sh.Code, +n: U32, -A: (U32 -> Data), f: @+x: U32 -> Runs(d, n, Me.With(U32, vs, v, 0, x), bs, ws, cs) -> {Me.At(U32, ws, k, 0) == Me.At(U32, Me.With(U32, vs, v, 0, x), k, 0) : Maybe<&2, U32>},
    h: Hp.Ex(U32, x => Gc.And(A(x), Runs(d, n, Me.With(U32, vs, v, 0, x), bs, ws, cs)))) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match h:
    case (+x, (_, +r)):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, k, 0), Me.At(U32, Me.With(U32, vs, v, 0, x), k, 0), Me.At(U32, vs, k, 0), f(x)(r), L.with.other(vs, v, k, 0, x, ne))

def vars.of(m: Maybe<&2, Me.St>, d: Us()) -> Us():
  match m:
    case None{}:
      d
    case Some{Me.St{ws, _}}:
      ws

def keep.set(+v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, o: Gc.And({U32.is_eq(v, k) == False{} : Bool}, {Bt.Numbers.has(Outs(d), k) == False{} : Bool}), f: @+x: U32 -> {Bt.Numbers.has(Outs(d), k) == False{} : Bool} -> Runs(d, n, Me.With(U32, vs, v, 0, x), bs, ws, cs) -> {Me.At(U32, ws, k, 0) == Me.At(U32, Me.With(U32, vs, v, 0, x), k, 0) : Maybe<&2, U32>},
    h: Runs(Sh.Code.set{v, e, d}, n, vs, bs, ws, cs)) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match o:
    case (+ne, +od):
      keep.step(v, k, vs, ws, ne, bs, cs, d, n, x => {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +x => r => f(x)(od)(r), step(Me.Exp.eval(e, n, vs, bs), v, d, n, vs, bs, ws, cs, h))

def keep(c: Sh.Code, +k: U32, +n: U32, +vs: Us(), +bs: Mm.Buffers, +ws: Us(), +cs: Mm.Buffers, +p: {Plain(c) == True{} : Bool}, +o: {Bt.Numbers.has(Outs(c), k) == False{} : Bool}, h: Runs(c, n, vs, bs, ws, cs)) -> {Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}:
  match c:
    case Sh.Code.end{}:
      %Equal.cong(Maybe<&2, Me.St>, Us(), m => vars.of(m, vs), Some{Me.St{vs, bs}}, Some{Me.St{ws, cs}}, h) : {Me.At(U32, _, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}
      {==}
    case Sh.Code.set{+v, +e, +d}:
      keep.set(v, e, d, k, n, vs, bs, ws, cs, or.f(U32.is_eq(v, k), Bt.Numbers.has(Outs(d), k), o), +x => +od => r => keep(d, k, n, Me.With(U32, vs, v, 0, x), bs, ws, cs, and.r(Bool.not(Bt.Numbers.has(Outs(d), v)), Plain(d), and.r(L.Ok(v), Bool.not(Bt.Numbers.has(Outs(d), v)) && Plain(d), p)), od, r), h)
    case Sh.Code.put{_, _, _, _}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, p)
    case Sh.Code.if{_, _, _, _}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, p)
    case Sh.Code.switch{_, _, _}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, p)
    case Sh.Code.case{_, _}:
      K.ff({Me.At(U32, ws, k, 0) == Me.At(U32, vs, k, 0) : Maybe<&2, U32>}, p)

# LEMMA. A plain code that leaves the variables as they are says what they are
def says.set(+v: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +r: L.Room(vs), +po: {L.Ok(v) == True{} : Bool}, +pn: {Bt.Numbers.has(Outs(d), v) == False{} : Bool}, +pd: {Plain(d) == True{} : Bool}, f: Runs(d, n, vs, bs, vs, bs) -> Says(d, n, vs, bs),
    h: Hp.Ex(U32, x => Gc.And({Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, Runs(d, n, Me.With(U32, vs, v, 0, x), bs, vs, bs)))) -> Says(Sh.Code.set{v, e, d}, n, vs, bs):
  match h:
    case (+x, (+ev, +g)):
      +at = {Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, v, 0), Me.At(U32, Me.With(U32, vs, v, 0, x), v, 0), Some{x}, keep(d, v, n, Me.With(U32, vs, v, 0, x), bs, vs, bs, pd, pn, g), L.with.same(vs, v, 0, x, L.there(vs, v, r, po))) : Bt.Vars.has(vs, v, x)}
      ((x, (ev, at)), f((%L.with.self(vs, v, 0, x, at) : Runs(d, n, _, bs, vs, bs); g)))

def says(c: Sh.Code, +n: U32, +vs: Us(), +bs: Mm.Buffers, +r: L.Room(vs), +p: {Plain(c) == True{} : Bool}, h: Runs(c, n, vs, bs, vs, bs)) -> Says(c, n, vs, bs):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+v, +e, +d}:
      +q = {and.r(L.Ok(v), Bool.not(Bt.Numbers.has(Outs(d), v)) && Plain(d), p) : {Bool.not(Bt.Numbers.has(Outs(d), v)) && Plain(d) == True{} : Bool}}
      +pd = {and.r(Bool.not(Bt.Numbers.has(Outs(d), v)), Plain(d), q) : {Plain(d) == True{} : Bool}}
      says.set(v, e, d, n, vs, bs, r, and.l(L.Ok(v), Bool.not(Bt.Numbers.has(Outs(d), v)) && Plain(d), p), K.not.t(Bt.Numbers.has(Outs(d), v), and.l(Bool.not(Bt.Numbers.has(Outs(d), v)), Plain(d), q)), pd,
        g => says(d, n, vs, bs, r, pd, g), step(Me.Exp.eval(e, n, vs, bs), v, d, n, vs, bs, vs, bs, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      K.ff(Says(Sh.Code.put{b, i, e, d}, n, vs, bs), p)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.ff(Says(Sh.Code.if{t, a, b, d}, n, vs, bs), p)
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Says(Sh.Code.switch{e, a, d}, n, vs, bs), p)
    case Sh.Code.case{+a, +d}:
      K.ff(Says(Sh.Code.case{a, d}, n, vs, bs), p)

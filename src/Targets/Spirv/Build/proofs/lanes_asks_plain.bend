# Questions that read only variables
# ==================================
#
# L.Is of lanes_lane.bend asks on the slice of a lane, and says no also when the question has no value. LEMMA said: a question on variables alone (Plain) has a value, the same on the slice and on the view of the lane, so
# with the answer no this value is 0. FACT due, soon: for the two questions that a jump asks at its end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/fail_stops.bend as Fs
import ../../Machine/proofs/names.bend as Nm
import ./lanes_note_run.bend as Nr
import ../../Machine/proofs/words.bend as Wo
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_turn_last.bend as Tl

def Op.is_sure(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case Sh.Bin.sub{}:
      True{}
    case Sh.Bin.mul{}:
      True{}
    case Sh.Bin.div{}:
      False{}
    case Sh.Bin.mod{}:
      False{}
    case Sh.Bin.and{}:
      True{}
    case Sh.Bin.or{}:
      True{}
    case Sh.Bin.xor{}:
      True{}
    case Sh.Bin.shl{}:
      False{}
    case Sh.Bin.shr{}:
      False{}
    case Sh.Bin.eq{}:
      True{}
    case Sh.Bin.ne{}:
      True{}
    case Sh.Bin.lt{}:
      True{}
    case Sh.Bin.ge{}:
      True{}

# it reads only variables that a lane has. The one behind them (G.Vars) says how many lanes there are
def Plain(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      Le.Ok(i) || U32.is_eq(i, G.Vars())
    case Sh.Exp.op{o, x, y}:
      Op.is_sure(o) && (Plain(x) && Plain(y))
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def bin(o: Sh.Bin, +x: U32, +y: U32, h: {Op.is_sure(o) == True{} : Bool}) -> Hp.Ex(U32, z => {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}):
  match o h:
    case Sh.Bin.add{} _:
      (U32.add(x, y), {==})
    case Sh.Bin.sub{} _:
      (U32.sub(x, y), {==})
    case Sh.Bin.mul{} _:
      (U32.mul(x, y), {==})
    case Sh.Bin.div{} no:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.div{}, x, y) == Some{z} : Maybe<&2, U32>}), no)
    case Sh.Bin.mod{} no:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.mod{}, x, y) == Some{z} : Maybe<&2, U32>}), no)
    case Sh.Bin.and{} _:
      (U32.and(x, y), {==})
    case Sh.Bin.or{} _:
      (U32.or(x, y), {==})
    case Sh.Bin.xor{} _:
      (U32.xor(x, y), {==})
    case Sh.Bin.shl{} no:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.shl{}, x, y) == Some{z} : Maybe<&2, U32>}), no)
    case Sh.Bin.shr{} no:
      K.ff(Hp.Ex(U32, z => {Me.Bin.eval(Sh.Bin.shr{}, x, y) == Some{z} : Maybe<&2, U32>}), no)
    case Sh.Bin.eq{} _:
      (Me.Bit(U32.is_eq(x, y)), {==})
    case Sh.Bin.ne{} _:
      (Me.Bit(U32.is_ne(x, y)), {==})
    case Sh.Bin.lt{} _:
      (Me.Bit(U32.is_lt(x, y)), {==})
    case Sh.Bin.ge{} _:
      (Me.Bit(U32.is_ge(x, y)), {==})

# the value of e, on the slice of the lane n in the buffers bs and on a view v
def Value(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => Gc.And({Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, vs, bs) == Some{z} : Maybe<&2, U32>}, {Me.Exp.eval(e, 0, vs, v) == Some{z} : Maybe<&2, U32>}))

def two(+a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +x: U32, +y: U32, +o: Sh.Bin, +z: U32, ha: {a == Some{x} : Maybe<&2, U32>}, hb: {b == Some{y} : Maybe<&2, U32>}, hz: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>}) ->
  {Maybe.bind(&2, U32, U32, a, +c => Maybe.bind(&2, U32, U32, b, d => Me.Bin.eval(o, c, d))) == Some{z} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, a, Some{x}, ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, b, d => Me.Bin.eval(o, c, d))) == Some{z} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, b, Some{y}, hb) : {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, x, d)) == Some{z} : Maybe<&2, U32>}
  hz

def value.bin(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +x: U32, +y: U32, +a1: {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), a), n, vs, bs) == Some{x} : Maybe<&2, U32>}, +a2: {Me.Exp.eval(a, 0, vs, v) == Some{x} : Maybe<&2, U32>},
  +b1: {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), b), n, vs, bs) == Some{y} : Maybe<&2, U32>}, +b2: {Me.Exp.eval(b, 0, vs, v) == Some{y} : Maybe<&2, U32>}, h: Hp.Ex(U32, z => {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>})) -> Value(Sh.Exp.op{o, a, b}, n, vs, bs, v):
  match h:
    case Tuple{+z, +hz}:
      (z, (two(Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), a), n, vs, bs), Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), b), n, vs, bs), x, y, o, z, a1, b1, hz), two(Me.Exp.eval(a, 0, vs, v), Me.Exp.eval(b, 0, vs, v), x, y, o, z, a2, b2, hz)))

def value.op(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +so: {Op.is_sure(o) == True{} : Bool}, ha: Value(a, n, vs, bs, v), hb: Value(b, n, vs, bs, v)) -> Value(Sh.Exp.op{o, a, b}, n, vs, bs, v):
  match ha hb:
    case Tuple{+x, Tuple{+a1, +a2}} Tuple{+y, Tuple{+b1, +b2}}:
      value.bin(o, a, b, n, vs, bs, v, x, y, a1, a2, b1, b2, bin(o, x, y, so))

def value.var(b: Bool, +i: U32, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +r: Le.Room(vs), +hw: S.Vars.has(vs, G.Vars(), w), +e: {Le.Ok(i) == b : Bool}, h: {Bool.or(b, U32.is_eq(i, G.Vars())) == True{} : Bool}) -> Value(Sh.Exp.var{i}, n, vs, bs, v):
  match b:
    case True{}:
      (T.D(vs, i), (T.held(vs, i, r, e), T.held(vs, i, r, e)))
    case False{}:
      %Equal.sym(U32, i, G.Vars(), Q.eq.of(i, G.Vars(), h)) : Value(Sh.Exp.var{_}, n, vs, bs, v)
      (w, (hw, hw))

def value(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +w: U32, +r: Le.Room(vs), +hw: S.Vars.has(vs, G.Vars(), w), +p: {Plain(e) == True{} : Bool}) -> Value(e, n, vs, bs, v):
  match e p:
    case Sh.Exp.k{+x} _:
      (x, ({==}, {==}))
    case Sh.Exp.var{+i} +ok:
      value.var(Le.Ok(i), i, n, vs, bs, v, w, r, hw, {==}, ok)
    case Sh.Exp.op{+o, +a, +b} +q:
      +q2 = K.and.r(Op.is_sure(o), Plain(a) && Plain(b), q)
      value.op(o, a, b, n, vs, bs, v, K.and.l(Op.is_sure(o), Plain(a) && Plain(b), q), value(a, n, vs, bs, v, w, r, hw, K.and.l(Plain(a), Plain(b), q2)), value(b, n, vs, bs, v, w, r, hw, K.and.r(Plain(a), Plain(b), q2)))
    case Sh.Exp.at{+b, +i} no:
      K.ff(Value(Sh.Exp.at{b, i}, n, vs, bs, v), no)
    case Sh.Exp.ones{+a} no:
      K.ff(Value(Sh.Exp.ones{a}, n, vs, bs, v), no)
    case Sh.Exp.pick{+c, +a, +b} no:
      K.ff(Value(Sh.Exp.pick{c, a, b}, n, vs, bs, v), no)
    case Sh.Exp.lane{} no:
      K.ff(Value(Sh.Exp.lane{}, n, vs, bs, v), no)

def zero.if(b: Bool, +z: U32, +e: {U32.is_eq(z, 0) == b : Bool}, h: {Bool.not(b) == False{} : Bool}) -> {z == 0 : U32}:
  match b:
    case True{}:
      Q.eq.of(z, 0, e)
    case False{}:
      K.ff({z == 0 : U32}, Equal.sym(Bool, True{}, False{}, h))

def said.of(+e: Sh.Exp, +n: U32, +x: Me.St, +v: Mm.Buffers, +l: Tl.Long(x), h: Value(e, n, C.St.vs(x), C.St.bs(x), v), +no: {L.Is(e, n, x) == False{} : Bool}) -> {Me.Exp.eval(e, 0, C.St.vs(x), v) == Some{0} : Maybe<&2, U32>}:
  match h:
    case Tuple{+z, Tuple{+a, +b}}:
      +e0 = {zero.if(U32.is_eq(z, 0), z, {==}, (%Tl.ask.is(e, n, x, z, l, a) : {U32.is_ne(_, 0) == False{} : Bool}; no)) : {z == 0 : U32}}
      %e0 : {Me.Exp.eval(e, 0, C.St.vs(x), v) == Some{_} : Maybe<&2, U32>}
      b

# LEMMA
def said(+e: Sh.Exp, +n: U32, +x: Me.St, +v: Mm.Buffers, +w: U32, +l: Tl.Long(x), +hw: L.Var(x, G.Vars(), w), +p: {Plain(e) == True{} : Bool}, +no: {L.Is(e, n, x) == False{} : Bool}) -> {Me.Exp.eval(e, 0, C.St.vs(x), v) == Some{0} : Maybe<&2, U32>}:
  said.of(e, n, x, v, l, value(e, n, C.St.vs(x), C.St.bs(x), v, w, T.room(C.St.vs(x), l), hw, p), no)

def second(a: Bool, b: Bool, +ya: {a == True{} : Bool}, h: {Bool.and(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == False{} : Bool}, ya)

# FACT: when the jump goes to a function that is known (on) and nothing else was done, these two are 0
def due(+n: U32, +x: Me.St, +v: Mm.Buffers, +w: U32, +l: Tl.Long(x), +hw: L.Var(x, G.Vars(), w), +on: {L.Is(Tl.On(), n, x) == True{} : Bool}, h: {(L.Is(Tl.On(), n, x) && L.Is(G.Due(), n, x)) == False{} : Bool}) -> {Me.Exp.eval(G.Due(), 0, C.St.vs(x), v) == Some{0} : Maybe<&2, U32>}:
  said(G.Due(), n, x, v, w, l, hw, {==}, second(L.Is(Tl.On(), n, x), L.Is(G.Due(), n, x), on, h))

def soon(+n: U32, +x: Me.St, +v: Mm.Buffers, +w: U32, +l: Tl.Long(x), +hw: L.Var(x, G.Vars(), w), +on: {L.Is(Tl.On(), n, x) == True{} : Bool}, h: {(L.Is(Tl.On(), n, x) && L.Is(G.Soon(), n, x)) == False{} : Bool}) -> {Me.Exp.eval(G.Soon(), 0, C.St.vs(x), v) == Some{0} : Maybe<&2, U32>}:
  said(G.Soon(), n, x, v, w, l, hw, {==}, second(L.Is(Tl.On(), n, x), L.Is(G.Soon(), n, x), on, h))

# From what the lane sees to its slice
# ====================================
#
# The kind of a turn (L.Deed.of of ./lanes_lane.bend) is asked on the slice of the lane, and the runs of ./lanes_pops_turn.bend are on its view. LEMMA said: a question has the same answer on both. LEMMA does: so has a run its end.
# LEMMA same: a question on variables alone does not see that others are set.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_turn_last.bend as Tl

# the lane whose slice begins at start sees v of bs, and its variables vs say where it begins
def Sees(+vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Gc.And({N.fits(Nu.n32(), size) == True{} : Bool}, Gc.And(Sc.Based(vs, start), Sc.View(v, bs, start, size)))

def Local(e: Sh.Exp) -> Data:
  {Sc.Exp.is_local(e) == True{} : Bool}

# LEMMA
def said(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +z: U32, +l: Tl.Long(Me.St{vs, bs}), +ok: Local(e), s: Sees(vs, v, bs, start, size), h: R.Is(e, vs, v, z)) -> {L.Is(e, n, Me.St{vs, bs}) == U32.is_ne(z, 0) : Bool}:
  match s:
    case Tuple{+f, Tuple{+b, +w}}:
      Equal.cong(U32, Bool, a => U32.is_ne(a, 0), L.Ask(e, n, Me.St{vs, bs}), z, Tl.ask.is(e, n, Me.St{vs, bs}, z, l, Sc.exp(e, n, 0, vs, v, bs, start, size, z, f, ok, b, w, h)))

def Ended(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Hp.Ex(Mm.Buffers, cs => Gc.And({L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, Sees(ws, u, cs, start, size)))

def ended(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +start: U32, +size: Nat, +f: {N.fits(Nu.n32(), size) == True{} : Bool}, h: Sc.Ends(L.Does(c, n, Me.St{vs, bs}), start, size, bs, ws, u, 0)) -> Ended(c, n, vs, bs, ws, u, start, size):
  match h:
    case Tuple{+cs, Tuple{a, Tuple{w, Tuple{b, _}}}}:
      (cs, (a, (f, (b, w))))

# LEMMA
def does(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +start: U32, +size: Nat, +ok: {Sc.Code.is_local(c) == True{} : Bool}, s: Sees(vs, v, bs, start, size), run: J.Runs(c, vs, v, ws, u)) -> Ended(c, n, vs, bs, ws, u, start, size):
  match s:
    case Tuple{+f, Tuple{+b, +w}}:
      ended(c, n, vs, bs, ws, u, start, size, f, Sc.slice(c, n, 0, 0, 0, vs, v, bs, start, size, ws, u, 0, f, ok, b, w, run))

# as the kind of a turn has it: the end, or where it began when there is none
def from(+c: Sh.Code, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, e: {L.Does(c, n, x) == Some{y} : Maybe<&2, Me.St>}) -> {L.From(L.Does(c, n, x), z) == y : Me.St}:
  Equal.cong(Maybe<&2, Me.St>, Me.St, m => L.From(m, z), L.Does(c, n, x), Some{y}, e)

# Variables that a question does not read
# ---------------------------------------

# it reads only variables, and none of js
def Far(e: Sh.Exp, +js: List<&2, U32>) -> Bool:
  match e:
    case Sh.Exp.k{_}:
      True{}
    case Sh.Exp.var{+i}:
      Bool.not(Bt.Numbers.has(js, i))
    case Sh.Exp.op{_, x, y}:
      Far(x, js) && Far(y, js)
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.ones{_}:
      False{}
    case Sh.Exp.pick{_, _, _}:
      False{}
    case Sh.Exp.lane{}:
      False{}

def Same(+e: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  {Me.Exp.eval(e, 0, ws, u) == Me.Exp.eval(e, 0, vs, v) : Maybe<&2, U32>}

def same.op(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, ha: Same(a, vs, v, ws, u), hb: Same(b, vs, v, ws, u)) -> Same(Sh.Exp.op{o, a, b}, vs, v, ws, u):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, 0, ws, u), Me.Exp.eval(a, 0, vs, v), ha) : {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, 0, ws, u), d => Me.Bin.eval(o, c, d))) == Me.Exp.eval(Sh.Exp.op{o, a, b}, 0, vs, v) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(b, 0, ws, u), Me.Exp.eval(b, 0, vs, v), hb) : {Maybe.bind(&2, U32, U32, Me.Exp.eval(a, 0, vs, v), +c => Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, c, d))) == Me.Exp.eval(Sh.Exp.op{o, a, b}, 0, vs, v) : Maybe<&2, U32>}
  {==}

def same.of(e: Sh.Exp, +us: Le.Sets(), +vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +js: List<&2, U32>, +r: Le.Room(vs), +a: Le.Yes(Le.Sets.ok(us)), +b: Le.Yes(Le.Sets.of(us, js)), +p: {Far(e, js) == True{} : Bool}) -> Same(e, vs, v, Le.Puts(us, vs), u):
  match e p:
    case Sh.Exp.k{_} _:
      {==}
    case Sh.Exp.var{+i} +q:
      Le.but(us, js, vs, r, a, b)(i)(K.not.t(Bt.Numbers.has(js, i), q))
    case Sh.Exp.op{+o, +x, +y} +q:
      same.op(o, x, y, vs, v, Le.Puts(us, vs), u, same.of(x, us, vs, v, u, js, r, a, b, K.and.l(Far(x, js), Far(y, js), q)), same.of(y, us, vs, v, u, js, r, a, b, K.and.r(Far(x, js), Far(y, js), q)))
    case Sh.Exp.at{+c, +x} no:
      K.ff(Same(Sh.Exp.at{c, x}, vs, v, Le.Puts(us, vs), u), no)
    case Sh.Exp.ones{+x} no:
      K.ff(Same(Sh.Exp.ones{x}, vs, v, Le.Puts(us, vs), u), no)
    case Sh.Exp.pick{+c, +x, +y} no:
      K.ff(Same(Sh.Exp.pick{c, x, y}, vs, v, Le.Puts(us, vs), u), no)
    case Sh.Exp.lane{} no:
      K.ff(Same(Sh.Exp.lane{}, vs, v, Le.Puts(us, vs), u), no)

# LEMMA
def same(+e: Sh.Exp, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +js: List<&2, U32>, +r: Le.Room(vs), +p: {Far(e, js) == True{} : Bool}, j: J.Sets(vs, ws, js)) -> Same(e, vs, v, ws, u):
  match j:
    case Tuple{+us, Tuple{+e0, Tuple{+a, +b}}}:
      %Equal.sym(List<&2, U32>, ws, Le.Puts(us, vs), e0) : Same(e, vs, v, _, u)
      same.of(e, us, vs, v, u, js, r, a, b, p)

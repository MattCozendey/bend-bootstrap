# lanes: steps of a code on known words
# =====================================
#
# The variables and the words are those of rows.bend. ./lanes_show_code.bend and ./lanes_record_code.bend run Show and Record with these steps. A code keeps what it does not write: its writes are a list ps
# on top of those before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/rows.bend as Ro
import ./lanes_clean_code.bend as Cc

# where a code runs: the lane, the known variables over vs, and the known words over bs
type At is Data:
  At{n: U32, us: Le.Sets(), vs: List<&2, U32>, cs: St.Stores(), bs: Mm.Buffers}

def Ev(+c: At, +e: Sh.Exp, +x: U32) -> Data:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      {Ro.Ev(e, n, us, vs, cs, bs) == Some{x} : Maybe<&2, U32>}

def State(+c: At) -> Me.St:
  match c:
    case At{_, us, vs, cs, bs}:
      Me.St{Le.Puts(us, vs), St.After(cs, bs)}

def Run(+d: Sh.Code, +c: At) -> Maybe<&2, Me.St>:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      Me.Code.run(d, n, 0, 0, Le.Puts(us, vs), St.After(cs, bs))

# the code d takes c to e
def Does(+d: Sh.Code, +c: At, +e: At) -> Data:
  {Run(d, c) == Some{State(e)} : Maybe<&2, Me.St>}

# c with the variable i, and with a word
def Setted(+c: At, +i: U32, +x: U32) -> At:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      At{n, Con{Le.Known{i, x}, us}, vs, cs, bs}

def Written(+c: At, +b: U32, +j: U32, +x: U32) -> At:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      At{n, us, vs, Con{St.Store{b, j, x}, cs}, bs}

def Fine(+c: At) -> Data:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      K.P2(Le.Room(vs), K.P2(Le.Yes(Le.Sets.ok(us)), St.There(cs, bs)))

# Values
# ------

def op(+c: At, +o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +a: U32, +b: U32, +z: U32, hx: Ev(c, x, a), hy: Ev(c, y, b), hz: {Me.Bin.eval(o, a, b) == Some{z} : Maybe<&2, U32>}) -> Ev(c, Sh.Exp.op{o, x, y}, z):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(x, n, us, vs, cs, bs), Some{a}, hx) : {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Ro.Ev(y, n, us, vs, cs, bs), j => Me.Bin.eval(o, i, j))) == Some{z} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(y, n, us, vs, cs, bs), Some{b}, hy) : {Maybe.bind(&2, U32, U32, _, j => Me.Bin.eval(o, a, j)) == Some{z} : Maybe<&2, U32>}
      hz

def pick(+c: At, +t: Sh.Exp, +x: Sh.Exp, +y: Sh.Exp, +q: U32, +a: U32, +b: U32, ht: Ev(c, t, q), hx: Ev(c, x, a), hy: Ev(c, y, b)) -> Ev(c, Sh.Exp.pick{t, x, y}, Me.Pick(q, a, b)):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(t, n, us, vs, cs, bs), Some{q}, ht) : {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Ro.Ev(x, n, us, vs, cs, bs), +j => Maybe.bind(&2, U32, U32, Ro.Ev(y, n, us, vs, cs, bs), k => Some{Me.Pick(i, j, k)}))) == Some{Me.Pick(q, a, b)} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(x, n, us, vs, cs, bs), Some{a}, hx) : {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Ro.Ev(y, n, us, vs, cs, bs), k => Some{Me.Pick(q, j, k)})) == Some{Me.Pick(q, a, b)} : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(y, n, us, vs, cs, bs), Some{b}, hy) : {Maybe.bind(&2, U32, U32, _, k => Some{Me.Pick(q, a, k)}) == Some{Me.Pick(q, a, b)} : Maybe<&2, U32>}
      {==}

# the word at the place that i says
def Reads(+c: At, +b: U32, +j: U32, +x: U32) -> Data:
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      {St.Get(cs, bs, b, j) == Some{x} : Maybe<&2, U32>}

def at(+c: At, +b: U32, +i: Sh.Exp, +j: U32, +x: U32, hi: Ev(c, i, j), hx: Reads(c, b, j, x)) -> Ev(c, Sh.Exp.at{b, i}, x):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      %Equal.sym(Maybe<&2, U32>, Ro.Ev(i, n, us, vs, cs, bs), Some{j}, hi) : {Maybe.bind(&2, U32, U32, _, k => St.Get(cs, bs, b, k)) == Some{x} : Maybe<&2, U32>}
      hx

# Steps
# -----

# the place is in the buffers
def In(+c: At, +b: U32, +j: U32) -> Data:
  match c:
    case At{_, _, _, _, +bs}:
      W.In(bs, b, j)

def fine.set(+c: At, +i: U32, +x: U32, f: Fine(c), o: Le.Yes(Le.Ok(i))) -> Fine(Setted(c, i, x)):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      (r, (g, t)) = f
      (r, (K.and.i(Le.Ok(i), Le.Sets.ok(us), o, g), t))

def fine.put(+c: At, +b: U32, +j: U32, +x: U32, f: Fine(c), i: In(c, b, j)) -> Fine(Written(c, b, j, x)):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      (r, (g, t)) = f
      (r, (g, (i, t)))

def set(+c: At, +i: U32, +e: Sh.Exp, +d: Sh.Code, +x: U32, +z: At, +f: Fine(c), h: Ev(c, e, x), next: Does(d, Setted(c, i, x), z)) -> Does(Sh.Code.set{i, e, d}, c, z):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      (+r, (+g, +t)) = f
      Equal.trans(Maybe<&2, Me.St>, Run(Sh.Code.set{i, e, d}, At{n, us, vs, cs, bs}), Run(d, At{n, Con{Le.Known{i, x}, us}, vs, cs, bs}), Some{State(z)}, Ro.set(i, e, d, n, us, vs, cs, bs, x, r, g, t, h), next)

def put(+c: At, +b: U32, +i: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +j: U32, +x: U32, +z: At, +f: Fine(c), hi: Ev(c, i, j), he: Ev(c, e, x), hj: In(c, b, j), next: Does(d, Written(c, b, j, x), z)) -> Does(Sh.Code.put{b, i, e, d}, c, z):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      (+r, (+g, +t)) = f
      Equal.trans(Maybe<&2, Me.St>, Run(Sh.Code.put{b, i, e, d}, At{n, us, vs, cs, bs}), Run(d, At{n, us, vs, Con{St.Store{b, j, x}, cs}, bs}), Some{State(z)}, Ro.put(b, i, e, d, n, us, vs, cs, bs, j, x, r, g, t, hi, he, hj), next)

def end(+c: At) -> Does(Sh.Code.end{}, c, c):
  match c:
    case At{+n, +us, +vs, +cs, +bs}:
      {==}

# a, and then d. The lane, vs and bs are the same
def seq(+a: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +us: Le.Sets(), +cs: St.Stores(), +ws: Le.Sets(), +ds: St.Stores(), +z: At, ha: Does(a, At{n, us, vs, cs, bs}, At{n, ws, vs, ds, bs}), hd: Does(d, At{n, ws, vs, ds, bs}, z)) -> Does(G.Seq(a, d), At{n, us, vs, cs, bs}, z):
  Equal.trans(Maybe<&2, Me.St>, Run(G.Seq(a, d), At{n, us, vs, cs, bs}), Run(d, At{n, ws, vs, ds, bs}), Some{State(z)},
    Ro.seq(1, a, Ma.End(), d, n, Le.Puts(us, vs), St.After(cs, bs), Le.Puts(ws, vs), St.After(ds, bs), {==}, ha), hd)

# a question that is answered with q, and nothing after it
def ask(q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: At, +x: U32, +z: At, +f: Fine(c), h: Ev(c, t, x), +e: {U32.is_ne(x, 0) == q : Bool}, next: Does(Bool.pick(Sh.Code, q, a, b), c, z)) -> Does(Sh.Code.if{t, a, b, Ma.End()}, c, z):
  match q c:
    case True{} At{+n, +us, +vs, +cs, +bs}:
      (+r, (+g, +k)) = f
      +vz = Le.Puts(us, vs)
      +bz = St.After(cs, bs)
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{t, a, b, Ma.End()}, n, 0, 0, vz, bz), Me.St.then(Me.Code.run(a, n, 0, 0, vz, bz), ws => ds => Some{Me.St{ws, ds}}), Some{State(z)}, Ro.ask(True{}, t, a, b, Ma.End(), n, us, vs, cs, bs, x, r, g, k, h, e),
        Equal.trans(Maybe<&2, Me.St>, Me.St.then(Me.Code.run(a, n, 0, 0, vz, bz), ws => ds => Some{Me.St{ws, ds}}), Me.Code.run(a, n, 0, 0, vz, bz), Some{State(z)}, Ro.then.end(Me.Code.run(a, n, 0, 0, vz, bz)), next))
    case False{} At{+n, +us, +vs, +cs, +bs}:
      (+r, (+g, +k)) = f
      +vz = Le.Puts(us, vs)
      +bz = St.After(cs, bs)
      Equal.trans(Maybe<&2, Me.St>, Me.Code.run(Sh.Code.if{t, a, b, Ma.End()}, n, 0, 0, vz, bz), Me.St.then(Me.Code.run(b, n, 0, 0, vz, bz), ws => ds => Some{Me.St{ws, ds}}), Some{State(z)}, Ro.ask(False{}, t, a, b, Ma.End(), n, us, vs, cs, bs, x, r, g, k, h, e),
        Equal.trans(Maybe<&2, Me.St>, Me.St.then(Me.Code.run(b, n, 0, 0, vz, bz), ws => ds => Some{Me.St{ws, ds}}), Me.Code.run(b, n, 0, 0, vz, bz), Some{State(z)}, Ro.then.end(Me.Code.run(b, n, 0, 0, vz, bz)), next))

# Writes on top
# -------------

def Over(ps: St.Stores(), cs: St.Stores()) -> St.Stores():
  match ps:
    case Nil{}:
      cs
    case Con{p, rest}:
      Con{p, Over(rest, cs)}

# each of ps is a register
def Lows(ps: St.Stores()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{St.Store{_, i, _}, rest}:
      Bool.and(Bool.not(U32.is_le(64, i)), Lows(rest))

def false.of(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  St.not.false(b, h)

def same.far(+c: U32, +j: U32, +b: U32, +i: U32, h: {U32.is_le(64, i) == True{} : Bool}, l: {U32.is_le(64, j) == False{} : Bool}) -> {St.Same(c, j, b, i) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, No.eq.sym(i, j, False{}, Cc.far(i, j, h, l))) : {Bool.and(U32.is_eq(c, b), _) == False{} : Bool}
  K.and.f(U32.is_eq(c, b))

# a word from 64 on is under them as it was
def far(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, +h: {U32.is_le(64, i) == True{} : Bool}, +l: {Lows(ps) == True{} : Bool}) -> {St.Get(Over(ps, cs), bs, b, i) == St.Get(cs, bs, b, i) : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest}:
      %Equal.sym(Bool, St.Same(c, j, b, i), False{}, same.far(c, j, b, i, h, false.of(U32.is_le(64, j), K.and.l(Bool.not(U32.is_le(64, j)), Lows(rest), l)))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(Over(rest, cs), bs, b, i)) == St.Get(cs, bs, b, i) : Maybe<&2, U32>}
      far(rest, cs, bs, b, i, h, K.and.r(Bool.not(U32.is_le(64, j)), Lows(rest), l))

# Answers
# -------

def bit(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  Le.bit.ne(b)

def both(a: Bool, b: Bool) -> {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == Bool.and(a, b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def one(a: Bool, b: Bool) -> {U32.is_ne(U32.or(Me.Bit(a), Me.Bit(b)), 0) == Bool.or(a, b) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def pick.bit(q: Bool, +a: Bool, +b: Bool) -> {Bool.pick(U32, q, Me.Bit(a), Me.Bit(b)) == Me.Bit(Bool.pick(Bool, q, a, b)) : U32}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def over.two(as: St.Stores(), +ps: St.Stores(), +cs: St.Stores()) -> {Over(Over(as, ps), cs) == Over(as, Over(ps, cs)) : St.Stores()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, rest}:
      Equal.cong(St.Stores(), St.Stores(), l => Con{a, l}, Over(Over(rest, ps), cs), Over(rest, Over(ps, cs)), over.two(rest, ps, cs))

# a word that no write of ps is to is under them as it was
def not.over(ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, +h: {St.Not(ps, b, i) == True{} : Bool}) -> {St.Get(Over(ps, cs), bs, b, i) == St.Get(cs, bs, b, i) : Maybe<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest}:
      %Equal.sym(Bool, St.Same(c, j, b, i), False{}, false.of(St.Same(c, j, b, i), K.and.l(Bool.not(St.Same(c, j, b, i)), St.Not(rest, b, i), h))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, St.Get(Over(rest, cs), bs, b, i)) == St.Get(cs, bs, b, i) : Maybe<&2, U32>}
      not.over(rest, cs, bs, b, i, K.and.r(Bool.not(St.Same(c, j, b, i)), St.Not(rest, b, i), h))

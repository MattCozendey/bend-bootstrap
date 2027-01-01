# A helper that comes to the arrays gives up
# =========================================
#
# A helper has no arrays: at flat_set, and at a flat_get of a word that is none of the first ones, its pass sets Fail. So a pass that does not fail (Goes) comes to none of them: LEMMA set, LEMMA get. What is left is a word that it reads as 0 (Header of ./lanes_inside_mute.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as Ha
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/work_away_end.bend as We
import ../../Machine/proofs/group_quits.bend as Qu
import ../../Machine/proofs/touched.bend as To
import ../../Shader/proofs/exp.bend as X
import ./lanes_learn_begins.bend as Lb
import ../../Machine/proofs/wait.bend as Wt
import ../../../shared/word.bend as Wd
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/operand.bend as O
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_asks_plain.bend as Ap
import ./lane_group.bend as Lg
import ./lanes_turn_last.bend as Tl
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_turned.bend as Td

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The pass does not fail
# ----------------------

def Fails(q: L.Deed) -> Bool:
  match q:
    case L.Deed.fails{}:
      True{}
    case _:
      False{}

def Goes(q: L.Deed) -> Data:
  No(Fails(q))

def sure(b: Bool, +d: L.Deed, h: Goes(L.Deed.pick(b, L.Deed.fails{}, d))) -> No(b):
  match b:
    case True{}:
      h
    case False{}:
      {==}

# as quit.end of ./lanes_inside_mute.bend, for each kind but fails
def quit.end(+n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: Vs(), +y: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +hf: S.Vars.has(ws, G.Fail(), 1), h: V.Ended(G.Group.pass(), n, vs, bs, ws, y, start, size), mu: Goes(L.Deed.of(n, Me.St{vs, bs}))) -> Empty:
  (+cs, h1) = h
  (+e, +se) = h1
  +x = {Me.St{vs, bs} : Me.St}
  +z = {Me.St{ws, cs} : Me.St}
  +lz = {(%V.from(G.Group.pass(), n, x, z, x, e) : Tl.Long(_); Tl.len(G.Group.pass(), n, x, l)) : Tl.Long(Me.St{ws, cs})}
  +no = sure(L.Is(G.V(G.Fail()), n, L.From(L.Does(G.Group.pass(), n, x), x)), L.Deed.op(n, L.From(L.Does(L.Fetch.code(), n, x), x)), mu)
  K.ft(Empty, Equal.trans(Bool, True{}, L.Is(G.V(G.Fail()), n, z), False{}, Equal.sym(Bool, L.Is(G.V(G.Fail()), n, z), True{}, V.said(G.V(G.Fail()), n, ws, y, cs, start, size, 1, lz, {==}, se, hf)),
    (%V.from(G.Group.pass(), n, x, z, x, e) : No(L.Is(G.V(G.Fail()), n, _)); no)))

# The lane at its operation
# -------------------------

# the lane with the number me before its pass. w: how many lanes there are
def Lane(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32) -> Data:
  Gc.And(Gc.And(V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs})), Gc.And(Gt.Full(vm), Td.Mine(more, w, me)))

def ctx.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, la: Lane(vm, more, v, bs, start, size, w, me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), y, start, size)) -> Hp.Ex(Mm.Buffers, b1 => Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w)):
  match la e:
    case Tuple{Tuple{+se, +l}, Tuple{+full, Tuple{Tuple{Tuple{+g0, _}, Tuple{_, +hw}}, _}}} Tuple{+b1, Tuple{+e, +s1}}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      +us = Gt.Lane.vars(xs, more)
      +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h)
      (b1, ((s1, (%V.from(L.Fetch.code(), n, x, Me.St{us, b1}, x, e) : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l))), (Gt.own(xs, more, G.Goes(), 0, f1, {==}, g0), Gt.own(xs, more, G.Vars(), w, f1, {==}, hw))))

def ctx(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y)) -> Hp.Ex(Mm.Buffers, b1 => Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w)):
  ((+se, _), (+full, _)) = la
  ctx.of(n, vm, more, v, bs, start, size, w, me, xs, y, la, h, V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), y, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h)))

def quits.end(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +k: U32, +xs: Vs(), +y: Mm.Buffers, +full: Gt.Full(vm), +st: Gt.Own(more, G.Stage(), 0), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), Gt.Lane.vars(xs, more), y, k),
  mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), ca: Mu.Cases(k, Gt.Lane.vars(xs, more), y), fe: Mu.Fell(Gt.Lane.vars(xs, more), y)) -> Empty:
  (+ws, fe1) = fe
  (+f, +hf) = fe1
  quit.end(n, Gt.Lane.vars(vm, more), v, bs, start, size, ws, y, l, hf, V.does(G.Group.pass(), n, Gt.Lane.vars(vm, more), v, bs, ws, y, start, size, Gt.pass.local(), se, Mu.quit.turn(vm, more, v, k, xs, y, ws, full, st, h, a, ca, f)), mu)

# LEMMA. The operation k does not give up
def quits(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +k: U32, +xs: Vs(), +y: Mm.Buffers, +b1: Mm.Buffers, la: Lane(vm, more, v, bs, start, size, w, me), +c: Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, k), +b: Yes(Mu.Between(k)), +ca: Mu.Cases(k, Gt.Lane.vars(xs, more), y)) -> Empty:
  match la:
    case Tuple{Tuple{+se, +l}, Tuple{+full, Tuple{Tuple{Tuple{+g0, +a0}, Tuple{+st, _}}, _}}}:
      +us = Gt.Lane.vars(xs, more)
      +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h)
      +a1 = Gt.wide.exp(Mu.Num(), xs, more, y, k, a)
      quits.end(n, vm, more, v, bs, start, size, k, xs, y, full, st, se, l, h, a1, mu, ca,
        Mu.fell(us, y, k, Mu.c.room(us, y, b1, start, size, w, c), Gt.own(xs, more, G.Goes(), 0, f1, {==}, g0), Gt.own(xs, more, G.Again(), 0, f1, {==}, a0), Mu.many(Gt.Lane.vars(vm, more), v, us, y, T.room(Gt.Lane.vars(vm, more), l), Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h)), a1,
          K.not.t(U32.is_lt(k, 6), K.and.l(Bool.not(U32.is_lt(k, 6)), U32.is_lt(k, 71), b)), K.and.r(Bool.not(U32.is_lt(k, 6)), U32.is_lt(k, 71), b)))

# A helper
# --------

def Help.er(+me: U32) -> Data:
  No(U32.is_eq(me, 0))

def lent.if(b: Bool, +z: U32, +xs: Vs(), +more: Vs(), +y: Mm.Buffers, +me: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), +ne: Help.er(me), +h: R.Is(G.Lent(), Gt.Lane.vars(xs, more), y, z), +e: {U32.is_ne(z, 0) == b : Bool}) -> Yes(U32.is_ne(z, 0)):
  match b:
    case True{}:
      e
    case False{}:
      K.ff(Yes(U32.is_ne(z, 0)), Equal.trans(Bool, False{}, U32.is_eq(me, 0), True{}, Equal.sym(Bool, U32.is_eq(me, 0), False{}, ne),
        (%Equal.sym(U32, me, 0, Td.first(xs, more, y, me, f, o, (%Mu.zero.is(U32.is_eq(z, 0), z, {==}, e) : R.Is(G.Lent(), Gt.Lane.vars(xs, more), y, _); h))) : Yes(U32.is_eq(_, 0)); {==})))

def alone.of(+d: Sh.Code, +k: U32, +xs: Vs(), +more: Vs(), +y: Mm.Buffers, +me: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), +ne: Help.er(me), wo: Mu.Worth(G.Lent(), Gt.Lane.vars(xs, more), y)) -> Gt.Runs(G.Alone(d), k, k, Gt.Lane.vars(xs, more), y, Mu.Gave(Gt.Lane.vars(xs, more)), y):
  (+z, +h) = wo
  Mu.quit.run(G.Lent(), d, k, k, z, Gt.Lane.vars(xs, more), y, h, lent.if(U32.is_ne(z, 0), z, xs, more, y, me, f, o, ne, h, {==}))

# the code before d gives up
def alone(+d: Sh.Code, +k: U32, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +b1: Mm.Buffers, la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +c: Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y)) -> Gt.Runs(G.Alone(d), k, k, Gt.Lane.vars(xs, more), y, Mu.Gave(Gt.Lane.vars(xs, more)), y):
  match la:
    case Tuple{_, Tuple{+full, Tuple{_, +o}}}:
      alone.of(d, k, xs, more, y, me, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h), o, ne, Mu.worth(G.Lent(), n, Gt.Lane.vars(xs, more), y, b1, start, size, w, c, {==}))

def set.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_set{})), c: Hp.Ex(Mm.Buffers, b1 => Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w))) -> Empty:
  (+b1, +c) = c
  +k = Ma.Op.number(Ma.Op.flat_set{})
  quits(n, vm, more, v, bs, start, size, w, me, k, xs, y, b1, la, c, mu, h, a, {==}, alone(Ma.Let(G.Flat(), Ma.K(1), Ma.Op.code(Ma.Op.flat_set{})), k, n, vm, more, v, bs, start, size, w, me, xs, y, b1, la, ne, c, h))

# LEMMA
def set(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_set{}))) -> Empty:
  set.of(n, vm, more, v, bs, start, size, w, me, xs, y, la, ne, mu, h, a, ctx(n, vm, more, v, bs, start, size, w, me, xs, y, la, h))

def get.if(b: Bool, +z: U32, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +b1: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_get{})), +c: Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w), +hz: R.Is(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y, z), +e: {U32.is_ne(z, 0) == b : Bool}) -> Mu.Header(Gt.Lane.vars(xs, more), y):
  match b:
    case True{}:
      (z, (hz, e))
    case False{}:
      +k = Ma.Op.number(Ma.Op.flat_get{})
      +d = Ma.Op.code(Ma.Op.flat_get{})
      +us = Gt.Lane.vars(xs, more)
      Empty.absurd(Mu.Header(Gt.Lane.vars(xs, more), y), quits(n, vm, more, v, bs, start, size, w, me, k, xs, y, b1, la, c, mu, h, a, {==},
        Gt.skip(Gt.Arrays.test(), Gt.Heads(d), G.Alone(d), k, k, us, y, Mu.Gave(us), y, (%Mu.zero.is(U32.is_eq(z, 0), z, {==}, e) : R.Is(Gt.Arrays.test(), us, y, _); hz), alone(d, k, n, vm, more, v, bs, start, size, w, me, xs, y, b1, la, ne, c, h))))

def get.at(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +b1: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_get{})), +c: Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w), wo: Mu.Worth(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y)) -> Mu.Header(Gt.Lane.vars(xs, more), y):
  (+z, +hz) = wo
  get.if(U32.is_ne(z, 0), z, n, vm, more, v, bs, start, size, w, me, xs, y, b1, la, ne, mu, h, a, c, hz, {==})

def get.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_get{})), c: Hp.Ex(Mm.Buffers, b1 => Mu.Ctx(Gt.Lane.vars(xs, more), y, b1, start, size, w))) -> Mu.Header(Gt.Lane.vars(xs, more), y):
  (+b1, +c) = c
  get.at(n, vm, more, v, bs, start, size, w, me, xs, y, b1, la, ne, mu, h, a, c, Mu.worth(Gt.Arrays.test(), n, Gt.Lane.vars(xs, more), y, b1, start, size, w, c, {==}))

# LEMMA
def get(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +me: U32, +xs: Vs(), +y: Mm.Buffers, +la: Lane(vm, more, v, bs, start, size, w, me), +ne: Help.er(me), +mu: Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Mu.Num(), xs, y, Ma.Op.number(Ma.Op.flat_get{}))) -> Mu.Header(Gt.Lane.vars(xs, more), y):
  get.of(n, vm, more, v, bs, start, size, w, me, xs, y, la, ne, mu, h, a, ctx(n, vm, more, v, bs, start, size, w, me, xs, y, la, h))

# LEMMA
def helper(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +me: U32, +xs: Vs(), +y: Mm.Buffers, +full: Gt.Full(vm), +o: Gt.Own(more, G.Me(), me), +ne: Help.er(me), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y)) -> Mu.Helper(Gt.Lane.vars(xs, more), y):
  (me, (Gt.own(xs, more, G.Me(), me, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h), {==}, o), (%Equal.sym(Bool, U32.is_eq(me, 0), False{}, ne) : Yes(Bool.not(_)); {==})))

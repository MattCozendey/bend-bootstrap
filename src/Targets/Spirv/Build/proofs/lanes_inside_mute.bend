# A turn of which the group sees nothing
# =======================================
#
# When the kind of a turn is plain or arrays (L.Deed.of of ./lanes_lane.bend), its operation has nothing to do with forks: Mid.quiet of ../../Machine/proofs/group_turn.bend. LEMMA mute: from the kind, on the view of the lane. One
# turn is not like that: a lane that does not have the arrays reads 0 where they would be (Heads).
#
# A jump looks at the flags of the frame that it is given. When this word is not there, the turn has no end, and the kind says nothing: Frames says that it is there.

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

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The kinds
# ---------

def Is(q: L.Deed) -> Bool:
  match q:
    case L.Deed.plain{}:
      True{}
    case L.Deed.arrays{}:
      True{}
    case _:
      False{}

def Mute(q: L.Deed) -> Data:
  Yes(Is(q))

def Never(q: L.Deed) -> Data:
  No(Is(q))

def clash(-A: Data, +q: L.Deed, h: Mute(q), n: Never(q)) -> A:
  K.ft(A, Equal.trans(Bool, True{}, Is(q), False{}, Equal.sym(Bool, Is(q), True{}, h), n))

def pick(b: Bool, a: L.Deed, c: L.Deed, h: Never(a), g: Never(c)) -> Never(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      h
    case False{}:
      g

def frame(+n: U32, +x: Me.St, +y: Me.St) -> Never(L.Deed.frame(n, x, y)):
  pick(L.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x), L.Deed.pick(L.Is(G.V(G.Join()), n, x), L.Deed.skips{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{})), L.Deed.pick(L.Is(G.V(G.Join()), n, x), L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}))), L.Deed.notes{}), pick(L.Is(G.V(G.Join()), n, x), L.Deed.skips{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{}), {==}, pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}), {==}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}, pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, {==}, {==}), {==})), {==})), pick(L.Is(G.V(G.Join()), n, x), L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}))), L.Deed.notes{}, pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), {==}, pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), {==}, pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, {==}, {==}))), {==}))

def jump(+n: U32, +x: Me.St, +y: Me.St) -> Never(L.Deed.jump(n, x, y)):
  pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, x), L.Deed.collected{}, L.Deed.pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), {==}, pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), {==}, pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, frame(n, x, y), {==})))

def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Never(L.Deed.after(n, x, y, z)):
  +on = L.Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)
  pick(on && L.Is(G.Due(), n, z), L.Deed.halts{}, L.Deed.pick(on && L.Is(G.Soon(), n, z), L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y)))), {==}, pick(on && L.Is(G.Soon(), n, z), L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y))), pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, {==}, {==}), pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y)), {==}, pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y), {==}, jump(n, x, y)))))

def keyed(+n: U32, +x: Me.St, +y: Me.St) -> Never(L.Deed.keyed(n, x, y)):
  after(n, x, y, L.From(L.Does(L.Op.code(), n, y), y))

def jumps(+n: U32, +x: Me.St) -> Never(L.Deed.jumps(n, x)):
  pick(L.Is(G.Safe(), n, x), L.Deed.keyed(n, L.From(L.Does(L.Keys.code(), n, x), x), L.From(L.Does(L.Before.code(), n, x), x)), L.Deed.inner{}, keyed(n, L.From(L.Does(L.Keys.code(), n, x), x), L.From(L.Does(L.Before.code(), n, x), x)), {==})

def first(b: Bool, +a: L.Deed, +c: L.Deed, y: Yes(b), h: Mute(L.Deed.pick(b, a, c))) -> Mute(a):
  match b:
    case True{}:
      h
    case False{}:
      K.ff(Mute(a), y)

def second(b: Bool, +a: L.Deed, +c: L.Deed, y: No(b), h: Mute(L.Deed.pick(b, a, c))) -> Mute(c):
  match b:
    case True{}:
      K.ft(Mute(c), y)
    case False{}:
      h

# the first one is never the kind, so the test said no
def says(-A: Data, b: Bool, +a: L.Deed, +c: L.Deed, n: Never(a), h: Mute(L.Deed.pick(b, a, c)), y: Yes(b)) -> A:
  match b:
    case True{}:
      clash(A, a, h, n)
    case False{}:
      K.ff(A, y)

# A lane that gives its work up
# -----------------------------

def Gave(+us: Vs()) -> Vs():
  Me.With(U32, Me.With(U32, us, G.Fail(), 0, 1), Ma.Run(), 0, 0)

def Gs() -> Le.Sets():
  [Le.Known{Ma.Run(), 0}, Le.Known{G.Fail(), 1}]

def Fell(+us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), ws => Gc.And(Gt.Runs(Gt.Group.tail(), 0, 0, Gave(us), v, ws, v), S.Vars.has(ws, G.Fail(), 1)))

def Num() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def fell.pc(b: Bool, +us: Vs(), +nx: U32, +l: U32, +r: Le.Room(us)) -> S.Vars.has(Bool.pick(Vs(), b, Me.With(U32, Me.With(U32, Gave(us), Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(l, 1)), Me.With(U32, Me.With(U32, Gave(us), Ma.Pc(), 0, nx), Ma.Run(), 0, 0)), G.Fail(), 1):
  match b:
    case True{}:
      Le.knows(Con{Le.Known{Ma.Left(), U32.sub(l, 1)}, Con{Le.Known{Ma.Pc(), nx}, Gs()}}, us, G.Fail(), 1, r, {==}, {==})
    case False{}:
      Le.knows(Con{Le.Known{Ma.Run(), 0}, Con{Le.Known{Ma.Pc(), nx}, Gs()}}, us, G.Fail(), 1, r, {==}, {==})

def still(+us: Vs(), +i: U32, +x: U32, +r: Le.Room(us), +e: {Le.Look(Gs(), us, i) == Me.At(U32, us, i, 0) : Maybe<&2, U32>}, h: S.Vars.has(us, i, x)) -> S.Vars.has(Gave(us), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Gave(us), i, 0), Le.Look(Gs(), us, i), Some{x}, Le.look(Gs(), us, i, r, {==}), Equal.trans(Maybe<&2, U32>, Le.Look(Gs(), us, i), Me.At(U32, us, i, 0), Some{x}, e, h))

# LEMMA. k: the number of the operation
def fell(+us: Vs(), +v: Mm.Buffers, +k: U32, +r: Le.Room(us), +g0: S.Vars.has(us, G.Goes(), 0), +a0: S.Vars.has(us, G.Again(), 0), +m0: S.Vars.has(us, Ma.Many.var(), 0), +a: R.Is(Num(), us, v, k), +lo: No(U32.is_lt(k, 6)), +hi: Yes(U32.is_lt(k, 71))) -> Fell(us, v):
  +nx = T.D(us, Ma.Next())
  +l = T.D(us, Ma.Left())
  +W = Gave(us)
  +ws = Qu.Tail.vars(W, nx, l)
  +num = Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Num(), 0, W, v), Me.Exp.eval(Num(), 0, us, v), Some{k}, Le.ev(Num(), 0, Gs(), us, v, r, {==}), a)
  (ws, (Gt.both(G.When(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())), Ma.Tested(Ks.Turn.tail()), 0, 0, W, v, W, v, ws, v,
    Gt.leave(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()), 0, 0, W, v, 0, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), W, v, 0, 0, 0, still(us, G.Goes(), 0, r, {==}, g0), still(us, G.Again(), 0, r, {==}, a0), {==}), {==}),
    Lb.tested(W, v, nx, l, k, num, lo, hi, still(us, Ma.Next(), nx, r, {==}, T.held(us, Ma.Next(), r, {==})), still(us, Ma.Left(), l, r, {==}, T.held(us, Ma.Left(), r, {==})), still(us, Ma.Many.var(), 0, r, {==}, m0))), fell.pc(U32.is_ne(l, 0), us, nx, l, r)))

# The head of a turn
# ------------------

def Zero.k(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{+x}:
      U32.is_eq(x, 0)
    case _:
      False{}

# the code sets the variable w to 0, and then leaves it
def Clears(c: Sh.Code, +w: U32) -> Bool:
  match c:
    case Sh.Code.set{+j, +e, +d}:
      Bool.pick(Bool, U32.is_eq(j, w), Zero.k(e) && To.Code.leaves(d, [w]), Clears(d, w))
    case _:
      False{}

def zero.k(e: Sh.Exp, +a: U32, +vs: Vs(), +v: Mm.Buffers, h: Yes(Zero.k(e)), g: {Me.Exp.eval(e, 0, vs, v) == Some{a} : Maybe<&2, U32>}) -> {a == 0 : U32}:
  match e:
    case Sh.Exp.k{+x}:
      Equal.trans(U32, a, x, 0, K.some.inj(U32, a, x, Equal.sym(Maybe<&2, U32>, Some{x}, Some{a}, g)), Q.eq.of(x, 0, h))
    case Sh.Exp.var{_}:
      K.ff({a == 0 : U32}, h)
    case Sh.Exp.op{_, _, _}:
      K.ff({a == 0 : U32}, h)
    case Sh.Exp.at{_, _}:
      K.ff({a == 0 : U32}, h)
    case Sh.Exp.ones{_}:
      K.ff({a == 0 : U32}, h)
    case Sh.Exp.pick{_, _, _}:
      K.ff({a == 0 : U32}, h)
    case Sh.Exp.lane{}:
      K.ff({a == 0 : U32}, h)

def clears.if(b: Bool, +j: U32, +e: Sh.Exp, +d: Sh.Code, +w: U32, +a: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +eq: {U32.is_eq(j, w) == b : Bool}, ok: Yes(Bool.pick(Bool, b, Zero.k(e) && To.Code.leaves(d, [w]), Clears(d, w))), +t: Le.There(vs, w), +g: {Me.Exp.eval(e, 0, vs, v) == Some{a} : Maybe<&2, U32>},
  run: Gt.Runs(d, 0, 0, Me.With(U32, vs, j, 0, a), v, ws, u), next: Yes(Clears(d, w)) -> Gt.Runs(d, 0, 0, Me.With(U32, vs, j, 0, a), v, ws, u) -> S.Vars.has(ws, w, 0)) -> S.Vars.has(ws, w, 0):
  match b:
    case True{}:
      +xs = {Me.With(U32, vs, j, 0, a) : Vs()}
      +ok2 = {ok : Yes(Zero.k(e) && To.Code.leaves(d, [w]))}
      Lg.left.one(xs, ws, w, 0, To.kept(d, 0, 0, 0, [w], xs, xs, v, Me.St{ws, u}, run, K.and.r(Zero.k(e), To.Code.leaves(d, [w]), ok2), To.kept.all([w], xs)),
        (%zero.k(e, a, vs, v, K.and.l(Zero.k(e), To.Code.leaves(d, [w]), ok2), g) : S.Vars.has(Me.With(U32, vs, j, 0, a), w, _); %Q.eq.of(j, w, eq) : S.Vars.has(Me.With(U32, vs, j, 0, a), _, a); Le.with.same(vs, j, 0, a, (%Equal.sym(U32, j, w, Q.eq.of(j, w, eq)) : Le.There(vs, _); t))))
    case False{}:
      next(ok)(run)

def clears(c: Sh.Code, +w: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: Yes(Clears(c, w)), +t: Le.There(vs, w), run: Gt.Runs(c, 0, 0, vs, v, ws, u)) -> S.Vars.has(ws, w, 0):
  match c:
    case Sh.Code.set{+j, +e, +d}:
      X.given(U32, Me.St, S.Vars.has(ws, w, 0), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, 0, 0, Me.With(U32, vs, j, 0, x), v), Me.St{ws, u}, run, +a => +g => r =>
        clears.if(U32.is_eq(j, w), j, e, d, w, a, vs, v, ws, u, {==}, ok, t, g, r, o => q => clears(d, w, Me.With(U32, vs, j, 0, a), v, ws, u, o, Le.there.with(vs, j, a, w, t), q)))
    case Sh.Code.end{}:
      K.ff(S.Vars.has(ws, w, 0), ok)
    case Sh.Code.put{_, _, _, _}:
      K.ff(S.Vars.has(ws, w, 0), ok)
    case Sh.Code.if{_, _, _, _}:
      K.ff(S.Vars.has(ws, w, 0), ok)
    case Sh.Code.switch{_, _, _}:
      K.ff(S.Vars.has(ws, w, 0), ok)
    case Sh.Code.case{_, _}:
      K.ff(S.Vars.has(ws, w, 0), ok)

# after the head nothing is given
def many(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +r: Le.Room(vs), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> S.Vars.has(ws, Ma.Many.var(), 0):
  clears(Ks.Turn.head(), Ma.Many.var(), vs, v, ws, u, {==}, Le.there(vs, Ma.Many.var(), r, {==}), run)

# What the questions say
# ----------------------

# the lane that begins at start sees v of the buffers bs, and has the variables us; w: how many lanes there are
def Ctx(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32) -> Data:
  Gc.And(Gc.And(V.Sees(us, v, bs, start, size), Tl.Long(Me.St{us, bs})), Gc.And(S.Vars.has(us, G.Goes(), 0), S.Vars.has(us, G.Vars(), w)))

def c.sees(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, c: Ctx(us, v, bs, start, size, w)) -> V.Sees(us, v, bs, start, size):
  ((a, b), (d, e)) = c
  a

def c.long(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, c: Ctx(us, v, bs, start, size, w)) -> Tl.Long(Me.St{us, bs}):
  ((a, b), (d, e)) = c
  b

def c.goes(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, c: Ctx(us, v, bs, start, size, w)) -> S.Vars.has(us, G.Goes(), 0):
  ((a, b), (d, e)) = c
  d

def c.vars(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, c: Ctx(us, v, bs, start, size, w)) -> S.Vars.has(us, G.Vars(), w):
  ((a, b), (d, e)) = c
  e

def c.room(+us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w)) -> Le.Room(us):
  T.room(us, c.long(us, v, bs, start, size, w, c))

def Worth(+e: Sh.Exp, +us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => R.Is(e, us, v, z))

def worth.of(+e: Sh.Exp, +n: U32, +us: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, h: Ap.Value(e, n, us, bs, v)) -> Worth(e, us, v):
  (+z, h1) = h
  (a, b) = h1
  (z, b)

# a question on variables has an answer
def worth(+e: Sh.Exp, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +p: Yes(Ap.Plain(e))) -> Worth(e, us, v):
  worth.of(e, n, us, bs, v, Ap.value(e, n, us, bs, v, w, c.room(us, v, bs, start, size, w, c), c.vars(us, v, bs, start, size, w, c), p))

# what the lane says to a question, when its value is z
def says.is(+e: Sh.Exp, +z: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +o: V.Local(e), h: R.Is(e, us, v, z)) -> {L.Is(e, n, Me.St{us, bs}) == U32.is_ne(z, 0) : Bool}:
  V.said(e, n, us, v, bs, start, size, z, c.long(us, v, bs, start, size, w, c), o, c.sees(us, v, bs, start, size, w, c), h)

# the number of the operation is that of p, or not
def is.op(+p: Ma.Op, +k: U32, +b: Bool, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +o: V.Local(L.Op.exp(p)), e: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(p))), 0) == b : Bool}) -> {L.Is(L.Op.exp(p), n, Me.St{us, bs}) == b : Bool}:
  Equal.trans(Bool, L.Is(L.Op.exp(p), n, Me.St{us, bs}), U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(p))), 0), b,
    says.is(L.Op.exp(p), Me.Bit(U32.is_eq(k, Ma.Op.number(p))), n, us, v, bs, start, size, w, c, o, R.bin(Sh.Bin.eq{}, Num(), Ma.K(Ma.Op.number(p)), us, v, k, Ma.Op.number(p), Me.Bit(U32.is_eq(k, Ma.Op.number(p))), a, {==}, {==})), e)

def no.is(b: Bool, +a: L.Deed, +d: L.Deed, +n: Never(a), h: Mute(L.Deed.pick(b, a, d))) -> No(b):
  match b:
    case True{}:
      clash(No(True{}), a, h, n)
    case False{}:
      {==}

def zero.is(b: Bool, +z: U32, +e: {U32.is_eq(z, 0) == b : Bool}, h: No(Bool.not(b))) -> {z == 0 : U32}:
  match b:
    case True{}:
      Q.eq.of(z, 0, e)
    case False{}:
      K.ft({z == 0 : U32}, h)

# A jump
# ------

# the frame that the jump is given, when it is one: the word with its flags is there
def Framed(+il: U32, +ih: U32, +us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, h => Gc.And(S.Vars.has(us, ih, h), Gt.Only(J.Jump.is_frame(h), Worth(G.Flags(Ma.V(il)), us, v))))

def Mark(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp) -> Sh.Code:
  G.Marked(o, Ma.V(il), Ma.V(ih), also)

# the turn says that it goes: then it is another kind
def loud.at(-A: Data, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +ws: Vs(), +q: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +cs: Mm.Buffers, +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +lw: Tl.Long(Me.St{ws, cs}), +hq: S.Vars.has(ws, G.Goes(), q), +ne: Yes(U32.is_ne(q, 0)),
  +e: {L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, +se: V.Sees(ws, v, cs, start, size), mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> A:
  +y = {Me.St{ws, cs} : Me.St}
  +m2 = {(%V.from(Mark(o, il, ih, also), n, Me.St{us, bs}, y, Me.St{us, bs}, e) : Mute(L.Deed.marked(n, _)); mu) : Mute(L.Deed.marked(n, Me.St{ws, cs}))}
  says(A, L.Is(G.V(G.Goes()), n, y), L.Deed.jumps(n, y), L.Deed.plain{}, jumps(n, y), m2, Equal.trans(Bool, L.Is(G.V(G.Goes()), n, y), U32.is_ne(q, 0), True{}, V.said(G.V(G.Goes()), n, ws, v, cs, start, size, q, lw, {==}, se, hq), ne))

def loud.of(-A: Data, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +ws: Vs(), +q: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +hq: S.Vars.has(ws, G.Goes(), q), +ne: Yes(U32.is_ne(q, 0)), h: V.Ended(Mark(o, il, ih, also), n, us, bs, ws, v, start, size),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> A:
  (+cs, h1) = h
  (+e, +se) = h1
  loud.at(A, o, il, ih, also, ws, q, n, us, v, bs, start, size, w, c, cs, lo, (%V.from(Mark(o, il, ih, also), n, Me.St{us, bs}, Me.St{ws, cs}, Me.St{us, bs}, e) : Tl.Long(_); Tl.len(Mark(o, il, ih, also), n, Me.St{us, bs}, c.long(us, v, bs, start, size, w, c))), hq, ne, e, se, mu)

def loud(-A: Data, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +ws: Vs(), +q: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +hq: S.Vars.has(ws, G.Goes(), q), +ne: Yes(U32.is_ne(q, 0)), run: Gt.Runs(Mark(o, il, ih, also), 0, 0, us, v, ws, v),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> A:
  loud.of(A, o, il, ih, also, ws, q, n, us, v, bs, start, size, w, c, lo, hq, ne, V.does(Mark(o, il, ih, also), n, us, v, bs, ws, v, start, size, lo, c.sees(us, v, bs, start, size, w, c), run), mu)

def Looked(+il: U32, +ih: U32) -> Sh.Code:
  Ma.Let(G.Goes(), Ma.And(G.Flags(Ma.V(il)), Ma.K(1)), Ma.End())

def Asks(+ih: U32) -> Sh.Exp:
  Ma.And(G.IsFrame(Ma.V(ih)), Ma.Eq(Ma.V(G.Goes()), Ma.K(0)))

def frame.is(+ih: U32, +h: U32, +us: Vs(), +v: Mm.Buffers, hh: S.Vars.has(us, ih, h)) -> R.Is(G.IsFrame(Ma.V(ih)), us, v, Me.Bit(J.Jump.is_frame(h))):
  R.bin(Sh.Bin.eq{}, Ma.Shr(Ma.V(ih), 7), G.K(Wd.Kind.frame()), us, v, U32.shrn(h, 7n), Wd.Kind.frame(), Me.Bit(J.Jump.is_frame(h)), R.bin(Sh.Bin.shr{}, Ma.V(ih), Ma.K(7), us, v, h, 7, U32.shrn(h, 7n), hh, {==}, T.shr7(h)), {==}, {==})

# the lane was to go already
def run.goes(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +z: U32, +h: U32, +us: Vs(), +v: Mm.Buffers, +r: Le.Room(us), +nh: No(U32.is_eq(G.Goes(), ih)), +hz: R.Is(Gt.Marked.goes(also), us, v, z), +ne: Yes(U32.is_ne(z, 0)), +hh: S.Vars.has(us, ih, h)) -> Gt.Runs(Mark(o, il, ih, also), 0, 0, us, v, Me.With(U32, us, G.Goes(), 0, z), v):
  +ws = {Me.With(U32, us, G.Goes(), 0, z) : Vs()}
  +g = {Le.with.same(us, G.Goes(), 0, z, Le.there(us, G.Goes(), r, {==})) : S.Vars.has(Me.With(U32, us, G.Goes(), 0, z), G.Goes(), z)}
  +h2 = {Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, ih, 0), Me.At(U32, us, ih, 0), Some{h}, Le.with.other(us, G.Goes(), ih, 0, z, nh), hh) : S.Vars.has(Me.With(U32, us, G.Goes(), 0, z), ih, h)}
  +e0 = {R.bin(Sh.Bin.eq{}, Ma.V(G.Goes()), Ma.K(0), ws, v, z, 0, 0, g, {==}, R.some(Me.Bit(U32.is_eq(z, 0)), 0, Equal.cong(Bool, U32, b => Me.Bit(b), U32.is_eq(z, 0), False{}, K.not.t(U32.is_eq(z, 0), ne)))) : R.Is(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), Me.With(U32, us, G.Goes(), 0, z), v, 0)}
  +op = {Ma.Op.code(o) : Sh.Code}
  R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, G.Goes(), Gt.Marked.goes(also), G.Seq(G.When(Asks(ih), Looked(il, ih)), G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op)), 0, 0, us, v, z, hz,
    Gt.both(G.When(Asks(ih), Looked(il, ih)), G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op), 0, 0, ws, v, ws, v, ws, v,
      Gt.leave(Asks(ih), Looked(il, ih), 0, 0, ws, v, 0, R.bin(Sh.Bin.and{}, G.IsFrame(Ma.V(ih)), Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), ws, v, Me.Bit(J.Jump.is_frame(h)), 0, 0, frame.is(ih, h, ws, v, h2), e0, R.some(U32.and(Me.Bit(J.Jump.is_frame(h)), 0), 0, Ha.u32.and.zero(Me.Bit(J.Jump.is_frame(h))))), {==}),
      Gt.leave(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op, 0, 0, ws, v, 0, e0, {==})))

# the frame says so
def run.flag(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +f: U32, +h: U32, +us: Vs(), +v: Mm.Buffers, +r: Le.Room(us), +g0: S.Vars.has(us, G.Goes(), 0), +hz: R.Is(Gt.Marked.goes(also), us, v, 0), +hh: S.Vars.has(us, ih, h), +fr: Yes(J.Jump.is_frame(h)), +hf: R.Is(G.Flags(Ma.V(il)), us, v, f), +ne: Yes(U32.is_ne(U32.and(f, 1), 0))) ->
  Gt.Runs(Mark(o, il, ih, also), 0, 0, us, v, Me.With(U32, us, G.Goes(), 0, U32.and(f, 1)), v):
  +q = U32.and(f, 1)
  +ws = {Me.With(U32, us, G.Goes(), 0, U32.and(f, 1)) : Vs()}
  +g = {Le.with.same(us, G.Goes(), 0, q, Le.there(us, G.Goes(), r, {==})) : S.Vars.has(Me.With(U32, us, G.Goes(), 0, U32.and(f, 1)), G.Goes(), U32.and(f, 1))}
  +f1 = {(%fr : R.Is(G.IsFrame(Ma.V(ih)), us, v, Me.Bit(_)); frame.is(ih, h, us, v, hh)) : R.Is(G.IsFrame(Ma.V(ih)), us, v, 1)}
  +op = {Ma.Op.code(o) : Sh.Code}
  Gt.goes.set(Gt.Marked.goes(also), G.Seq(G.When(Asks(ih), Looked(il, ih)), G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op)), 0, 0, us, v, ws, v, g0, hz,
    Gt.both(G.When(Asks(ih), Looked(il, ih)), G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op), 0, 0, us, v, ws, v, ws, v,
      Gt.take(Asks(ih), Looked(il, ih), 0, 0, us, v, 1, ws, v, R.bin(Sh.Bin.and{}, G.IsFrame(Ma.V(ih)), Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), us, v, 1, 1, 1, f1, Gt.goes.none(us, v, g0), {==}), {==},
        R.set(z => {z == Some{Me.St{ws, v}} : R.End()}, G.Goes(), Ma.And(G.Flags(Ma.V(il)), Ma.K(1)), Ma.End(), 0, 0, us, v, q, R.bin(Sh.Bin.and{}, G.Flags(Ma.V(il)), Ma.K(1), us, v, f, 1, q, hf, {==}, {==}), {==})),
      Gt.leave(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), op, 0, 0, ws, v, 0,
        R.bin(Sh.Bin.eq{}, Ma.V(G.Goes()), Ma.K(0), ws, v, q, 0, 0, g, {==}, R.some(Me.Bit(U32.is_eq(q, 0)), 0, Equal.cong(Bool, U32, b => Me.Bit(b), U32.is_eq(q, 0), False{}, K.not.t(U32.is_eq(q, 0), ne)))), {==})))

def flag.if(b: Bool, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +f: U32, +h: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +hz: R.Is(Gt.Marked.goes(also), us, v, 0), +hh: S.Vars.has(us, ih, h), +fr: Yes(J.Jump.is_frame(h)), +hf: R.Is(G.Flags(Ma.V(il)), us, v, f), +e: {U32.is_ne(U32.and(f, 1), 0) == b : Bool},
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Zero(Ma.And(G.Flags(Ma.V(il)), Ma.K(1)), us, v):
  match b:
    case True{}:
      +r = c.room(us, v, bs, start, size, w, c)
      loud(Gt.Zero(Ma.And(G.Flags(Ma.V(il)), Ma.K(1)), us, v), o, il, ih, also, Me.With(U32, us, G.Goes(), 0, U32.and(f, 1)), U32.and(f, 1), n, us, v, bs, start, size, w, c, lo, Le.with.same(us, G.Goes(), 0, U32.and(f, 1), Le.there(us, G.Goes(), r, {==})), e,
        run.flag(o, il, ih, also, f, h, us, v, r, c.goes(us, v, bs, start, size, w, c), hz, hh, fr, hf, e), mu)
    case False{}:
      R.bin(Sh.Bin.and{}, G.Flags(Ma.V(il)), Ma.K(1), us, v, f, 1, 0, hf, {==}, R.some(U32.and(f, 1), 0, zero.is(U32.is_eq(U32.and(f, 1), 0), U32.and(f, 1), {==}, e)))

def flag.of(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +h: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +hz: R.Is(Gt.Marked.goes(also), us, v, 0), +hh: S.Vars.has(us, ih, h), +fr: Yes(J.Jump.is_frame(h)), wo: Worth(G.Flags(Ma.V(il)), us, v),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Zero(Ma.And(G.Flags(Ma.V(il)), Ma.K(1)), us, v):
  (+f, +hf) = wo
  flag.if(U32.is_ne(U32.and(f, 1), 0), o, il, ih, also, f, h, n, us, v, bs, start, size, w, c, lo, hz, hh, fr, hf, {==}, mu)

def frame.if(b: Bool, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +h: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +hz: R.Is(Gt.Marked.goes(also), us, v, 0), +hh: S.Vars.has(us, ih, h), +fr: {J.Jump.is_frame(h) == b : Bool}, wo: Gt.Only(b, Worth(G.Flags(Ma.V(il)), us, v)),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Frame.quiet(Ma.V(il), Ma.V(ih), us, v):
  match b:
    case True{}:
      (1, ((%fr : R.Is(G.IsFrame(Ma.V(ih)), us, v, Me.Bit(_)); frame.is(ih, h, us, v, hh)), flag.of(o, il, ih, also, h, n, us, v, bs, start, size, w, c, lo, hz, hh, fr, wo, mu)))
    case False{}:
      (0, ((%fr : R.Is(G.IsFrame(Ma.V(ih)), us, v, Me.Bit(_)); frame.is(ih, h, us, v, hh)), Unit{}))

def goes.if(b: Bool, +o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +z: U32, +h: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +nh: No(U32.is_eq(G.Goes(), ih)), +hz: R.Is(Gt.Marked.goes(also), us, v, z), +hh: S.Vars.has(us, ih, h), wo: Gt.Only(J.Jump.is_frame(h), Worth(G.Flags(Ma.V(il)), us, v)), +e: {U32.is_ne(z, 0) == b : Bool},
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Marked.quiet(Ma.V(il), Ma.V(ih), also, us, v):
  match b:
    case True{}:
      +r = c.room(us, v, bs, start, size, w, c)
      loud(Gt.Marked.quiet(Ma.V(il), Ma.V(ih), also, us, v), o, il, ih, also, Me.With(U32, us, G.Goes(), 0, z), z, n, us, v, bs, start, size, w, c, lo, Le.with.same(us, G.Goes(), 0, z, Le.there(us, G.Goes(), r, {==})), e, run.goes(o, il, ih, also, z, h, us, v, r, nh, hz, e, hh), mu)
    case False{}:
      +h0 = {(%zero.is(U32.is_eq(z, 0), z, {==}, e) : R.Is(Gt.Marked.goes(also), us, v, _); hz) : R.Is(Gt.Marked.goes(also), us, v, 0)}
      (h0, frame.if(J.Jump.is_frame(h), o, il, ih, also, h, n, us, v, bs, start, size, w, c, lo, h0, hh, {==}, wo, mu))

def marked.of(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +nh: No(U32.is_eq(G.Goes(), ih)), wz: Worth(Gt.Marked.goes(also), us, v), fr: Framed(il, ih, us, v),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Marked.quiet(Ma.V(il), Ma.V(ih), also, us, v):
  (+z, +hz) = wz
  (+h, fr1) = fr
  (+hh, wo) = fr1
  goes.if(U32.is_ne(z, 0), o, il, ih, also, z, h, n, us, v, bs, start, size, w, c, lo, nh, hz, hh, wo, {==}, mu)

# LEMMA
def marked(+o: Ma.Op, +il: U32, +ih: U32, +also: Sh.Exp, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +lo: Yes(Sc.Code.is_local(Mark(o, il, ih, also))), +nh: No(U32.is_eq(G.Goes(), ih)), +pl: Yes(Ap.Plain(Gt.Marked.goes(also))), fr: Framed(il, ih, us, v),
  mu: Mute(L.Deed.marked(n, L.From(L.Does(Mark(o, il, ih, also), n, Me.St{us, bs}), Me.St{us, bs})))) -> Gt.Marked.quiet(Ma.V(il), Ma.V(ih), also, us, v):
  marked.of(o, il, ih, also, n, us, v, bs, start, size, w, c, lo, nh, worth(Gt.Marked.goes(also), n, us, v, bs, start, size, w, c, pl), fr, mu)

# The tests one after the other
# -----------------------------

def R7(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})

def R6(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), R7(n, x))

def R5(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, R6(n, x))

def R4(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, R5(n, x))

def R3(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, R4(n, x))

def R2(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), R3(n, x))

def R1(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), R2(n, x))

def no.and(a: Bool, +b: Bool, h: No(a)) -> No(a && b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      {==}

def no.or(a: Bool, +b: Bool, h: No(a), g: No(b)) -> No(a || b):
  match a:
    case True{}:
      K.ft(No(True{}), h)
    case False{}:
      g

def to.one(+k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +e1: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{}))), 0) == False{} : Bool}, mu: Mute(L.Deed.op(n, Me.St{us, bs}))) -> Mute(R1(n, Me.St{us, bs})):
  second(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, Me.St{us, bs}), Me.St{us, bs})), R1(n, Me.St{us, bs}), is.op(Ma.Op.jump_one{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e1), mu)

def to.three(+k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +e1: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{}))), 0) == False{} : Bool}, +e2: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{}))), 0) == False{} : Bool}, +e3: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{}))), 0) == False{} : Bool}, mu: Mute(L.Deed.op(n, Me.St{us, bs}))) -> Mute(R3(n, Me.St{us, bs})):
  second(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, Me.St{us, bs}), Me.St{us, bs})), R3(n, Me.St{us, bs}), is.op(Ma.Op.goto_one{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e3),
    second(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, Me.St{us, bs}), Me.St{us, bs})), R2(n, Me.St{us, bs}), is.op(Ma.Op.jump_two{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e2), to.one(k, n, us, v, bs, start, size, w, c, a, e1, mu)))

def to.four(+k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +e: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.new{}))), 0) == False{} : Bool}, mu: Mute(R3(n, Me.St{us, bs}))) -> Mute(R4(n, Me.St{us, bs})):
  second(L.Is(L.Op.exp(Ma.Op.new{}), n, Me.St{us, bs}) && L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), L.Deed.pushes{}, R4(n, Me.St{us, bs}), no.and(L.Is(L.Op.exp(Ma.Op.new{}), n, Me.St{us, bs}), L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), is.op(Ma.Op.new{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e)), mu)

def to.six(+k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +e: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.go{}))), 0) == False{} : Bool}, +e1: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.flat_get{}))), 0) == False{} : Bool}, +e2: {U32.is_ne(Me.Bit(U32.is_eq(k, Ma.Op.number(Ma.Op.flat_set{}))), 0) == False{} : Bool}, mu: Mute(R4(n, Me.St{us, bs}))) -> Mute(R6(n, Me.St{us, bs})):
  second(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, Me.St{us, bs}) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, Me.St{us, bs}), L.Deed.arrays{}, R6(n, Me.St{us, bs}), no.or(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, Me.St{us, bs}), L.Is(L.Op.exp(Ma.Op.flat_set{}), n, Me.St{us, bs}), is.op(Ma.Op.flat_get{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e1), is.op(Ma.Op.flat_set{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e2)), second(L.Is(L.Op.exp(Ma.Op.go{}), n, Me.St{us, bs}) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), L.Deed.bulk{}, R5(n, Me.St{us, bs}), no.and(L.Is(L.Op.exp(Ma.Op.go{}), n, Me.St{us, bs}), L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), is.op(Ma.Op.go{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, e)), mu))

# The operations
# --------------

# the word is one that says where the arrays are
def Header(+us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => Gc.And(R.Is(Gt.Arrays.test(), us, v, z), Yes(U32.is_ne(z, 0))))

# the lane is not the first one
def Helper(+us: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, m => Gc.And(R.Is(Ma.V(G.Me()), us, v, m), Yes(U32.is_ne(m, 0))))

# a helper, which has no arrays, and the word is one of these
def Heads(+k: U32, +us: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And({k == Ma.Op.number(Ma.Op.flat_get{}) : U32}, Gc.And(Header(us, v), Helper(us, v)))

# what is asked of the three jumps with a value
def Frames(+k: U32, +us: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), Framed(Ma.XL(), Ma.XHi(), us, v)),
    Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), Framed(Ma.YL(), Ma.YHi(), us, v)), Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), Framed(Ma.YL(), Ma.YHi(), us, v))))

def Cases(+k: U32, +us: Vs(), +v: Mm.Buffers) -> Data:
  Gt.Runs(G.Group.cases(Ma.Ops.all()), k, 0, us, v, Gave(us), v)

# the operations that give up are those with a number in the middle
def Between(+k: U32) -> Bool:
  Bool.not(U32.is_lt(k, 6)) && U32.is_lt(k, 71)

def One(+o: Ma.Op, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(Ma.Op.number(o), us, v))

def quit.run(+t: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +z: U32, +us: Vs(), +v: Mm.Buffers, +h: R.Is(t, us, v, z), +ne: Yes(U32.is_ne(z, 0))) -> Gt.Runs(Sh.Code.if{t, G.GiveUp(), d, Ma.End()}, k, i, us, v, Gave(us), v):
  R.if.yes(q => {q == Some{Me.St{Gave(us), v}} : R.End()}, t, G.GiveUp(), d, Ma.End(), k, i, us, v, z, h, ne, {==})

def none.if(b: Bool, +t: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +z: U32, +us: Vs(), +v: Mm.Buffers, +h: R.Is(t, us, v, z), +e: {U32.is_ne(z, 0) == b : Bool}, no: Gt.Runs(Sh.Code.if{t, G.GiveUp(), d, Ma.End()}, k, i, us, v, Gave(us), v) -> Empty) -> Gt.Zero(t, us, v):
  match b:
    case True{}:
      Empty.absurd(Gt.Zero(t, us, v), no(quit.run(t, d, k, i, z, us, v, h, e)))
    case False{}:
      %zero.is(U32.is_eq(z, 0), z, {==}, e) : R.Is(t, us, v, _)
      h

# the test before an operation that a helper may not do was 0
def none(+t: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +us: Vs(), +v: Mm.Buffers, wo: Worth(t, us, v), no: Gt.Runs(Sh.Code.if{t, G.GiveUp(), d, Ma.End()}, k, i, us, v, Gave(us), v) -> Empty) -> Gt.Zero(t, us, v):
  (+z, +h) = wo
  none.if(U32.is_ne(z, 0), t, d, k, i, z, us, v, h, {==}, no)

def bin.at(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +us: Vs(), +v: Mm.Buffers, +x: U32, +y: U32, +h1: R.Is(a, us, v, x), +h2: R.Is(b, us, v, y), h: Hp.Ex(U32, z => {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>})) -> Worth(Sh.Exp.op{o, a, b}, us, v):
  (+z, +h3) = h
  (z, R.bin(o, a, b, us, v, x, y, z, h1, h2, h3))

def bin.of(+o: Sh.Bin, +a: Sh.Exp, +b: Sh.Exp, +us: Vs(), +v: Mm.Buffers, ha: Worth(a, us, v), hb: Worth(b, us, v), f: @+x: U32 -> @+y: U32 -> Hp.Ex(U32, z => {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>})) -> Worth(Sh.Exp.op{o, a, b}, us, v):
  (+x, +h1) = ha
  (+y, +h2) = hb
  bin.at(o, a, b, us, v, x, y, h1, h2, f(x)(y))

def shifted(+us: Vs(), +v: Mm.Buffers, h: Worth(Ma.V(G.Piece()), us, v)) -> Worth(Ma.Shl(Ma.V(G.Piece()), 16), us, v):
  (+p, +hp) = h
  (O.Left(p, Wo.Bits(16)), R.bin(Sh.Bin.shl{}, Ma.V(G.Piece()), Ma.K(16), us, v, p, 16, O.Left(p, Wo.Bits(16)), hp, {==}, Wo.shl(p, 16)))

def mine(+n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w)) -> Worth(Gt.Mine.test(), us, v):
  bin.of(Sh.Bin.and{}, Ma.Ne(Ma.V(G.Me()), Ma.K(0)), Ma.Ge(Ma.Sub(Ma.X(), Ma.V(G.Lo())), Ma.Shl(Ma.V(G.Piece()), 16)), us, v, worth(Ma.Ne(Ma.V(G.Me()), Ma.K(0)), n, us, v, bs, start, size, w, c, {==}),
    bin.of(Sh.Bin.ge{}, Ma.Sub(Ma.X(), Ma.V(G.Lo())), Ma.Shl(Ma.V(G.Piece()), 16), us, v, worth(Ma.Sub(Ma.X(), Ma.V(G.Lo())), n, us, v, bs, start, size, w, c, {==}), shifted(us, v, worth(Ma.V(G.Piece()), n, us, v, bs, start, size, w, c, {==})), x => y => Ap.bin(Sh.Bin.ge{}, x, y, {==})), x => y => Ap.bin(Sh.Bin.and{}, x, y, {==}))

def get.if(b: Bool, +z: U32, +d: Sh.Code, +k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +h: R.Is(Gt.Arrays.test(), us, v, z), +e: {U32.is_ne(z, 0) == b : Bool}, no: Gt.Runs(G.Arrays(d), k, k, us, v, Gave(us), v) -> Empty) ->
  Gc.Alt(K.P2(Gt.Zero(Gt.Arrays.test(), us, v), Gt.Zero(G.Lent(), us, v)), Header(us, v)):
  match b:
    case True{}:
      Inr{(z, (h, e))}
    case False{}:
      +h0 = {(%zero.is(U32.is_eq(z, 0), z, {==}, e) : R.Is(Gt.Arrays.test(), us, v, _); h) : R.Is(Gt.Arrays.test(), us, v, 0)}
      Inl{(h0, none(G.Lent(), d, k, k, us, v, worth(G.Lent(), n, us, v, bs, start, size, w, c, {==}), r => no(Gt.skip(Gt.Arrays.test(), Gt.Heads(d), G.Alone(d), k, k, us, v, Gave(us), v, h0, r))))}

def get.of(+d: Sh.Code, +k: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), wo: Worth(Gt.Arrays.test(), us, v), no: Gt.Runs(G.Arrays(d), k, k, us, v, Gave(us), v) -> Empty) ->
  Gc.Alt(K.P2(Gt.Zero(Gt.Arrays.test(), us, v), Gt.Zero(G.Lent(), us, v)), Header(us, v)):
  (+z, +h) = wo
  get.if(U32.is_ne(z, 0), z, d, k, n, us, v, bs, start, size, w, c, h, {==}, no)

# the first lane reads the word itself
def get.heads(b: Bool, +m: U32, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Header(us, v), +hm: R.Is(Ma.V(G.Me()), us, v, m), +e: {U32.is_ne(m, 0) == b : Bool}) -> One(Ma.Op.flat_get{}, us, v, ws, u):
  match b h:
    case True{} h:
      Inr{({==}, (h, (m, (hm, e))))}
    case False{} Tuple{+z, hz}:
      Inl{Inr{(z, (hz, (%zero.is(U32.is_eq(m, 0), m, {==}, e) : R.Is(Ma.V(G.Me()), us, v, _); hm)))}}

def get.to(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, wo: Worth(Ma.V(G.Me()), us, v), h: Gc.Alt(K.P2(Gt.Zero(Gt.Arrays.test(), us, v), Gt.Zero(G.Lent(), us, v)), Header(us, v))) -> One(Ma.Op.flat_get{}, us, v, ws, u):
  match wo h:
    case _ Inl{a}:
      Inl{Inl{a}}
    case Tuple{+m, +hm} Inr{b}:
      get.heads(U32.is_ne(m, 0), m, us, v, ws, u, b, hm, {==})

# the new cell is no frame
def new(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.new{})), +hy: S.Vars.has(ws, Ma.YHi(), T.D(us, Ma.YHi())), mu: Mute(L.Deed.op(n, Me.St{us, bs}))) -> Gt.New.quiet(ws, u):
  +h = T.D(us, Ma.YHi())
  +k = Ma.Op.number(Ma.Op.new{})
  +n3 = no.is(L.Is(L.Op.exp(Ma.Op.new{}), n, Me.St{us, bs}) && L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), L.Deed.pushes{}, R4(n, Me.St{us, bs}), {==}, to.three(k, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, mu))
  +n4 = Ap.second(L.Is(L.Op.exp(Ma.Op.new{}), n, Me.St{us, bs}), L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), is.op(Ma.Op.new{}, k, True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}), n3)
  +fr = {Equal.trans(Bool, J.Jump.is_frame(h), L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), False{}, Equal.trans(Bool, J.Jump.is_frame(h), U32.is_ne(Me.Bit(J.Jump.is_frame(h)), 0), L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), Equal.sym(Bool, U32.is_ne(Me.Bit(J.Jump.is_frame(h)), 0), J.Jump.is_frame(h), Le.bit.ne(J.Jump.is_frame(h))),
    Equal.sym(Bool, L.Is(G.IsFrame(Ma.YH()), n, Me.St{us, bs}), U32.is_ne(Me.Bit(J.Jump.is_frame(h)), 0), says.is(G.IsFrame(Ma.YH()), Me.Bit(J.Jump.is_frame(h)), n, us, v, bs, start, size, w, c, {==}, frame.is(Ma.YHi(), h, us, v, T.held(us, Ma.YHi(), c.room(us, v, bs, start, size, w, c), {==}))))), n4) : No(J.Jump.is_frame(T.D(us, Ma.YHi())))}
  (0, ((%fr : R.Is(G.IsFrame(Ma.V(Ma.YHi())), ws, u, Me.Bit(_)); frame.is(Ma.YHi(), h, ws, u, hy)), Unit{}))

# the instruction goes on with no cells
def go(+ws: Vs(), +u: Mm.Buffers, +x: U32, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.go{})), +hc: S.Vars.has(ws, Ma.Code(), T.D(us, Ma.Code())), +ho: S.Vars.has(ws, G.On(), x), mu: Mute(L.Deed.op(n, Me.St{us, bs}))) -> Gt.Zero(Gt.Bulk.test(), ws, u):
  +h = T.D(us, Ma.Code())
  +s = U32.shrn(h, 7n)
  +k = Ma.Op.number(Ma.Op.go{})
  +n3 = no.is(L.Is(L.Op.exp(Ma.Op.go{}), n, Me.St{us, bs}) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), L.Deed.bulk{}, R5(n, Me.St{us, bs}), {==}, to.four(k, n, us, v, bs, start, size, w, c, a, {==}, to.three(k, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, mu)))
  +n4 = Ap.second(L.Is(L.Op.exp(Ma.Op.go{}), n, Me.St{us, bs}), L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), is.op(Ma.Op.go{}, k, True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}), n3)
  +s0 = {zero.is(U32.is_eq(s, 0), s, {==}, Equal.trans(Bool, U32.is_ne(s, 0), L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), False{}, Equal.sym(Bool, L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, Me.St{us, bs}), U32.is_ne(s, 0),
    says.is(Ma.Shr(G.V(Ma.Code()), 7), s, n, us, v, bs, start, size, w, c, {==}, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), us, v, h, 7, s, T.held(us, Ma.Code(), c.room(us, v, bs, start, size, w, c), {==}), {==}, T.shr7(h)))), n4)) : {U32.shrn(T.D(us, Ma.Code()), 7n) == 0 : U32}}
  +hs = {(%s0 : R.Is(Ma.Shr(Ma.V(Ma.Code()), 7), ws, u, _); R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), ws, u, h, 7, s, hc, {==}, T.shr7(h))) : R.Is(Ma.Shr(Ma.V(Ma.Code()), 7), ws, u, 0)}
  R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(G.On()), ws, u, 0, x, 0, hs, ho, R.some(U32.and(0, x), 0, Wt.zero.and(x)))

# one operation, by its number
def one.jump_one(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.jump_one{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.jump_one{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.jump_one{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.jump_one{}))) -> Cases(Ma.Op.number(Ma.Op.jump_one{}), us, v) -> Empty) -> One(Ma.Op.jump_one{}, us, v, ws, u):
  (f, _) = fr
  Inl{marked(Ma.Op.jump_one{}, Ma.XL(), Ma.XHi(), Ma.K(0), n, us, v, bs, start, size, w, c, {==}, {==}, {==}, f,
    first(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, Me.St{us, bs}), Me.St{us, bs})), R1(n, Me.St{us, bs}), is.op(Ma.Op.jump_one{}, Ma.Op.number(Ma.Op.jump_one{}), True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}), mu))}

def one.jump_two(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.jump_two{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.jump_two{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.jump_two{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.jump_two{}))) -> Cases(Ma.Op.number(Ma.Op.jump_two{}), us, v) -> Empty) -> One(Ma.Op.jump_two{}, us, v, ws, u):
  (_, (f, _)) = fr
  Inl{marked(Ma.Op.jump_two{}, Ma.YL(), Ma.YHi(), Ma.K(0), n, us, v, bs, start, size, w, c, {==}, {==}, {==}, f,
    first(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, Me.St{us, bs}), Me.St{us, bs})), R2(n, Me.St{us, bs}), is.op(Ma.Op.jump_two{}, Ma.Op.number(Ma.Op.jump_two{}), True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
      to.one(Ma.Op.number(Ma.Op.jump_two{}), n, us, v, bs, start, size, w, c, a, {==}, mu)))}

def one.goto_one(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.goto_one{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.goto_one{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.goto_one{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.goto_one{}))) -> Cases(Ma.Op.number(Ma.Op.goto_one{}), us, v) -> Empty) -> One(Ma.Op.goto_one{}, us, v, ws, u):
  (_, (_, f)) = fr
  Inl{marked(Ma.Op.goto_one{}, Ma.YL(), Ma.YHi(), Gt.Goto.also(), n, us, v, bs, start, size, w, c, {==}, {==}, {==}, f,
    first(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, Me.St{us, bs}), Me.St{us, bs})), R3(n, Me.St{us, bs}), is.op(Ma.Op.goto_one{}, Ma.Op.number(Ma.Op.goto_one{}), True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}),
      second(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, Me.St{us, bs}), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, Me.St{us, bs}), Me.St{us, bs})), R2(n, Me.St{us, bs}), is.op(Ma.Op.jump_two{}, Ma.Op.number(Ma.Op.goto_one{}), False{}, n, us, v, bs, start, size, w, c, a, {==}, {==}), to.one(Ma.Op.number(Ma.Op.goto_one{}), n, us, v, bs, start, size, w, c, a, {==}, mu))))}

def one.new(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.new{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.new{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.new{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.new{}))) -> Cases(Ma.Op.number(Ma.Op.new{}), us, v) -> Empty) -> One(Ma.Op.new{}, us, v, ws, u):
  Inl{new(ws, u, n, us, v, bs, start, size, w, c, a, Lg.leaves(Ma.Ops.all(), Ma.Op.number(Ma.Op.new{}), 0, Ma.YHi(), T.D(us, Ma.YHi()), us, v, ws, u, T.held(us, Ma.YHi(), c.room(us, v, bs, start, size, w, c), {==}), {==}, ca), mu)}

def one.go(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.go{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.go{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.go{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.go{}))) -> Cases(Ma.Op.number(Ma.Op.go{}), us, v) -> Empty) -> One(Ma.Op.go{}, us, v, ws, u):
  Inl{go(ws, u, T.D(ws, G.On()), n, us, v, bs, start, size, w, c, a, Lg.leaves(Ma.Ops.all(), Ma.Op.number(Ma.Op.go{}), 0, Ma.Code(), T.D(us, Ma.Code()), us, v, ws, u, T.held(us, Ma.Code(), c.room(us, v, bs, start, size, w, c), {==}), {==}, ca), T.held(ws, G.On(), rw, {==}), mu)}

def one.store(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.store{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.store{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.store{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.store{}))) -> Cases(Ma.Op.number(Ma.Op.store{}), us, v) -> Empty) -> One(Ma.Op.store{}, us, v, ws, u):
  Inl{none(Gt.Mine.test(), Ma.Op.code(Ma.Op.store{}), Ma.Op.number(Ma.Op.store{}), Ma.Op.number(Ma.Op.store{}), us, v, mine(n, us, v, bs, start, size, w, c), no({==}))}

def one.put(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.put{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.put{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.put{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.put{}))) -> Cases(Ma.Op.number(Ma.Op.put{}), us, v) -> Empty) -> One(Ma.Op.put{}, us, v, ws, u):
  Inl{none(Gt.Mine.test(), Ma.Op.code(Ma.Op.put{}), Ma.Op.number(Ma.Op.put{}), Ma.Op.number(Ma.Op.put{}), us, v, mine(n, us, v, bs, start, size, w, c), no({==}))}

def one.flat_get(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.flat_get{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.flat_get{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.flat_get{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.flat_get{}))) -> Cases(Ma.Op.number(Ma.Op.flat_get{}), us, v) -> Empty) -> One(Ma.Op.flat_get{}, us, v, ws, u):
  get.to(us, v, ws, u, worth(Ma.V(G.Me()), n, us, v, bs, start, size, w, c, {==}), get.of(Ma.Op.code(Ma.Op.flat_get{}), Ma.Op.number(Ma.Op.flat_get{}), n, us, v, bs, start, size, w, c, worth(Gt.Arrays.test(), n, us, v, bs, start, size, w, c, {==}), no({==})))

def one.flat_set(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.flat_set{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.flat_set{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.flat_set{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.flat_set{}))) -> Cases(Ma.Op.number(Ma.Op.flat_set{}), us, v) -> Empty) -> One(Ma.Op.flat_set{}, us, v, ws, u):
  Inl{none(G.Lent(), Ma.Let(G.Flat(), Ma.K(1), Ma.Op.code(Ma.Op.flat_set{})), Ma.Op.number(Ma.Op.flat_set{}), Ma.Op.number(Ma.Op.flat_set{}), us, v, worth(G.Lent(), n, us, v, bs, start, size, w, c, {==}), no({==}))}

def one.host(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.host{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.host{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.host{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.host{}))) -> Cases(Ma.Op.number(Ma.Op.host{}), us, v) -> Empty) -> One(Ma.Op.host{}, us, v, ws, u):
  says(One(Ma.Op.host{}, us, v, ws, u), L.Is(L.Op.exp(Ma.Op.host{}), n, Me.St{us, bs}), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, Me.St{us, bs}), L.Deed.again{}, L.Deed.asks{}), R7(n, Me.St{us, bs}), pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, Me.St{us, bs}), L.Deed.again{}, L.Deed.asks{}, {==}, {==}),
    to.six(70, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, to.four(70, n, us, v, bs, start, size, w, c, a, {==}, to.three(70, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, mu))), is.op(Ma.Op.host{}, 70, True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}))

def one.return(+ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(Ma.Op.return{})), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(Ma.Op.return{}), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(Ma.Op.return{}), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(Ma.Op.return{}))) -> Cases(Ma.Op.number(Ma.Op.return{}), us, v) -> Empty) -> One(Ma.Op.return{}, us, v, ws, u):
  +k = Ma.Op.number(Ma.Op.return{})
  says(One(Ma.Op.return{}, us, v, ws, u), L.Is(L.Op.exp(Ma.Op.return{}), n, Me.St{us, bs}), L.Deed.returns{}, L.Deed.plain{}, {==},
    second(L.Is(L.Op.exp(Ma.Op.host{}), n, Me.St{us, bs}), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, Me.St{us, bs}), L.Deed.again{}, L.Deed.asks{}), R7(n, Me.St{us, bs}), is.op(Ma.Op.host{}, k, False{}, n, us, v, bs, start, size, w, c, a, {==}, {==}), to.six(k, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, to.four(k, n, us, v, bs, start, size, w, c, a, {==}, to.three(k, n, us, v, bs, start, size, w, c, a, {==}, {==}, {==}, mu)))), is.op(Ma.Op.return{}, k, True{}, n, us, v, bs, start, size, w, c, a, {==}, {==}))

def one(o: Ma.Op, +ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, Ma.Op.number(o)), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Ma.Op.number(o), 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(Ma.Op.number(o), us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(Ma.Op.number(o))) -> Cases(Ma.Op.number(o), us, v) -> Empty) -> One(o, us, v, ws, u):
  match o:
    case Ma.Op.jump_one{}:
      one.jump_one(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.jump_two{}:
      one.jump_two(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.goto_one{}:
      one.goto_one(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.new{}:
      one.new(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.go{}:
      one.go(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.store{}:
      one.store(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.put{}:
      one.put(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.flat_get{}:
      one.flat_get(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.flat_set{}:
      one.flat_set(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.host{}:
      one.host(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.return{}:
      one.return(ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no)
    case Ma.Op.flo{_}:
      Inl{Unit{}}
    case Ma.Op.eq{}:
      Inl{Unit{}}
    case Ma.Op.lt{}:
      Inl{Unit{}}
    case Ma.Op.kind{}:
      Inl{Unit{}}
    case Ma.Op.high{}:
      Inl{Unit{}}
    case Ma.Op.low{}:
      Inl{Unit{}}
    case Ma.Op.near{}:
      Inl{Unit{}}
    case Ma.Op.no{_}:
      Inl{Unit{}}
    case Ma.Op.move{}:
      Inl{Unit{}}
    case Ma.Op.add{}:
      Inl{Unit{}}
    case Ma.Op.sub{}:
      Inl{Unit{}}
    case Ma.Op.mul{}:
      Inl{Unit{}}
    case Ma.Op.div{}:
      Inl{Unit{}}
    case Ma.Op.mod{}:
      Inl{Unit{}}
    case Ma.Op.and{}:
      Inl{Unit{}}
    case Ma.Op.or{}:
      Inl{Unit{}}
    case Ma.Op.xor{}:
      Inl{Unit{}}
    case Ma.Op.shl{}:
      Inl{Unit{}}
    case Ma.Op.shr{}:
      Inl{Unit{}}
    case Ma.Op.ones{}:
      Inl{Unit{}}
    case Ma.Op.zeros{}:
      Inl{Unit{}}
    case Ma.Op.log{}:
      Inl{Unit{}}
    case Ma.Op.nat_add{}:
      Inl{Unit{}}
    case Ma.Op.nat_mul{}:
      Inl{Unit{}}
    case Ma.Op.nat_sub{}:
      Inl{Unit{}}
    case Ma.Op.tag{}:
      Inl{Unit{}}
    case Ma.Op.half{}:
      Inl{Unit{}}
    case Ma.Op.with_low{}:
      Inl{Unit{}}
    case Ma.Op.slot{}:
      Inl{Unit{}}
    case Ma.Op.plus{}:
      Inl{Unit{}}
    case Ma.Op.minus{}:
      Inl{Unit{}}
    case Ma.Op.span{}:
      Inl{Unit{}}
    case Ma.Op.at{}:
      Inl{Unit{}}
    case Ma.Op.words{}:
      Inl{Unit{}}
    case Ma.Op.keep{}:
      Inl{Unit{}}
    case Ma.Op.own{}:
      Inl{Unit{}}
    case Ma.Op.cons{}:
      Inl{Unit{}}
    case Ma.Op.snoc{}:
      Inl{Unit{}}
    case Ma.Op.bool{}:
      Inl{Unit{}}
    case Ma.Op.label{}:
      Inl{Unit{}}
    case Ma.Op.build{}:
      Inl{Unit{}}
    case Ma.Op.odd{}:
      Inl{Unit{}}
    case Ma.Op.size{}:
      Inl{Unit{}}
    case Ma.Op.load{}:
      Inl{Unit{}}
    case Ma.Op.byte{}:
      Inl{Unit{}}
    case Ma.Op.left{}:
      Inl{Unit{}}
    case Ma.Op.right{}:
      Inl{Unit{}}
    case Ma.Op.from{}:
      Inl{Unit{}}
    case Ma.Op.count{}:
      Inl{Unit{}}
    case Ma.Op.arr{}:
      Inl{Unit{}}
    case Ma.Op.move_two{}:
      Inl{Unit{}}
    case Ma.Op.arg{}:
      Inl{Unit{}}
    case Ma.Op.arg_two{}:
      Inl{Unit{}}
    case Ma.Op.call_arg{}:
      Inl{Unit{}}
    case Ma.Op.call_arg_two{}:
      Inl{Unit{}}
    case Ma.Op.set{}:
      Inl{Unit{}}
    case Ma.Op.cell{}:
      Inl{Unit{}}
    case Ma.Op.cell_two{}:
      Inl{Unit{}}
    case Ma.Op.jump{}:
      Inl{Unit{}}
    case Ma.Op.goto{}:
      Inl{Unit{}}
    case Ma.Op.call{}:
      Inl{Unit{}}
    case Ma.Op.call_one{}:
      Inl{Unit{}}

# The list of them
# ----------------

# each one has the number of its place
def Placed(os: List<&2, Ma.Op>, +i: U32) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{+o, rest}:
      U32.is_eq(Ma.Op.number(o), i) && Placed(rest, U32.inc(i))

def ops.if(b: Bool, +o: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: {U32.is_eq(i, k) == b : Bool}, +p: {Ma.Op.number(o) == i : U32}, f: @+o: Ma.Op -> @+e: {k == Ma.Op.number(o) : U32} -> Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(k, us, v)),
  next: (@+o: Ma.Op -> @+e: {k == Ma.Op.number(o) : U32} -> Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(k, us, v))) -> Gc.Alt(Gt.Ops.quiet(rest, k, U32.inc(i), us, v, ws, u), Heads(k, us, v))) ->
  Gc.Alt(Bool.pick(Data, b, Gt.Op.quiet(o, us, v, ws, u), Gt.Ops.quiet(rest, k, U32.inc(i), us, v, ws, u)), Heads(k, us, v)):
  match b:
    case True{}:
      f(o)(Equal.trans(U32, k, i, Ma.Op.number(o), Equal.sym(U32, i, k, Q.eq.of(i, k, e)), Equal.sym(U32, Ma.Op.number(o), i, p)))
    case False{}:
      next(f)

def ops(os: List<&2, Ma.Op>, +k: U32, +i: U32, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: Yes(Placed(os, i)), f: @+o: Ma.Op -> @+e: {k == Ma.Op.number(o) : U32} -> Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(k, us, v))) -> Gc.Alt(Gt.Ops.quiet(os, k, i, us, v, ws, u), Heads(k, us, v)):
  match os:
    case Nil{}:
      Inl{Unit{}}
    case Con{+o, +rest}:
      ops.if(U32.is_eq(i, k), o, rest, k, i, us, v, ws, u, {==}, Q.eq.of(Ma.Op.number(o), i, K.and.l(U32.is_eq(Ma.Op.number(o), i), Placed(rest, U32.inc(i)), ok)), f, g => ops(rest, k, U32.inc(i), us, v, ws, u, K.and.r(U32.is_eq(Ma.Op.number(o), i), Placed(rest, U32.inc(i)), ok), g))

def one.of(+o: Ma.Op, +k: U32, +e: {k == Ma.Op.number(o) : U32}, +ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(k, us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(k)) -> Cases(k, us, v) -> Empty) ->
  Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(k, us, v)):
  %Equal.sym(U32, k, Ma.Op.number(o), e) : Gc.Alt(Gt.Op.quiet(o, us, v, ws, u), Heads(_, us, v))
  one(o, ws, u, n, us, v, bs, start, size, w, c, (%e : R.Is(Num(), us, v, _); a), (%e : Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), _, 0, us, v, ws, u); ca), rw, (%e : Frames(_, us, v); fr), mu, g => r => no((%Equal.sym(U32, k, Ma.Op.number(o), e) : Yes(Between(_)); g))((%Equal.sym(U32, k, Ma.Op.number(o), e) : Cases(_, us, v); r)))

# LEMMA
def all(+k: U32, +ws: Vs(), +u: Mm.Buffers, +n: U32, +us: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +c: Ctx(us, v, bs, start, size, w), +a: R.Is(Num(), us, v, k), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v, ws, u), +rw: Le.Room(ws), fr: Frames(k, us, v), mu: Mute(L.Deed.op(n, Me.St{us, bs})), no: Yes(Between(k)) -> Cases(k, us, v) -> Empty) -> Gc.Alt(Gt.Ops.quiet(Ma.Ops.all(), k, 0, us, v, ws, u), Heads(k, us, v)):
  ops(Ma.Ops.all(), k, 0, us, v, ws, u, {==}, +o => +e => one.of(o, k, e, ws, u, n, us, v, bs, start, size, w, c, a, ca, rw, fr, mu, no))

# The turn
# --------

# what the lane has of its own: nothing goes on, it is in no stage, and there are w lanes
def Owns(+more: Vs(), +w: U32) -> Data:
  Gc.And(Gc.And(Gt.Own(more, G.Goes(), 0), Gt.Own(more, G.Again(), 0)), Gc.And(Gt.Own(more, G.Stage(), 0), Gt.Own(more, G.Vars(), w)))

def quit.turn(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +k: U32, +xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +full: Gt.Full(vm), +st: Gt.Own(more, G.Stage(), 0), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Num(), Gt.Lane.vars(xs, more), y, k), +ca: Cases(k, Gt.Lane.vars(xs, more), y),
  +fe: Gt.Runs(Gt.Group.tail(), 0, 0, Gave(Gt.Lane.vars(xs, more)), y, ws, y)) -> Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vm, more), v, ws, y):
  +vs = Gt.Lane.vars(vm, more)
  +us = Gt.Lane.vars(xs, more)
  Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, vs, v, ws, y, Gt.own(vm, more, G.Stage(), 0, full, {==}, st),
    (%Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : Gt.Runs(_, 0, 0, vs, v, ws, y);
      K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), 0, 0, vs, v), R.Run(Gt.Group.sw(), 0, 0, us, y), R.Run(Gt.Group.tail(), 0, 0, Gave(us), y), Some{Me.St{ws, y}},
        Gt.after(Gt.Group.sw(), vs, v, us, y, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h)),
        Gt.chosen(G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), k, us, y, Gave(us), y, a, ca), fe)))

def quit.end(+n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: Vs(), +y: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +hf: S.Vars.has(ws, G.Fail(), 1), h: V.Ended(G.Group.pass(), n, vs, bs, ws, y, start, size), mu: Mute(L.Deed.of(n, Me.St{vs, bs}))) -> Empty:
  (+cs, h1) = h
  (+e, +se) = h1
  +x = {Me.St{vs, bs} : Me.St}
  +z = {Me.St{ws, cs} : Me.St}
  +lz = {(%V.from(G.Group.pass(), n, x, z, x, e) : Tl.Long(_); Tl.len(G.Group.pass(), n, x, l)) : Tl.Long(Me.St{ws, cs})}
  +no = no.is(L.Is(G.V(G.Fail()), n, L.From(L.Does(G.Group.pass(), n, x), x)), L.Deed.fails{}, L.Deed.op(n, L.From(L.Does(L.Fetch.code(), n, x), x)), {==}, mu)
  K.ft(Empty, Equal.trans(Bool, True{}, L.Is(G.V(G.Fail()), n, z), False{}, Equal.sym(Bool, L.Is(G.V(G.Fail()), n, z), True{}, V.said(G.V(G.Fail()), n, ws, y, cs, start, size, 1, lz, {==}, se, hf)),
    (%V.from(G.Group.pass(), n, x, z, x, e) : No(L.Is(G.V(G.Fail()), n, _)); no)))

def quit.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +k: U32, +xs: Vs(), +y: Mm.Buffers, +full: Gt.Full(vm), +st: Gt.Own(more, G.Stage(), 0), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Num(), Gt.Lane.vars(xs, more), y, k), fe: Fell(Gt.Lane.vars(xs, more), y), mu: Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), ca: Cases(k, Gt.Lane.vars(xs, more), y)) -> Empty:
  (+ws, fe1) = fe
  (+f, +hf) = fe1
  quit.end(n, Gt.Lane.vars(vm, more), v, bs, start, size, ws, y, l, hf, V.does(G.Group.pass(), n, Gt.Lane.vars(vm, more), v, bs, ws, y, start, size, Gt.pass.local(), se, quit.turn(vm, more, v, k, xs, y, ws, full, st, h, a, ca, f)), mu)

# the kind of the operation alone
def fetched(+n: U32, +x: Me.St, mu: Mute(L.Deed.of(n, x))) -> Mute(L.Deed.op(n, L.From(L.Does(L.Fetch.code(), n, x), x))):
  +b = L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x))
  +d = L.Deed.op(n, L.From(L.Does(L.Fetch.code(), n, x), x))
  +m = {mu : Mute(L.Deed.pick(L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)), L.Deed.fails{}, L.Deed.op(n, L.From(L.Does(L.Fetch.code(), n, x), x))))}
  second(b, L.Deed.fails{}, d, no.is(b, L.Deed.fails{}, d, {==}, m), m)

def Mid.frames(m: Gt.Mid) -> Data:
  match m:
    case Gt.Mid{+k, +xs, +y, _, _}:
      Frames(k, xs, y)

def Mid.heads(m: Gt.Mid, +more: Vs()) -> Data:
  match m:
    case Gt.Mid{+k, +xs, +y, _, _}:
      Heads(k, Gt.Lane.vars(xs, more), y)

def worth.wide(b: Bool, +e: Sh.Exp, +us: Vs(), +more: Vs(), +v: Mm.Buffers, h: Gt.Only(b, Worth(e, us, v))) -> Gt.Only(b, Worth(e, Gt.Lane.vars(us, more), v)):
  match b:
    case True{}:
      (+z, a) = h
      (z, Gt.wide.exp(e, us, more, v, z, a))
    case False{}:
      Unit{}

def framed.wide(+il: U32, +ih: U32, +us: Vs(), +more: Vs(), +v: Mm.Buffers, h: Framed(il, ih, us, v)) -> Framed(il, ih, Gt.Lane.vars(us, more), v):
  (+x, h1) = h
  (a, b) = h1
  (x, (Gt.at.app(us, more, ih, 0, x, a), worth.wide(J.Jump.is_frame(x), G.Flags(Ma.V(il)), us, more, v, b)))

def only.wide(b: Bool, +il: U32, +ih: U32, +us: Vs(), +more: Vs(), +v: Mm.Buffers, h: Gt.Only(b, Framed(il, ih, us, v))) -> Gt.Only(b, Framed(il, ih, Gt.Lane.vars(us, more), v)):
  match b:
    case True{}:
      framed.wide(il, ih, us, more, v, h)
    case False{}:
      Unit{}

def frames.wide(+k: U32, +us: Vs(), +more: Vs(), +v: Mm.Buffers, h: Frames(k, us, v)) -> Frames(k, Gt.Lane.vars(us, more), v):
  (a, (b, c)) = h
  (only.wide(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), Ma.XL(), Ma.XHi(), us, more, v, a), (only.wide(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), Ma.YL(), Ma.YHi(), us, more, v, b), only.wide(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), Ma.YL(), Ma.YHi(), us, more, v, c)))

def mute.at(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +b1: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +k: U32, +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +full: Gt.Full(vm),
  +own: Owns(more, w), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Num(), xs, y, k), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z), +fr: Frames(k, xs, y), +mu: Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})),
  +e: {L.Does(L.Fetch.code(), n, Me.St{Gt.Lane.vars(vm, more), bs}) == Some{Me.St{Gt.Lane.vars(xs, more), b1}} : Maybe<&2, Me.St>}, +s1: V.Sees(Gt.Lane.vars(xs, more), y, b1, start, size)) -> Gc.Alt(Gt.Ops.quiet(Ma.Ops.all(), k, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z), Heads(k, Gt.Lane.vars(xs, more), y)):
  ((+g0, +a0), (+st, +hw)) = own
  +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
  +us = Gt.Lane.vars(xs, more)
  +ws = Gt.Lane.vars(ys, more)
  +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h)
  +l1 = {(%V.from(L.Fetch.code(), n, x, Me.St{us, b1}, x, e) : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l)) : Tl.Long(Me.St{Gt.Lane.vars(xs, more), b1})}
  +r1 = T.room(us, l1)
  +a1 = Gt.wide.exp(Num(), xs, more, y, k, a)
  +c1 = {Gt.wide.run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, more, y, ys, z, {==}, f1, ca) : Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z)}
  +lw = {Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, us), Nat.add(U32.to_nat(G.Vars()), 2n), (%c1 : T.Same(us, _); T.same(Ma.Ops.cases(Ma.Ops.all()), 0, k, 0, us, y)), l1) : {List.length(&2, U32, Gt.Lane.vars(ys, more)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}}
  +g1 = Gt.own(xs, more, G.Goes(), 0, f1, {==}, g0)
  all(k, ws, z, n, us, y, b1, start, size, w, ((s1, l1), (g1, Gt.own(xs, more, G.Vars(), w, f1, {==}, hw))), a1, c1, T.room(ws, lw), frames.wide(k, xs, more, y, fr),
    (%V.from(L.Fetch.code(), n, x, Me.St{us, b1}, x, e) : Mute(L.Deed.op(n, _)); fetched(n, x, mu)),
    +b => r => quit.of(n, vm, more, v, bs, start, size, k, xs, y, full, st, se, l, h, a1, fell(us, y, k, r1, g1, Gt.own(xs, more, G.Again(), 0, f1, {==}, a0), many(Gt.Lane.vars(vm, more), v, us, y, T.room(Gt.Lane.vars(vm, more), l), Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h)), a1, K.not.t(U32.is_lt(k, 6), K.and.l(Bool.not(U32.is_lt(k, 6)), U32.is_lt(k, 71), b)), K.and.r(Bool.not(U32.is_lt(k, 6)), U32.is_lt(k, 71), b)), mu, r))

def mute.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +k: U32, +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +full: Gt.Full(vm),
  +own: Owns(more, w), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, y), +a: R.Is(Num(), xs, y, k), +ca: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z), +fr: Frames(k, xs, y), +mu: Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})),
  e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), y, start, size)) -> Gc.Alt(Gt.Ops.quiet(Ma.Ops.all(), k, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ys, more), z), Heads(k, Gt.Lane.vars(xs, more), y)):
  (+b1, e1) = e
  (+e2, +s1) = e1
  mute.at(n, vm, more, v, bs, b1, start, size, w, k, xs, y, ys, z, se, l, full, own, h, a, ca, fr, mu, e2, s1)

# LEMMA. m: the turn of the machine; w: how many lanes there are
def mute(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, m: Gt.Mid, +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +full: Gt.Full(vm),
  +own: Owns(more, w), mid: Gt.Mid.is(vm, v, m), +fr: Mid.frames(m), +mu: Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs}))) -> Gc.Alt(Gt.Mid.quiet(m, more), Mid.heads(m, more)):
  match m mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} Tuple{+h, Tuple{+a, +ca}}:
      mute.of(n, vm, more, v, bs, start, size, w, k, xs, y, ys, z, se, l, full, own, h, a, ca, fr, mu,
        V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), y, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, y, {==}, full, h)))

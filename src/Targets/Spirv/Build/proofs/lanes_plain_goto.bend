# The return as the plain machine does it
# =======================================
#
# The state says that the machine of a lane goes on as one lane alone does (Ma.Turn of ../../Machine/impl.bend). LEMMA head: so the head of the turn has an end, and it only sets its variables. LEMMA arity: when the instruction is a
# return with one value and the machine did not stop (6 in the word 0 of control), the function takes as many words as the instruction says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_pops_turn.bend as Pt
import ./lanes_only_lets.bend as Ol

# The head
# --------

def Head.one() -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.End())))))))

# behind the variable Many, which it sets to 0
def Head.two() -> Sh.Code:
  Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End())))))

def Two.vars() -> List<&2, U32>:
  [Ma.Code(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()]

def many.of(+vs: List<&2, U32>, +v: Mm.Buffers, +ps: List<&2, U32>, +z: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +l: Pt.Long(vs), +b: Ol.Fin(R.Run(Ma.Let(Ma.Many.var(), Ma.K(0), Head.two()), 0, 0, ps, z), xs, y), h: Ol.Res(Pt.Head.vars(), vs, v, ps, z)) -> S.Vars.has(xs, Ma.Many.var(), 0):
  match h:
    case Tuple{_, +j}:
      +qs = {Me.With(U32, ps, Ma.Many.var(), 0, 0) : List<&2, U32>}
      +lp = {Jo.long.sets(vs, ps, Pt.Head.vars(), l, j) : Pt.Long(ps)}
      +jq = {([Le.Known{Ma.Many.var(), 0}], ({==}, ({==}, {==}))) : J.Sets(ps, qs, [Ma.Many.var()])}
      T.sets.stay(qs, xs, Two.vars(), Ma.Many.var(), 0, T.room(qs, Jo.long.sets(ps, qs, [Ma.Many.var()], lp, jq)), {==}, K.p2.snd({y == z : Mm.Buffers}, J.Sets(qs, xs, Two.vars()), Ol.run(Head.two(), Two.vars(), 0, 0, qs, z, xs, y, {==}, {==}, b)), Le.knows([Le.Known{Ma.Many.var(), 0}], ps, Ma.Many.var(), 0, T.room(ps, lp), {==}, {==}))

def Many.is(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +l: Pt.Long(vs), h: Ol.Parts(Head.one(), Ma.Let(Ma.Many.var(), Ma.K(0), Head.two()), 0, 0, vs, v, xs, y)) -> S.Vars.has(xs, Ma.Many.var(), 0):
  match h:
    case Tuple{+ps, Tuple{+z, Tuple{+a, +b}}}:
      many.of(vs, v, ps, z, xs, y, l, b, Ol.run(Head.one(), Pt.Head.vars(), 0, 0, vs, v, ps, z, {==}, {==}, a))

def Headed(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, xs => Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())), Gc.And(S.Vars.has(xs, Ma.Many.var(), 0), J.Runs(Ks.Turn.sw(), xs, v, ws, u))))

def headed(+vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +l: Pt.Long(vs), +a: J.Runs(Ks.Turn.head(), vs, v, xs, y), +b: J.Runs(Ks.Turn.sw(), xs, y, ws, u), r: Ol.Res(Pt.Head.vars(), vs, v, xs, y)) -> Headed(vs, v, ws, u):
  match r:
    case Tuple{+e, +j}:
      (xs, (((%e : J.Runs(Ks.Turn.head(), vs, v, xs, _); a), j), (Many.is(vs, v, xs, y, l, Ol.parts(Head.one(), Ma.Let(Ma.Many.var(), Ma.K(0), Head.two()), 0, 0, vs, v, xs, y, {==}, a)), (%e : J.Runs(Ks.Turn.sw(), xs, _, ws, u); b))))

def head.of(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +l: Pt.Long(vs), h: Ol.Parts(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, ws, u)) -> Headed(vs, v, ws, u):
  match h:
    case Tuple{+xs, Tuple{+y, Tuple{+a, +b}}}:
      headed(vs, v, xs, y, ws, u, l, a, b, Ol.run(Ks.Turn.head(), Pt.Head.vars(), 0, 0, vs, v, xs, y, {==}, {==}, a))

# LEMMA
def head(+vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +l: Pt.Long(vs), h: J.Runs(Ma.Turn(), vs, v, ws, u)) -> Headed(vs, v, ws, u):
  head.of(vs, v, ws, u, l, Ol.parts(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, ws, u, {==}, h))

# The function
# ------------

def Good() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(1))))

def Test() -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()))

def Tail() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

# after the switch comes the operation
def chosen(+xs: List<&2, U32>, +v: Mm.Buffers, +hc: S.Vars.has(xs, Ma.Code(), J.Goto())) -> {R.Run(Ks.Turn.sw(), 0, 0, xs, v) == R.Then(R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v), Tail(), 0, 0) : R.End()}:
  R.switch(q => {q == R.Then(R.Run(Ma.Op.code(Ma.Op.goto_one{}), J.Goto(), J.Goto(), xs, v), Tail(), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Tail(), 0, 0, xs, v, J.Goto(),
    R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, J.Goto(), 127, J.Goto(), hc, {==}, {==}), {==})

# no value is given when Many is 0
def rests(+ys: List<&2, U32>, +z: Mm.Buffers, +hc: S.Vars.has(ys, Ma.Code(), J.Goto()), +hm: S.Vars.has(ys, Ma.Many.var(), 0)) -> {R.Run(Tail(), 0, 0, ys, z) == R.Run(Ks.Turn.tail(), 0, 0, ys, z) : R.End()}:
  +ht = {R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), ys, z, J.Goto(), 127, J.Goto(), hc, {==}, {==}) : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), ys, z, J.Goto())}
  +b = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +fin = {R.Run(Ks.Turn.tail(), 0, 0, ys, z) : R.End()}
  +two = {Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}))) : Sh.Code}
  +gi = {R.if.no(q => {q == Some{Me.St{ys, z}} : R.End()}, Ma.V(Ma.Many.var()), two, Ma.End(), Ma.End(), 0, 0, ys, z, 0, hm, {==}, {==}) : {R.Run(Ma.Given(), 0, 0, ys, z) == Some{Me.St{ys, z}} : R.End()}}
  +rb = {R.if.yes(q => {q == Some{Me.St{ys, z}} : R.End()}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ys, z, 1, R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), ys, z, J.Goto(), 71, 1, ht, {==}, {==}), {==}, gi) : {R.Run(b, 0, 0, ys, z) == Some{Me.St{ys, z}} : R.End()}}
  R.if.no(q => {q == fin : R.End()}, Ks.Tested.e1(), Ks.Tested.b1(), b, Ks.Turn.tail(), 0, 0, ys, z, 0, R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6), ys, z, J.Goto(), 6, 0, ht, {==}, {==}), {==},
    R.then(q => {q == fin : R.End()}, R.Run(b, 0, 0, ys, z), Ks.Turn.tail(), 0, 0, ys, z, rb, {==}))

def six(-A: Data, +u: Mm.Buffers, +z: Mm.Buffers, h: {u == z : Mm.Buffers}, a: {Me.Read(z, 0, 0) == Some{6} : Maybe<&2, U32>}, +b: S.Control.is(u, 0, 0)) -> A:
  +e = {K.some.inj(U32, 0, 6, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(u, 0, 0), Some{6}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 0), Some{0}, b), (%Equal.sym(Mm.Buffers, u, z, h) : {Me.Read(_, 0, 0) == Some{6} : Maybe<&2, U32>}; a))) : {0 == 6 : U32}}
  K.ft(A, (%e : {True{} == U32.is_eq(0, _) : Bool}; {==}))

def ends(-A: Data, +ys: List<&2, U32>, +z: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, h: Ol.Fin(R.Run(Ks.Turn.tail(), 0, 0, ys, z), ws, u), a: {Me.Read(z, 0, 0) == Some{6} : Maybe<&2, U32>}, +b: S.Control.is(u, 0, 0)) -> A:
  six(A, u, z, K.p2.fst({u == z : Mm.Buffers}, J.Sets(ys, ws, [Ma.Pc(), Ma.Left(), Ma.Run()]), Ol.run(Ks.Turn.tail(), [Ma.Pc(), Ma.Left(), Ma.Run()], 0, 0, ys, z, ws, u, {==}, {==}, h)), a, b)

# the machine stopped with 6
def stops(-A: Data, m: Maybe<&2, Mm.Buffers>, +xs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +e: {Me.Write(v, 0, 0, 6) == m : Maybe<&2, Mm.Buffers>}, +hc: S.Vars.has(Me.With(U32, xs, Ma.Run(), 0, 0), Ma.Code(), J.Goto()), +hm: S.Vars.has(Me.With(U32, xs, Ma.Run(), 0, 0), Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Me.Code.run(Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 0, J.Goto(), J.Goto(), xs, cs)), Tail(), 0, 0), ws, u), +b: S.Control.is(u, 0, 0)) -> A:
  match m:
    case None{}:
      Ol.none(A, ws, u, h)
    case Some{+z}:
      +ys = {Me.With(U32, xs, Ma.Run(), 0, 0) : List<&2, U32>}
      ends(A, ys, z, ws, u, (%rests(ys, z, hc, hm) : Ol.Fin(_, ws, u); h), W.there(v, 0, 0, 6, z, e), b)

def then.end(m: R.End()) -> {R.Then(m, Ma.End(), J.Goto(), J.Goto()) == m : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+a, +b}}:
      {==}

def ne.bit(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Sure(+v: Mm.Buffers, +xl: U32, +p: U32) -> Data:
  {Me.Read(v, 3, xl) == Some{p} : Maybe<&2, U32>}

def after(b: Bool, +a: U32, +xs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +e: {U32.is_eq(a, p) == b : Bool}, +rd: {Me.Read(v, 3, xl) == Some{a} : Maybe<&2, U32>}, +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hm: S.Vars.has(xs, Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(R.Then(Bool.pick(Maybe<&2, Me.St>, b, R.Run(Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto()), Tail(), 0, 0), ws, u), +c: S.Control.is(u, 0, 0)) -> Sure(v, xl, p):
  match b:
    case True{}:
      %Q.eq.of(a, p, e) : Sure(v, xl, _)
      rd
    case False{}:
      +j = {([Le.Known{Ma.Run(), 0}], ({==}, ({==}, {==}))) : J.Sets(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()])}
      stops(Sure(v, xl, p), Me.Write(v, 0, 0, 6), xs, v, ws, u, {==}, T.sets.stay(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()], Ma.Code(), J.Goto(), r, {==}, j, hc), T.sets.stay(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()], Ma.Many.var(), 0, r, {==}, j, hm),
        (%then.end(R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)) : Ol.Fin(R.Then(_, Tail(), 0, 0), ws, u); h), c)

def loaded(m: Maybe<&2, U32>, +xs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +e: {Me.Read(v, 3, xl) == m : Maybe<&2, U32>}, +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hm: S.Vars.has(xs, Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, m, a => Some{Me.Bit(U32.is_eq(a, p))}), x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto())), Tail(), 0, 0), ws, u), +c: S.Control.is(u, 0, 0)) -> Sure(v, xl, p):
  match m:
    case None{}:
      Ol.none(Sure(v, xl, p), ws, u, h)
    case Some{+a}:
      after(U32.is_eq(a, p), a, xs, v, ws, u, xl, p, r, {==}, e, hc, hm, (%ne.bit(U32.is_eq(a, p)) : Ol.Fin(R.Then(R.Then(Bool.pick(Maybe<&2, Me.St>, _, R.Run(Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto()), Tail(), 0, 0), ws, u); h), c)

# what the test asks
def asked(+xs: List<&2, U32>, +v: Mm.Buffers, +xl: U32, +p: U32, hx: S.Vars.has(xs, Ma.XL(), xl), hp: S.Vars.has(xs, Ma.PD(), p)) -> {Me.Exp.eval(Test(), 0, xs, v) == Maybe.bind(&2, U32, U32, Me.Read(v, 3, xl), a => Some{Me.Bit(U32.is_eq(a, p))}) : Maybe<&2, U32>}:
  +fin = {Maybe.bind(&2, U32, U32, Me.Read(v, 3, xl), a => Some{Me.Bit(U32.is_eq(a, p))}) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, Ma.XL(), 0), Some{xl}, hx) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, i => Me.Read(v, 3, i)), +a => Maybe.bind(&2, U32, U32, Me.At(U32, xs, Ma.PD(), 0), b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == fin : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, xs, Ma.PD(), 0), Some{p}, hp) : {Maybe.bind(&2, U32, U32, Me.Read(v, 3, xl), +a => Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(Sh.Bin.eq{}, a, b))) == fin : Maybe<&2, U32>}
  {==}

# LEMMA
def arity(+xs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hx: S.Vars.has(xs, Ma.XL(), xl), +hp: S.Vars.has(xs, Ma.PD(), p), +hm: S.Vars.has(xs, Ma.Many.var(), 0), h: J.Runs(Ks.Turn.sw(), xs, v, ws, u), +c: S.Control.is(u, 0, 0)) -> Sure(v, xl, p):
  loaded(Me.Read(v, 3, xl), xs, v, ws, u, xl, p, r, {==}, hc, hm,
    (%asked(xs, v, xl, p, hx, hp) : Ol.Fin(R.Then(Maybe.bind(&2, U32, Me.St, _, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto())), Tail(), 0, 0), ws, u);
      %chosen(xs, v, hc) : Ol.Fin(_, ws, u);
      h), c)

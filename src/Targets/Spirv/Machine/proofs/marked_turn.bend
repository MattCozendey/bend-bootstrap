# A turn of the lane machine at an instruction of the collector in bulk
# =====================================================================
#
# The instruction goes on with the next one, and its mark says that Bulk runs in it (../group.bend). Whatever Bulk does, the turn does nothing else:
# it takes the next instruction that Bulk leaves, and counts itself.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as G
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as Gr
import ./run.bend as R
import ./operand.bend as O
import ./words.bend as Wd
import ./bulk_spec.bend as B
import ./bulk_slide.bend as Bs

def Vs() -> Data:
  List<&2, U32>

def Does(+c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers) -> Data:
  {R.Run(c, 0, 0, vs, m) == Some{Me.St{ws, m2}} : R.End()}

# The statement
# -------------

# the variables that a turn at such an instruction may change
def Changed() -> Vs():
  [Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL(), Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH(), Ma.Pc(), Ma.Left(), Ma.Run()]

# nothing is left to do of the turn before: no jump, and no look at the entries
def Quiet(+vs: Vs()) -> Data:
  K.P2(B.V(vs, Gr.Goes(), 0), B.V(vs, Gr.Again(), 0))

# the instruction at pc in the code, for the function with the number k. It goes w words on
def Marked.by(+m: Mm.Buffers, +pc: U32, +k: U32, +w: U32) -> Data:
  K.P2(K.P2({Me.Read(m, 3, pc) == Some{189} : Maybe<&2, U32>}, {Me.Read(m, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}),
    K.P2({Me.Read(m, 3, U32.add(pc, 2)) == Some{0} : Maybe<&2, U32>}, {Me.Read(m, 3, U32.add(pc, 3)) == Some{w} : Maybe<&2, U32>}))

def Marked(+m: Mm.Buffers, +pc: U32, +k: U32) -> Data:
  Marked.by(m, pc, k, 4)

# the machine reads two operands for each instruction, here the locals k and 0. So these words have to be there
def Read.two(+m: Mm.Buffers, +fp: U32, +i: U32, +x: U32, +y: U32) -> Data:
  K.P2({Me.Read(m, 0, B.Local(fp, i)) == Some{x} : Maybe<&2, U32>}, {Me.Read(m, 0, U32.add(B.Local(fp, i), 1)) == Some{y} : Maybe<&2, U32>})

# the variables when Bulk starts
def Before.by(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32) -> Vs():
  Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189), Ma.Next(), U32.add(pc, w))

def Before(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32) -> Vs():
  Before.by(vs, pc, fp, k, x0, x1, y0, y1, 4)

# and after the turn, when Bulk ended with us and the next instruction nx
def Ended(+us: Vs(), +nx: U32, +left: U32) -> Vs():
  Bool.pick(Vs(), U32.is_ne(left, 0), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0))

def Turn.marked() -> Type:
  @+vs: Vs() -> @+m: Mm.Buffers -> @+pc: U32 -> @+fp: U32 -> @+left: U32 -> @+k: U32 -> @+x0: U32 -> @+x1: U32 -> @+y0: U32 -> @+y1: U32 -> @+us: Vs() -> @+m2: Mm.Buffers -> @+nx: U32 ->
  @vars: K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Quiet(vs)))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} ->
  @code: Marked(m, pc, k) -> @first: Read.two(m, fp, k, x0, x1) -> @second: Read.two(m, fp, 0, y0, y1) ->
  @bulk: Does(Gr.Bulk(), Before(vs, pc, fp, k, x0, x1, y0, y1), m, us, m2) -> @next: B.V(us, Ma.Next(), nx) -> @same: {B.Scan.rest(us) == B.Scan.rest(Before(vs, pc, fp, k, x0, x1, y0, y1)) : Vs()} ->
    K.P2(Does(Gr.Group.turn(), vs, m, Ended(us, nx, left), m2), K.P2(B.V(Ended(us, nx, left), Ma.Pc(), nx), {Bs.Mask(Changed(), Ended(us, nx, left)) == Bs.Mask(Changed(), vs) : Vs()}))

# Code without a case of a switch does not ask for the number of the case
# -----------------------------------------------------------------------

def Flat(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Flat(d)
    case Sh.Code.put{_, _, _, d}:
      Flat(d)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(Flat(a), Bool.and(Flat(b), Flat(d)))
    case Sh.Code.switch{_, _, d}:
      Flat(d)
    case Sh.Code.case{_, _}:
      False{}

def bind.eq(-A: Data, -B: Data, o: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -g: A -> Maybe<&2, B>, h: @+x: A -> {f(x) == g(x) : Maybe<&2, B>}) -> {Maybe.bind(&2, A, B, o, f) == Maybe.bind(&2, A, B, o, g) : Maybe<&2, B>}:
  match o:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def then.eq(o: R.End(), -f: Vs() -> Mm.Buffers -> R.End(), -g: Vs() -> Mm.Buffers -> R.End(), h: @+vs: Vs() -> @+m: Mm.Buffers -> {f(vs)(m) == g(vs)(m) : R.End()}) -> {Me.St.then(o, f) == Me.St.then(o, g) : R.End()}:
  match o:
    case None{}:
      {==}
    case Some{Me.St{+vs, +m}}:
      h(vs, m)

def flat(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +h: {Flat(c) == True{} : Bool}) -> {R.Run(c, k, i, vs, m) == R.Run(c, 0, 0, vs, m) : R.End()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      bind.eq(U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => R.Run(d, k, i, Me.With(U32, vs, v, 0, x), m), x => R.Run(d, 0, 0, Me.With(U32, vs, v, 0, x), m), +x => flat(d, k, i, Me.With(U32, vs, v, 0, x), m, h))
    case Sh.Code.put{+b, +at, +e, +d}:
      bind.eq(U32, Me.St, Me.Exp.eval(at, 0, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), n => R.Run(d, k, i, vs, n))),
        +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), n => R.Run(d, 0, 0, vs, n))),
        +j => bind.eq(U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), n => R.Run(d, k, i, vs, n)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), n => R.Run(d, 0, 0, vs, n)),
          +x => bind.eq(Mm.Buffers, Me.St, Me.Write(m, b, j, x), n => R.Run(d, k, i, vs, n), n => R.Run(d, 0, 0, vs, n), +n => flat(d, k, i, vs, n, h))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +hb = K.and.r(Flat(a), Bool.and(Flat(b), Flat(d)), h)
      %Equal.sym(R.End(), R.Run(a, k, i, vs, m), R.Run(a, 0, 0, vs, m), flat(a, k, i, vs, m, K.and.l(Flat(a), Bool.and(Flat(b), Flat(d)), h))) :
        {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, m), x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), _, R.Run(b, k, i, vs, m)), d, k, i)) == R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m) : R.End()}
      %Equal.sym(R.End(), R.Run(b, k, i, vs, m), R.Run(b, 0, 0, vs, m), flat(b, k, i, vs, m, K.and.l(Flat(b), Flat(d), hb))) :
        {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, m), x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, 0, 0, vs, m), _), d, k, i)) == R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m) : R.End()}
      bind.eq(U32, Me.St, Me.Exp.eval(t, 0, vs, m), x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, 0, 0, vs, m), R.Run(b, 0, 0, vs, m)), d, k, i), x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, 0, 0, vs, m), R.Run(b, 0, 0, vs, m)), d, 0, 0),
        +x => then.eq(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, 0, 0, vs, m), R.Run(b, 0, 0, vs, m)), us => n => R.Run(d, k, i, us, n), us => n => R.Run(d, 0, 0, us, n), +us => +n => flat(d, k, i, us, n, K.and.r(Flat(b), Flat(d), hb))))
    case Sh.Code.switch{+e, +cs, +d}:
      bind.eq(U32, Me.St, Me.Exp.eval(e, 0, vs, m), x => R.Then(R.Run(cs, x, 0, vs, m), d, k, i), x => R.Then(R.Run(cs, x, 0, vs, m), d, 0, 0),
        +x => then.eq(R.Run(cs, x, 0, vs, m), us => n => R.Run(d, k, i, us, n), us => n => R.Run(d, 0, 0, us, n), +us => +n => flat(d, k, i, us, n, h)))
    case Sh.Code.case{+a, +rest}:
      K.ff({R.Run(Sh.Code.case{a, rest}, k, i, vs, m) == R.Run(Sh.Code.case{a, rest}, 0, 0, vs, m) : R.End()}, h)

# Variables with known values
# ---------------------------

# the variables is have the values xs
def Vals(iz: Vs(), xs: Vs(), +vs: Vs()) -> Data:
  match iz xs:
    case Nil{} Nil{}:
      Unit
    case Con{+i, is1} Con{+x, xs1}:
      K.P2(B.V(vs, i, x), Vals(is1, xs1, vs))
    case _ _:
      Empty

# the values after the variable j has got y
def Puts(iz: Vs(), xs: Vs(), +j: U32, +y: U32) -> Vs():
  match iz xs:
    case Con{i, is1} Con{x, xs1}:
      Con{Bool.pick(U32, U32.is_eq(j, i), y, x), Puts(is1, xs1, j, y)}
    case _ xs1:
      xs1

def val.if(z: Bool, +vs: Vs(), +j: U32, +y: U32, +i: U32, +x: U32, +q: {U32.is_eq(j, i) == z : Bool}, h: B.V(vs, i, x)) -> B.V(Bs.W(vs, j, y), i, Bool.pick(U32, z, y, x)):
  match z:
    case True{}:
      %Q.eq.of(j, i, q) : B.V(Bs.W(vs, j, y), _, y)
      Bs.with.same(vs, j, 0, y, x, (%Equal.sym(U32, j, i, Q.eq.of(j, i, q)) : B.V(vs, _, x); h))
    case False{}:
      Bs.v.other(vs, j, i, y, x, q, h)

def vals.put(iz: Vs(), xs: Vs(), +vs: Vs(), +j: U32, +y: U32, h: Vals(iz, xs, vs)) -> Vals(iz, Puts(iz, xs, j, y), Bs.W(vs, j, y)):
  match iz xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+i, +is1} Con{+x, +xs1} Tuple{+a, more}:
      (val.if(U32.is_eq(j, i), vs, j, y, i, x, {==}, a), vals.put(is1, xs1, vs, j, y, more))
    case Nil{} Con{_, _} n:
      n
    case Con{_, _} Nil{} n:
      n

def Nth(xs: Vs(), j: Nat) -> Maybe<&2, U32>:
  match xs j:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      Some{x}
    case Con{_, rest} 1n+p:
      Nth(rest, p)

def vals.get(iz: Vs(), xs: Vs(), j: Nat, +vs: Vs(), +i: U32, +x: U32, +e: {Nth(iz, j) == Some{i} : Maybe<&2, U32>}, +f: {Nth(xs, j) == Some{x} : Maybe<&2, U32>}, h: Vals(iz, xs, vs)) -> B.V(vs, i, x):
  match iz xs j h:
    case Nil{} Nil{} _ _:
      K.none.some(U32, B.V(vs, i, x), i, e)
    case Con{+q, +is1} Con{+y, +xs1} 0n Tuple{a, _}:
      %K.some.inj(U32, q, i, e) : B.V(vs, _, x)
      %K.some.inj(U32, y, x, f) : B.V(vs, q, _)
      a
    case Con{+q, +is1} Con{+y, +xs1} 1n+(+p) Tuple{_, more}:
      vals.get(is1, xs1, p, vs, i, x, e, f, more)
    case Nil{} Con{_, _} _ n:
      Empty.absurd(B.V(vs, i, x), n)
    case Con{_, _} Nil{} _ n:
      Empty.absurd(B.V(vs, i, x), n)

def Is() -> Vs():
  [Ma.Pc(), Ma.Left(), Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi()]

# vs has the values xs, and is as vs0 but for what a turn changes
def At(+vs0: Vs(), +vs: Vs(), +xs: Vs()) -> Data:
  K.P2(Vals(Is(), xs, vs), {Bs.Mask(Changed(), vs) == Bs.Mask(Changed(), vs0) : Vs()})

def at.put(+vs0: Vs(), +vs: Vs(), +xs: Vs(), +i: U32, +x: U32, +h: {Bs.Has(Changed(), i) == True{} : Bool}, a: At(vs0, vs, xs)) -> At(vs0, Bs.W(vs, i, x), Puts(Is(), xs, i, x)):
  (v, e) = a
  (vals.put(Is(), xs, vs, i, x, v), Equal.trans(Vs(), Bs.Mask(Changed(), Bs.W(vs, i, x)), Bs.Mask(Changed(), vs), Bs.Mask(Changed(), vs0), Bs.mask.with(Changed(), vs, i, x, h), e))

def at.get(+vs0: Vs(), +vs: Vs(), +xs: Vs(), +j: Nat, +i: U32, +x: U32, +e: {Nth(Is(), j) == Some{i} : Maybe<&2, U32>}, +f: {Nth(xs, j) == Some{x} : Maybe<&2, U32>}, a: At(vs0, vs, xs)) -> B.V(vs, i, x):
  (v, _) = a
  vals.get(Is(), xs, j, vs, i, x, e, f, v)

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def mask.at(xs: Vs(), +vs: Vs(), +i: U32, +h: {Bs.Has(xs, i) == False{} : Bool}) -> {Me.At(U32, Bs.Mask(xs, vs), i, 0) == Me.At(U32, vs, i, 0) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      +o = or.no(U32.is_eq(i, j), Bs.Has(rest, i), h)
      Equal.trans(Maybe<&2, U32>, Me.At(U32, Bs.Mask(rest, Bs.W(vs, j, 0)), i, 0), Me.At(U32, Bs.W(vs, j, 0), i, 0), Me.At(U32, vs, i, 0), mask.at(rest, Bs.W(vs, j, 0), i, K.p2.snd({U32.is_eq(i, j) == False{} : Bool}, {Bs.Has(rest, i) == False{} : Bool}, o)),
        Bs.with.other(vs, j, i, 0, 0, Bs.eq.flip(U32.is_eq(j, i), i, j, {==}, K.p2.fst({U32.is_eq(i, j) == False{} : Bool}, {Bs.Has(rest, i) == False{} : Bool}, o))))

# a variable outside of the list xs, in which vs and vs0 may differ
def fixed(+xs: Vs(), +vs0: Vs(), +vs: Vs(), +i: U32, +a: U32, +n: {Bs.Has(xs, i) == False{} : Bool}, +e: {Bs.Mask(xs, vs) == Bs.Mask(xs, vs0) : Vs()}, h: B.V(vs0, i, a)) -> B.V(vs, i, a):
  K.trans4(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Me.At(U32, Bs.Mask(xs, vs), i, 0), Me.At(U32, Bs.Mask(xs, vs0), i, 0), Me.At(U32, vs0, i, 0), Some{a}, Equal.sym(Maybe<&2, U32>, Me.At(U32, Bs.Mask(xs, vs), i, 0), Me.At(U32, vs, i, 0), mask.at(xs, vs, i, n)),
    Equal.cong(Vs(), Maybe<&2, U32>, z => Me.At(U32, z, i, 0), Bs.Mask(xs, vs), Bs.Mask(xs, vs0), e), mask.at(xs, vs0, i, n), h)

def at.fixed(+vs0: Vs(), +vs: Vs(), +xs: Vs(), +i: U32, +x: U32, +n: {Bs.Has(Changed(), i) == False{} : Bool}, h: B.V(vs0, i, x), a: At(vs0, vs, xs)) -> B.V(vs, i, x):
  (_, e) = a
  fixed(Changed(), vs0, vs, i, x, n, e, h)

# Rules
# -----

def let(+i: U32, +e: Sh.Exp, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(e, vs, m, x), h: Does(c, Bs.W(vs, i, x), m, ws, m2)) -> Does(Ma.Let(i, e, c), vs, m, ws, m2):
  R.set(r => {r == Some{Me.St{ws, m2}} : R.End()}, i, e, c, 0, 0, vs, m, x, g, h)

def yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(t, vs, m, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, h: Does(a, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Sh.Code.if{t, a, b, c}, vs, m, ws, m2):
  R.if.yes(r => {r == Some{Me.St{ws, m2}} : R.End()}, t, a, b, c, 0, 0, vs, m, x, g, n, R.then(r => {r == Some{Me.St{ws, m2}} : R.End()}, R.Run(a, 0, 0, vs, m), c, 0, 0, us, m1, h, k))

def no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +x: U32, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, g: R.Is(t, vs, m, x), +n: {U32.is_ne(x, 0) == False{} : Bool}, h: Does(b, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Sh.Code.if{t, a, b, c}, vs, m, ws, m2):
  R.if.no(r => {r == Some{Me.St{ws, m2}} : R.End()}, t, a, b, c, 0, 0, vs, m, x, g, n, R.then(r => {r == Some{Me.St{ws, m2}} : R.End()}, R.Run(b, 0, 0, vs, m), c, 0, 0, us, m1, h, k))

def seq(+a: Sh.Code, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +us: Vs(), +m1: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, h: Does(a, vs, m, us, m1), k: Does(c, us, m1, ws, m2)) -> Does(Gr.Seq(a, c), vs, m, ws, m2):
  yes(Ma.K(1), a, Ma.End(), c, vs, m, 1, us, m1, ws, m2, {==}, {==}, h, k)

# The code in parts
# -----------------

def Count.code() -> Sh.Code:
  Ma.Let(Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()})

def Jump.code() -> Sh.Code:
  Gr.Seq(Gr.When(Ma.V(Gr.Goes()), Gr.Jumps()), Gr.Top.late())

def After.code() -> Sh.Code:
  Gr.Seq(Gr.When(Ma.Join(Ma.V(Gr.Goes()), Ma.V(Gr.Again())), Jump.code()), Ma.Tested(Count.code()))

def Go.code() -> Sh.Code:
  Gr.Seq(Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Gr.When(Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(Gr.On())), Gr.Bulk()))

def Switch.code() -> Sh.Code:
  Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Gr.Group.cases(Ma.Ops.all()), After.code()}

def Known.code() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Switch.code())))

def Second.code() -> Sh.Code:
  Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Known.code())

def First.code() -> Sh.Code:
  Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Second.code())

def turn.is() -> {Gr.Group.turn() == Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code())))))))) : Sh.Code}:
  {==}

def cases.go(+vs: Vs(), +m: Mm.Buffers) -> {R.Run(Gr.Group.cases(Ma.Ops.all()), 61, 0, vs, m) == R.Run(Go.code(), 61, 61, vs, m) : R.End()}:
  {==}

# The operands
# ------------

# where the operand a is
def place.is(+v: U32, +a: U32, +vs: Vs(), +m: Mm.Buffers, +fp: U32, g: B.V(vs, v, a), w: B.V(vs, Ma.W(), 0), f: B.V(vs, Ma.Fp(), fp)) -> R.Is(Ma.Shl(Ma.Add(Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), vs, m, B.Local(fp, a)):
  %G.comm(a, fp) : R.Is(Ma.Shl(Ma.Add(Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), vs, m, O.Left(_, 1n))
  R.bin(Sh.Bin.shl{}, Ma.Add(Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), Ma.K(1), vs, m, U32.add(a, fp), 1, O.Left(U32.add(a, fp), 1n),
    R.bin(Sh.Bin.add{}, Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp())), vs, m, a, fp, U32.add(a, fp), g, R.pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()), vs, m, 0, 0, fp, w, {==}, f), {==}), {==}, Wd.shl(U32.add(a, fp), 1))

# an operand that is a local of the frame. s: how far its two bits are up in the code
def operand(+sh: U32, +v: U32, +a: U32, +l: U32, +h: U32, +c: Sh.Code, +vs: Vs(), +m: Mm.Buffers, +fp: U32, +x: U32, +y: U32, +ws: Vs(), +m2: Mm.Buffers, +g: R.Is(Ma.And(Ma.Shr(Ma.V(Ma.Code()), sh), Ma.K(3)), vs, m, 0), +w: B.V(Bs.W(vs, Ma.W(), 0), Ma.W(), 0), +gv: B.V(Bs.W(vs, Ma.W(), 0), v, a), +gf: B.V(Bs.W(vs, Ma.W(), 0), Ma.Fp(), fp),
  +u: B.V(Bs.W(Bs.W(vs, Ma.W(), 0), Ma.U(), B.Local(fp, a)), Ma.U(), B.Local(fp, a)), +u2: B.V(Bs.W(Bs.W(Bs.W(vs, Ma.W(), 0), Ma.U(), B.Local(fp, a)), l, x), Ma.U(), B.Local(fp, a)), +r: Read.two(m, fp, a, x, y),
  k: Does(c, Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.W(), 0), Ma.U(), B.Local(fp, a)), l, x), h, y), m, ws, m2)) -> Does(Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), sh), v, l, h, c), vs, m, ws, m2):
  (+r1, +r2) = r
  +v1 = Bs.W(vs, Ma.W(), 0)
  +v2 = Bs.W(v1, Ma.U(), B.Local(fp, a))
  +v3 = Bs.W(v2, l, x)
  +v4 = Bs.W(v3, h, y)
  +small = Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(v)), Ma.Load(3, Ma.U(), l, h))
  +heap = Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(v)), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), l, h))
  +own = Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), l, h))
  let(Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), sh), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), small, Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), heap, own, Ma.End()}, c}, vs, m, 0, ws, m2, g,
    no(Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), small, Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), heap, own, Ma.End()}, c, v1, m, 0, v4, m, ws, m2, R.bin(Sh.Bin.eq{}, Ma.V(Ma.W()), Ma.K(1), v1, m, 0, 1, 0, w, {==}, {==}), {==},
      no(Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), heap, own, Ma.End(), v1, m, 0, v4, m, v4, m, R.bin(Sh.Bin.eq{}, Ma.V(Ma.W()), Ma.K(2), v1, m, 0, 2, 0, w, {==}, {==}), {==},
        let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(v), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), l, h), v1, m, B.Local(fp, a), v4, m, place.is(v, a, v1, m, fp, gv, w, gf),
          let(l, Sh.Exp.at{0, Ma.V(Ma.U())}, Ma.Let(h, Sh.Exp.at{0, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End()), v2, m, x, v4, m, R.at(0, Ma.V(Ma.U()), v2, m, B.Local(fp, a), x, u, r1),
            let(h, Sh.Exp.at{0, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End(), v3, m, y, v4, m, R.at(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), v3, m, U32.add(B.Local(fp, a), 1), y, R.bin(Sh.Bin.add{}, Ma.V(Ma.U()), Ma.K(1), v3, m, B.Local(fp, a), 1, U32.add(B.Local(fp, a), 1), u2, {==}, {==}), r2), {==}))), {==}), k))

# The end of the turn
# -------------------

def count.if(z: Bool, +us: Vs(), +m: Mm.Buffers, +nx: U32, +left: U32, +e: {U32.is_ne(left, 0) == z : Bool}, +g: B.V(Bs.W(us, Ma.Pc(), nx), Ma.Left(), left)) ->
  Does(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, Bs.W(us, Ma.Pc(), nx), m, Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), m):
  match z:
    case True{}:
      +v = Bs.W(us, Ma.Pc(), nx)
      +w = Bs.W(v, Ma.Left(), U32.sub(left, 1))
      yes(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), v, m, left, w, m, w, m, g, e,
        let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), v, m, U32.sub(left, 1), w, m, R.bin(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), v, m, left, 1, U32.sub(left, 1), g, {==}, {==}), {==}), {==})
    case False{}:
      +v = Bs.W(us, Ma.Pc(), nx)
      +w = Bs.W(v, Ma.Run(), 0)
      no(Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), v, m, left, w, m, w, m, g, e, let(Ma.Run(), Ma.K(0), Ma.End(), v, m, 0, w, m, {==}, {==}), {==})

def below(+k: U32, +us: Vs(), +m: Mm.Buffers, +z: U32, +c: B.V(us, Ma.Code(), 189), +e: {Me.Bin.eval(Sh.Bin.lt{}, 61, k) == Some{z} : Maybe<&2, U32>}) -> R.Is(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(k)), us, m, z):
  R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(k), us, m, 61, k, z, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), us, m, 189, 127, 61, c, {==}, {==}), {==}, e)

def given(+us: Vs(), +m: Mm.Buffers, +y: B.V(us, Ma.Many.var(), 0)) -> Does(Ma.Given(), us, m, us, m):
  no(Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}))), Ma.End(), Ma.End(), us, m, 0, us, m, us, m, y, {==}, {==}, {==})

def after(+us: Vs(), +m: Mm.Buffers, +nx: U32, +left: U32, +g: B.V(us, Gr.Goes(), 0), +b: B.V(us, Gr.Again(), 0), +c: B.V(us, Ma.Code(), 189), +y: B.V(us, Ma.Many.var(), 0), +n: B.V(us, Ma.Next(), nx), +l: B.V(us, Ma.Left(), left)) -> Does(After.code(), us, m, Ended(us, nx, left), m):
  +ws = Ended(us, nx, left)
  +floats = {Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  seq(Gr.When(Ma.Join(Ma.V(Gr.Goes()), Ma.V(Gr.Again())), Jump.code()), Ma.Tested(Count.code()), us, m, us, m, ws, m, no(Ma.Join(Ma.V(Gr.Goes()), Ma.V(Gr.Again())), Jump.code(), Ma.End(), Ma.End(), us, m, 0, us, m, us, m, R.bin(Sh.Bin.or{}, Ma.V(Gr.Goes()), Ma.V(Gr.Again()), us, m, 0, 0, 0, g, b, {==}), {==}, {==}, {==}),
    no(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, floats, Count.code(), us, m, 0, us, m, ws, m, below(6, us, m, 0, c, {==}), {==},
      yes(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), us, m, 1, us, m, us, m, below(71, us, m, 1, c, {==}), {==}, {==}, given(us, m, y)),
      let(Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, us, m, nx, ws, m, n,
        count.if(U32.is_ne(left, 0), us, m, nx, left, {==}, Bs.v.other(us, Ma.Pc(), Ma.Left(), nx, left, {==}, l)))))

def ended.pc(z: Bool, +us: Vs(), +nx: U32, +left: U32, +old: U32, h: B.V(us, Ma.Pc(), old)) -> B.V(Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), Ma.Pc(), nx):
  match z:
    case True{}:
      Bs.v.other(Bs.W(us, Ma.Pc(), nx), Ma.Left(), Ma.Pc(), U32.sub(left, 1), nx, {==}, Bs.with.same(us, Ma.Pc(), 0, nx, old, h))
    case False{}:
      Bs.v.other(Bs.W(us, Ma.Pc(), nx), Ma.Run(), Ma.Pc(), 0, nx, {==}, Bs.with.same(us, Ma.Pc(), 0, nx, old, h))

def ended.mask(z: Bool, +us: Vs(), +nx: U32, +left: U32) -> {Bs.Mask(Changed(), Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0))) == Bs.Mask(Changed(), us) : Vs()}:
  match z:
    case True{}:
      Equal.trans(Vs(), Bs.Mask(Changed(), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1))), Bs.Mask(Changed(), Bs.W(us, Ma.Pc(), nx)), Bs.Mask(Changed(), us), Bs.mask.with(Changed(), Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1), {==}), Bs.mask.with(Changed(), us, Ma.Pc(), nx, {==}))
    case False{}:
      Equal.trans(Vs(), Bs.Mask(Changed(), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), Bs.Mask(Changed(), Bs.W(us, Ma.Pc(), nx)), Bs.Mask(Changed(), us), Bs.mask.with(Changed(), Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0, {==}), Bs.mask.with(Changed(), us, Ma.Pc(), nx, {==}))

# LAW: the instruction runs Bulk, and the turn does nothing else
def turn.on(+vs: Vs(), +m: Mm.Buffers, +pc: U32, +fp: U32, +left: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +us: Vs(), +m2: Mm.Buffers, +nx: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +a5: U32, +a6: U32, +a7: U32, +a8: U32, +s0: At(vs, vs, [pc, left, a0, a1, a2, a3, a4, a5, a6, a7, a8]), +hf: B.V(vs, Ma.Fp(), fp), +ho: B.V(vs, Gr.On(), 1), +hg: Quiet(vs), +c0: {Me.Read(m, 3, pc) == Some{189} : Maybe<&2, U32>}, +c1: {Me.Read(m, 3, U32.add(pc, 1)) == Some{k} : Maybe<&2, U32>}, +c2: {Me.Read(m, 3, U32.add(pc, 2)) == Some{0} : Maybe<&2, U32>}, +c3: {Me.Read(m, 3, U32.add(pc, 3)) == Some{w} : Maybe<&2, U32>},
  +first: Read.two(m, fp, k, x0, x1), +second: Read.two(m, fp, 0, y0, y1), +bulk: Does(Gr.Bulk(), Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), m, us, m2), +next: B.V(us, Ma.Next(), nx), +same: {B.Scan.rest(us) == B.Scan.rest(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w)) : Vs()}) ->
  K.P2(Does(Gr.Group.turn(), vs, m, Ended(us, nx, left), m2), K.P2(B.V(Ended(us, nx, left), Ma.Pc(), nx), {Bs.Mask(Changed(), Ended(us, nx, left)) == Bs.Mask(Changed(), vs) : Vs()})):
  +v1 = Bs.W(vs, Ma.Code(), 189)
  +s1 = at.put(vs, vs, [pc, left, a0, a1, a2, a3, a4, a5, a6, a7, a8], Ma.Code(), 189, {==}, s0)
  +v2 = Bs.W(v1, Ma.PA(), k)
  +s2 = at.put(vs, v1, [pc, left, 189, a1, a2, a3, a4, a5, a6, a7, a8], Ma.PA(), k, {==}, s1)
  +v3 = Bs.W(v2, Ma.PB(), 0)
  +s3 = at.put(vs, v2, [pc, left, 189, k, a2, a3, a4, a5, a6, a7, a8], Ma.PB(), 0, {==}, s2)
  +v4 = Bs.W(v3, Ma.PD(), w)
  +s4 = at.put(vs, v3, [pc, left, 189, k, 0, a3, a4, a5, a6, a7, a8], Ma.PD(), w, {==}, s3)
  +v5 = Bs.W(v4, Ma.PE(), 0)
  +s5 = at.put(vs, v4, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], Ma.PE(), 0, {==}, s4)
  +v6 = Bs.W(v5, Ma.Next(), U32.add(pc, 4))
  +s6 = at.put(vs, v5, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], Ma.Next(), U32.add(pc, 4), {==}, s5)
  +v7 = Bs.W(v6, Ma.To(), fp)
  +s7 = at.put(vs, v6, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], Ma.To(), fp, {==}, s6)
  +v8 = Bs.W(v7, Ma.Many.var(), 0)
  +s8 = at.put(vs, v7, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], Ma.Many.var(), 0, {==}, s7)
  +v9 = Bs.W(v8, Ma.W(), 0)
  +s9 = at.put(vs, v8, [pc, left, 189, k, 0, w, 0, a5, a6, a7, a8], Ma.W(), 0, {==}, s8)
  +v10 = Bs.W(v9, Ma.U(), B.Local(fp, k))
  +s10 = at.put(vs, v9, [pc, left, 189, k, 0, w, 0, 0, a6, a7, a8], Ma.U(), B.Local(fp, k), {==}, s9)
  +v11 = Bs.W(v10, Ma.XL(), x0)
  +s11 = at.put(vs, v10, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), a7, a8], Ma.XL(), x0, {==}, s10)
  +v12 = Bs.W(v11, Ma.XHi(), x1)
  +s12 = at.put(vs, v11, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, a8], Ma.XHi(), x1, {==}, s11)
  +v13 = Bs.W(v12, Ma.W(), 0)
  +s13 = at.put(vs, v12, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], Ma.W(), 0, {==}, s12)
  +v14 = Bs.W(v13, Ma.U(), B.Local(fp, 0))
  +s14 = at.put(vs, v13, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], Ma.U(), B.Local(fp, 0), {==}, s13)
  +v15 = Bs.W(v14, Ma.YL(), y0)
  +s15 = at.put(vs, v14, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.YL(), y0, {==}, s14)
  +v16 = Bs.W(v15, Ma.YHi(), y1)
  +s16 = at.put(vs, v15, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.YHi(), y1, {==}, s15)
  +v17 = Bs.W(v16, Ma.RL(), x0)
  +s17 = at.put(vs, v16, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.RL(), x0, {==}, s16)
  +v18 = Bs.W(v17, Ma.RH(), x1)
  +s18 = at.put(vs, v17, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.RH(), x1, {==}, s17)
  +v19 = Bs.W(v18, Ma.Code(), 189)
  +s19 = at.put(vs, v18, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.Code(), 189, {==}, s18)
  +v20 = Bs.W(v19, Ma.Next(), U32.add(pc, w))
  +s20 = at.put(vs, v19, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Ma.Next(), U32.add(pc, w), {==}, s19)
  +ws = {Ended(us, nx, left) : Vs()}
  +go = {seq(Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Gr.When(Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(Gr.On())), Gr.Bulk()), v19, m, v20, m, us, m2,
    let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End(), v19, m, U32.add(pc, w), v20, m, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.V(Ma.PD()), v19, m, pc, w, U32.add(pc, w), at.get(vs, v19, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 0n, Ma.Pc(), pc, {==}, {==}, s19), at.get(vs, v19, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 5n, Ma.PD(), w, {==}, {==}, s19), {==}), {==}),
    yes(Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(Gr.On())), Gr.Bulk(), Ma.End(), Ma.End(), v20, m, 1, us, m2, us, m2, R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(Gr.On()), v20, m, 1, 1, 1, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), v20, m, 189, 7, 1, at.get(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 2n, Ma.Code(), 189, {==}, {==}, s20), {==}, {==}), at.fixed(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Gr.On(), 1, {==}, ho, s20), {==}), {==}, bulk, {==})) : Does(Go.code(), v19, m, us, m2)}
  +af = {after(us, m2, nx, left, fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Gr.Goes(), 0, {==}, same, at.fixed(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Gr.Goes(), 0, {==}, K.p2.fst(B.V(vs, Gr.Goes(), 0), B.V(vs, Gr.Again(), 0), hg), s20)), fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Gr.Again(), 0, {==}, same, at.fixed(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], Gr.Again(), 0, {==}, K.p2.snd(B.V(vs, Gr.Goes(), 0), B.V(vs, Gr.Again(), 0), hg), s20)), fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Ma.Code(), 189, {==}, same, at.get(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 2n, Ma.Code(), 189, {==}, {==}, s20)), fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Ma.Many.var(), 0, {==}, same, at.get(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 6n, Ma.Many.var(), 0, {==}, {==}, s20)), next, fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Ma.Left(), left, {==}, same, at.get(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 1n, Ma.Left(), left, {==}, {==}, s20))) : Does(After.code(), us, m2, ws, m2)}
  +sw = {R.switch(r => {r == Some{Me.St{ws, m2}} : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Gr.Group.cases(Ma.Ops.all()), After.code(), 0, 0, v19, m, 61, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), v19, m, 189, 127, 61, at.get(vs, v19, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 2n, Ma.Code(), 189, {==}, {==}, s19), {==}, {==}),
    R.then(r => {r == Some{Me.St{ws, m2}} : R.End()}, R.Run(Gr.Group.cases(Ma.Ops.all()), 61, 0, v19, m), After.code(), 0, 0, us, m2, Equal.trans(R.End(), R.Run(Gr.Group.cases(Ma.Ops.all()), 61, 0, v19, m), R.Run(Go.code(), 61, 61, v19, m), Some{Me.St{us, m2}}, cases.go(v19, m), Equal.trans(R.End(), R.Run(Go.code(), 61, 61, v19, m), R.Run(Go.code(), 0, 0, v19, m), Some{Me.St{us, m2}}, flat(Go.code(), 61, 61, v19, m, {==}), go)), af)) : Does(Switch.code(), v19, m, ws, m2)}
  (let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code()))))))), vs, m, 189, ws, m2, R.at(3, Ma.V(Ma.Pc()), vs, m, pc, 189, at.get(vs, vs, [pc, left, a0, a1, a2, a3, a4, a5, a6, a7, a8], 0n, Ma.Pc(), pc, {==}, {==}, s0), c0),
    let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code())))))), v1, m, k, ws, m2, R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1)), v1, m, U32.add(pc, 1), k, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(1), v1, m, pc, 1, U32.add(pc, 1), at.get(vs, v1, [pc, left, 189, a1, a2, a3, a4, a5, a6, a7, a8], 0n, Ma.Pc(), pc, {==}, {==}, s1), {==}, {==}), c1),
    let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code()))))), v2, m, 0, ws, m2, R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2)), v2, m, U32.add(pc, 2), 0, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(2), v2, m, pc, 2, U32.add(pc, 2), at.get(vs, v2, [pc, left, 189, k, a2, a3, a4, a5, a6, a7, a8], 0n, Ma.Pc(), pc, {==}, {==}, s2), {==}, {==}), c2),
    let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code())))), v3, m, w, ws, m2, R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3)), v3, m, U32.add(pc, 3), w, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(3), v3, m, pc, 3, U32.add(pc, 3), at.get(vs, v3, [pc, left, 189, k, 0, a3, a4, a5, a6, a7, a8], 0n, Ma.Pc(), pc, {==}, {==}, s3), {==}, {==}), c3),
    let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code()))), v4, m, 0, ws, m2, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(12), v4, m, 189, 12, 0, at.get(vs, v4, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], 2n, Ma.Code(), 189, {==}, {==}, s4), {==}, {==}),
    let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code())), v5, m, U32.add(pc, 4), ws, m2, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(4), v5, m, pc, 4, U32.add(pc, 4), at.get(vs, v5, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], 0n, Ma.Pc(), pc, {==}, {==}, s5), {==}, {==}),
    let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), First.code()), v6, m, fp, ws, m2, at.fixed(vs, v6, [pc, left, 189, k, 0, w, a4, a5, a6, a7, a8], Ma.Fp(), fp, {==}, hf, s6),
    let(Ma.Many.var(), Ma.K(0), First.code(), v7, m, 0, ws, m2, {==},
    operand(8, Ma.PA(), k, Ma.XL(), Ma.XHi(), Second.code(), v8, m, fp, x0, x1, ws, m2, R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 8), Ma.K(3), v8, m, 0, 3, 0, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(8), v8, m, 189, 8, 0, at.get(vs, v8, [pc, left, 189, k, 0, w, 0, a5, a6, a7, a8], 2n, Ma.Code(), 189, {==}, {==}, s8), {==}, {==}), {==}, {==}), at.get(vs, v9, [pc, left, 189, k, 0, w, 0, 0, a6, a7, a8], 7n, Ma.W(), 0, {==}, {==}, s9), at.get(vs, v9, [pc, left, 189, k, 0, w, 0, 0, a6, a7, a8], 3n, Ma.PA(), k, {==}, {==}, s9), at.fixed(vs, v9, [pc, left, 189, k, 0, w, 0, 0, a6, a7, a8], Ma.Fp(), fp, {==}, hf, s9), at.get(vs, v10, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), a7, a8], 8n, Ma.U(), B.Local(fp, k), {==}, {==}, s10), at.get(vs, v11, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, a8], 8n, Ma.U(), B.Local(fp, k), {==}, {==}, s11), first,
      operand(10, Ma.PB(), 0, Ma.YL(), Ma.YHi(), Known.code(), v12, m, fp, y0, y1, ws, m2, R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 10), Ma.K(3), v12, m, 0, 3, 0, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(10), v12, m, 189, 10, 0, at.get(vs, v12, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], 2n, Ma.Code(), 189, {==}, {==}, s12), {==}, {==}), {==}, {==}), at.get(vs, v13, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], 7n, Ma.W(), 0, {==}, {==}, s13), at.get(vs, v13, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], 4n, Ma.PB(), 0, {==}, {==}, s13), at.fixed(vs, v13, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, k), x0, x1], Ma.Fp(), fp, {==}, hf, s13), at.get(vs, v14, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 8n, Ma.U(), B.Local(fp, 0), {==}, {==}, s14), at.get(vs, v15, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 8n, Ma.U(), B.Local(fp, 0), {==}, {==}, s15), second,
        let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Switch.code())), v16, m, x0, ws, m2, at.get(vs, v16, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 9n, Ma.XL(), x0, {==}, {==}, s16),
          let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Switch.code()), v17, m, x1, ws, m2, at.get(vs, v17, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 10n, Ma.XHi(), x1, {==}, {==}, s17),
            let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Switch.code(), v18, m, 189, ws, m2, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(255), v18, m, 189, 255, 189, at.get(vs, v18, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 2n, Ma.Code(), 189, {==}, {==}, s18), {==}, {==}), sw))))))))))))),
    (ended.pc(U32.is_ne(left, 0), us, nx, left, pc, fixed([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], v20, us, Ma.Pc(), pc, {==}, same, at.get(vs, v20, [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], 0n, Ma.Pc(), pc, {==}, {==}, s20))), Equal.trans(Vs(), Bs.Mask(Changed(), ws), Bs.Mask(Changed(), us), Bs.Mask(Changed(), vs), ended.mask(U32.is_ne(left, 0), us, nx, left),
      Equal.trans(Vs(), Bs.Mask(Changed(), us), Bs.Mask(Changed(), v20), Bs.Mask(Changed(), vs), Equal.cong(Vs(), Vs(), z => Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH(), Ma.Pc(), Ma.Left(), Ma.Run()], z), B.Scan.rest(us), B.Scan.rest(v20), same), K.p2.snd(Vals(Is(), [pc, left, 189, k, 0, w, 0, 0, B.Local(fp, 0), x0, x1], v20), {Bs.Mask(Changed(), v20) == Bs.Mask(Changed(), vs) : Vs()}, s20)))))

def turn.of(+vs: Vs(), +m: Mm.Buffers, +pc: U32, +fp: U32, +left: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +us: Vs(), +m2: Mm.Buffers, +nx: U32, +hp: B.V(vs, Ma.Pc(), pc), +hl: B.V(vs, Ma.Left(), left), +hf: B.V(vs, Ma.Fp(), fp), +ho: B.V(vs, Gr.On(), 1), +hg: Quiet(vs), +code: Marked.by(m, pc, k, w), +first: Read.two(m, fp, k, x0, x1), +second: Read.two(m, fp, 0, y0, y1), +bulk: Does(Gr.Bulk(), Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), m, us, m2), +next: B.V(us, Ma.Next(), nx), +same: {B.Scan.rest(us) == B.Scan.rest(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w)) : Vs()}, h0: Bs.Some.at(vs, Ma.Code(), 0), h1: Bs.Some.at(vs, Ma.PA(), 0), h2: Bs.Some.at(vs, Ma.PB(), 0), h3: Bs.Some.at(vs, Ma.PD(), 0), h4: Bs.Some.at(vs, Ma.Many.var(), 0), h5: Bs.Some.at(vs, Ma.W(), 0), h6: Bs.Some.at(vs, Ma.U(), 0), h7: Bs.Some.at(vs, Ma.XL(), 0), h8: Bs.Some.at(vs, Ma.XHi(), 0)) ->
  K.P2(Does(Gr.Group.turn(), vs, m, Ended(us, nx, left), m2), K.P2(B.V(Ended(us, nx, left), Ma.Pc(), nx), {Bs.Mask(Changed(), Ended(us, nx, left)) == Bs.Mask(Changed(), vs) : Vs()})):
  (q1, q2) = code
  (+c0, +c1) = q1
  (+c2, +c3) = q2
  (+a0, +e0) = h0
  (+a1, +e1) = h1
  (+a2, +e2) = h2
  (+a3, +e3) = h3
  (+a4, +e4) = h4
  (+a5, +e5) = h5
  (+a6, +e6) = h6
  (+a7, +e7) = h7
  (+a8, +e8) = h8
  turn.on(vs, m, pc, fp, left, k, x0, x1, y0, y1, w, us, m2, nx, a0, a1, a2, a3, a4, a5, a6, a7, a8, ((hp, (hl, (e0, (e1, (e2, (e3, (e4, (e5, (e6, (e7, (e8, Unit{}))))))))))), {==}), hf, ho, hg, c0, c1, c2, c3, first, second, bulk, next, same)

def turn.vars(+vs: Vs(), +m: Mm.Buffers, +pc: U32, +fp: U32, +left: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +us: Vs(), +m2: Mm.Buffers, +nx: U32, vars: K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Quiet(vs)))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}, +code: Marked.by(m, pc, k, w), +first: Read.two(m, fp, k, x0, x1), +second: Read.two(m, fp, 0, y0, y1), +bulk: Does(Gr.Bulk(), Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), m, us, m2), +next: B.V(us, Ma.Next(), nx), +same: {B.Scan.rest(us) == B.Scan.rest(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w)) : Vs()}) ->
  K.P2(Does(Gr.Group.turn(), vs, m, Ended(us, nx, left), m2), K.P2(B.V(Ended(us, nx, left), Ma.Pc(), nx), {Bs.Mask(Changed(), Ended(us, nx, left)) == Bs.Mask(Changed(), vs) : Vs()})):
  (g1, g2) = vars
  (+hp, +hf) = g1
  (+hl, g3) = g2
  (+ho, +hg) = g3
  turn.of(vs, m, pc, fp, left, k, x0, x1, y0, y1, w, us, m2, nx, hp, hl, hf, ho, hg, code, first, second, bulk, next, same, Bs.var.at(U32.to_nat(Ma.Code()), vs, Ma.Code(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.PA()), vs, Ma.PA(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.PB()), vs, Ma.PB(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.PD()), vs, Ma.PD(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.Many.var()), vs, Ma.Many.var(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.W()), vs, Ma.W(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.U()), vs, Ma.U(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.XL()), vs, Ma.XL(), {==}, {==}, size), Bs.var.at(U32.to_nat(Ma.XHi()), vs, Ma.XHi(), {==}, {==}, size))

def turn() -> Turn.marked():
  +vs => +m => +pc => +fp => +left => +k => +x0 => +x1 => +y0 => +y1 => +us => +m2 => +nx => +vars => +size => +code => +first => +second => +bulk => +next => +same =>
    turn.vars(vs, m, pc, fp, left, k, x0, x1, y0, y1, 4, us, m2, nx, vars, size, code, first, second, bulk, next, same)

# The variables when Bulk starts
# ------------------------------

def before.mask.by(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32) -> {Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Before.by(vs, pc, fp, k, x0, x1, y0, y1, w)) == Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs) : Vs()}:
  +e20 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189), Ma.Next(), U32.add(pc, w), {==})
  +e19 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189, {==})
  +e18 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1, {==})
  +e17 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0, {==})
  +e16 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1, {==})
  +e15 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0, {==})
  +e14 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0), {==})
  +e13 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0, {==})
  +e12 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1, {==})
  +e11 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0, {==})
  +e10 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k), {==})
  +e9 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0, {==})
  +e8 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0, {==})
  +e7 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp, {==})
  +e6 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4), {==})
  +e5 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0, {==})
  +e4 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w, {==})
  +e3 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0, {==})
  +e2 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(vs, Ma.Code(), 189), Ma.PA(), k, {==})
  +e1 = Bs.mask.with([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs, Ma.Code(), 189, {==})
  Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189), Ma.Next(), U32.add(pc, w))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e20, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e19, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e18, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e17, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e16, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e15, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e14, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e13, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e12, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e11, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e10, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e9, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e8, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e7, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4))), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e6, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e5, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e4, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e3, Equal.trans(Vs(), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Bs.W(vs, Ma.Code(), 189)), Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs), e2, e1)))))))))))))))))))

def before.mask(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32) -> {Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], Before(vs, pc, fp, k, x0, x1, y0, y1)) == Bs.Mask([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs) : Vs()}:
  before.mask.by(vs, pc, fp, k, x0, x1, y0, y1, 4)

# a variable that the turn did not write before Bulk
def before.fixed.by(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +i: U32, +a: U32, +n: {Bs.Has([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], i) == False{} : Bool}, h: B.V(vs, i, a)) -> B.V(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), i, a):
  fixed([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], vs, Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), i, a, n, before.mask.by(vs, pc, fp, k, x0, x1, y0, y1, w), h)

def before.fixed(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +i: U32, +a: U32, +n: {Bs.Has([Ma.Code(), Ma.PA(), Ma.PB(), Ma.PD(), Ma.PE(), Ma.Next(), Ma.To(), Ma.Many.var(), Ma.W(), Ma.U(), Ma.XL(), Ma.XHi(), Ma.YL(), Ma.YHi(), Ma.RL(), Ma.RH()], i) == False{} : Bool}, h: B.V(vs, i, a)) -> B.V(Before(vs, pc, fp, k, x0, x1, y0, y1), i, a):
  before.fixed.by(vs, pc, fp, k, x0, x1, y0, y1, 4, i, a, n, h)

def before.pa.by(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +h: Bs.Some.at(vs, Ma.PA(), 0)) -> B.V(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), Ma.PA(), k):
  (+a, +e) = h
  Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189), Ma.Next(), Ma.PA(), U32.add(pc, w), k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), Ma.PA(), 189, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), Ma.PA(), x1, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), Ma.PA(), x0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), Ma.PA(), y1, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), Ma.PA(), y0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), Ma.PA(), B.Local(fp, 0), k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), Ma.PA(), 0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), Ma.PA(), x1, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), Ma.PA(), x0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), Ma.PA(), B.Local(fp, k), k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), Ma.PA(), 0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), Ma.PA(), 0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), Ma.PA(), fp, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), Ma.PA(), U32.add(pc, 4), k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), Ma.PA(), 0, k, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), Ma.PA(), w, k, {==}, Bs.v.other(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), Ma.PA(), 0, k, {==}, Bs.with.same(Bs.W(vs, Ma.Code(), 189), Ma.PA(), 0, k, a, Bs.v.other(vs, Ma.Code(), Ma.PA(), 189, a, {==}, e))))))))))))))))))))

def before.pa(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +h: Bs.Some.at(vs, Ma.PA(), 0)) -> B.V(Before(vs, pc, fp, k, x0, x1, y0, y1), Ma.PA(), k):
  before.pa.by(vs, pc, fp, k, x0, x1, y0, y1, 4, h)

def before.next.by(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +w: U32, +h: Bs.Some.at(vs, Ma.Next(), 0)) -> B.V(Before.by(vs, pc, fp, k, x0, x1, y0, y1, w), Ma.Next(), U32.add(pc, w)):
  (+a, +g) = h
  Bs.with.same(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), 189), Ma.Next(), 0, U32.add(pc, w), U32.add(pc, 4), Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), x1), Ma.Code(), Ma.Next(), 189, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), x0), Ma.RH(), Ma.Next(), x1, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), y1), Ma.RL(), Ma.Next(), x0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), y0), Ma.YHi(), Ma.Next(), y1, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), B.Local(fp, 0)), Ma.YL(), Ma.Next(), y0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), 0), Ma.U(), Ma.Next(), B.Local(fp, 0), U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), x1), Ma.W(), Ma.Next(), 0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), x0), Ma.XHi(), Ma.Next(), x1, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), B.Local(fp, k)), Ma.XL(), Ma.Next(), x0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), 0), Ma.U(), Ma.Next(), B.Local(fp, k), U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), 0), Ma.W(), Ma.Next(), 0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), fp), Ma.Many.var(), Ma.Next(), 0, U32.add(pc, 4), {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), U32.add(pc, 4)), Ma.To(), Ma.Next(), fp, U32.add(pc, 4), {==}, Bs.with.same(Bs.W(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), 0), Ma.Next(), 0, U32.add(pc, 4), a, Bs.v.other(Bs.W(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), w), Ma.PE(), Ma.Next(), 0, a, {==}, Bs.v.other(Bs.W(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), 0), Ma.PD(), Ma.Next(), w, a, {==}, Bs.v.other(Bs.W(Bs.W(vs, Ma.Code(), 189), Ma.PA(), k), Ma.PB(), Ma.Next(), 0, a, {==}, Bs.v.other(Bs.W(vs, Ma.Code(), 189), Ma.PA(), Ma.Next(), k, a, {==}, Bs.v.other(vs, Ma.Code(), Ma.Next(), 189, a, {==}, g))))))))))))))))))))

def before.next(+vs: Vs(), +pc: U32, +fp: U32, +k: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +h: Bs.Some.at(vs, Ma.Next(), 0)) -> B.V(Before(vs, pc, fp, k, x0, x1, y0, y1), Ma.Next(), U32.add(pc, 4)):
  before.next.by(vs, pc, fp, k, x0, x1, y0, y1, 4, h)

def len.if(z: Bool, +y: U32, +rest: Vs(), +x: U32, +n: Vs(), +e: {List.length(&2, U32, n) == List.length(&2, U32, rest) : Nat}) -> {List.length(&2, U32, Bool.pick(Vs(), z, Con{x, rest}, Con{y, n})) == 1n+List.length(&2, U32, rest) : Nat}:
  match z:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, a => 1n+a, List.length(&2, U32, n), List.length(&2, U32, rest), e)

def with.len(vs: Vs(), +i: U32, +j: U32, +x: U32) -> {List.length(&2, U32, Me.With(U32, vs, i, j, x)) == List.length(&2, U32, vs) : Nat}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      len.if(U32.is_eq(j, i), y, rest, x, Me.With(U32, rest, i, U32.inc(j), x), with.len(rest, i, U32.inc(j), x))

def mask.len(xs: Vs(), +vs: Vs()) -> {List.length(&2, U32, Bs.Mask(xs, vs)) == List.length(&2, U32, vs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+i, +rest}:
      Equal.trans(Nat, List.length(&2, U32, Bs.Mask(rest, Bs.W(vs, i, 0))), List.length(&2, U32, Bs.W(vs, i, 0)), List.length(&2, U32, vs), mask.len(rest, Bs.W(vs, i, 0)), with.len(vs, i, 0, 0))

# there are as many variables as before
def same.size(+xs: Vs(), +vs: Vs(), +ws: Vs(), +e: {Bs.Mask(xs, ws) == Bs.Mask(xs, vs) : Vs()}, +h: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, ws)) == True{} : Bool}:
  %mask.len(xs, ws) : {Nat.is_lt(U32.to_nat(Gr.Vars()), _) == True{} : Bool}
  %Equal.sym(Vs(), Bs.Mask(xs, ws), Bs.Mask(xs, vs), e) : {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, _)) == True{} : Bool}
  %Equal.sym(Nat, List.length(&2, U32, Bs.Mask(xs, vs)), List.length(&2, U32, vs), mask.len(xs, vs)) : {Nat.is_lt(U32.to_nat(Gr.Vars()), _) == True{} : Bool}
  h

# The clock of the dispatch after the turn
# ----------------------------------------

# the turns that are left, and whether the lane still runs
def Left.next(+left: U32) -> U32:
  Bool.pick(U32, U32.is_ne(left, 0), U32.sub(left, 1), left)

def Run.next(+run: U32, +left: U32) -> U32:
  Bool.pick(U32, U32.is_ne(left, 0), run, 0)

def ended.left.if(z: Bool, +us: Vs(), +nx: U32, +left: U32, +g: B.V(Bs.W(us, Ma.Pc(), nx), Ma.Left(), left)) -> B.V(Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), Ma.Left(), Bool.pick(U32, z, U32.sub(left, 1), left)):
  match z:
    case True{}:
      Bs.with.same(Bs.W(us, Ma.Pc(), nx), Ma.Left(), 0, U32.sub(left, 1), left, g)
    case False{}:
      Bs.v.other(Bs.W(us, Ma.Pc(), nx), Ma.Run(), Ma.Left(), 0, left, {==}, g)

def ended.left(z: Bool, +us: Vs(), +nx: U32, +left: U32, +h: B.V(us, Ma.Left(), left)) -> B.V(Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), Ma.Left(), Bool.pick(U32, z, U32.sub(left, 1), left)):
  +g = Bs.v.other(us, Ma.Pc(), Ma.Left(), nx, left, {==}, h)
  ended.left.if(z, us, nx, left, g)

def ended.run(z: Bool, +us: Vs(), +nx: U32, +left: U32, +run: U32, +h: B.V(us, Ma.Run(), run)) -> B.V(Bool.pick(Vs(), z, Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Left(), U32.sub(left, 1)), Bs.W(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0)), Ma.Run(), Bool.pick(U32, z, run, 0)):
  match z:
    case True{}:
      Bs.v.other(Bs.W(us, Ma.Pc(), nx), Ma.Left(), Ma.Run(), U32.sub(left, 1), run, {==}, Bs.v.other(us, Ma.Pc(), Ma.Run(), nx, run, {==}, h))
    case False{}:
      Bs.with.same(Bs.W(us, Ma.Pc(), nx), Ma.Run(), 0, 0, run, Bs.v.other(us, Ma.Pc(), Ma.Run(), nx, run, {==}, h))

# The turn at the start of a block that has a new one
# ---------------------------------------------------
#
# This block starts with a marked instruction for the number 3 that goes 8 words on. The word at pc + 4 is where the new block is (Gr.Go.early).

# where the lane goes. e: whether it wants the new block
def Early.next(+pc: U32, +e: U32, +a: U32) -> U32:
  Bool.pick(U32, U32.is_ne(e, 0), U32.add(a, 1), U32.add(pc, 8))

# the variables when Bulk ends
def Early.vars(+vs: Vs(), +pc: U32, +e: U32, +a: U32) -> Vs():
  Bool.pick(Vs(), U32.is_ne(e, 0), Bs.W(vs, Ma.Next(), U32.add(a, 1)), vs)

# LAW: the turn goes to the new block when the lane wants it, else behind the four words. It writes no memory, and changes no other variable that lasts
def Turn.early() -> Type:
  @+vs: Vs() -> @+m: Mm.Buffers -> @+pc: U32 -> @+fp: U32 -> @+left: U32 -> @+x0: U32 -> @+x1: U32 -> @+y0: U32 -> @+y1: U32 -> @+e: U32 -> @+a: U32 ->
  @vars: K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Quiet(vs)))) -> @size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool} ->
  @code: Marked.by(m, pc, 3, 8) -> @to: {Me.Read(m, 3, U32.add(pc, 4)) == Some{a} : Maybe<&2, U32>} -> @first: Read.two(m, fp, 3, x0, x1) -> @second: Read.two(m, fp, 0, y0, y1) -> @early: B.V(vs, Gr.Early.var(), e) ->
    K.P2(Does(Gr.Group.turn(), vs, m, Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), m),
      K.P2(B.V(Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), Ma.Pc(), Early.next(pc, e, a)),
        {Bs.Mask(Changed(), Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left)) == Bs.Mask(Changed(), vs) : Vs()}))

def go.early(z: Bool, +us: Vs(), +m: Mm.Buffers, +pc: U32, +e: U32, +a: U32, +q: {U32.is_ne(e, 0) == z : Bool}, +hp: B.V(us, Ma.Pc(), pc), +he: B.V(us, Gr.Early.var(), e), +to: {Me.Read(m, 3, U32.add(pc, 4)) == Some{a} : Maybe<&2, U32>}) ->
  Does(Gr.Go.early(), us, m, Bool.pick(Vs(), z, Bs.W(us, Ma.Next(), U32.add(a, 1)), us), m):
  match z:
    case True{}:
      yes(Ma.V(Gr.Early.var()), Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(4))}, Ma.K(1)), Ma.End()), Ma.End(), Ma.End(), us, m, e, Bs.W(us, Ma.Next(), U32.add(a, 1)), m, Bs.W(us, Ma.Next(), U32.add(a, 1)), m, he, q,
        let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(4))}, Ma.K(1)), Ma.End(), us, m, U32.add(a, 1), Bs.W(us, Ma.Next(), U32.add(a, 1)), m,
          R.bin(Sh.Bin.add{}, Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(4))}, Ma.K(1), us, m, a, 1, U32.add(a, 1), R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), us, m, U32.add(pc, 4), a, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(4), us, m, pc, 4, U32.add(pc, 4), hp, {==}, {==}), to), {==}, {==}), {==}), {==})
    case False{}:
      no(Ma.V(Gr.Early.var()), Ma.Let(Ma.Next(), Ma.Add(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(4))}, Ma.K(1)), Ma.End()), Ma.End(), Ma.End(), us, m, e, us, m, us, m, he, q, {==}, {==})

# Bulk with the number 3 is Go.early
def bulk.early(+us: Vs(), +m: Mm.Buffers, +ws: Vs(), +hk: B.V(us, Ma.PA(), 3), +g: Does(Gr.Go.early(), us, m, ws, m)) -> Does(Gr.Bulk(), us, m, ws, m):
  no(Ma.Eq(Ma.V(Ma.PA()), Ma.K(1)), Gr.Slide.bulk(), Sh.Code.if{Ma.Eq(Ma.V(Ma.PA()), Ma.K(2)), Gr.Scan.bulk(), Gr.Go.early(), Ma.End()}, Ma.End(), us, m, 0, ws, m, ws, m, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(1), us, m, 3, 1, 0, hk, {==}, {==}), {==},
    no(Ma.Eq(Ma.V(Ma.PA()), Ma.K(2)), Gr.Scan.bulk(), Gr.Go.early(), Ma.End(), us, m, 0, ws, m, ws, m, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(2), us, m, 3, 2, 0, hk, {==}, {==}), {==}, g, {==}), {==})

def early.next(z: Bool, +us: Vs(), +n: U32, +a: U32, +h: B.V(us, Ma.Next(), n)) -> B.V(Bool.pick(Vs(), z, Bs.W(us, Ma.Next(), a), us), Ma.Next(), Bool.pick(U32, z, a, n)):
  match z:
    case True{}:
      Bs.with.same(us, Ma.Next(), 0, a, n, h)
    case False{}:
      h

def early.rest(z: Bool, +us: Vs(), +a: U32) -> {B.Scan.rest(Bool.pick(Vs(), z, Bs.W(us, Ma.Next(), a), us)) == B.Scan.rest(us) : Vs()}:
  match z:
    case True{}:
      Bs.mask.with([Gr.KL(), Gr.KF(), Gr.GL(), Gr.GH(), Ma.Next(), Gr.CH(), Gr.T(), Gr.T2(), Gr.U0(), Gr.CL()], us, Ma.Next(), a, {==})
    case False{}:
      {==}

def early.of(+vs: Vs(), +m: Mm.Buffers, +pc: U32, +fp: U32, +left: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +e: U32, +a: U32, +hp: B.V(vs, Ma.Pc(), pc), +hf: B.V(vs, Ma.Fp(), fp), +rest: K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Quiet(vs))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool},
  +code: Marked.by(m, pc, 3, 8), +to: {Me.Read(m, 3, U32.add(pc, 4)) == Some{a} : Maybe<&2, U32>}, +first: Read.two(m, fp, 3, x0, x1), +second: Read.two(m, fp, 0, y0, y1), +early: B.V(vs, Gr.Early.var(), e)) ->
    K.P2(Does(Gr.Group.turn(), vs, m, Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), m),
      K.P2(B.V(Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), Ma.Pc(), Early.next(pc, e, a)),
        {Bs.Mask(Changed(), Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left)) == Bs.Mask(Changed(), vs) : Vs()})):
  +b = {Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8) : Vs()}
  +z = U32.is_ne(e, 0)
  turn.vars(vs, m, pc, fp, left, 3, x0, x1, y0, y1, 8, Early.vars(b, pc, e, a), m, Early.next(pc, e, a), ((hp, hf), rest), size, code, first, second,
    bulk.early(b, m, Early.vars(b, pc, e, a), before.pa.by(vs, pc, fp, 3, x0, x1, y0, y1, 8, Bs.var.at(U32.to_nat(Ma.PA()), vs, Ma.PA(), {==}, {==}, size)),
      go.early(z, b, m, pc, e, a, {==}, before.fixed.by(vs, pc, fp, 3, x0, x1, y0, y1, 8, Ma.Pc(), pc, {==}, hp), before.fixed.by(vs, pc, fp, 3, x0, x1, y0, y1, 8, Gr.Early.var(), e, {==}, early), to)),
    early.next(z, b, U32.add(pc, 8), U32.add(a, 1), before.next.by(vs, pc, fp, 3, x0, x1, y0, y1, 8, Bs.var.at(U32.to_nat(Ma.Next()), vs, Ma.Next(), {==}, {==}, size))), early.rest(z, b, U32.add(a, 1)))

def early.split(+vs: Vs(), +m: Mm.Buffers, +pc: U32, +fp: U32, +left: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32, +e: U32, +a: U32, vars: K.P2(K.P2(B.V(vs, Ma.Pc(), pc), B.V(vs, Ma.Fp(), fp)), K.P2(B.V(vs, Ma.Left(), left), K.P2(B.V(vs, Gr.On(), 1), Quiet(vs)))), +size: {Nat.is_lt(U32.to_nat(Gr.Vars()), List.length(&2, U32, vs)) == True{} : Bool},
  +code: Marked.by(m, pc, 3, 8), +to: {Me.Read(m, 3, U32.add(pc, 4)) == Some{a} : Maybe<&2, U32>}, +first: Read.two(m, fp, 3, x0, x1), +second: Read.two(m, fp, 0, y0, y1), +early: B.V(vs, Gr.Early.var(), e)) ->
    K.P2(Does(Gr.Group.turn(), vs, m, Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), m),
      K.P2(B.V(Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left), Ma.Pc(), Early.next(pc, e, a)),
        {Bs.Mask(Changed(), Ended(Early.vars(Before.by(vs, pc, fp, 3, x0, x1, y0, y1, 8), pc, e, a), Early.next(pc, e, a), left)) == Bs.Mask(Changed(), vs) : Vs()})):
  match vars:
    case Tuple{Tuple{+hp, +hf}, +rest}:
      early.of(vs, m, pc, fp, left, x0, x1, y0, y1, e, a, hp, hf, rest, size, code, to, first, second, early)

def turn.early() -> Turn.early():
  +vs => +m => +pc => +fp => +left => +x0 => +x1 => +y0 => +y1 => +e => +a => vars => +size => +code => +to => +first => +second => +early =>
    early.split(vs, m, pc, fp, left, x0, x1, y0, y1, e, a, vars, size, code, to, first, second, early)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./floats/common.bend as Fc
import ./slice.bend as Sc

# A turn that has nothing to do with forks
# ========================================
#
# Then a turn of ../group.bend is one of ../impl.bend, on the slice of its lane. A lane has the variables of the machine first, vs, and
# then more of its own. Such a turn changes none of its own, but that it says when there is a memory of arrays.

def Vars() -> Data:
  List<&2, U32>

def Lane.vars(vs: Vars(), more: Vars()) -> Vars():
  List.append(&2, U32, vs, more)

def Shape(vs: Vars()) -> Vars():
  match vs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Con{0, Shape(rest)}

def First() -> Vars():
  S.Zeros(Nu.n28())

# vs has the 28 variables of the machine
def Full(vs: Vars()) -> Data:
  {Shape(vs) == First() : Vars()}

# the own variable i has the value x
def Own(more: Vars(), i: U32, x: U32) -> Data:
  {Me.At(U32, more, i, Ma.Vars.count()) == Some{x} : Maybe<&2, U32>}

# When an operation has nothing to do with forks
# ----------------------------------------------
#
# us and v: the variables of the lane and the buffers before the operation, ws and u after it

def Zero(e: Sh.Exp, us: Vars(), v: Mm.Buffers) -> Data:
  R.Is(e, us, v, 0)

def Only(b: Bool, d: Data) -> Data:
  match b:
    case True{}:
      d
    case False{}:
      Unit

# what makes a jump go to Jumps, but for the flags of its frame
def Marked.goes(also: Sh.Exp) -> Sh.Exp:
  Ma.Join(also, Ma.Join(Ma.V(G.Join()), Ma.Join(Ma.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))))

# the word l, h points to no frame that is a fork
def Frame.quiet(+l: Sh.Exp, h: Sh.Exp, +us: Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, f => K.P2(R.Is(G.IsFrame(h), us, v, f), Only(U32.is_ne(U32.and(f, 1), 0), Zero(Ma.And(G.Flags(l), Ma.K(1)), us, v)))>

def Marked.quiet(+l: Sh.Exp, +h: Sh.Exp, also: Sh.Exp, +us: Vars(), +v: Mm.Buffers) -> Data:
  K.P2(Zero(Marked.goes(also), us, v), Frame.quiet(l, h, us, v))

def Goto.also() -> Sh.Exp:
  Ma.Join(Ma.Eq(Ma.XH(), Ma.K(1920)), Ma.Join(Ma.Eq(Ma.Y(), Ma.V(G.Watch())), Ma.Eq(Ma.Y(), Ma.K(G.Bottom.bytes()))))

def Mine.test() -> Sh.Exp:
  Ma.And(Ma.Ne(Ma.V(G.Me()), Ma.K(0)), Ma.Ge(Ma.Sub(Ma.X(), Ma.V(G.Lo())), Ma.Shl(Ma.V(G.Piece()), 16)))

# what a lane that is lent does for one of these words: 0 for a helper
def Heads(+c: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.V(G.Me()), Ma.Both(Ma.K(0), Ma.K(0)), c, Ma.End()}

def Arrays.test() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), Ma.K(0)), Ma.And(Ma.Lt(Ma.X(), Ma.K(64)), Ma.Ne(Ma.X(), Ma.K(8))))

# the lane is the first one, away from its place: it reads the words of the arrays that are there
def Arrays.real(+us: Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, z => K.P2(K.P2(R.Is(Arrays.test(), us, v, z), {U32.is_ne(z, 0) == True{} : Bool}), Zero(Ma.V(G.Me()), us, v))>

# whether the first lane has a checkpoint
def Ground.test() -> Sh.Exp:
  Ma.Ne(G.M(Ma.K(G.At.ground())), Ma.K(0))

def Asked.test() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.PD()), Ma.K(5)), Ground.test())

# whether the program asks for pages: turn.asks is for that
def Pages.test() -> Sh.Exp:
  Ma.Eq(Ma.V(Ma.PD()), Ma.K(4))

def Return.test() -> Sh.Exp:
  Ma.And(G.Safe(), Ma.Ne(G.Lent(), Ma.K(0)))

def Pushed.test() -> Sh.Exp:
  Ma.And(Ma.And(G.Safe(), Ma.Eq(Ma.V(G.Join()), Ma.K(0))), Ma.And(G.Flags(Ma.V(Ma.RL())), Ma.K(1)))

def Bulk.test() -> Sh.Exp:
  Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.V(G.On()))

# whether a new cell is a fork that is to be noted
def New.quiet(+ws: Vars(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, f => K.P2(R.Is(G.IsFrame(Ma.YH()), ws, u, f), Only(U32.is_ne(f, 0), Zero(Pushed.test(), ws, u)))>

def Op.quiet(o: Ma.Op, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers) -> Data:
  match o:
    case Ma.Op.jump_one{}:
      Marked.quiet(Ma.X(), Ma.XH(), Ma.K(0), us, v)
    case Ma.Op.jump_two{}:
      Marked.quiet(Ma.Y(), Ma.YH(), Ma.K(0), us, v)
    case Ma.Op.goto_one{}:
      Marked.quiet(Ma.Y(), Ma.YH(), Goto.also(), us, v)
    case Ma.Op.new{}:
      New.quiet(ws, u)
    case Ma.Op.go{}:
      Zero(Bulk.test(), ws, u)
    case Ma.Op.store{}:
      Zero(Mine.test(), us, v)
    case Ma.Op.put{}:
      Zero(Mine.test(), us, v)
    case Ma.Op.flat_get{}:
      Either<&2, &2, K.P2(Zero(Arrays.test(), us, v), Zero(G.Lent(), us, v)), Arrays.real(us, v)>
    case Ma.Op.flat_set{}:
      Zero(G.Lent(), us, v)
    case Ma.Op.host{}:
      K.P2(Zero(Ma.V(G.Me()), us, v), K.P2(Zero(Asked.test(), us, v), Zero(Pages.test(), us, v)))
    case Ma.Op.return{}:
      Zero(Return.test(), us, v)
    case _:
      Unit

# the own variables after an operation
def Op.more(o: Ma.Op, more: Vars()) -> Vars():
  match o:
    case Ma.Op.flat_set{}:
      Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1)
    case _:
      more

# of the operations os, whose first one has the number i, the one with the number k
def Ops.quiet(os: List<&2, Ma.Op>, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers) -> Data:
  match os:
    case Nil{}:
      Unit
    case Con{o, rest}:
      Bool.pick(Data, U32.is_eq(i, k), Op.quiet(o, us, v, ws, u), Ops.quiet(rest, k, U32.inc(i), us, v, ws, u))

def Ops.more(os: List<&2, Ma.Op>, +k: U32, +i: U32, +more: Vars()) -> Vars():
  match os:
    case Nil{}:
      more
    case Con{o, rest}:
      Bool.pick(Vars(), U32.is_eq(i, k), Op.more(o, more), Ops.more(rest, k, U32.inc(i), more))

# A turn
# ------

# a turn when it comes to its operation k, with the variables vs and the buffers v, and after that one, with ws and u
type Mid is Data:
  Mid{k: U32, vs: List<&2, U32>, v: Mm.Buffers, ws: List<&2, U32>, u: Mm.Buffers}

def Mid.is(+vs: Vars(), +v: Mm.Buffers, m: Mid) -> Data:
  match m:
    case Mid{+k, +us, +u, +ws, +w}:
      K.P2({R.Run(Ks.Turn.head(), 0, 0, vs, v) == Some{Me.St{us, u}} : R.End()}, K.P2(R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), us, u, k), {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, u) == Some{Me.St{ws, w}} : R.End()}))

def Mid.quiet(m: Mid, +more: Vars()) -> Data:
  match m:
    case Mid{+k, +vs, +v, +ws, +u}:
      Ops.quiet(Ma.Ops.all(), k, 0, Lane.vars(vs, more), v, Lane.vars(ws, more), u)

def Mid.more(m: Mid, more: Vars()) -> Vars():
  match m:
    case Mid{k, _, _, _, _}:
      Ops.more(Ma.Ops.all(), k, 0, more)

# Its parts
# ---------

# The machine's variables, and more after them
# --------------------------------------------

def at.app.if(b: Bool, +y: U32, +A: Maybe<&2, U32>, +B: Maybe<&2, U32>, +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{y}, A) == Some{x} : Maybe<&2, U32>}, r: {A == Some{x} : Maybe<&2, U32>} -> {B == Some{x} : Maybe<&2, U32>}) ->
  {Bool.pick(Maybe<&2, U32>, b, Some{y}, B) == Some{x} : Maybe<&2, U32>}:
  match b:
    case True{}:
      h
    case False{}:
      r(h)

def at.app(vs: Vars(), +more: Vars(), +i: U32, +j: U32, +x: U32, h: {Me.At(U32, vs, i, j) == Some{x} : Maybe<&2, U32>}) -> {Me.At(U32, Lane.vars(vs, more), i, j) == Some{x} : Maybe<&2, U32>}:
  match vs:
    case Nil{}:
      K.none.some(U32, {Me.At(U32, Lane.vars(Nil{}, more), i, j) == Some{x} : Maybe<&2, U32>}, x, h)
    case Con{+y, +rest}:
      at.app.if(U32.is_eq(j, i), y, Me.At(U32, rest, i, U32.inc(j)), Me.At(U32, Lane.vars(rest, more), i, U32.inc(j)), x, h, g => at.app(rest, more, i, U32.inc(j), x, g))

def Has(+zs: Vars(), +i: U32, +j: U32) -> Bool:
  Maybe.is_some(&2, U32, Me.At(U32, zs, i, j))

def with.app.if(b: Bool, +y: U32, +rest: Vars(), +more: Vars(), +A: Vars(), +B: Vars(), +x: U32, +z: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{0}, z)) == True{} : Bool},
  r: {Maybe.is_some(&2, U32, z) == True{} : Bool} -> {A == Lane.vars(B, more) : Vars()}) ->
  {Bool.pick(Vars(), b, Con{x, Lane.vars(rest, more)}, Con{y, A}) == Lane.vars(Bool.pick(Vars(), b, Con{x, rest}, Con{y, B}), more) : Vars()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Vars(), Vars(), t => Con{y, t}, A, Lane.vars(B, more), r(h))

def with.app(vs: Vars(), +more: Vars(), +i: U32, +j: U32, +x: U32, h: Sc.Yes(Has(Shape(vs), i, j))) -> {Me.With(U32, Lane.vars(vs, more), i, j, x) == Lane.vars(Me.With(U32, vs, i, j, x), more) : Vars()}:
  match vs:
    case Nil{}:
      K.ff({Me.With(U32, Lane.vars(Nil{}, more), i, j, x) == Lane.vars(Me.With(U32, Nil{}, i, j, x), more) : Vars()}, h)
    case Con{+y, +rest}:
      with.app.if(U32.is_eq(j, i), y, rest, more, Me.With(U32, Lane.vars(rest, more), i, U32.inc(j), x), Me.With(U32, rest, i, U32.inc(j), x), x, Me.At(U32, Shape(rest), i, U32.inc(j)), h, g => with.app(rest, more, i, U32.inc(j), x, g))

def shape.with.if(b: Bool, +y: U32, +rest: Vars(), +B: Vars(), +x: U32, r: {Shape(B) == Shape(rest) : Vars()}) -> {Shape(Bool.pick(Vars(), b, Con{x, rest}, Con{y, B})) == Shape(Con{y, rest}) : Vars()}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Vars(), Vars(), t => Con{0, t}, Shape(B), Shape(rest), r)

def shape.with(vs: Vars(), +i: U32, +j: U32, +x: U32) -> {Shape(Me.With(U32, vs, i, j, x)) == Shape(vs) : Vars()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      shape.with.if(U32.is_eq(j, i), y, rest, Me.With(U32, rest, i, U32.inc(j), x), x, shape.with(rest, i, U32.inc(j), x))

# the number of the first own variable
def Past(vs: Vars(), j: U32) -> U32:
  match vs:
    case Nil{}:
      j
    case Con{_, rest}:
      Past(rest, U32.inc(j))

def past.shape(vs: Vars(), +j: U32) -> {Past(Shape(vs), j) == Past(vs, j) : U32}:
  match vs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      past.shape(rest, U32.inc(j))

def at.own.if(b: Bool, +y: U32, +A: Maybe<&2, U32>, +B: Maybe<&2, U32>, +z: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{0}, z)) == False{} : Bool}, r: {Maybe.is_some(&2, U32, z) == False{} : Bool} -> {A == B : Maybe<&2, U32>}) ->
  {Bool.pick(Maybe<&2, U32>, b, Some{y}, A) == B : Maybe<&2, U32>}:
  match b:
    case True{}:
      K.ft({Some{y} == B : Maybe<&2, U32>}, h)
    case False{}:
      r(h)

def at.past(vs: Vars(), +more: Vars(), +i: U32, +j: U32, h: {Has(Shape(vs), i, j) == False{} : Bool}) -> {Me.At(U32, Lane.vars(vs, more), i, j) == Me.At(U32, more, i, Past(vs, j)) : Maybe<&2, U32>}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      at.own.if(U32.is_eq(j, i), y, Me.At(U32, Lane.vars(rest, more), i, U32.inc(j)), Me.At(U32, more, i, Past(rest, U32.inc(j))), Me.At(U32, Shape(rest), i, U32.inc(j)), h, g => at.past(rest, more, i, U32.inc(j), g))

def with.own.if(b: Bool, +y: U32, +rest: Vars(), +more: Vars(), +A: Vars(), +B: Vars(), +x: U32, +z: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{0}, z)) == False{} : Bool}, r: {Maybe.is_some(&2, U32, z) == False{} : Bool} -> {A == B : Vars()}) ->
  {Bool.pick(Vars(), b, Con{x, Lane.vars(rest, more)}, Con{y, A}) == Con{y, B} : Vars()}:
  match b:
    case True{}:
      K.ft({Con{x, Lane.vars(rest, more)} == Con{y, B} : Vars()}, h)
    case False{}:
      Equal.cong(Vars(), Vars(), t => Con{y, t}, A, B, r(h))

def with.past(vs: Vars(), +more: Vars(), +i: U32, +j: U32, +x: U32, h: {Has(Shape(vs), i, j) == False{} : Bool}) -> {Me.With(U32, Lane.vars(vs, more), i, j, x) == Lane.vars(vs, Me.With(U32, more, i, Past(vs, j), x)) : Vars()}:
  match vs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.own.if(U32.is_eq(j, i), y, rest, more, Me.With(U32, Lane.vars(rest, more), i, U32.inc(j), x), Lane.vars(rest, Me.With(U32, more, i, Past(rest, U32.inc(j)), x)), x, Me.At(U32, Shape(rest), i, U32.inc(j)), h, g => with.past(rest, more, i, U32.inc(j), x, g))

def past.full(+vs: Vars(), full: Full(vs)) -> {Past(vs, 0) == Ma.Vars.count() : U32}:
  Equal.trans(U32, Past(vs, 0), Past(Shape(vs), 0), Ma.Vars.count(), Equal.sym(U32, Past(Shape(vs), 0), Past(vs, 0), past.shape(vs, 0)), Equal.cong(Vars(), U32, t => Past(t, 0), Shape(vs), First(), full))

def has.full(+vs: Vars(), +i: U32, full: Full(vs), h: {Has(First(), i, 0) == False{} : Bool}) -> {Has(Shape(vs), i, 0) == False{} : Bool}:
  %Equal.sym(Vars(), Shape(vs), First(), full) : {Has(_, i, 0) == False{} : Bool}
  h

# an own variable of the lane
def own(+vs: Vars(), +more: Vars(), +i: U32, +x: U32, +full: Full(vs), h: {Has(First(), i, 0) == False{} : Bool}, o: Own(more, i, x)) -> {Me.At(U32, Lane.vars(vs, more), i, 0) == Some{x} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, Lane.vars(vs, more), i, 0), Me.At(U32, more, i, Past(vs, 0)), at.past(vs, more, i, 0, has.full(vs, i, full, h))) : {_ == Some{x} : Maybe<&2, U32>}
  %Equal.sym(U32, Past(vs, 0), Ma.Vars.count(), past.full(vs, full)) : {Me.At(U32, more, i, _) == Some{x} : Maybe<&2, U32>}
  o

def own.with(+vs: Vars(), +more: Vars(), +i: U32, +x: U32, +full: Full(vs), h: {Has(First(), i, 0) == False{} : Bool}) -> {Me.With(U32, Lane.vars(vs, more), i, 0, x) == Lane.vars(vs, Me.With(U32, more, i, Ma.Vars.count(), x)) : Vars()}:
  %past.full(vs, full) : {Me.With(U32, Lane.vars(vs, more), i, 0, x) == Lane.vars(vs, Me.With(U32, more, i, _, x)) : Vars()}
  with.past(vs, more, i, 0, x, has.full(vs, i, full, h))

def with.id.if(b: Bool, +y: U32, +x: U32, +rest: Vars(), +A: Vars(), +z: Maybe<&2, U32>, h: {Bool.pick(Maybe<&2, U32>, b, Some{y}, z) == Some{x} : Maybe<&2, U32>}, r: {z == Some{x} : Maybe<&2, U32>} -> {A == rest : Vars()}) ->
  {Bool.pick(Vars(), b, Con{x, rest}, Con{y, A}) == Con{y, rest} : Vars()}:
  match b:
    case True{}:
      Equal.cong(U32, Vars(), t => Con{t, rest}, x, y, Equal.sym(U32, y, x, K.some.inj(U32, y, x, h)))
    case False{}:
      Equal.cong(Vars(), Vars(), t => Con{y, t}, A, rest, r(h))

# a variable that gets the value that it has
def with.id(xs: Vars(), +i: U32, +j: U32, +x: U32, h: {Me.At(U32, xs, i, j) == Some{x} : Maybe<&2, U32>}) -> {Me.With(U32, xs, i, j, x) == xs : Vars()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.id.if(U32.is_eq(j, i), y, x, rest, Me.With(U32, rest, i, U32.inc(j), x), Me.At(U32, rest, i, U32.inc(j)), h, g => with.id(rest, i, U32.inc(j), x, g))

# A code of the machine does the same with more variables
# -------------------------------------------------------

# whether c sets only variables of zs
def Code.sets_in(c: Sh.Code, +zs: Vars()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+v, _, d}:
      Has(zs, v, 0) && Code.sets_in(d, zs)
    case Sh.Code.put{_, _, _, d}:
      Code.sets_in(d, zs)
    case Sh.Code.if{_, a, b, d}:
      Code.sets_in(a, zs) && (Code.sets_in(b, zs) && Code.sets_in(d, zs))
    case Sh.Code.switch{_, a, d}:
      Code.sets_in(a, zs) && Code.sets_in(d, zs)
    case Sh.Code.case{a, d}:
      Code.sets_in(a, zs) && Code.sets_in(d, zs)

def wide.exp(e: Sh.Exp, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +x: U32, h: R.Is(e, vs, v, x)) -> R.Is(e, Lane.vars(vs, more), v, x):
  match e:
    case Sh.Exp.k{+y}:
      h
    case Sh.Exp.var{+i}:
      at.app(vs, more, i, 0, x, h)
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, R.Is(Sh.Exp.at{b, i}, Lane.vars(vs, more), v, x), Me.Exp.eval(i, 0, vs, v), j => Me.Read(v, b, j), x, h, j => p => r => Sc.eval.at(b, i, 0, Lane.vars(vs, more), v, j, x, wide.exp(i, vs, more, v, j, p), r))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, R.Is(Sh.Exp.op{o, y, z}, Lane.vars(vs, more), v, x), Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Me.Bin.eval(o, a, b)), x, h, a => p => r =>
        X.given(U32, U32, R.Is(Sh.Exp.op{o, y, z}, Lane.vars(vs, more), v, x), Me.Exp.eval(z, 0, vs, v), b => Me.Bin.eval(o, a, b), x, r, b => p2 => r2 =>
          Sc.eval.op(o, y, z, 0, Lane.vars(vs, more), v, a, b, x, wide.exp(y, vs, more, v, a, p), wide.exp(z, vs, more, v, b, p2), r2)))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, R.Is(Sh.Exp.ones{y}, Lane.vars(vs, more), v, x), Me.Exp.eval(y, 0, vs, v), a => Some{Me.Ones(a)}, x, h, a => p => r => Sc.eval.ones(y, 0, Lane.vars(vs, more), v, a, x, wide.exp(y, vs, more, v, a, p), r))
    case Sh.Exp.pick{+c, +y, +z}:
      X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, Lane.vars(vs, more), v, x), Me.Exp.eval(c, 0, vs, v), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)})), x, h, t => p => r =>
        X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, Lane.vars(vs, more), v, x), Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)}), x, r, a => p2 => r2 =>
          X.given(U32, U32, R.Is(Sh.Exp.pick{c, y, z}, Lane.vars(vs, more), v, x), Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)}, x, r2, b => p3 => r3 =>
            Sc.eval.pick(c, y, z, 0, Lane.vars(vs, more), v, t, a, b, x, wide.exp(c, vs, more, v, t, p), wide.exp(y, vs, more, v, a, p2), wide.exp(z, vs, more, v, b, p3), r3))))
    case Sh.Exp.lane{}:
      h

# the run e of the lane ends with ws and u, and ws has the variables zs
def Wide(+zs: Vars(), +more: Vars(), +ws: Vars(), +u: Mm.Buffers, e: R.End()) -> Data:
  K.P2({e == Some{Me.St{Lane.vars(ws, more), u}} : R.End()}, {Shape(ws) == zs : Vars()})

def wide.pick(t: Bool, -A: R.End(), -B: R.End(), -s: Me.St, +a: Sh.Code, +b: Sh.Code, +x: U32, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +zs: Vars(), +more: Vars(), +ws: Vars(), +u: Mm.Buffers, h: {Bool.pick(R.End(), t, A, B) == Some{s} : R.End()},
  f: {A == Some{s} : R.End()} -> Wide(zs, more, ws, u, R.Run(a, k, i, us, v)), g: {B == Some{s} : R.End()} -> Wide(zs, more, ws, u, R.Run(b, k, x, us, v))) -> Wide(zs, more, ws, u, Bool.pick(R.End(), t, R.Run(a, k, i, us, v), R.Run(b, k, x, us, v))):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

def wide.then(+a: R.End(), +d: Sh.Code, +k: U32, +i: U32, +zs: Vars(), +more: Vars(), +us: Vars(), +y: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, w: Wide(zs, more, us, y, a),
  next: {Shape(us) == zs : Vars()} -> Wide(zs, more, ws, u, R.Run(d, k, i, Lane.vars(us, more), y))) -> Wide(zs, more, ws, u, R.Then(a, d, k, i)):
  (h, z) = w
  R.then(q => Wide(zs, more, ws, u, q), a, d, k, i, Lane.vars(us, more), y, h, next(z))

def wide.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +x: U32, +zs: Vars(), +more: Vars(), +ws: Vars(), +u: Mm.Buffers, h: R.Is(t, us, v, x),
  r: Wide(zs, more, ws, u, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i))) -> Wide(zs, more, ws, u, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v)):
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, us, v), Some{x}, h) :
    Wide(zs, more, ws, u, Maybe.bind(&2, U32, Me.St, _, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i)))
  r

def wide.set(+c: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +w: U32, +x: U32, +v: Mm.Buffers, +zs: Vars(), +ws: Vars(), +u: Mm.Buffers, h: Sc.Yes(Has(zs, w, 0)), +full: {Shape(vs) == zs : Vars()},
  r: Wide(zs, more, ws, u, R.Run(c, k, i, Lane.vars(Me.With(U32, vs, w, 0, x), more), v))) -> Wide(zs, more, ws, u, R.Run(c, k, i, Me.With(U32, Lane.vars(vs, more), w, 0, x), v)):
  %Equal.sym(Vars(), Me.With(U32, Lane.vars(vs, more), w, 0, x), Lane.vars(Me.With(U32, vs, w, 0, x), more), with.app(vs, more, w, 0, x, (%Equal.sym(Vars(), Shape(vs), zs, full) : Sc.Yes(Has(_, w, 0)); h))) :
    Wide(zs, more, ws, u, R.Run(c, k, i, _, v))
  r

def wide.end(+vs: Vars(), +more: Vars(), +v: Mm.Buffers, +zs: Vars(), +ws: Vars(), +u: Mm.Buffers, full: {Shape(vs) == zs : Vars()}, +h: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> Wide(zs, more, ws, u, Some{Me.St{Lane.vars(vs, more), v}}):
  %Equal.cong(Me.St, Vars(), s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Wide(zs, more, _, u, Some{Me.St{Lane.vars(vs, more), v}})
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, h) : Wide(zs, more, vs, _, Some{Me.St{Lane.vars(vs, more), v}})
  ({==}, full)

def wide(c: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +zs: Vars(), +ws: Vars(), +u: Mm.Buffers, +ok: Sc.Yes(Code.sets_in(c, zs)), +full: {Shape(vs) == zs : Vars()}, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) ->
  Wide(zs, more, ws, u, R.Run(c, k, i, Lane.vars(vs, more), v)):
  match c:
    case Sh.Code.end{}:
      wide.end(vs, more, v, zs, ws, u, full, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run))
    case Sh.Code.set{+w, +e, +d}:
      +o1 = Has(zs, w, 0)
      +o2 = Code.sets_in(d, zs)
      X.given(U32, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.set{w, e, d}, k, i, Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r =>
        R.set(q => Wide(zs, more, ws, u, q), w, e, d, k, i, Lane.vars(vs, more), v, x, wide.exp(e, vs, more, v, x, p),
          wide.set(d, k, i, vs, more, w, x, v, zs, ws, u, K.and.l(o1, o2, ok), full,
            wide(d, k, i, Me.With(U32, vs, w, 0, x), more, v, zs, ws, u, K.and.r(o1, o2, ok), Equal.trans(Vars(), Shape(Me.With(U32, vs, w, 0, x)), Shape(vs), zs, shape.with(vs, w, 0, x), full), r))))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Lane.vars(vs, more), v)), Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, j => p => r =>
        X.given(U32, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.put{b, at, e, d}, k, i, Lane.vars(vs, more), v)), Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, y => p3 => r3 =>
            R.put(q => Wide(zs, more, ws, u, q), b, at, e, d, k, i, Lane.vars(vs, more), v, j, x, y, wide.exp(at, vs, more, v, j, p), wide.exp(e, vs, more, v, x, p2), p3, wide(d, k, i, vs, more, y, zs, ws, u, ok, full, r3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = Code.sets_in(a, zs)
      +o2 = Code.sets_in(b, zs)
      +o3 = Code.sets_in(d, zs)
      +k2 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.if{t, a, b, d}, k, i, Lane.vars(vs, more), v)), Me.Exp.eval(t, 0, vs, v), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        wide.if(t, a, b, d, k, i, Lane.vars(vs, more), v, x, zs, more, ws, u, wide.exp(t, vs, more, v, x, p),
          C.ran(Wide(zs, more, ws, u, R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, Lane.vars(vs, more), v), R.Run(b, k, i, Lane.vars(vs, more), v)), d, k, i)),
            Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
              wide.then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, Lane.vars(vs, more), v), R.Run(b, k, i, Lane.vars(vs, more), v)), d, k, i, zs, more, us, y, ws, u,
                wide.pick(U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{us, y}, a, b, i, k, i, Lane.vars(vs, more), v, zs, more, us, y, p2,
                  g => wide(a, k, i, vs, more, v, zs, us, y, K.and.l(o1, o2 && o3, ok), full, g), g => wide(b, k, i, vs, more, v, zs, us, y, K.and.l(o2, o3, k2), full, g)),
                z => wide(d, k, i, us, more, y, zs, ws, u, K.and.r(o2, o3, k2), z, r2)))))
    case Sh.Code.switch{+e, +a, +d}:
      +o1 = Code.sets_in(a, zs)
      +o2 = Code.sets_in(d, zs)
      X.given(U32, Me.St, Wide(zs, more, ws, u, R.Run(Sh.Code.switch{e, a, d}, k, i, Lane.vars(vs, more), v)), Me.Exp.eval(e, 0, vs, v), x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        R.switch(q => Wide(zs, more, ws, u, q), e, a, d, k, i, Lane.vars(vs, more), v, x, wide.exp(e, vs, more, v, x, p),
          C.ran(Wide(zs, more, ws, u, R.Then(R.Run(a, x, 0, Lane.vars(vs, more), v), d, k, i)), Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
            wide.then(R.Run(a, x, 0, Lane.vars(vs, more), v), d, k, i, zs, more, us, y, ws, u, wide(a, x, 0, vs, more, v, zs, us, y, K.and.l(o1, o2, ok), full, p2), z => wide(d, k, i, us, more, y, zs, ws, u, K.and.r(o1, o2, ok), z, r2)))))
    case Sh.Code.case{+a, +d}:
      +o1 = Code.sets_in(a, zs)
      +o2 = Code.sets_in(d, zs)
      wide.pick(U32.is_eq(i, k), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, a, d, U32.inc(i), k, i, Lane.vars(vs, more), v, zs, more, ws, u, run,
        g => wide(a, k, i, vs, more, v, zs, ws, u, K.and.l(o1, o2, ok), full, g), g => wide(d, k, U32.inc(i), vs, more, v, zs, ws, u, K.and.r(o1, o2, ok), full, g))

def wide.run(+c: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +ok: Sc.Yes(Code.sets_in(c, First())), +full: Full(vs), run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) ->
  {R.Run(c, k, i, Lane.vars(vs, more), v) == Some{Me.St{Lane.vars(ws, more), u}} : R.End()}:
  K.p2.fst({R.Run(c, k, i, Lane.vars(vs, more), v) == Some{Me.St{Lane.vars(ws, more), u}} : R.End()}, Full(ws), wide(c, k, i, vs, more, v, First(), ws, u, ok, full, run))

def wide.full(+c: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +ok: Sc.Yes(Code.sets_in(c, First())), +full: Full(vs), run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Full(ws):
  K.p2.snd({R.Run(c, k, i, Lane.vars(vs, Nil{}), v) == Some{Me.St{Lane.vars(ws, Nil{}), u}} : R.End()}, Full(ws), wide(c, k, i, vs, Nil{}, v, First(), ws, u, ok, full, run))

# Steps that do nothing
# ---------------------

def Runs(c: Sh.Code, k: U32, i: U32, us: Vars(), v: Mm.Buffers, ws: Vars(), u: Mm.Buffers) -> Data:
  {R.Run(c, k, i, us, v) == Some{Me.St{ws, u}} : R.End()}

# the test is 0
def skip(+t: Sh.Exp, +a: Sh.Code, +c: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, z: Zero(t, us, v), r: Runs(c, k, i, us, v, ws, u)) -> Runs(Sh.Code.if{t, a, c, Ma.End()}, k, i, us, v, ws, u):
  R.if.no(q => {q == Some{Me.St{ws, u}} : R.End()}, t, a, c, Ma.End(), k, i, us, v, 0, z, {==}, R.then(q => {q == Some{Me.St{ws, u}} : R.End()}, R.Run(c, k, i, us, v), Ma.End(), k, i, ws, u, r, {==}))

def take(+t: Sh.Exp, +a: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +x: U32, +ws: Vars(), +u: Mm.Buffers, z: R.Is(t, us, v, x), n: {U32.is_ne(x, 0) == True{} : Bool}, r: Runs(a, k, i, us, v, ws, u)) -> Runs(G.When(t, a), k, i, us, v, ws, u):
  R.if.yes(q => {q == Some{Me.St{ws, u}} : R.End()}, t, a, Ma.End(), Ma.End(), k, i, us, v, x, z, n, R.then(q => {q == Some{Me.St{ws, u}} : R.End()}, R.Run(a, k, i, us, v), Ma.End(), k, i, ws, u, r, {==}))

def leave(+t: Sh.Exp, +a: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +x: U32, z: R.Is(t, us, v, x), n: {U32.is_ne(x, 0) == False{} : Bool}) -> Runs(G.When(t, a), k, i, us, v, us, v):
  R.if.no(q => {q == Some{Me.St{us, v}} : R.End()}, t, a, Ma.End(), Ma.End(), k, i, us, v, x, z, n, {==})

def both(+a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +xs: Vars(), +y: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, r: Runs(a, k, i, us, v, xs, y), s: Runs(b, k, i, xs, y, ws, u)) -> Runs(G.Seq(a, b), k, i, us, v, ws, u):
  R.if.yes(q => {q == Some{Me.St{ws, u}} : R.End()}, Ma.K(1), a, Ma.End(), b, k, i, us, v, 1, {==}, {==}, R.then(q => {q == Some{Me.St{ws, u}} : R.End()}, R.Run(a, k, i, us, v), b, k, i, xs, y, r, s))

# Goes gets 0 again
def goes.set(+e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, g: {Me.At(U32, us, G.Goes(), 0) == Some{0} : Maybe<&2, U32>}, z: Zero(e, us, v), r: Runs(d, k, i, us, v, ws, u)) -> Runs(Ma.Let(G.Goes(), e, d), k, i, us, v, ws, u):
  R.set(q => {q == Some{Me.St{ws, u}} : R.End()}, G.Goes(), e, d, k, i, us, v, 0, z,
    (%Equal.sym(Vars(), Me.With(U32, us, G.Goes(), 0, 0), us, with.id(us, G.Goes(), 0, 0, g)) : Runs(d, k, i, _, v, ws, u); r))

def goes.none(+us: Vars(), +v: Mm.Buffers, g: {Me.At(U32, us, G.Goes(), 0) == Some{0} : Maybe<&2, U32>}) -> R.Is(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), us, v, 1):
  R.bin(Sh.Bin.eq{}, Ma.V(G.Goes()), Ma.K(0), us, v, 0, 0, 1, g, {==}, {==})

def flag.if(b: Bool, +l: Sh.Exp, +h: Sh.Exp, +f: U32, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +e: {U32.is_ne(U32.and(f, 1), 0) == b : Bool}, +g: {Me.At(U32, us, G.Goes(), 0) == Some{0} : Maybe<&2, U32>},
  t: R.Is(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), us, v, U32.and(f, 1)), z: Only(b, Zero(Ma.And(G.Flags(l), Ma.K(1)), us, v))) ->
  Runs(G.When(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End())), k, i, us, v, us, v):
  match b:
    case True{}:
      take(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End()), k, i, us, v, U32.and(f, 1), us, v, t, e, goes.set(Ma.And(G.Flags(l), Ma.K(1)), Ma.End(), k, i, us, v, us, v, g, z, {==}))
    case False{}:
      leave(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End()), k, i, us, v, U32.and(f, 1), t, e)

def flag(+l: Sh.Exp, +h: Sh.Exp, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +g: {Me.At(U32, us, G.Goes(), 0) == Some{0} : Maybe<&2, U32>}, f: Frame.quiet(l, h, us, v)) ->
  Runs(G.When(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End())), k, i, us, v, us, v):
  (+x, f1) = f
  (a, z) = f1
  flag.if(U32.is_ne(U32.and(x, 1), 0), l, h, x, k, i, us, v, {==}, g, R.bin(Sh.Bin.and{}, G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), us, v, x, 1, U32.and(x, 1), a, goes.none(us, v, g), {==}), z)

# the three jumps, as Marked of ../group.bend
def marked(+c: Sh.Code, +l: Sh.Exp, +h: Sh.Exp, +also: Sh.Exp, +k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +g: {Me.At(U32, us, G.Goes(), 0) == Some{0} : Maybe<&2, U32>}, m: Marked.quiet(l, h, also, us, v), r: Runs(c, k, i, us, v, ws, u)) ->
  Runs(Ma.Let(G.Goes(), Marked.goes(also), G.Seq(G.When(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End())), G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), c))), k, i, us, v, ws, u):
  (z, f) = m
  +a = G.When(Ma.And(G.IsFrame(h), Ma.Eq(Ma.V(G.Goes()), Ma.K(0))), Ma.Let(G.Goes(), Ma.And(G.Flags(l), Ma.K(1)), Ma.End()))
  +b = G.When(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), c)
  goes.set(Marked.goes(also), G.Seq(a, b), k, i, us, v, ws, u, g, z, both(a, b, k, i, us, v, us, v, ws, u, flag(l, h, k, i, us, v, g, f), take(Ma.Eq(Ma.V(G.Goes()), Ma.K(0)), c, k, i, us, v, 1, ws, u, goes.none(us, v, g), {==}, r)))

def pushed.if(b: Bool, +f: U32, +k: U32, +i: U32, +ws: Vars(), +u: Mm.Buffers, e: {U32.is_ne(f, 0) == b : Bool}, a: R.Is(G.IsFrame(Ma.YH()), ws, u, f), z: Only(b, Zero(Pushed.test(), ws, u))) -> Runs(G.When(G.IsFrame(Ma.YH()), G.Pushed()), k, i, ws, u, ws, u):
  match b:
    case True{}:
      take(G.IsFrame(Ma.YH()), G.Pushed(), k, i, ws, u, f, ws, u, a, e, leave(Pushed.test(), Ma.Let(G.KL(), Ma.V(Ma.RL()), Ma.Let(G.KH(), Ma.V(Ma.RH()), G.Note())), k, i, ws, u, 0, z, {==}))
    case False{}:
      leave(G.IsFrame(Ma.YH()), G.Pushed(), k, i, ws, u, f, a, e)

def pushed(+k: U32, +i: U32, +ws: Vars(), +u: Mm.Buffers, n: New.quiet(ws, u)) -> Runs(G.When(G.IsFrame(Ma.YH()), G.Pushed()), k, i, ws, u, ws, u):
  (+f, n1) = n
  (a, z) = n1
  pushed.if(U32.is_ne(f, 0), f, k, i, ws, u, {==}, a, z)

# Each operation
# --------------

def op(o: Ma.Op, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +goes: Own(more, G.Goes(), 0), z: Op.quiet(o, Lane.vars(vs, more), v, Lane.vars(ws, more), u), +run: Runs(Ma.Op.code(o), k, i, vs, v, ws, u)) ->
  Runs(G.Group.op(o), k, i, Lane.vars(vs, more), v, Lane.vars(ws, Op.more(o, more)), u):
  match o z:
    case Ma.Op.flo{+p} z:
      wide.run(Ma.Op.code(Ma.Op.flo{p}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.eq{} z:
      wide.run(Ma.Op.code(Ma.Op.eq{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.lt{} z:
      wide.run(Ma.Op.code(Ma.Op.lt{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.kind{} z:
      wide.run(Ma.Op.code(Ma.Op.kind{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.high{} z:
      wide.run(Ma.Op.code(Ma.Op.high{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.low{} z:
      wide.run(Ma.Op.code(Ma.Op.low{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.near{} z:
      wide.run(Ma.Op.code(Ma.Op.near{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.no{+p} z:
      wide.run(Ma.Op.code(Ma.Op.no{p}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.move{} z:
      wide.run(Ma.Op.code(Ma.Op.move{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.add{} z:
      wide.run(Ma.Op.code(Ma.Op.add{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.sub{} z:
      wide.run(Ma.Op.code(Ma.Op.sub{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.mul{} z:
      wide.run(Ma.Op.code(Ma.Op.mul{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.div{} z:
      wide.run(Ma.Op.code(Ma.Op.div{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.mod{} z:
      wide.run(Ma.Op.code(Ma.Op.mod{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.and{} z:
      wide.run(Ma.Op.code(Ma.Op.and{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.or{} z:
      wide.run(Ma.Op.code(Ma.Op.or{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.xor{} z:
      wide.run(Ma.Op.code(Ma.Op.xor{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.shl{} z:
      wide.run(Ma.Op.code(Ma.Op.shl{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.shr{} z:
      wide.run(Ma.Op.code(Ma.Op.shr{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.ones{} z:
      wide.run(Ma.Op.code(Ma.Op.ones{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.zeros{} z:
      wide.run(Ma.Op.code(Ma.Op.zeros{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.log{} z:
      wide.run(Ma.Op.code(Ma.Op.log{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.nat_add{} z:
      wide.run(Ma.Op.code(Ma.Op.nat_add{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.nat_mul{} z:
      wide.run(Ma.Op.code(Ma.Op.nat_mul{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.nat_sub{} z:
      wide.run(Ma.Op.code(Ma.Op.nat_sub{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.tag{} z:
      wide.run(Ma.Op.code(Ma.Op.tag{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.half{} z:
      wide.run(Ma.Op.code(Ma.Op.half{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.with_low{} z:
      wide.run(Ma.Op.code(Ma.Op.with_low{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.slot{} z:
      wide.run(Ma.Op.code(Ma.Op.slot{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.plus{} z:
      wide.run(Ma.Op.code(Ma.Op.plus{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.minus{} z:
      wide.run(Ma.Op.code(Ma.Op.minus{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.span{} z:
      wide.run(Ma.Op.code(Ma.Op.span{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.at{} z:
      wide.run(Ma.Op.code(Ma.Op.at{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.words{} z:
      wide.run(Ma.Op.code(Ma.Op.words{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.keep{} z:
      wide.run(Ma.Op.code(Ma.Op.keep{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.own{} z:
      wide.run(Ma.Op.code(Ma.Op.own{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.cons{} z:
      wide.run(Ma.Op.code(Ma.Op.cons{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.snoc{} z:
      wide.run(Ma.Op.code(Ma.Op.snoc{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.bool{} z:
      wide.run(Ma.Op.code(Ma.Op.bool{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.label{} z:
      wide.run(Ma.Op.code(Ma.Op.label{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.build{} z:
      wide.run(Ma.Op.code(Ma.Op.build{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.odd{} z:
      wide.run(Ma.Op.code(Ma.Op.odd{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.size{} z:
      wide.run(Ma.Op.code(Ma.Op.size{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.load{} z:
      wide.run(Ma.Op.code(Ma.Op.load{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.byte{} z:
      wide.run(Ma.Op.code(Ma.Op.byte{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.flat_get{} Inl{Tuple{z1, z2}}:
      skip(Arrays.test(), Heads(Ma.Op.code(Ma.Op.flat_get{})), G.Alone(Ma.Op.code(Ma.Op.flat_get{})), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z1, skip(G.Lent(), G.GiveUp(), Ma.Op.code(Ma.Op.flat_get{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z2, wide.run(Ma.Op.code(Ma.Op.flat_get{}), k, i, vs, more, v, ws, u, {==}, full, run)))
    case Ma.Op.flat_get{} Inr{Tuple{+z, Tuple{Tuple{+a, +n}, m}}}:
      R.if.yes(q => {q == Some{Me.St{Lane.vars(ws, more), u}} : R.End()}, Arrays.test(), Heads(Ma.Op.code(Ma.Op.flat_get{})), G.Alone(Ma.Op.code(Ma.Op.flat_get{})), Ma.End(), k, i, Lane.vars(vs, more), v, z, a, n,
        R.then(q => {q == Some{Me.St{Lane.vars(ws, more), u}} : R.End()}, R.Run(Heads(Ma.Op.code(Ma.Op.flat_get{})), k, i, Lane.vars(vs, more), v), Ma.End(), k, i, Lane.vars(ws, more), u,
          skip(Ma.V(G.Me()), Ma.Both(Ma.K(0), Ma.K(0)), Ma.Op.code(Ma.Op.flat_get{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, m, wide.run(Ma.Op.code(Ma.Op.flat_get{}), k, i, vs, more, v, ws, u, {==}, full, run)), {==}))
    case Ma.Op.left{} z:
      wide.run(Ma.Op.code(Ma.Op.left{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.right{} z:
      wide.run(Ma.Op.code(Ma.Op.right{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.from{} z:
      wide.run(Ma.Op.code(Ma.Op.from{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.count{} z:
      wide.run(Ma.Op.code(Ma.Op.count{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.arr{} z:
      wide.run(Ma.Op.code(Ma.Op.arr{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.new{} z:
      both(Ma.Op.code(Ma.Op.new{}), G.When(G.IsFrame(Ma.YH()), G.Pushed()), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, Lane.vars(ws, more), u, wide.run(Ma.Op.code(Ma.Op.new{}), k, i, vs, more, v, ws, u, {==}, full, run), pushed(k, i, Lane.vars(ws, more), u, z))
    case Ma.Op.move_two{} z:
      wide.run(Ma.Op.code(Ma.Op.move_two{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.arg{} z:
      wide.run(Ma.Op.code(Ma.Op.arg{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.arg_two{} z:
      wide.run(Ma.Op.code(Ma.Op.arg_two{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.call_arg{} z:
      wide.run(Ma.Op.code(Ma.Op.call_arg{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.call_arg_two{} z:
      wide.run(Ma.Op.code(Ma.Op.call_arg_two{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.store{} z:
      skip(Mine.test(), G.GiveUp(), Ma.Op.code(Ma.Op.store{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z, wide.run(Ma.Op.code(Ma.Op.store{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.put{} z:
      skip(Mine.test(), G.GiveUp(), Ma.Op.code(Ma.Op.put{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z, wide.run(Ma.Op.code(Ma.Op.put{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.flat_set{} z:
      skip(G.Lent(), G.GiveUp(), Ma.Let(G.Flat(), Ma.K(1), Ma.Op.code(Ma.Op.flat_set{})), k, i, Lane.vars(vs, more), v, Lane.vars(ws, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1)), u, z,
        (%Equal.sym(Vars(), Me.With(U32, Lane.vars(vs, more), G.Flat(), 0, 1), Lane.vars(vs, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1)), own.with(vs, more, G.Flat(), 1, full, {==})) : Runs(Ma.Op.code(Ma.Op.flat_set{}), k, i, _, v, Lane.vars(ws, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1)), u);
          wide.run(Ma.Op.code(Ma.Op.flat_set{}), k, i, vs, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), v, ws, u, {==}, full, run)))
    case Ma.Op.set{} z:
      wide.run(Ma.Op.code(Ma.Op.set{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.cell{} z:
      wide.run(Ma.Op.code(Ma.Op.cell{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.cell_two{} z:
      wide.run(Ma.Op.code(Ma.Op.cell_two{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.go{} z:
      both(Ma.Op.code(Ma.Op.go{}), G.When(Bulk.test(), G.Bulk()), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, Lane.vars(ws, more), u, wide.run(Ma.Op.code(Ma.Op.go{}), k, i, vs, more, v, ws, u, {==}, full, run), leave(Bulk.test(), G.Bulk(), k, i, Lane.vars(ws, more), u, 0, z, {==}))
    case Ma.Op.jump{} z:
      wide.run(Ma.Op.code(Ma.Op.jump{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.jump_one{} z:
      marked(Ma.Op.code(Ma.Op.jump_one{}), Ma.X(), Ma.XH(), Ma.K(0), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, own(vs, more, G.Goes(), 0, full, {==}, goes), z, wide.run(Ma.Op.code(Ma.Op.jump_one{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.jump_two{} z:
      marked(Ma.Op.code(Ma.Op.jump_two{}), Ma.Y(), Ma.YH(), Ma.K(0), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, own(vs, more, G.Goes(), 0, full, {==}, goes), z, wide.run(Ma.Op.code(Ma.Op.jump_two{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.goto{} z:
      wide.run(Ma.Op.code(Ma.Op.goto{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.goto_one{} z:
      marked(Ma.Op.code(Ma.Op.goto_one{}), Ma.Y(), Ma.YH(), Goto.also(), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, own(vs, more, G.Goes(), 0, full, {==}, goes), z, wide.run(Ma.Op.code(Ma.Op.goto_one{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.call{} z:
      wide.run(Ma.Op.code(Ma.Op.call{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.call_one{} z:
      wide.run(Ma.Op.code(Ma.Op.call_one{}), k, i, vs, more, v, ws, u, {==}, full, run)
    case Ma.Op.return{} z:
      skip(Return.test(), G.Hold(Ma.K(G.At.full()), Ma.Ne(Ma.V(G.Me()), Ma.K(0)), G.GiveUp()), Ma.Op.code(Ma.Op.return{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z, wide.run(Ma.Op.code(Ma.Op.return{}), k, i, vs, more, v, ws, u, {==}, full, run))
    case Ma.Op.host{} Tuple{z1, Tuple{z2, z3}}:
      skip(Ma.V(G.Me()), Sh.Code.if{Ma.Eq(Ma.V(Ma.PD()), Ma.K(4)), Ma.Put(0, Ma.K(4), Ma.K(0), Ma.Put(0, Ma.K(5), Ma.K(0), Ma.End())), G.GiveUp(), Ma.End()}, Sh.Code.if{Asked.test(), G.Back.go(), G.Seq(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{})), Ma.End()}, k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z1,
        skip(Asked.test(), G.Back.go(), G.Seq(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{})), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u, z2,
          both(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{}), k, i, Lane.vars(vs, more), v, Lane.vars(vs, more), v, Lane.vars(ws, more), u,
            leave(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End()), k, i, Lane.vars(vs, more), v, 0, z3, {==}), wide.run(Ma.Op.code(Ma.Op.host{}), k, i, vs, more, v, ws, u, {==}, full, run))))

def Pages.word(+us: Vars(), +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => K.P2(R.Is(Ma.Add(Ma.V(G.Rel()), Ma.K(G.At.asks())), us, v, j), Sigma<&2, &2, U32, x => K.P2(R.Is(Ma.X(), us, v, x), {Me.Write(v, 0, j, x) == Some{v2} : Maybe<&2, Mm.Buffers>})>)>

# what the first lane has to do with the request for pages: v2 is v with X, the buffer that is to grow, in the word At.asks of its slice
def Pages(+us: Vars(), +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  K.P2(Zero(Ma.V(G.Me()), us, v), K.P2(R.Is(Ma.V(Ma.PD()), us, v, 4), Pages.word(us, v, v2)))

# a value that is 4 is not 5
def asked.no(+us: Vars(), +v: Mm.Buffers, +d: R.Is(Ma.V(Ma.PD()), us, v, 4), +y: U32, h: R.Is(Ground.test(), us, v, y)) -> Zero(Asked.test(), us, v):
  R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.PD()), Ma.K(5)), Ground.test(), us, v, 0, y, 0,
    R.bin(Sh.Bin.eq{}, Ma.V(Ma.PD()), Ma.K(5), us, v, 4, 5, 0, d, {==}, {==}), h, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(0, y), 0, Fc.zero.and(y)))

# the operation host then does what the machine does on v2
def op.asks(+k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +v2: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +z: Zero(Asked.test(), Lane.vars(vs, more), v), p: Pages(Lane.vars(vs, more), v, v2), run: Runs(Ma.Op.code(Ma.Op.host{}), k, i, vs, v2, ws, u)) ->
  Runs(G.Group.op(Ma.Op.host{}), k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u):
  match p:
    case Tuple{+z1, Tuple{+d, Tuple{+j, Tuple{+hj, Tuple{+x, Tuple{+hx, +w}}}}}}:
      +us = Lane.vars(vs, more)
      skip(Ma.V(G.Me()), Sh.Code.if{Ma.Eq(Ma.V(Ma.PD()), Ma.K(4)), Ma.Put(0, Ma.K(4), Ma.K(0), Ma.Put(0, Ma.K(5), Ma.K(0), Ma.End())), G.GiveUp(), Ma.End()}, Sh.Code.if{Asked.test(), G.Back.go(), G.Seq(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{})), Ma.End()}, k, i, us, v, Lane.vars(ws, more), u, z1,
        skip(Asked.test(), G.Back.go(), G.Seq(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{})), k, i, us, v, Lane.vars(ws, more), u, z,
          both(G.When(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{}), k, i, us, v, us, v2, Lane.vars(ws, more), u,
            take(Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End()), k, i, us, v, 1, us, v2, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PD()), Ma.K(4), us, v, 4, 4, 1, d, {==}, {==}), {==},
              R.put(q => {q == Some{Me.St{us, v2}} : R.End()}, 0, Ma.Add(Ma.V(G.Rel()), Ma.K(G.At.asks())), Ma.X(), Ma.End(), k, i, us, v, j, x, v2, hj, hx, w, {==})),
            wide.run(Ma.Op.code(Ma.Op.host{}), k, i, vs, more, v2, ws, u, {==}, full, run))))

# the own variables but Flat stay
def more.op(o: Ma.Op, +more: Vars(), +j: U32, +x: U32, +n: {U32.is_eq(G.Flat(), j) == False{} : Bool}, +goes: Own(more, j, x)) -> Own(Op.more(o, more), j, x):
  match o:
    case Ma.Op.flo{_}:
      goes
    case Ma.Op.eq{}:
      goes
    case Ma.Op.lt{}:
      goes
    case Ma.Op.kind{}:
      goes
    case Ma.Op.high{}:
      goes
    case Ma.Op.low{}:
      goes
    case Ma.Op.near{}:
      goes
    case Ma.Op.no{_}:
      goes
    case Ma.Op.move{}:
      goes
    case Ma.Op.add{}:
      goes
    case Ma.Op.sub{}:
      goes
    case Ma.Op.mul{}:
      goes
    case Ma.Op.div{}:
      goes
    case Ma.Op.mod{}:
      goes
    case Ma.Op.and{}:
      goes
    case Ma.Op.or{}:
      goes
    case Ma.Op.xor{}:
      goes
    case Ma.Op.shl{}:
      goes
    case Ma.Op.shr{}:
      goes
    case Ma.Op.ones{}:
      goes
    case Ma.Op.zeros{}:
      goes
    case Ma.Op.log{}:
      goes
    case Ma.Op.nat_add{}:
      goes
    case Ma.Op.nat_mul{}:
      goes
    case Ma.Op.nat_sub{}:
      goes
    case Ma.Op.tag{}:
      goes
    case Ma.Op.half{}:
      goes
    case Ma.Op.with_low{}:
      goes
    case Ma.Op.slot{}:
      goes
    case Ma.Op.plus{}:
      goes
    case Ma.Op.minus{}:
      goes
    case Ma.Op.span{}:
      goes
    case Ma.Op.at{}:
      goes
    case Ma.Op.words{}:
      goes
    case Ma.Op.keep{}:
      goes
    case Ma.Op.own{}:
      goes
    case Ma.Op.cons{}:
      goes
    case Ma.Op.snoc{}:
      goes
    case Ma.Op.bool{}:
      goes
    case Ma.Op.label{}:
      goes
    case Ma.Op.build{}:
      goes
    case Ma.Op.odd{}:
      goes
    case Ma.Op.size{}:
      goes
    case Ma.Op.load{}:
      goes
    case Ma.Op.byte{}:
      goes
    case Ma.Op.flat_get{}:
      goes
    case Ma.Op.left{}:
      goes
    case Ma.Op.right{}:
      goes
    case Ma.Op.from{}:
      goes
    case Ma.Op.count{}:
      goes
    case Ma.Op.arr{}:
      goes
    case Ma.Op.new{}:
      goes
    case Ma.Op.move_two{}:
      goes
    case Ma.Op.arg{}:
      goes
    case Ma.Op.arg_two{}:
      goes
    case Ma.Op.call_arg{}:
      goes
    case Ma.Op.call_arg_two{}:
      goes
    case Ma.Op.store{}:
      goes
    case Ma.Op.put{}:
      goes
    case Ma.Op.flat_set{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, more, G.Flat(), Ma.Vars.count(), 1), j, Ma.Vars.count()), Me.At(U32, more, j, Ma.Vars.count()), Sc.with.other(more, G.Flat(), Ma.Vars.count(), 1, j, n)) : {_ == Some{x} : Maybe<&2, U32>}
      goes
    case Ma.Op.set{}:
      goes
    case Ma.Op.cell{}:
      goes
    case Ma.Op.cell_two{}:
      goes
    case Ma.Op.go{}:
      goes
    case Ma.Op.jump{}:
      goes
    case Ma.Op.jump_one{}:
      goes
    case Ma.Op.jump_two{}:
      goes
    case Ma.Op.goto{}:
      goes
    case Ma.Op.goto_one{}:
      goes
    case Ma.Op.call{}:
      goes
    case Ma.Op.call_one{}:
      goes
    case Ma.Op.return{}:
      goes
    case Ma.Op.host{}:
      goes

def more.if(b: Bool, -xs: Vars(), -ys: Vars(), -j: U32, -x: U32, h: Own(xs, j, x), g: Own(ys, j, x)) -> Own(Bool.pick(Vars(), b, xs, ys), j, x):
  match b:
    case True{}:
      h
    case False{}:
      g

def more.ops(os: List<&2, Ma.Op>, +k: U32, +i: U32, +more: Vars(), +j: U32, +x: U32, +n: {U32.is_eq(G.Flat(), j) == False{} : Bool}, +goes: Own(more, j, x)) -> Own(Ops.more(os, k, i, more), j, x):
  match os:
    case Nil{}:
      goes
    case Con{+o, +rest}:
      more.if(U32.is_eq(i, k), Op.more(o, more), Ops.more(rest, k, U32.inc(i), more), j, x, more.op(o, more, j, x, n, goes), more.ops(rest, k, U32.inc(i), more, j, x, n, goes))

def ops.if(b: Bool, +o: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +goes: Own(more, G.Goes(), 0), +ok: Sc.Yes(Code.sets_in(Ma.Ops.cases(rest), First())),
  z: Bool.pick(Data, b, Op.quiet(o, Lane.vars(vs, more), v, Lane.vars(ws, more), u), Ops.quiet(rest, k, U32.inc(i), Lane.vars(vs, more), v, Lane.vars(ws, more), u)),
  run: {Bool.pick(R.End(), b, R.Run(Ma.Op.code(o), k, i, vs, v), R.Run(Ma.Ops.cases(rest), k, U32.inc(i), vs, v)) == Some{Me.St{ws, u}} : R.End()},
  next: Ops.quiet(rest, k, U32.inc(i), Lane.vars(vs, more), v, Lane.vars(ws, more), u) -> Runs(Ma.Ops.cases(rest), k, U32.inc(i), vs, v, ws, u) -> Runs(G.Group.cases(rest), k, U32.inc(i), Lane.vars(vs, more), v, Lane.vars(ws, Ops.more(rest, k, U32.inc(i), more)), u)) ->
  {Bool.pick(R.End(), b, R.Run(G.Group.op(o), k, i, Lane.vars(vs, more), v), R.Run(G.Group.cases(rest), k, U32.inc(i), Lane.vars(vs, more), v)) == Some{Me.St{Lane.vars(ws, Bool.pick(Vars(), b, Op.more(o, more), Ops.more(rest, k, U32.inc(i), more))), u}} : R.End()}:
  match b:
    case True{}:
      op(o, k, i, vs, more, v, ws, u, full, goes, z, run)
    case False{}:
      next(z)(run)

# the operation with the number k
def ops(os: List<&2, Ma.Op>, +k: U32, +i: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +goes: Own(more, G.Goes(), 0), +ok: Sc.Yes(Code.sets_in(Ma.Ops.cases(os), First())), z: Ops.quiet(os, k, i, Lane.vars(vs, more), v, Lane.vars(ws, more), u),
  run: Runs(Ma.Ops.cases(os), k, i, vs, v, ws, u)) -> Runs(G.Group.cases(os), k, i, Lane.vars(vs, more), v, Lane.vars(ws, Ops.more(os, k, i, more)), u):
  match os:
    case Nil{}:
      wide.run(Ma.End(), k, i, vs, more, v, ws, u, {==}, full, run)
    case Con{+o, +rest}:
      +ok2 = K.and.r(Code.sets_in(Ma.Op.code(o), First()), Code.sets_in(Ma.Ops.cases(rest), First()), ok)
      ops.if(U32.is_eq(i, k), o, rest, k, i, vs, more, v, ws, u, full, goes, ok2, z, run, y => r => ops(rest, k, U32.inc(i), vs, more, v, ws, u, full, goes, ok2, y, r))

# One code after another one
# --------------------------

# whether c is no chain of cases
def Code.is_line(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Code.is_line(d)
    case Sh.Code.put{_, _, _, d}:
      Code.is_line(d)
    case Sh.Code.if{_, _, _, d}:
      Code.is_line(d)
    case Sh.Code.switch{_, _, d}:
      Code.is_line(d)
    case Sh.Code.case{_, _}:
      False{}

def Does(+c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers) -> Data:
  {R.Run(Ks.Seq(c, d), k, i, vs, v) == R.Then(R.Run(c, k, i, vs, v), d, k, i) : R.End()}

def seq.set(m: Maybe<&2, U32>, +w: U32, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, r: @+x: U32 -> Does(c, d, k, i, Me.With(U32, vs, w, 0, x), v)) ->
  {Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(Ks.Seq(c, d), 0, k, i, Me.With(U32, vs, w, 0, x), v)) == R.Then(Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(c, 0, k, i, Me.With(U32, vs, w, 0, x), v)), d, k, i) : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      r(x)

def seq.write(m: Maybe<&2, Mm.Buffers>, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), r: @+cs: Mm.Buffers -> Does(c, d, k, i, vs, cs)) ->
  {Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Me.Code.run(Ks.Seq(c, d), 0, k, i, vs, cs)) == R.Then(Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Me.Code.run(c, 0, k, i, vs, cs)), d, k, i) : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{+cs}:
      r(cs)

def seq.put(m: Maybe<&2, U32>, m2: Maybe<&2, U32>, +b: U32, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, r: @+cs: Mm.Buffers -> Does(c, d, k, i, vs, cs)) ->
  {Maybe.bind(&2, U32, Me.St, m, +j => Maybe.bind(&2, U32, Me.St, m2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(Ks.Seq(c, d), 0, k, i, vs, cs)))) ==
    R.Then(Maybe.bind(&2, U32, Me.St, m, +j => Maybe.bind(&2, U32, Me.St, m2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(c, 0, k, i, vs, cs)))), d, k, i) : R.End()}:
  match m m2:
    case None{} _:
      {==}
    case Some{+j} None{}:
      {==}
    case Some{+j} Some{+x}:
      seq.write(Me.Write(v, b, j, x), c, d, k, i, vs, r)

def seq.then(m: R.End(), +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, r: @+vs: Vars() -> @+v: Mm.Buffers -> Does(c, d, k, i, vs, v)) -> {R.Then(m, Ks.Seq(c, d), k, i) == R.Then(R.Then(m, c, k, i), d, k, i) : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +v}}:
      r(vs)(v)

def seq.if(m: Maybe<&2, U32>, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, r: @+us: Vars() -> @+u: Mm.Buffers -> Does(c, d, k, i, us, u)) ->
  {Maybe.bind(&2, U32, Me.St, m, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), Ks.Seq(c, d), k, i)) ==
    R.Then(Maybe.bind(&2, U32, Me.St, m, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), c, k, i)), d, k, i) : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      seq.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), c, d, k, i, r)

def seq.switch(m: Maybe<&2, U32>, +a: Sh.Code, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, r: @+us: Vars() -> @+u: Mm.Buffers -> Does(c, d, k, i, us, u)) ->
  {Maybe.bind(&2, U32, Me.St, m, x => R.Then(R.Run(a, x, 0, vs, v), Ks.Seq(c, d), k, i)) == R.Then(Maybe.bind(&2, U32, Me.St, m, x => R.Then(R.Run(a, x, 0, vs, v), c, k, i)), d, k, i) : R.End()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      seq.then(R.Run(a, x, 0, vs, v), c, d, k, i, r)

def seq(c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vars(), +v: Mm.Buffers, +ok: Sc.Yes(Code.is_line(c))) -> Does(c, d, k, i, vs, v):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +c2}:
      seq.set(Me.Exp.eval(e, 0, vs, v), w, c2, d, k, i, vs, v, x => seq(c2, d, k, i, Me.With(U32, vs, w, 0, x), v, ok))
    case Sh.Code.put{+b, +at, +e, +c2}:
      seq.put(Me.Exp.eval(at, 0, vs, v), Me.Exp.eval(e, 0, vs, v), b, c2, d, k, i, vs, v, cs => seq(c2, d, k, i, vs, cs, ok))
    case Sh.Code.if{+t, +a, +b, +c2}:
      seq.if(Me.Exp.eval(t, 0, vs, v), a, b, c2, d, k, i, vs, v, us => u => seq(c2, d, k, i, us, u, ok))
    case Sh.Code.switch{+e, +a, +c2}:
      seq.switch(Me.Exp.eval(e, 0, vs, v), a, c2, d, k, i, vs, v, us => u => seq(c2, d, k, i, us, u, ok))
    case Sh.Code.case{+a, +c2}:
      K.ff(Does(Sh.Code.case{a, c2}, d, k, i, vs, v), ok)

# after the head of a turn comes d
def after(+d: Sh.Code, +vs: Vars(), +v: Mm.Buffers, +us: Vars(), +y: Mm.Buffers, h: Runs(Ks.Turn.head(), 0, 0, vs, v, us, y)) -> {R.Run(Ks.Seq(Ks.Turn.head(), d), 0, 0, vs, v) == R.Run(d, 0, 0, us, y) : R.End()}:
  %Equal.sym(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), d), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), d, 0, 0), seq(Ks.Turn.head(), d, 0, 0, vs, v, {==})) : {_ == R.Run(d, 0, 0, us, y) : R.End()}
  R.then(q => {q == R.Run(d, 0, 0, us, y) : R.End()}, R.Run(Ks.Turn.head(), 0, 0, vs, v), d, 0, 0, us, y, h, {==})

def chosen(+cs: Sh.Code, +d: Sh.Code, +k: U32, +vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), vs, v, k), h: Runs(cs, k, 0, vs, v, ws, u)) ->
  {R.Run(Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), cs, d}, 0, 0, vs, v) == R.Run(d, 0, 0, ws, u) : R.End()}:
  R.switch(q => {q == R.Run(d, 0, 0, ws, u) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), cs, d, 0, 0, vs, v, k, a, R.then(q => {q == R.Run(d, 0, 0, ws, u) : R.End()}, R.Run(cs, k, 0, vs, v), d, 0, 0, ws, u, h, {==}))

def Group.tail() -> Sh.Code:
  G.Seq(G.When(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())), Ma.Tested(Ks.Turn.tail()))

def Group.sw() -> Sh.Code:
  Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), G.Group.cases(Ma.Ops.all()), Group.tail()}

def group.split() -> {G.Group.turn() == Ks.Seq(Ks.Turn.head(), Group.sw()) : Sh.Code}:
  {==}

# what the machine does after its operation
def turn.last(+k: U32, +vs: Vars(), +v: Mm.Buffers, +xs: Vars(), +y: Mm.Buffers, +ys: Vars(), +z: Mm.Buffers, +h: Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, k), +c: Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z)) ->
  {R.Run(Ma.Turn(), 0, 0, vs, v) == R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z) : R.End()}:
  +td = Ma.Tested(Ks.Turn.tail())
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {R.Run(_, 0, 0, vs, v) == R.Run(td, 0, 0, ys, z) : R.End()}
  Equal.trans(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), 0, 0, vs, v), R.Run(Ks.Turn.sw(), 0, 0, xs, y), R.Run(td, 0, 0, ys, z), after(Ks.Turn.sw(), vs, v, xs, y, h), chosen(Ma.Ops.cases(Ma.Ops.all()), td, k, xs, y, ys, z, a, c))

# after the head comes the operation, and after that the end of the turn
def turn.by(+k: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +xs: Vars(), +y: Mm.Buffers, +ys: Vars(), +own2: Vars(), +z: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +f2: Full(ys), +goes: Own(own2, G.Goes(), 0), +again: Own(own2, G.Again(), 0),
  +h: Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, k), +c: Runs(G.Group.cases(Ma.Ops.all()), k, 0, Lane.vars(xs, more), y, Lane.vars(ys, own2), z), +last: Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z, ws, u)) ->
  Runs(G.Group.turn(), 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, own2), u):
  +td = Ma.Tested(Ks.Turn.tail())
  %Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Group.sw()), group.split()) : Runs(_, 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, own2), u)
  K.trans3(R.End(), R.Run(Ks.Seq(Ks.Turn.head(), Group.sw()), 0, 0, Lane.vars(vs, more), v), R.Run(Group.sw(), 0, 0, Lane.vars(xs, more), y), R.Run(Group.tail(), 0, 0, Lane.vars(ys, own2), z), Some{Me.St{Lane.vars(ws, own2), u}},
    after(Group.sw(), Lane.vars(vs, more), v, Lane.vars(xs, more), y, wide.run(Ks.Turn.head(), 0, 0, vs, more, v, xs, y, {==}, full, h)),
    chosen(G.Group.cases(Ma.Ops.all()), Group.tail(), k, Lane.vars(xs, more), y, Lane.vars(ys, own2), z, wide.exp(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, more, y, k, a), c),
    both(G.When(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())), td, 0, 0, Lane.vars(ys, own2), z, Lane.vars(ys, own2), z, Lane.vars(ws, own2), u,
      leave(Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again())), G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late()), 0, 0, Lane.vars(ys, own2), z, 0,
        R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), Lane.vars(ys, own2), z, 0, 0, 0, own(ys, own2, G.Goes(), 0, f2, {==}, goes), own(ys, own2, G.Again(), 0, f2, {==}, again), {==}), {==}),
      wide.run(td, 0, 0, ys, own2, z, ws, u, {==}, f2, last)))

def turn.of(+k: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +xs: Vars(), +y: Mm.Buffers, +ys: Vars(), +z: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +goes: Own(more, G.Goes(), 0), +again: Own(more, G.Again(), 0), +h: Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y),
  +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, k), +c: Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z), quiet: Ops.quiet(Ma.Ops.all(), k, 0, Lane.vars(xs, more), y, Lane.vars(ys, more), z), run: Runs(Ma.Turn(), 0, 0, vs, v, ws, u)) ->
  Runs(G.Group.turn(), 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, Ops.more(Ma.Ops.all(), k, 0, more)), u):
  +own2 = Ops.more(Ma.Ops.all(), k, 0, more)
  +td = Ma.Tested(Ks.Turn.tail())
  +f1 = wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, full, h)
  +f2 = wide.full(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z, {==}, f1, c)
  turn.by(k, vs, more, v, xs, y, ys, own2, z, ws, u, full, f2, more.ops(Ma.Ops.all(), k, 0, more, G.Goes(), 0, {==}, goes), more.ops(Ma.Ops.all(), k, 0, more, G.Again(), 0, {==}, again), h, a,
    ops(Ma.Ops.all(), k, 0, xs, more, y, ys, z, f1, goes, {==}, quiet, c), Equal.trans(R.End(), R.Run(td, 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Run(td, 0, 0, ys, z), turn.last(k, vs, v, xs, y, ys, z, h, a, c)), run))

def Group.boards() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.V(G.Stage()), Ma.K(9)), G.Board.pass(), Sh.Code.if{Ma.Eq(Ma.V(G.Stage()), Ma.K(9)), G.Group.decide(), Sh.Code.if{Ma.Eq(Ma.V(G.Stage()), Ma.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}, Ma.End()}, Ma.End()}

# on the view: a pass of the loop is a turn
def pass(+vs: Vars(), +more: Vars(), +v: Mm.Buffers, m: Mid, +ws: Vars(), +u: Mm.Buffers, +full: Full(vs), +goes: Own(more, G.Goes(), 0), +again: Own(more, G.Again(), 0), +stage: Own(more, G.Stage(), 0), mid: Mid.is(vs, v, m), quiet: Mid.quiet(m, more), run: Runs(Ma.Turn(), 0, 0, vs, v, ws, u)) ->
  Runs(G.Group.pass(), 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, Mid.more(m, more)), u):
  match m mid:
    case Mid{+k, +xs, +y, +ys, +z} Tuple{h, (a, c)}:
      skip(Ma.V(G.Stage()), Group.boards(), G.Group.turn(), 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, Ops.more(Ma.Ops.all(), k, 0, more)), u, own(vs, more, G.Stage(), 0, full, {==}, stage),
        turn.of(k, vs, more, v, xs, y, ys, z, ws, u, full, goes, again, h, a, c, quiet, run))

def pass.local() -> Sc.Yes(Sc.Code.is_local(G.Group.pass())):
  K.and.l(Sc.Code.is_local(G.Group.pass()), Sc.Code.is_local(G.Group.end()), K.and.r(Sc.Code.is_local(G.Group.start()), Sc.Code.is_local(G.Group.pass()) && Sc.Code.is_local(G.Group.end()), Sc.group.local()))

# LEMMA W1: a turn of the machine on the view of a lane, whose operation has nothing to do with forks, is one of the lane on its slice. It is a pass of
# the loop. q: a word of control
def turn(+l: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +m: Mid, +ws: Vars(), +u: Mm.Buffers, +q: U32,
  +fits: Sc.Yes(N.fits(Nu.n32(), size)), +full: Full(vs), +goes: Own(more, G.Goes(), 0), +again: Own(more, G.Again(), 0), +stage: Own(more, G.Stage(), 0), +base: Own(more, G.Base(), start), +view: Sc.View(v, bs, start, size),
  +mid: Mid.is(vs, v, m), +quiet: Mid.quiet(m, more), run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) ->
  Sc.Ends(Me.Code.run(G.Group.slice(G.Group.pass()), l, 0, 0, Lane.vars(vs, more), bs), start, size, bs, Lane.vars(ws, Mid.more(m, more)), u, q):
  Sc.slice(G.Group.pass(), l, 0, 0, 0, Lane.vars(vs, more), v, bs, start, size, Lane.vars(ws, Mid.more(m, more)), u, q, fits, pass.local(), own(vs, more, G.Base(), start, full, {==}, base), view,
    pass(vs, more, v, m, ws, u, full, goes, again, stage, mid, quiet, run))

# LEMMA: a turn of the first lane whose operation asks the host for pages. It says in its slice which buffer is to grow, which gives v2 from v, and then does what the machine does on v2.
# h and h2: the head of the turn is the same on v and on v2. y: whether the lane has a checkpoint
def turn.asks(+l: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +v2: Mm.Buffers, +xs: Vars(), +ys: Vars(), +z: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: Vars(), +u: Mm.Buffers, +q: U32, +y: U32,
  +fits: Sc.Yes(N.fits(Nu.n32(), size)), +full: Full(vs), +goes: Own(more, G.Goes(), 0), +again: Own(more, G.Again(), 0), +stage: Own(more, G.Stage(), 0), +base: Own(more, G.Base(), start), +view: Sc.View(v, bs, start, size),
  +h: Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +h2: Runs(Ks.Turn.head(), 0, 0, vs, v2, xs, v2), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, 70), +a2: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v2, 70), +c: Runs(Ma.Op.code(Ma.Op.host{}), 70, 70, xs, v2, ys, z),
  +ground: R.Is(Ground.test(), Lane.vars(xs, more), v, y), +pages: Pages(Lane.vars(xs, more), v, v2), run: {R.Run(Ma.Turn(), 0, 0, vs, v2) == Some{Me.St{ws, u}} : R.End()}) ->
  Sc.Ends(Me.Code.run(G.Group.slice(G.Group.pass()), l, 0, 0, Lane.vars(vs, more), bs), start, size, bs, Lane.vars(ws, more), u, q):
  +td = Ma.Tested(Ks.Turn.tail())
  +us = Lane.vars(xs, more)
  +f1 = wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, v, {==}, full, h)
  +f2 = wide.full(Ma.Op.code(Ma.Op.host{}), 70, 70, xs, v2, ys, z, {==}, f1, c)
  +no = K.p2.fst(R.Is(Ma.V(Ma.PD()), us, v, 4), Pages.word(us, v, v2), K.p2.snd(Zero(Ma.V(G.Me()), us, v), K.P2(R.Is(Ma.V(Ma.PD()), us, v, 4), Pages.word(us, v, v2)), pages))
  +last = Equal.trans(R.End(), R.Run(td, 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vs, v2), Some{Me.St{ws, u}},
    Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v2), R.Run(td, 0, 0, ys, z), turn.last(70, vs, v2, xs, v2, ys, z, h2, a2, c)), run)
  Sc.slice(G.Group.pass(), l, 0, 0, 0, Lane.vars(vs, more), v, bs, start, size, Lane.vars(ws, more), u, q, fits, pass.local(), own(vs, more, G.Base(), start, full, {==}, base), view,
    skip(Ma.V(G.Stage()), Group.boards(), G.Group.turn(), 0, 0, Lane.vars(vs, more), v, Lane.vars(ws, more), u, own(vs, more, G.Stage(), 0, full, {==}, stage),
      turn.by(70, vs, more, v, xs, v, ys, more, z, ws, u, full, f2, goes, again, h, a, op.asks(70, 70, xs, more, v, v2, ys, z, f1, asked.no(us, v, no, y, ground), pages, c), last)))

# For the next turn
# -----------------

# the lane has the variables of the machine again
def turn.full(+vs: Vars(), +v: Mm.Buffers, +ws: Vars(), +u: Mm.Buffers, full: Full(vs), run: Runs(Ma.Turn(), 0, 0, vs, v, ws, u)) -> Full(ws):
  wide.full(Ma.Turn(), 0, 0, vs, v, ws, u, {==}, full, run)

# and its own ones, but Flat
def turn.own(m: Mid, +more: Vars(), +i: U32, +x: U32, n: {U32.is_eq(G.Flat(), i) == False{} : Bool}, o: Own(more, i, x)) -> Own(Mid.more(m, more), i, x):
  match m:
    case Mid{+k, _, _, _, _}:
      more.ops(Ma.Ops.all(), k, 0, more, i, x, n, o)

# each turn has a state before and after its operation
def mid(+vs: Vars(), +v: Mm.Buffers, +s: Me.St, run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Sigma<&2, &2, Mid, m => Mid.is(vs, v, m)>:
  +td = Ma.Tested(Ks.Turn.tail())
  +cs = Ma.Ops.cases(Ma.Ops.all())
  +code = Ma.And(Ma.V(Ma.Code()), Ma.K(127))
  C.ran(Sigma<&2, &2, Mid, m => Mid.is(vs, v, m)>, R.Run(Ks.Turn.head(), 0, 0, vs, v), us => y => Me.Code.run(Ks.Turn.sw(), 0, 0, 0, us, y), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s},
      Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0),
        (%Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {R.Run(_, 0, 0, vs, v) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0) : R.End()}; seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, {==}))), run),
    us => y => h => r => X.given(U32, Me.St, Sigma<&2, &2, Mid, m => Mid.is(vs, v, m)>, Me.Exp.eval(code, 0, us, y), k => R.Then(R.Run(cs, k, 0, us, y), td, 0, 0), s, r, k => a => r2 =>
      C.ran(Sigma<&2, &2, Mid, m => Mid.is(vs, v, m)>, R.Run(cs, k, 0, us, y), ws => u => Me.Code.run(td, 0, 0, 0, ws, u), s, r2, ws => u => c => _ => (Mid{k, us, y, ws, u}, (h, (a, c))))))

# What a helper reads of the arrays
# ---------------------------------
#
# This is the one operation where the two machines differ, and `turn` does not speak of it. The first 8 words of 64 bits of the arrays say where they are
# (Compiler/Runtime/impl.bend, Arrays and Dead arrays), and each of them is 0 as long as there is no array. For a helper, flat_get gives 0 for these, and
# reads nothing, whatever the first lane has there. The first lane reads them itself, also away from its place (Arrays.real). So a helper goes on as the machine does with arrays that nobody used: heads.zero.

# the variables us after two words that are 0
def Heads.none(us: Vars()) -> Vars():
  Me.With(U32, Me.With(U32, Me.With(U32, us, Ma.RL(), 0, 0), Ma.RH(), 0, 0), Ma.Many.var(), 0, 1)

def heads.none(+k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +x: U32, h: R.Is(Arrays.test(), us, v, x), n: {U32.is_ne(x, 0) == True{} : Bool}, +m: U32, hm: R.Is(Ma.V(G.Me()), us, v, m), nm: {U32.is_ne(m, 0) == True{} : Bool}) -> Runs(G.Group.op(Ma.Op.flat_get{}), k, i, us, v, Heads.none(us), v):
  R.if.yes(q => {q == Some{Me.St{Heads.none(us), v}} : R.End()}, Arrays.test(), Heads(Ma.Op.code(Ma.Op.flat_get{})), G.Alone(Ma.Op.code(Ma.Op.flat_get{})), Ma.End(), k, i, us, v, x, h, n,
    R.then(q => {q == Some{Me.St{Heads.none(us), v}} : R.End()}, R.Run(Heads(Ma.Op.code(Ma.Op.flat_get{})), k, i, us, v), Ma.End(), k, i, Heads.none(us), v,
      R.if.yes(q => {q == Some{Me.St{Heads.none(us), v}} : R.End()}, Ma.V(G.Me()), Ma.Both(Ma.K(0), Ma.K(0)), Ma.Op.code(Ma.Op.flat_get{}), Ma.End(), k, i, us, v, m, hm, nm, {==}), {==}))

# the machine where both words are 0. at: the number of the first one, which it keeps in U for this turn only
def heads.zero(+k: U32, +i: U32, +us: Vars(), +v: Mm.Buffers, +at: U32, a: R.Is(Ma.Shr(Ma.X(), 2), us, v, at), +j: R.Is(Ma.V(Ma.U()), Me.With(U32, us, Ma.U(), 0, at), v, at), l: {Me.Read(v, 2, at) == Some{0} : Maybe<&2, U32>}, h: {Me.Read(v, 2, U32.add(at, 1)) == Some{0} : Maybe<&2, U32>}) ->
  Runs(Ma.Op.code(Ma.Op.flat_get{}), k, i, us, v, Heads.none(Me.With(U32, us, Ma.U(), 0, at)), v):
  +vs = Me.With(U32, us, Ma.U(), 0, at)
  +ws = Heads.none(vs)
  +j2 = {Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, Ma.RL(), 0, 0), Ma.U(), 0), Me.At(U32, vs, Ma.U(), 0), Some{at}, Sc.with.other(vs, Ma.RL(), 0, 0, Ma.U(), {==}), j) : R.Is(Ma.V(Ma.U()), Me.With(U32, vs, Ma.RL(), 0, 0), v, at)}
  R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.U(), Ma.Shr(Ma.X(), 2), Ma.Both(Sh.Exp.at{2, Ma.V(Ma.U())}, Sh.Exp.at{2, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}), k, i, us, v, at, a,
    R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.RL(), Sh.Exp.at{2, Ma.V(Ma.U())}, Ma.High(Sh.Exp.at{2, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}), k, i, vs, v, 0, R.at(2, Ma.V(Ma.U()), vs, v, at, 0, j, l),
      R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.RH(), Sh.Exp.at{2, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.Give(), k, i, Me.With(U32, vs, Ma.RL(), 0, 0), v, 0,
        R.at(2, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Me.With(U32, vs, Ma.RL(), 0, 0), v, U32.add(at, 1), 0, R.bin(Sh.Bin.add{}, Ma.V(Ma.U()), Ma.K(1), Me.With(U32, vs, Ma.RL(), 0, 0), v, at, 1, U32.add(at, 1), j2, {==}, {==}), h), {==})))

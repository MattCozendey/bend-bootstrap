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

def Arrays.test() -> Sh.Exp:
  Ma.And(Ma.Ne(Ma.V(G.Me()), Ma.K(0)), Ma.Lt(Ma.X(), Ma.K(64)))

def Asked.test() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.PD()), Ma.K(5)), Ma.Join(Ma.Eq(Ma.V(G.Mode()), Ma.K(G.Mode.many())), Ma.Eq(Ma.V(G.Mode()), Ma.K(G.Mode.stop()))))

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
      K.P2(Zero(Arrays.test(), us, v), Zero(G.Lent(), us, v))
    case Ma.Op.flat_set{}:
      Zero(G.Lent(), us, v)
    case Ma.Op.host{}:
      K.P2(Zero(Ma.V(G.Me()), us, v), Zero(Asked.test(), us, v))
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

# LEMMA W1: a turn of the machine on the view of a lane, whose operation has nothing to do with forks, is one of the lane on its slice. It is a pass of
# the loop. q: a word of control
def turn(+l: U32, +vs: Vars(), +more: Vars(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +m: Mid, +ws: Vars(), +u: Mm.Buffers, +q: U32,
  +fits: Sc.Yes(N.fits(Nu.n32(), size)), +full: Full(vs), +goes: Own(more, G.Goes(), 0), +stage: Own(more, G.Stage(), 0), +base: Own(more, G.Base(), start), +view: Sc.View(v, bs, start, size),
  +mid: Mid.is(vs, v, m), +quiet: Mid.quiet(m, more), run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) ->
  Sc.Ends(Me.Code.run(G.Group.slice(G.Group.pass()), l, 0, 0, Lane.vars(vs, more), bs), start, size, bs, Lane.vars(ws, Mid.more(m, more)), u, q):
  ?TODO

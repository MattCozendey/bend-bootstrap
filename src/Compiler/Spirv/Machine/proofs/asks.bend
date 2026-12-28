import Base
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/order.bend as Od
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./checks.bend as Ck
import ./start.bend as St

# The two questions of a lane for its number
# ==========================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Lanes by computation
# --------------------

# the lane after a step
def Step(s: Maybe<&2, Ln.Stepped>, +l: Ln.Lane) -> Ln.Lane:
  match s:
    case Some{Ln.Stepped{Some{m}, _}}:
      m
    case _:
      l

def Bare() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.none{}}

def Next(+c: Ln.Code, +l: Ln.Lane) -> Ln.Lane:
  Step(Ln.Lane.step(l, c, Bare()), l)

def Steps(j: Nat, +c: Ln.Code, +l: Ln.Lane) -> Ln.Lane:
  match j:
    case 0n:
      l
    case 1n+p:
      Steps(p, c, Next(c, l))

# the next j steps do the same with all buffers, which they do not change
def Same(j: Nat, +c: Ln.Code, +l: Ln.Lane) -> Type:
  match j:
    case 0n:
      Unit
    case 1n+p:
      Od.And(@+bs: Mm.Buffers -> {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{Next(c, l)}, bs}} : Maybe<&2, Ln.Stepped>}, Same(p, c, Next(c, l)))

def quiet.step(+k: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, h: @+bs: Mm.Buffers -> {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, bs}} : Maybe<&2, Ln.Stepped>}, q: Od.Quiet(k, c, m)) ->
  Od.Quiet(1n+k, c, l):
  +bs => (%Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, bs}}, h(bs)) : Od.Quiet.after(_, bs, x => Od.Quiet(k, c, x)); ({==}, q))

def skip(j: Nat, +k: Nat, +c: Ln.Code, +l: Ln.Lane, h: Same(j, c, l), q: Od.Quiet(k, c, Steps(j, c, l))) -> Od.Quiet(Nat.add(j, k), c, l):
  match j h:
    case 0n _:
      q
    case 1n++p Tuple{a, b}:
      quiet.step(Nat.add(p, k), c, l, Next(c, l), a, skip(p, k, c, Next(c, l), b, q))

# the same with all that is computed as an equation
def skip.to(+j: Nat, +k: Nat, +t: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane, d: {Nat.add(j, k) == t : Nat}, e: {Steps(j, c, l) == m : Ln.Lane}, h: Same(j, c, l), q: Od.Quiet(k, c, m)) ->
  Od.Quiet(t, c, l):
  %d : Od.Quiet(_, c, l)
  skip(j, k, c, l, h, (%Equal.sym(Ln.Lane, Steps(j, c, l), m, e) : Od.Quiet(k, c, _); q))

# the lane that goes to a branch, with b as what it asks
def Asks(e: Sx.Term) -> U32:
  match e:
    case Sx.Term.cond{x, _, _}:
      x
    case _:
      0

def End(l: Ln.Lane) -> Sx.Term:
  match l:
    case Ln.Lane{_, _, _, _, _, _, e, _, _}:
      e

def With(+l: Ln.Lane, b: Bool) -> Ln.Lane:
  Ln.Lane.with(l, Asks(End(l)), Sx.Val.bool{b})

# The lane of the number n
# ------------------------

def Head() -> Tt.Tail:
  Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))

# before its first step
def Begin(+n: U32, more: List<&2, Sx.Val>, turns: Nat) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Tail.code(Head()), Tt.Tail.end(Head()), None{}, turns}

# whether the number is not 0
def Other(n: U32) -> Bool:
  I.Int.is_ne(32n, Me.Word.of(n), Word.zero(32n))

# at the first question for the number of the lane, and at the second one
def One(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, b: Bool) -> Ln.Lane:
  With(Steps(59n, Ck.Code(), Begin(n, more, Nat.add(71n, r))), b)

def Two(+n: U32, +more: List<&2, Sx.Val>, +r: Nat, b: Bool) -> Ln.Lane:
  With(Steps(9n, Ck.Code(), One(n, more, r, True{})), b)

def last(b: Bool, +n: U32, +more: List<&2, Sx.Val>, +r: Nat, e: Yes(b)) -> Od.Quiet(3n, Ck.Code(), Two(n, more, r, b)):
  match b:
    case False{}:
      K.ff(Od.Quiet(3n, Ck.Code(), Two(n, more, r, False{})), e)
    case True{}:
      skip.to(2n, 1n, 3n, Ck.Code(), Two(n, more, r, True{}), Steps(2n, Ck.Code(), Two(n, more, r, True{})), {==}, {==}, (+bs => {==}, (+bs => {==}, Unit{})), +bs => {==})

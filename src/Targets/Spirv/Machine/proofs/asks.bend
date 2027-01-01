import Base
import ../../../../Shared/num/int.bend as I
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/shader.bend as S
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./checks.bend as Ck
import ./start.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# Lane startup definitions and quiet-step combinator
# ==================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Bare() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.none{}}

def quiet.step(+k: Nat, +c: Ln.Code, +l: Ln.Lane, +m: Ln.Lane,
  h: @+bs: Mm.Buffers -> {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, bs}} : Maybe<&2, Ln.Stepped>},
  q: Od.Quiet(k, c, m)) -> Od.Quiet(1n+k, c, l):
  +bs => (%Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, bs}}, h(bs)) :
    Od.Quiet.after(_, bs, x => Od.Quiet(k, c, x)); ({==}, q))

def Head() -> Tt.Tail:
  Tt.Tail.start(Ma.Vars.count(), Ck.Ids(), S.Shader.first(Ck.A(Ma.Machine.shader()), Ck.Ids(), Ck.Label()))

# before its first step
def Begin(+n: U32, more: List<&2, Sx.Val>, turns: Nat) -> Ln.Lane:
  Ln.Lane{Mm.Self{n, 0n, Mm.Clock.new()}, Tr.Tree.none{}, Ln.Vars{St.Input(n, more), Ck.First()}, Nil{}, Ck.Label(), Tt.Tail.code(Head()), Tt.Tail.end(Head()), None{}, turns}

# whether the number is not 0
def Other(n: U32) -> Bool:
  I.Int.is_ne(Nu.n32(), Me.Word.of(n), Word.zero(Nu.n32()))

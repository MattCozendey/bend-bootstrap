import Base
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Link/impl.bend as Lk
import ../group.bend as Bg

# Where the test for the pages of the slices goes when the host refuses them
# ---------------------------------------------------------------------------

def Turn() -> Cd.Out:
  Cd.Jump.put(Nil{}, Cd.Word32.fn{Lk.Fn.turn()}, 0n, 0n, Lk.Stop(5, Lk.End()))

def Wide(+k: U32) -> Cd.Out:
  Cd.Test(Ma.Op.no{Ma.Op.lt{}}, Lk.Reg.answer(), Cd.Const(7, 0), k, Cd.Reg.put(26, Cd.Const(1, 0), Turn()))

# how many instructions the test skips, and what is there
def Off(o: Cd.Out) -> Maybe<&2, Cd.Word32>:
  match o:
    case Cd.Out{_, _, Con{Cd.Instr{_, _, _, _, d}, _}}: Some{d}
    case _: None{}

def Later(o: Cd.Out, +k: Nat) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}: List.drop(&2, Cd.Instr, xs, k)

# with 1, as Boot.out has it, it goes 12 words on: to the third instruction after it, Stop 5
def refused.stops() -> {Off(Wide(1)) == Some{Cd.Word32.k{12}} : Maybe<&2, Cd.Word32>} & {Later(Wide(1), 3n) == [Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}] : List<&2, Cd.Instr>}:
  ({==}, {==})

# with 2 it goes to the jump to the turn
def refused.goes() -> {Off(Wide(2)) == Some{Cd.Word32.k{8}} : Maybe<&2, Cd.Word32>} & {Later(Wide(2), 2n) == Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}, [Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}]} : List<&2, Cd.Instr>}:
  ({==}, {==})

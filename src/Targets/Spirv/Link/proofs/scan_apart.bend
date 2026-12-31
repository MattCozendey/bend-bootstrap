import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as Gr
import ../../Machine/proofs/run.bend as R
import ../../Code/impl.bend as Cd
import ./turn_spec.bend as Ts
import ./rel.bend as Re
import ./slide_real.bend as Re2
import ./turn_real.bend as Tn

# Where a scan in bulk is not the function
# ========================================
#
# A cell of two words at 11, in the space that moves, goes to 10, the end of the old space. Native stores the new address in the word 11 and then copies the word 12 there. A turn with the mark copies first. So on a heap that is not
# right the word 11 is not the same after both.

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Re2.Pointer(11n), Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.rfl{}, Nt.Wd.nil{}]

def Funs() -> List<&2, Nt.Fun>:
  [Rt.Fun.scan(), Rt.Fun.follow(), Rt.Fun.move(), Rt.Fun.copy()]

def Start() -> Nt.State:
  Nt.State{Words(), [Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{11n}, Nt.Wd.adr{13n}, Nt.Wd.adr{10n}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.nil{}], 1n, 1n, Nil{}}

def Res.at(r: Nt.Res, +i: Nat) -> Maybe<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}:
      Some{Nt.Mem.get(m, i)}
    case _:
      None{}

def Body(f: Nt.Fun) -> Nt.Ins:
  match f:
    case Nt.Fun{_, _, c}:
      c

def native() -> {Res.at(Nt.Ins.run(40n, Body(Rt.Fun.scan()), [Nt.Wd.adr{5n}], Start(), Funs()), 11n) == Some{Nt.Wd.rfl{}} : Maybe<&2, Nt.Wd>}:
  {==}

def Heap() -> Mm.Buffers:
  Tn.Memory(11n, 13n, Ts.Kept{Words(), 10n, 5n, False{}, 0n, 0n, 0n})

# the halves of the word 11, and the two words that say what is left of the scan, with its place and its end
def Left(m: Mm.Buffers) -> List<&2, Maybe<&2, U32>>:
  match m:
    case +u:
      [Me.Read(u, 1, 22), Me.Read(u, 0, Ts.Follow(500)), Me.Read(u, 0, Ts.Many(500)), Me.Read(u, 0, Ts.Local(200)), Me.Read(u, 0, 24)]

def Next(e: R.End()) -> Maybe<&2, Mm.Buffers>:
  match e:
    case Some{Me.St{_, m}}:
      Some{m}
    case None{}:
      None{}

# n turns with the mark, each from the variables of a new dispatch
def Turns(n: Nat, m: Maybe<&2, Mm.Buffers>) -> Maybe<&2, Mm.Buffers>:
  match n m:
    case 0n m0:
      m0
    case 1n+p Some{u}:
      Turns(p, Next(R.Run(Gr.Group.turn(), 0, 0, Tn.Vars(), u)))
    case 1n+_ None{}:
      None{}

def Lefts(m: Maybe<&2, Mm.Buffers>) -> List<&2, Maybe<&2, U32>>:
  match m:
    case Some{u}:
      Left(u)
    case None{}:
      Nil{}

# four turns are the whole scan: nothing is left, and the place is the end 12. The low half of the word 11 is the address 10
def bulk() -> {Lefts(Turns(4n, Some{Heap()})) == [Some{Cd.Low8(10n)}, Some{0}, Some{0}, Some{Cd.Low8(12n)}, Some{Cd.Low8(12n)}] : List<&2, Maybe<&2, U32>>}:
  {==}

# that of the word in Native is another one
def other() -> {Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.rfl{})) == Cd.Low8(10n) : U32} -> Empty:
  h => K.ff(Empty, Equal.cong(U32, Bool, x => U32.is_eq(x, 80), Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.rfl{})), Cd.Low8(10n), h))

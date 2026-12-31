import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/hop.bend as Ho
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ./turn_spec.bend as Ts
import ./slide_real.bend as Re2
import ./turn_real.bend as Tn
import ./scan_apart.bend as Sa

# Two runs that show what the law of a lane has to ask for
# =======================================================
#
# The heap is right here: a cell of two words at 4 in the space that moves (4 to 6), a pointer to it in the word 6, and the old space ends at 10.
#
# rounds: Rt.scan goes to itself behind a pointer, and else after two words, so its code starts at 6, 7 and 9. The turns with the mark leave its place at 7, 7, 11 and 12, and the last one leaves the mark. So a lane is never there where Native is after its
# second round, and no law can say that the lane follows Rt.scan from round to round.
#
# stale: the word Many of the links says how many words of a cell are still to copy. When it is not 0 at the start of a scan, the first turn copies words that Native never copies: here the word 5 to the word 8.

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.rfl{}, Re2.Pointer(4n), Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}, Nt.Wd.nil{}]

def Start() -> Nt.State:
  Nt.State{Words(), [Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{4n}, Nt.Wd.adr{6n}, Nt.Wd.adr{10n}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.nil{}], 1n, 1n, Nil{}}

# the function that comes, and its words
def Stop.words(r: Nt.Res) -> Maybe<&2, List<&2, Nt.Wd>>:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{ws, _}, _}:
      Some{ws}
    case _:
      None{}

def Round(+x: Nat, s: Nt.State) -> Nt.Res:
  Ho.run(40n, Sa.Body(Rt.Fun.scan()), [Nt.Wd.adr{x}], s, Sa.Funs())

def Then(+x: Nat, r: Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{_, s}:
      Round(x, s)
    case r0:
      r0

def native1() -> {Stop.words(Round(6n, Start())) == Some{[Nt.Wd.fun{Nt.Fn.rt{Rt.Rt.scan()}}, Nt.Wd.adr{7n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  {==}

def native2() -> {Stop.words(Then(7n, Round(6n, Start()))) == Some{[Nt.Wd.fun{Nt.Fn.rt{Rt.Rt.scan()}}, Nt.Wd.adr{9n}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  {==}

# many: how many words an old scan had still to copy
def Heap(+many: Nat) -> Mm.Buffers:
  Tn.Memory(4n, 6n, Ts.Kept{Words(), 10n, 6n, False{}, many, 5n, 8n})

# the place of the scan after n turns, and the high half of the word 8
def Seen(m: Maybe<&2, Mm.Buffers>) -> List<&2, Maybe<&2, U32>>:
  match m:
    case Some{+u}:
      [Me.Read(u, 0, Ts.Local(200)), Me.Read(u, 1, 17)]
    case None{}:
      Nil{}

def turn1() -> {Seen(Sa.Turns(1n, Some{Heap(0n)})) == [Some{Cd.Low8(7n)}, Me.Read(Heap(0n), 1, 17)] : List<&2, Maybe<&2, U32>>}:
  {==}

def turn2() -> {Seen(Sa.Turns(2n, Some{Heap(0n)})) == [Some{Cd.Low8(7n)}, Me.Read(Heap(0n), 1, 17)] : List<&2, Maybe<&2, U32>>}:
  {==}

def turn3() -> {Seen(Sa.Turns(3n, Some{Heap(0n)})) == [Some{Cd.Low8(11n)}, Me.Read(Heap(0n), 1, 17)] : List<&2, Maybe<&2, U32>>}:
  {==}

def turn4() -> {Seen(Sa.Turns(4n, Some{Heap(0n)})) == [Some{Cd.Low8(12n)}, Me.Read(Heap(0n), 1, 17)] : List<&2, Maybe<&2, U32>>}:
  {==}

# with an old scan the word 8 gets the word 5
def stale() -> {Seen(Sa.Turns(1n, Some{Heap(1n)})) == [Some{Cd.Low8(6n)}, Me.Read(Heap(1n), 1, 11)] : List<&2, Maybe<&2, U32>>}:
  {==}

# and these are two words
def differ() -> {Maybe.bind(&2, U32, Bool, Me.Read(Heap(1n), 1, 17), x => Maybe.bind(&2, U32, Bool, Me.Read(Heap(1n), 1, 11), y => Some{U32.is_eq(x, y)})) == Some{False{}} : Maybe<&2, Bool>}:
  {==}

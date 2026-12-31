# The engine: its turns with the linker
# =====================================
#
# A turn is what one compile asks of the linker, and what the host gets then. The turns of an
# engine since its last program from nothing say all of its program: Turns.linked, with the
# homes Turns.homes, and of the pieces that the host has: Turns.pieces.

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/turns.bend as Tu
import ./told.bend as Tt
import ../../../Targets/Wasm/Build/impl.bend as Bui

def Users() -> Data:
  Tu.Users()

# rt: the runtime of the program, with its start; es: its homes that are not what they were;
# us: the users of each name; os: the homes that name hidden functions of others
def Turn(-R: Data, -O: Data) -> Data:
  Tu.Turn<R, O>

def Turn.runtime(-R: Data, -O: Data, t: Turn(R, O)) -> R:
  Tu.Turn.runtime(R, O, t)

def Turn.edits(-R: Data, -O: Data, t: Turn(R, O)) -> List<&2, Be.Edit<O>>:
  Tu.Turn.edits(R, O, t)

def Turn.users(-R: Data, -O: Data, t: Turn(R, O)) -> Users():
  Tu.Turn.users(R, O, t)

# the homes that name hidden functions of others, after this turn
def Turn.odd(t: Turn(Ob.Obj, Ob.Obj)) -> List<&2, Nt.Home>:
  match t:
    case Tu.Turn{_, es, _, os}:
      En.Edits.odd(es, os)

# the last turn first
def Turns(-R: Data, -O: Data) -> Data:
  Tu.Turns(R, O)

# the program after the turns
def Turns.linked(ts: Turns(Ob.Obj, Ob.Obj)) -> Lk.Linked:
  match ts:
    case Nil{}:
      Lk.Linked.empty()
    case Con{+t, rest}:
      Lk.Step.linked(Lk.Linked.step(Turns.linked(rest), Turn.runtime(Ob.Obj, Ob.Obj, t), Turn.edits(Ob.Obj, Ob.Obj, t)))

# its homes with their objects, in their order
def Turns.homes(-R: Data, -O: Data, ts: Turns(R, O)) -> G.Reg(O):
  Tu.Turns.homes(R, O, ts)

# the turn t after the turns ts
def Turn.step(+t: Turn(Ob.Obj, Ob.Obj), ts: Turns(Ob.Obj, Ob.Obj)) -> Lk.Step:
  Lk.Linked.step(Turns.linked(ts), Turn.runtime(Ob.Obj, Ob.Obj, t), Turn.edits(Ob.Obj, Ob.Obj, t))

def Step.patches(+s: Lk.Step, us: Users(), os: List<&2, Nt.Home>) -> List<&2, Lk.Patch>:
  Lk.Step.patches(s, En.Step.homes(s, us, os))

# what the host gets
def Turn.patches(+t: Turn(Ob.Obj, Ob.Obj), ts: Turns(Ob.Obj, Ob.Obj)) -> List<&2, Lk.Patch>:
  +s = Turn.step(t, ts)
  Lk.Step.patches(s, En.Step.homes(s, Turn.users(Ob.Obj, Ob.Obj, t), Turn.odd(t)))

# the pieces of the host after the turns, when it had ps
def Turns.pieces(ts: Turns(Ob.Obj, Ob.Obj), ps: List<&2, Lk.Piece>) -> List<&2, Lk.Piece>:
  match ts:
    case Nil{}:
      ps
    case Con{t, +rest}:
      Sp.Host.patches(Turn.patches(t, rest), Turns.pieces(rest, ps))

# Turns that are right
# --------------------

# each home names no hidden function of another one, or it is among os
def Odd(g: G.Reg(Ob.Obj), +os: List<&2, Nt.Home>) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{+h, o}, rest}:
      K.P2({Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h)) == True{} : Bool}, Odd(rest, os))

# what the choice of the homes that go out rests on. The first turn sends all of them
def Chosen(+t: Turn(Ob.Obj, Ob.Obj), +ts: Turns(Ob.Obj, Ob.Obj)) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+u, +rest}:
      K.P2(Tt.Used(~Ob.Obj, ~Bui.Obj.homes, Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, rest}}), Turn.users(Ob.Obj, Ob.Obj, t)), Odd(Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, rest}}), Turn.odd(t)))

# each edit has the object that its home had, each program fits into a module, and the
# users are right
def Right(ts: Turns(Ob.Obj, Ob.Obj)) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +rest}:
      K.P2(Tu.Fair(Ob.Obj, Turn.edits(Ob.Obj, Ob.Obj, t), Turns.homes(Ob.Obj, Ob.Obj, rest)), K.P2({Lk.Linked.fits(Turns.linked(Con{t, rest})) == True{} : Bool}, K.P2(Chosen(t, rest), Right(rest))))

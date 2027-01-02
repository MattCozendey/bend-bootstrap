# The engine: its turns with the linker
# =====================================
#
# A turn is what one compile asks of the linker, and what the host gets then. The turns of an
# engine since its last program from nothing say all of its program: Turns.linked, with the
# homes Turns.homes, and of the pieces that the host has: Turns.pieces.

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Compiler/Wasm/Link/numbers.bend as Nb
import ../../../Compiler/Wasm/Link/proofs/num_reg.bend as G
import ../../../Compiler/Wasm/Link/proofs/num_edit.bend as E
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../spec.bend as Sp
import ../../../Shared/shared.bend as Sd

def Users() -> Data:
  Nm.Trie<List<&2, List<&2, Word(8n)>>>

# rt: the runtime of the program, with its start; es: its homes that are not what they were;
# us: the users of each name; os: the homes that name hidden functions of others
type Turn is Data:
  Turn{rt: Ob.Obj, es: List<&2, Lk.Edit>, us: Users(), os: List<&2, Nt.Home>}

def Turn.runtime(t: Turn) -> Ob.Obj:
  match t:
    case Turn{rt, _, _, _}:
      rt

def Turn.edits(t: Turn) -> List<&2, Lk.Edit>:
  match t:
    case Turn{_, es, _, _}:
      es

def Turn.users(t: Turn) -> Users():
  match t:
    case Turn{_, _, us, _}:
      us

def Turn.odd(t: Turn) -> List<&2, Nt.Home>:
  match t:
    case Turn{_, _, _, os}:
      os

# the last turn first
def Turns() -> Data:
  List<&2, Turn>

# the program after the turns
def Turns.linked(ts: Turns()) -> Lk.Linked:
  match ts:
    case Nil{}:
      Lk.Linked.empty()
    case Con{+t, rest}:
      Lk.Step.linked(Lk.Linked.step(Turns.linked(rest), Turn.runtime(t), Turn.edits(t)))

def edited.linked(ts: Turns(), +t: Turn) -> Lk.Linked:
  Lk.Linked.edited(Turns.linked(ts), Turn.runtime(t), Turn.edits(t))


def step.linked(ts: Turns(), +t: Turn) -> Lk.Step:
  Lk.Linked.step(Turns.linked(ts), Turn.runtime(t), Turn.edits(t))


# its homes with their objects, in their order
def Turns.homes(ts: Turns()) -> G.Reg():
  match ts:
    case Nil{}:
      ts
    case Con{t, rest}:
      G.Reg.edits(Turn.edits(t), Turns.homes(rest))

# the turn t after the turns ts
def Turn.step(+t: Turn, ts: Turns()) -> Lk.Step:
  step.linked(ts, t)

# what the host gets
def Turn.patches(+t: Turn, ts: Turns()) -> List<&2, Lk.Patch>:
  +s = Turn.step(t, ts)
  Lk.Step.patches(s, En.Step.homes(s, Turn.users(t), Turn.odd(t)))

# the pieces of the host after the turns, when it had ps
def Turns.pieces(ts: Turns(), ps: List<&2, Lk.Piece>) -> List<&2, Lk.Piece>:
  match ts:
    case Nil{}:
      ps
    case Con{t, +rest}:
      Sp.Host.patches(Turn.patches(t, rest), Turns.pieces(rest, ps))

# Turns that are right
# --------------------

# the name k is among the users of each of hs
def Uses(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +us: Users()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{i, rest}:
      K.P2(K.Yes(Sd.Names.has(En.Home.users(i, us), k)), Uses(rest, k, us))

# each home is among the users of the homes that its object names
def Used(g: G.Reg(), +us: Users()) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, o}, rest}:
      K.P2(Uses(Ob.Obj.homes(o, Nil{}), En.Home.name(h), us), Used(rest, us))

# each home names no hidden function of another one, or it is among os
def Odd(g: G.Reg(), +os: List<&2, Nt.Home>) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Nb.Part{+h, o}, rest}:
      K.P2(K.Yes(Bool.or(Lk.Home.keeps(h, o), En.Homes.are_in(os, h))), Odd(rest, os))

# what the choice of the homes that go out rests on. The first turn sends all of them
def Chosen(+t: Turn, +ts: Turns()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+u, +rest}:
      K.P2(Used(Turns.homes(Con{t, ts}), Turn.users(t)), Odd(Turns.homes(Con{t, ts}), Turn.odd(t)))

# each edit has the object that its home had, each program fits into a module, and the
# users are right
def Right(ts: Turns()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +rest}:
      K.P2(E.Fair(Turn.edits(t), Turns.homes(rest)), K.P2(K.Yes(Lk.Linked.fits(Turns.linked(ts))), K.P2(Chosen(t, rest), Right(rest))))

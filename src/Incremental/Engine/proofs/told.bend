# The engine: what its turns say to the linker
# ============================================
#
# A turn hands on what the one before gave: its program, and the homes to look at again. It
# also gives the users of each name. Here the turns of an engine are put together with the
# linker of a target (Targets/shared/proofs/turns.bend).

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as En
import ../core.bend as Co
import ../../../Targets/shared/backend.bend as Be
import ../../../Targets/shared/parts.bend as Pt
import ../../../Targets/shared/proofs/registry.bend as G
import ../../../Targets/shared/proofs/turns.bend as Tu

# The linker
# ----------
#
# rt: the runtime that the engine was opened with

# what the linker makes of the turn t after the turns us
def Out(t: Tu.Turn<Ob.Obj, Ob.Obj>, us: Tu.Turns(Ob.Obj, Ob.Obj), rt: Ob.Obj) -> Be.LinkOut<Lk.Linked, Lk.Patch>:
  Tu.Turns.out(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~En.Link.none, ~En.Link.step, t, us, rt)

def Linked(ts: Tu.Turns(Ob.Obj, Ob.Obj), rt: Ob.Obj) -> Lk.Linked:
  Tu.Turns.linked(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~En.Link.none, ~En.Link.step, ts, rt)

def Asked(+t: Tu.Turn<Ob.Obj, Ob.Obj>, us: Tu.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj) -> Data:
  Tu.Asked(~Ob.Obj, ~Ob.Obj, ~Ob.Obj.of, ~Lk.Runtime.with, t, us, rt)

def Right(ts: Tu.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj) -> Data:
  Tu.Right(~Ob.Obj, ~Ob.Obj, ~Lk.Linked, ~Lk.Patch, ~Ob.Obj.of, ~Lk.Runtime.with, ~En.Link.none, ~En.Link.step, ts, rt)

# the homes that the turns us ask to look at again
def Odd(us: Tu.Turns(Ob.Obj, Ob.Obj), rt: Ob.Obj) -> List<&2, Nt.Home>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Tu.Out.odd(Lk.Linked, Lk.Patch, Out(u, rest, rt))

# Users
# -----

# the name k is among the users of each of hs
def Uses(hs: List<&2, Nt.Home>, +k: List<&2, Word(8n)>, +us: Tu.Users()) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{i, rest}:
      K.P2({Co.Names.has(Co.Home.users(i, us), k) == True{} : Bool}, Uses(rest, k, us))

# each home is among the users of the homes that its object names
def Used(g: G.Reg(Ob.Obj), +us: Tu.Users()) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2(Uses(Bui.Obj.homes(o), Be.Home.name(h), us), Used(rest, us))

# the users that the turn t gives. The first turn needs none
def Known(+t: Tu.Turn<Ob.Obj, Ob.Obj>, us: Tu.Turns(Ob.Obj, Ob.Obj)) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Used(Tu.Turns.homes(Ob.Obj, Ob.Obj, Con{t, Con{u, rest}}), Tu.Turn.users(Ob.Obj, Ob.Obj, t))

# each turn hands on what the one before asked for, and knows the users
def Told(ts: Tu.Turns(Ob.Obj, Ob.Obj), +rt: Ob.Obj) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +us}:
      K.P2({Tu.Turn.odd(Ob.Obj, Ob.Obj, t) == Odd(us, rt) : List<&2, Nt.Home>}, K.P2(Known(t, us), Told(us, rt)))

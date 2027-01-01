# The engine: what its turns say to the linker
# ============================================
#
# A turn hands on what the one before gave: its program, and the homes to look at again. It
# also gives the users of each name. Here the turns of an engine are put together with the
# linker of a target (Targets/shared/proofs/turns.bend).

import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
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
def Out(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, t: Tu.Turn<R, O>, us: Tu.Turns(R, O), rt: R) -> Be.LinkOut<L, P>:
  Tu.Turns.out(~R, ~O, ~L, ~P, ~emp, ~lnk, t, us, rt)

def Linked(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ts: Tu.Turns(R, O), rt: R) -> L:
  Tu.Turns.linked(~R, ~O, ~L, ~P, ~emp, ~lnk, ts, rt)

def Asked(~R: Data, ~O: Data, ~mk: List<&2, Nt.Fun> -> O, ~str: R -> List<&2, Nt.Fun> -> R, +t: Tu.Turn<R, O>, us: Tu.Turns(R, O), +rt: R) -> Data:
  Tu.Asked(~R, ~O, ~mk, ~str, t, us, rt)

def Right(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~mk: List<&2, Nt.Fun> -> O, ~str: R -> List<&2, Nt.Fun> -> R, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ts: Tu.Turns(R, O), +rt: R) -> Data:
  Tu.Right(~R, ~O, ~L, ~P, ~mk, ~str, ~emp, ~lnk, ts, rt)

# the homes that the turns us ask to look at again
def Odd(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, us: Tu.Turns(R, O), rt: R) -> List<&2, Nt.Home>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Tu.Out.odd(L, P, Out(~R, ~O, ~L, ~P, ~emp, ~lnk, u, rest, rt))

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
def Used(~O: Data, ~hom: O -> List<&2, Nt.Home>, g: G.Reg(O), +us: Tu.Users()) -> Data:
  match g:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2(Uses(hom(o), Be.Home.name(h), us), Used(~O, ~hom, rest, us))

# the users that the turn t gives. The first turn needs none
def Known(~R: Data, ~O: Data, ~hom: O -> List<&2, Nt.Home>, +t: Tu.Turn<R, O>, us: Tu.Turns(R, O)) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{u, rest}:
      Used(~O, ~hom, Tu.Turns.homes(R, O, Con{t, Con{u, rest}}), Tu.Turn.users(R, O, t))

# each turn hands on what the one before asked for, and knows the users
def Told(~R: Data, ~O: Data, ~L: Data, ~P: Data, ~hom: O -> List<&2, Nt.Home>, ~emp: R -> L, ~lnk: L -> R -> List<&2, Be.Edit<O>> -> Nm.Trie<List<&2, List<&2, Word(8n)>>> -> List<&2, Nt.Home> -> Be.LinkOut<L, P>, ts: Tu.Turns(R, O), +rt: R) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +us}:
      K.P2({Tu.Turn.odd(R, O, t) == Odd(~R, ~O, ~L, ~P, ~emp, ~lnk, us, rt) : List<&2, Nt.Home>}, K.P2(Known(~R, ~O, ~hom, t, us), Told(~R, ~O, ~L, ~P, ~hom, ~emp, ~lnk, us, rt)))

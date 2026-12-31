# The low language, with new answers of the host in each step
# ===========================================================
#
# Cell of state.bend has all answers of the host to its requests for pages from the start on. A SPIR-V module asks the host only for the
# pages that it does not have yet, so what the host says to it is not known at the start. Paged is Cell with one more freedom: each step
# gets its own answers, and the slot of the machine names them (Answers). LEMMA named: each list of answers has a slot.

import Base
import ../../target.bend as T
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../Pair/Model/host.bend as H
import ./state.bend as St

# The answers of a slot
# ---------------------

def next(xs: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      [False{}]
    case Con{False{}, rest}:
      Con{True{}, rest}
    case Con{True{}, rest}:
      Con{False{}, next(rest)}

def Answers(k: Nat) -> List<&2, Bool>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      next(Answers(p))

def twice(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      2n+twice(p)

def slot(xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{False{}, rest}:
      1n+twice(slot(rest))
    case Con{True{}, rest}:
      2n+twice(slot(rest))

def odd(n: Nat) -> {Answers(1n+twice(n)) == Con{False{}, Answers(n)} : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, xs => next(next(xs)), Answers(1n+twice(p)), Con{False{}, Answers(p)}, odd(p))

# LEMMA
def named(xs: List<&2, Bool>) -> {Answers(slot(xs)) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{False{}, +rest}:
      Equal.trans(List<&2, Bool>, Answers(1n+twice(slot(rest))), Con{False{}, Answers(slot(rest))}, Con{False{}, rest}, odd(slot(rest)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, Answers(slot(rest)), rest, named(rest)))
    case Con{True{}, +rest}:
      Equal.trans(List<&2, Bool>, Answers(2n+twice(slot(rest))), Con{True{}, Answers(slot(rest))}, Con{True{}, rest},
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => next(l), Answers(1n+twice(slot(rest))), Con{False{}, Answers(slot(rest))}, odd(slot(rest))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{True{}, l}, Answers(slot(rest)), rest, named(rest)))

# The machine
# -----------

def State.with(s: Nt.State, oks: List<&2, Bool>) -> Nt.State:
  match s:
    case Nt.State{m, gs, pages, max, _}:
      Nt.State{m, gs, pages, max, oks}

def Cell.with(x: St.Cell, oks: List<&2, Bool>) -> St.Cell:
  match x:
    case St.Cell{p, s}:
      St.Cell{p, State.with(s, oks)}

def Live.slot(live: H.Live) -> Nat:
  match live:
    case H.Live{k, _, _}:
      k

# one step of state.bend with the answers of the slot
def drive(+live: H.Live, mapped: Bool, f: Nat, x: St.Cell, bs: T.Bytes()) -> Maybe<&2, H.Pulse<St.Cell>>:
  St.Cell.drive(live, mapped, f, Cell.with(x, Answers(Live.slot(live))), bs)

# n bytes from the address a on, when the memory has all of them. Cell.read also gives no bytes at an address past the end of the memory, where a host fails
def look(x: St.Cell, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case St.Cell{_, Nt.State{+m, _, +pages, _, _}}:
      Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, n)), Nat.mul(pages, Nt.Page.words())), Nt.Mem.bytes(n, a, 0n, m, pages))

# lanes: the watched frames that get entries
# ==========================================
#
# The list of a lane has the frames of its own work, of its entries, and then those that it noted and that wait for an entry. Here is the last part of the list, with the places of its words, before and after the records are written.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_shows_task.bend as Ta

def Frs() -> Data:
  List<&2, S.Frames()>

def Len(+es: Ta.Entries()) -> Nat:
  List.length(&2, S.Entry, es)

def skip(es: Ta.Entries(), +ys: Frs(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(S.Watched.entries(es, ys), m, y, shown, a, w, n)) -> N.Watched.at(ys, m, y, shown, Nat.add(Len(es), a), w, n):
  match es h:
    case Nil{} _:
      h
    case Con{_, +rest} Tuple{_, t}:
      %K.add.succ(Len(rest), a) : N.Watched.at(ys, m, y, shown, _, w, n)
      skip(rest, ys, m, y, shown, 1n+a, w, n, t)

# LAW
def tail(own: Maybe<&2, S.Own>, b: Bool, +es: Ta.Entries(), +ys: Frs(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(S.Watched.own(own, b, S.Watched.entries(es, ys)), m, y, shown, a, w, n)) -> N.Watched.at(ys, m, y, shown, Nat.add(Nat.add(S.Own.count(own), Len(es)), a), w, n):
  match own b h:
    case None{} _ _:
      skip(es, ys, m, y, shown, a, w, n, h)
    case Some{S.Own{_, S.Offer{_, _}, _}} True{} Tuple{_, t}:
      %K.add.succ(Len(es), a) : N.Watched.at(ys, m, y, shown, _, w, n)
      skip(es, ys, m, y, shown, 1n+a, w, n, t)
    case Some{S.Own{_, S.Offer{_, _}, _}} False{} Tuple{_, t}:
      %K.add.succ(Len(es), a) : N.Watched.at(ys, m, y, shown, _, w, n)
      skip(es, ys, m, y, shown, 1n+a, w, n, t)

# how many words the list has
def entries.len(es: Ta.Entries(), +ys: Frs()) -> {List.length(&2, S.Frames(), S.Watched.entries(es, ys)) == Nat.add(Len(es), List.length(&2, S.Frames(), ys)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.entries(rest, ys)), Nat.add(Len(rest), List.length(&2, S.Frames(), ys)), entries.len(rest, ys))

def own.len(own: Maybe<&2, S.Own>, b: Bool, +es: Ta.Entries(), +ys: Frs()) -> {List.length(&2, S.Frames(), S.Watched.own(own, b, S.Watched.entries(es, ys))) == Nat.add(Nat.add(S.Own.count(own), Len(es)), List.length(&2, S.Frames(), ys)) : Nat}:
  match own b:
    case None{} _:
      entries.len(es, ys)
    case Some{S.Own{_, S.Offer{_, _}, _}} True{}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.entries(es, ys)), Nat.add(Len(es), List.length(&2, S.Frames(), ys)), entries.len(es, ys))
    case Some{S.Own{_, S.Offer{_, _}, _}} False{}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.entries(es, ys)), Nat.add(Len(es), List.length(&2, S.Frames(), ys)), entries.len(es, ys))

def noted.len(xs: Ta.Noteds()) -> {List.length(&2, S.Frames(), S.Watched.noted(xs)) == List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Frames(), S.Watched.noted(rest)), List.length(&2, S.Noted, rest), noted.len(rest))

# The clauses of the task that are of the memory
# ----------------------------------------------

def room.of(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Ta.Entries(), +xs: Ta.Noteds(), +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Task.words(own, c, w, es, xs, Nil{}, v, two, S.Cells{m, shown, notes, ss}, s)) -> N.Room.now(m, s, N.Task.count(own, es, xs)):
  (_, (_, (_, (_, (_, (r, _)))))) = h
  r

def watched.of(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +es: Ta.Entries(), +xs: Ta.Noteds(), +v: Mm.Buffers, +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Task.words(own, c, w, es, xs, Nil{}, v, two, S.Cells{m, shown, notes, ss}, s)) ->
  N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))):
  (_, (_, (_, (_, (_, (_, l)))))) = h
  l

# a lane watches 24 frames at the most
def few.of(+m: H.Mem(), +s: S.Space, +n: Nat, h: N.Room.now(m, s, n)) -> Gc.Le(n, 24n):
  (_, (_, (_, (_, f)))) = h
  f

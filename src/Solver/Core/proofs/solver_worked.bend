import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_grow.bend as G
import ./solver_work.bend as W

# The work with the core that stays
# =================================
#
# What the work gives is true, the world only grows, and the core that stays still has the book. The core is linear,
# so the three come from one look at the work.

type Went<-i: D.Instance, -t: V.Tried, -r: V.Worked & V.Stay> is Type:
  Went{
    ok: W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, r)), grows: G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, r))>,
    stays: Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, r), Sp.Stay.book(i))}

# The same for any use G of the work: k gets the work with its facts. The work takes st once
def all_by(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +fits: Bool, st: V.Stay,
  h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Ok(st, Sp.Stay.book(i)),
  hf: {fits == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>},
  -G: V.Worked & V.Stay -> Type,
  k: @y: V.Worked & V.Stay -> W.Worked.Ok(i, Pair.fst(V.Worked, V.Stay, y)) -> G.Grows<t, G.Worked.t(Pair.fst(V.Worked, V.Stay, y))> -> Sp.Stay.Ok(Pair.snd(V.Worked, V.Stay, y), Sp.Stay.book(i)) -> G(y)) ->
  G(V.Work.all(n, t, i, names, over, qs, again, fits, st)):
  ?TODO

def all(n: Nat, +t: V.Tried, +i: D.Instance, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +qs: List<&2, D.Question>, +again: Bool, +fits: Bool, st: V.Stay,
  h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Ok(st, Sp.Stay.book(i)),
  hf: {fits == V.Instance.fits(i, Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))) : Bool},
  ew: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}) ->
  Went<i, t, V.Work.all(n, t, i, names, over, qs, again, fits, st)>:
  all_by(n, t, i, names, over, qs, again, fits, st, h, hs, hf, ew, y => Went<i, t, y>, y => ok => g => s => Went{ok, g, s})

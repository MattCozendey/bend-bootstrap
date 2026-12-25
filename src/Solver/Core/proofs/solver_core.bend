import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_grow.bend as G
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_work.bend as W
import ./top_nums.bend as Tn
import ../../../Compiler/Link/proofs/num_nat.bend as Nn

# The runs of the core for the questions of a page
# ================================================

def Bad(+i: S.Instance) -> List<&2, Sl.Hint>:
  V.Hints.bad(Old.Instance.book(i), Sp.Names.marked(i))

def Whole(+i: S.Instance) -> Bool:
  V.Names.marked(Sl.Instance.open(i), Sp.Names.marked(i))

def less(+a: U32, +fuel: U32) -> {U32.is_le(U32.min(a, fuel), fuel) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(U32.min(a, fuel), fuel), Nat.is_le(U32.to_nat(U32.min(a, fuel)), U32.to_nat(fuel)), True{}, Nn.le.to(U32.min(a, fuel), fuel), Tn.min_le(a, fuel))

def At(+i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Bad(i), Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns}

def paid(y: V.Worked, +i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)),
  us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), +ok: W.Worked.Ok(i, y), ex: {V.Tried.x(G.Worked.t(y)) == V.Tried.x(t) : Sh.Shelf}, ew: {V.Tried.world(G.Worked.t(y)) == V.Tried.world(t) : List<&2, Bk.Term>}, g: S.Question -> G.Grows<t, G.Worked.t(y)>) ->
  Rw.Went<i, At(i, t, more, turns), fuel, P.Paid.c(V.Paid.of(y, i, Sp.Names.marked(i), Bad(i), Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, fuel)), P.Paid.fuel(V.Paid.of(y, i, Sp.Names.marked(i), Bad(i), Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), more, turns, fuel))>:
  match y:
    case V.Worked{+n, +u}:
      Rw.Went{
        Sp.Compiled.Of{{==}, {==}, {==}, Equal.trans(List<&2, Bk.Term>, V.Tried.world(u), V.Tried.world(t), V.World.given(Sl.Instance.open(i), Old.Instance.book(i)), ew, eg), {==},
          (%ex : {V.Open.over(Sl.Instance.open(i), _) == V.Open.over(Sl.Instance.open(i), V.Tried.x(u)) : Nm.Trie<Bool>}; {==}), ok, ts, us},
        less(U32.from_nat(n), fuel),
        +q => +room => +room2 => G.ask_more(V.Question.ask(q, Sp.Names.marked(i)), t, u, i, Whole(i), more, turns, room, room2, tt, ok, g(q))}

def world_is(-t: V.Tried, -u: V.Tried, g: G.Grows<t, u>) -> {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}:
  match g:
    case G.Grows{w, _, _, _, _}:
      w

def shelf_is(-t: V.Tried, -u: V.Tried, g: G.Grows<t, u>) -> {V.Tried.x(u) == V.Tried.x(t) : Sh.Shelf}:
  match g:
    case G.Grows{_, x, _, _, _}:
      x

def work_at(+i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u))) ->
  Rw.Went<i, At(i, t, more, turns), fuel, P.Paid.c(V.Compiled.work(At(i, t, more, turns), fuel, qs, again)), P.Paid.fuel(V.Compiled.work(At(i, t, more, turns), fuel, qs, again))>:
  +names = Sp.Names.marked(i)
  +over = V.Open.over(Sl.Instance.open(i), V.Tried.x(t))
  +n = U32.to_nat(fuel)
  +y = V.Work.all(n, t, i, names, over, qs, again)
  paid(y, i, t, more, turns, fuel, eg, tt, ts, us, W.all(n, t, i, names, over, qs, again, tt), shelf_is(t, G.Worked.t(y), G.all(n, t, i, names, over, qs, again, tt)),
    world_is(t, G.Worked.t(y), G.all(n, t, i, names, over, qs, again, tt)), q => G.all(n, t, i, names, over, qs, again, tt))

def Goal(+i: S.Instance, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, +c: V.Compiled) -> Type:
  Rw.Went<i, c, fuel, P.Paid.c(V.Compiled.work(c, fuel, qs, again)), P.Paid.fuel(V.Compiled.work(c, fuel, qs, again))>

# the core works for the questions of a page
def core_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +qs: List<&2, S.Question>, +again: Bool) -> Goal(i, fuel, qs, again, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      +m = Sp.Names.marked(i)
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, fuel, qs, again, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Old.Instance.book(i), names), eb) : Goal(i, fuel, qs, again, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, fuel, qs, again, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, fuel, qs, again, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, m, en) : Goal(i, fuel, qs, again, V.Compiled{i, _, V.Hints.bad(Old.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
      work_at(i, t, more, turns, fuel, qs, again, eg, tt, ts, us)

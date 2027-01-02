import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_grow.bend as G
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_work.bend as W
import ./solver_worked.bend as Wd
import ./top_nums.bend as Tn
import ../../../Shared/proofs/nat.bend as Nn
import ./terms.bend as Te

# The runs of the core for the questions of a page
# ================================================

def Bad(+i: S.Instance) -> List<&2, Sl.Hint>:
  V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i))

def get.open(t: V.Tried, +i: S.Instance, ks: List<&2, List<&2, Word(8n)>>) -> V.Glance:
  V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Bad(i), ks)


def Whole(+i: S.Instance) -> Bool:
  V.Names.marked(Sl.Instance.open(i), Sp.Names.marked(i))

def At(+i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Bad(i), Whole(i), Te.over.open(i, t), t, more, turns}

# What the work of the core from c is linear in the core that stays st, so a lemma of it gives its value y with what is
# known of y: the compiled instance after it, and the core that stays after it
def Core.By(+i: S.Instance, +c: V.Compiled, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay) -> Type:
  @-G: (V.Paid & V.Stay -> Type) -> (@y: V.Paid & V.Stay -> Rw.Went<i, c, fuel, P.c.of2(y), P.fuel.of2(y)> -> Sp.Stay.Part<Pair.snd(V.Paid, V.Stay, y), i> -> G(y)) ->
    G(V.Compiled.work(c, fuel, qs, again, st))

def Fits(+i: S.Instance) -> Unit -> Bool:
  u => V.Instance.fits(i, Sp.Names.marked(i), Bad(i))

# the part of the core that stays, and that it fits, once more
def with_fits(-st: V.Stay, -i: S.Instance, h: Sp.Stay.Part<st, i>, -R: Type, k: Sp.Stay.Part<st, i> -> Sp.Stay.Fits(i, st) -> R) -> R:
  match h:
    case Sp.Stay.Part{_, _, _, +f}:
      k(h, f)

# the work of n units, with the core that stays (./solver_worked.bend)
def all_st(n: Nat, +t: V.Tried, +i: S.Instance, +over: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, h: Sp.Tried.Ok(i, t), hs: Sp.Stay.Part<st, i>,
  ew: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}) ->
  @-G: (V.Worked & V.Stay -> Type) -> (@y: V.Worked & V.Stay -> W.ok.of2(i, y) -> G.Grows<t, G.t.of2(y)> -> Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i> -> G(y)) ->
    G(V.Work.all(n, t, i, Sp.Names.marked(i), over, qs, again, Fits(i), st)):
  G => k => with_fits(st, i, hs, G(V.Work.all(n, t, i, Sp.Names.marked(i), over, qs, again, Fits(i), st)), hs2 => sf => Wd.all_by(n, t, i, Sp.Names.marked(i), over, qs, again, Fits(i), st, h, hs2, sf, {==}, ew, G, k))

def paid(y: V.Worked & V.Stay, +i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +eg: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t), ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)),
  us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), ok: W.ok.of2(i, y), g: G.Grows<t, G.t.of2(y)>, hs: Sp.Stay.Part<Pair.snd(V.Worked, V.Stay, y), i>, -R: V.Paid & V.Stay -> Type,
  k: @y: V.Paid & V.Stay -> Rw.Went<i, At(i, t, more, turns), fuel, P.c.of2(y), P.fuel.of2(y)> -> Sp.Stay.Part<Pair.snd(V.Paid, V.Stay, y), i> -> R(y)) ->
  R(V.Paid.of(y, i, Sp.Names.marked(i), Bad(i), Whole(i), Te.over.open(i, t), more, turns, fuel)):
  match y ok g:
    case Tuple{V.Worked{+n, +u}, st} +ok G.Grows{+ew, +ex, _, _, _, _}:
      k(Tuple{V.Paid{V.Compiled{i, Sp.Names.marked(i), Bad(i), Whole(i), Te.over.open(i, t), u, more, turns}, U32.min(U32.from_nat(n), fuel)}, st},
        Rw.Went{
          Sp.Compiled.Of{{==}, {==}, {==}, (%eg : {V.Tried.world(u) == _ : List<&2, Bk.Term>}; ew), {==},
            (%ex : {V.Open.over(Sl.Instance.open(i), _) == Te.over.open(i, u) : Nm.Trie<Bool>}; {==}), ok, ts, us},
          (%Tn.min_le(U32.from_nat(n), fuel) : {U32.is_le(U32.min(U32.from_nat(n), fuel), fuel) == _ : Bool}; Nn.le.to(U32.min(U32.from_nat(n), fuel), fuel)),
          q => room => room2 => G.ask_more(V.Question.ask(q, Sp.Names.marked(i)), t, u, i, Whole(i), more, turns, room, room2, tt, ok, g)},
        hs)

def Goal(+i: S.Instance, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, +c: V.Compiled) -> Type:
  Core.By(i, c, fuel, qs, again, st)

# the core works for the questions of a page
def core_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, st: V.Stay, hs: Sp.Stay.Part<st, i>) -> Goal(i, fuel, qs, again, st, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, +eg, ew, eo, +tt, ts, us}:
      +m = Sp.Names.marked(i)
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, fuel, qs, again, st, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, Te.bad.book(i, names), eb) : Goal(i, fuel, qs, again, st, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, Te.marked.open(i, names), ew) : Goal(i, fuel, qs, again, st, V.Compiled{i, names, Te.bad.book(i, names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, Te.over.open(i, t), eo) : Goal(i, fuel, qs, again, st, V.Compiled{i, names, Te.bad.book(i, names), Te.marked.open(i, names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, m, en) : Goal(i, fuel, qs, again, st, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), Te.over.open(i, t), t, more, turns})
      +over2 = Te.over.open(i, t)
      R => k => all_st(U32.to_nat(fuel), t, i, over2, qs, again, st, tt, hs, eg, y => R(V.Paid.of(y, i, Sp.Names.marked(i), Bad(i), Whole(i), over2, more, turns, fuel)), y => ok => g => hs2 => paid(y, i, t, more, turns, fuel, eg, tt, ts, us, ok, g, hs2, R, k))

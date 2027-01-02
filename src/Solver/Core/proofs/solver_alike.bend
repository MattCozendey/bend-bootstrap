import Base
import ../ones.bend as Oo
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_say.bend as Y
import ./solver_grow.bend as G
import ./solver_core.bend as Co
import ./solver_look.bend as Lk
import ./solver_bare.bend as Ba
import ./solver_unseen.bend as U
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# What compiled instances say that differ in the looks only
# =========================================================

def Comp(+i: S.Instance, over: Nm.Trie<Bool>, t: V.Tried, more: List<&2, V.Tried>, turns: List<&2, V.Turn>) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), over, t, more, turns}

# c is of the instance, as far as its answers go
type Fit<-i: S.Instance, -c: V.Compiled> is Data:
  Fit{over: Nm.Trie<Bool>, t: V.Tried, more: List<&2, V.Tried>, turns: List<&2, V.Turn>, e: {c == Comp(i, over, t, more, turns) : V.Compiled}, tt: Sp.Tried.Ok(i, t)}

def fit_of(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i)) -> Fit<i, c>:
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, _, ew, _, tt, _, _}:
      -t1 = Comp(i, over, t, more, turns)
      Fit{over, t, more, turns,
        (%Equal.sym(S.Instance, j, i, ei) : {V.Compiled{_, names, bad, whole, over, t, more, turns} == t1 : V.Compiled};
         %Equal.sym(List<&2, Sl.Hint>, bad, Te.bad.book(i, names), eb) : {V.Compiled{i, names, _, whole, over, t, more, turns} == t1 : V.Compiled};
         %Equal.sym(Bool, whole, Te.marked.open(i, names), ew) : {V.Compiled{i, names, Te.bad.book(i, names), _, over, t, more, turns} == t1 : V.Compiled};
         %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : {V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), over, t, more, turns} == t1 : V.Compiled};
         {==}), tt}

# The search leaves the core as it is
# -----------------------------------

def put(c: V.Compiled, more: List<&2, V.Tried>, turns: List<&2, V.Turn>) -> V.Compiled:
  match c:
    case V.Compiled{i, names, bad, whole, over, t, _, _}:
      V.Compiled{i, names, bad, whole, over, t, more, turns}

type Put<-c: V.Compiled> is Data:
  Put{more: List<&2, V.Tried>, turns: List<&2, V.Turn>, e: {put(U.core(c), more, turns) == c : V.Compiled}}

def put_of(c: V.Compiled) -> Put<c>:
  match c:
    case V.Compiled{_, _, _, _, _, _, more, turns}:
      Put{more, turns, {==}}

def fit_kin(+i: S.Instance, -c: V.Compiled, +d: V.Compiled, f: Fit<i, c>, k: U.Kin(c, d)) -> Fit<i, d>:
  {\{Fit: +over => +t => more => turns => e => tt => \{Put: +more2 => +turns2 => e2 => Fit{over, t, more2, turns2, (%e2 : {_ == Comp(i, over, t, more2, turns2) : V.Compiled}; %e : {put(U.core(d), more2, turns2) == put(U.core(_), more2, turns2) : V.Compiled}; %Equal.sym(V.Compiled, U.core(c), U.core(d), k) : {put(U.core(d), more2, turns2) == put(_, more2, turns2) : V.Compiled}; {==}), tt}; \{}}; \{}} : @f2: Fit<i, c> -> @x3: Put<d> -> Fit<i, d>}(f, put_of(d))

def looks_bare(m: Nat, qs: List<&2, S.Question>, +t: V.Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +near: Maybe<&2, List<&2, V.Near>>) -> {Ba.bare(V.Tried.glance(m, qs, t, open, names, bad, near)) == Ba.bare(t) : V.Tried}:
  match m qs:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{+q, rest}:
      +u = V.Ask.glance(V.Question.ask(q, names), t, open, names, bad, near)
      Equal.trans(V.Tried, Ba.bare(V.Tried.glance(m, rest, u, open, names, bad, near)), Ba.bare(u), Ba.bare(t), looks_bare(m, rest, u, open, names, bad, near), {\{V.Ask.goals: +ks => By.bool(Bool.or(Te.all.parts(ks, t), V.Glance.is_for(Te.get.key(ks, t), ks)), seen => {Ba.bare(V.Tried.glance.new(seen, t, open, names, bad, near, ks)) == Ba.bare(t) : V.Tried}, {==}, (+c = V.Nears.part(near, ks, V.Tried.x(t)); {\{True: \{V.Tried: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{False: t2 => {==}; \{}}} : @told2: Bool -> @t3: V.Tried -> {Ba.bare(V.Tried.glance.put(told2, u2 => V.Glance.told(t, open, names, bad, ks, c), t3, ks)) == Ba.bare(t3) : V.Tried}}(V.Fails.told(V.Tried.fails(t), ks, c, open), t))); \{V.Ask.bad: _ => {==}; \{V.Ask.open: _ => _ => {==}; \{}}}} : @a2: V.Ask -> {Ba.bare(V.Ask.glance(a2, t, open, names, bad, near)) == Ba.bare(t) : V.Tried}}(V.Question.ask(q, names)))

def look_if(any: Bool, +m: Nat, +qs: List<&2, S.Question>, +t: V.Tried, +open: List<&2, List<&2, Word(8n)>>, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>) -> {Ba.bare(V.Tried.glance.if(any, m, qs, t, open, names, bad)) == Ba.bare(t) : V.Tried}:
  match any:
    case True{}:
      looks_bare(m, qs, t, open, names, bad, V.Tried.near(m, qs, t, open, names, bad))
    case False{}:
      {==}

def seen_near(c: V.Compiled, +m: Nat, +qs: List<&2, S.Question>) -> U.Near(V.Compiled.glance(c, m, qs), c):
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      Equal.cong(V.Tried, V.Compiled, x => V.Compiled{i, names, bad, whole, over, x, more, turns}, Ba.bare(V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad)), Ba.bare(t),
        look_if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), names, bad))

def ok_of(-i: S.Instance, -t: V.Tried, -u: V.Tried, n: Lk.Next(i, t, u)) -> Sp.Tried.Ok(i, u):
  match n:
    case Sp.And{_, ok}:
      ok

def fit_seen(+i: S.Instance, -c: V.Compiled, +m: Nat, +qs: List<&2, S.Question>, f: Fit<i, c>) -> Fit<i, V.Compiled.glance(c, m, qs)>:
  match f:
    case Fit{+over, +t, +more, +turns, e, tt}:
      +t1 = V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))
      Fit{over, t1, more, turns,
        (%e : {V.Compiled.glance(c, m, qs) == V.Compiled.glance(_, m, qs) : V.Compiled}; {==}),
        ok_of(i, t, t1, Lk.all_if(V.Fails.any(V.Tried.fails(t)), m, qs, i, t, tt))}

# Both say as much
# ----------------

def looks(t: V.Tried, u: V.Tried, +e: {Ba.bare(t) == Ba.bare(u) : V.Tried}) -> Lk.Looks<t, u>:
  match t u:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, _} V.Tried{+w2, +x2, +ps2, +os2, +fs2, +rs2, _}:
      +a : V.Tried = V.Tried{w, x, ps, os, fs, rs, Nm.Trie.empty{}}
      +b : V.Tried = V.Tried{w2, x2, ps2, os2, fs2, rs2, Nm.Trie.empty{}}
      +h : {b == a : V.Tried} = Equal.sym(V.Tried, a, b, e)
      Lk.Looks{Equal.cong(V.Tried, List<&2, Bk.Term>, t => V.Tried.world(t), b, a, h), (%h : {V.Tried.x(b) == V.Tried.x(_) : Sh.Shelf}; {==}),
        Equal.cong(V.Tried, List<&2, V.Part>, t => V.Tried.parts(t), b, a, h), Equal.cong(V.Tried, List<&2, V.Failed>, t => V.Tried.fails(t), b, a, h),
        Equal.cong(V.Tried, Nm.Trie<Oo.One>, t => V.Tried.ones(t), b, a, h)}

def Compiled.t(c: V.Compiled) -> V.Tried:
  match c:
    case V.Compiled{_, _, _, _, _, t, _, _}:
      t

def Compiled.more(c: V.Compiled) -> List<&2, V.Tried>:
  match c:
    case V.Compiled{_, _, _, _, _, _, more, _}:
      more

def Compiled.turns(c: V.Compiled) -> List<&2, V.Turn>:
  match c:
    case V.Compiled{_, _, _, _, _, _, _, turns}:
      turns

# what the runs of the core add takes nothing away
def grown_say(+i: S.Instance, -over: Nm.Trie<Bool>, -over2: Nm.Trie<Bool>, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, tt: Sp.Tried.Ok(i, t), uu: Sp.Tried.Ok(i, u), g: G.Grows<t, u>, +q: S.Question, +room: Bool, +room2: Bool) ->
  Y.More<V.Say.of(Comp(i, over, t, more, turns), q, room), V.Say.of(Comp(i, over2, u, more, turns), q, room2)>:
  G.ask_more(V.Question.ask(q, Sp.Names.marked(i)), t, u, i, Co.Whole(i), more, turns, room, room2, tt, uu, g)

def fits_say(+i: S.Instance, -c: V.Compiled, -d: V.Compiled, f: Fit<i, c>, g: Fit<i, d>, n: U.Near(c, d), +q: S.Question, +room: Bool, +room2: Bool) -> Y.More<V.Say.of(c, q, room), V.Say.of(d, q, room2)>:
  match f g:
    case Fit{+over, +t, +more, +turns, +e, tt} Fit{+over2, +u, +more2, +turns2, +e2, uu}:
      -t2 = Comp(i, over2, u, more2, turns2)
      -t1 = Comp(i, over, t, more, turns)
      -t3 = V.Say.of(t1, q, room)
      %Equal.sym(V.Compiled, c, t1, e) : Y.More<V.Say.of(_, q, room), V.Say.of(d, q, room2)>
      %Equal.sym(V.Compiled, d, t2, e2) : Y.More<t3, V.Say.of(_, q, room2)>
      +h : U.Near(t1, t2) = (%e : U.Near(_, t2); %e2 : U.Near(c, _); n)
      %h : Y.More<t3, V.Say.of(Comp(i, over2, u, Compiled.more(_), turns2), q, room2)>
      %h : Y.More<t3, V.Say.of(Comp(i, over2, u, more, Compiled.turns(_)), q, room2)>
      grown_say(i, over, over2, t, u, more, turns, tt, uu, Lk.grows(t, u, looks(t, u, (%h : {Compiled.t(U.bare(t1)) == Compiled.t(_) : V.Tried}; {==}))), q, room, room2)

def near_back(-c: V.Compiled, -d: V.Compiled, n: U.Near(c, d)) -> U.Near(d, c):
  Equal.sym(V.Compiled, U.bare(c), U.bare(d), n)

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as D
import ../proposal.bend as Pr
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../turns.bend as T
import ./solver_core.bend as Co
import ./solver_grow.bend as G
import ../../../solver_contract/proofs/nums.bend as Nums
import ./solver_last.bend as Lt
import ./solver_once.bend as O
import ./solver_rows.bend as Rw
import ./solver_say.bend as Sa
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# A turn that is put back
# =======================
#
# When the turn of a question knows no less than before, no question loses a found or a hint that lasts. A found world can
# take the place of the hints of its question.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Turns() -> Data:
  List<&2, V.Turn>


def Last(hs: Hints()) -> Bool:
  Lt.Last(hs)

# what the turn tells of its question
def Tells(t: V.Turn, rest: Hints()) -> Hints():
  match t:
    case V.Turn{_, _, _, _, _, hints, _, stay, split}:
      V.Best.put(stay, V.Best.put(split, Te.append.of2(hints, rest)))

def no_same(+a: Names(), +b: Names(), +c: Names(), e: {a == b : Names()}, h: K.No(V.Names.same(b, c))) -> K.No(V.Names.same(a, c)):
  %Equal.sym(Names(), a, b, e) : K.No(V.Names.same(_, c))
  h

def turn_hints(t: V.Turn, +more: Turns(), +js: Names(), +rest: Hints()) -> {V.Turns.hints(Con{t, more}, js, rest) == V.Turn.hints.if(Te.same.ks(t, js), u => Tells(t, rest), u => V.Turns.hints(more, js, rest)) : Hints()}:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

# the turns of other names are not touched
def drop_hints(ts: Turns(), +ks: Names(), +js: Names(), +rest: Hints(), +hn: K.No(V.Names.same(ks, js))) -> {V.Turns.hints(T.Turns.drop(ts, ks), js, rest) == V.Turns.hints(ts, js, rest) : Hints()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      +t7 = Te.same.ks(u, js)
      -t6 = Tells(u, rest)
      -t5 = V.Turns.hints(Con{u, more}, js, rest)
      -t3 = V.Turns.hints(more, js, rest)
      +t2 = T.Turns.drop(more, ks)
      -t4 = V.Turns.hints(t2, js, rest)
      -t1 = V.Turn.hints.if(t7, v => t6, v => t3)
      By.bool.of(Te.same.ks(u, ks), b => {V.Turns.hints(T.Turns.drop.if(b, u, t2), js, rest) == t5 : Hints()}, +eb => (%Equal.sym(Hints(), t5, t1, turn_hints(u, more, js, rest)) : {t4 == _ : Hints()}; %By.bool(t7, b2 => @e: K.No(b2) -> {t3 == V.Turn.hints.if(b2, u2 => t6, u2 => t3) : Hints()}, e => K.ff({t3 == t6 : Hints()}, Equal.sym(Bool, True{}, False{}, e)), e => {==})(no_same(T.Turn.ks(u), ks, js, G.same_eq(T.Turn.ks(u), ks, eb), hn)) : {t4 == _ : Hints()}; drop_hints(more, ks, js, rest, hn)), eb => (%Equal.sym(Hints(), t5, t1, turn_hints(u, more, js, rest)) : {V.Turns.hints(Con{u, t2}, js, rest) == _ : Hints()}; %Equal.sym(Hints(), V.Turns.hints(Con{u, t2}, js, rest), V.Turn.hints.if(t7, v => t6, v => t4), turn_hints(u, t2, js, rest)) : {_ == t1 : Hints()}; By.bool(t7, b3 => {V.Turn.hints.if(b3, u3 => t6, u3 => t4) == V.Turn.hints.if(b3, u3 => t6, u3 => t3) : Hints()}, {==}, drop_hints(more, ks, js, rest, hn))))

def put_hints(+ts: Turns(), +t: V.Turn, +js: Names(), +rest: Hints(), big: K.Yes(Te.same.ks(t, js)) -> K.Yes(Last(V.Turns.hints(ts, T.Turn.ks(t), rest))) -> K.Yes(Last(Tells(t, rest))), +h: K.Yes(Last(V.Turns.hints(ts, js, rest)))) -> K.Yes(Last(V.Turns.hints(T.Turns.put(ts, t), js, rest))):
  +t1 = T.Turns.drop(ts, T.Turn.ks(t))
  -t2 = V.Turns.hints(t1, js, rest)
  %Equal.sym(Hints(), V.Turns.hints(Con{t, t1}, js, rest), V.Turn.hints.if(Te.same.ks(t, js), u => Tells(t, rest), u => t2), turn_hints(t, t1, js, rest)) : K.Yes(Last(_))
  By.bool.of(Te.same.ks(t, js), b => @big2: (K.Yes(b) -> K.Yes(Last(V.Turns.hints(ts, T.Turn.ks(t), rest))) -> K.Yes(Last(Tells(t, rest)))) -> K.Yes(Last(V.Turn.hints.if(b, u2 => Tells(t, rest), u2 => t2))), +eb => big2 => big2({==}, (%Equal.sym(Names(), T.Turn.ks(t), js, G.same_eq(T.Turn.ks(t), js, eb)) : K.Yes(Last(V.Turns.hints(ts, _, rest))); h)), eb => big2 => (%Equal.sym(Hints(), t2, V.Turns.hints(ts, js, rest), drop_hints(ts, T.Turn.ks(t), js, rest, eb)) : K.Yes(Last(_)); h))(big)

# The answers
# -----------

def rest_say(g: V.Glance, +i: D.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +more2: List<&2, V.Tried>, +ts: Turns(), +ts2: Turns(), +room: Bool, +room2: Bool, +js: Names(),
  go: @hs: Hints() -> @hs2: Hints() -> (K.Yes(Last(hs)) -> K.Yes(Last(hs2))) -> Sa.More<V.Tried.say(more, js, room, u => V.Say.unknown{hs}), V.Tried.say(more2, js, room2, u => V.Say.unknown{hs2})>,
  hh: @+rest: Hints() -> K.Yes(Last(V.Turns.hints(ts, js, rest))) -> K.Yes(Last(V.Turns.hints(ts2, js, rest)))) ->
  Sa.More<V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, ts, room, js), V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more2, ts2, room2, js)>:
  match g:
    case V.Glance{+ks, +clear, +hints}:
      +ok = G.Ok(i, whole, js)
      G.if_more(clear, clear, room, room2, world, world, u => V.Tried.say(more, js, room, v => V.Say.unknown{G.Hs(ok, i, ts, js, g)}), u => V.Tried.say(more2, js, room2, v => V.Say.unknown{G.Hs(ok, i, ts2, js, g)}),
        y => y, e => go(V.Goals.put(ok, i, V.Turns.hints(ts, js, hints)), V.Goals.put(ok, i, V.Turns.hints(ts2, js, hints)), y => G.goals_more(ok, i, V.Turns.hints(ts, js, hints), V.Turns.hints(ts2, js, hints), z => hh(hints, z), y)))

# what is said when only the turns change, and worlds come after the ones that are there
def ask_turns(a: V.Ask, +i: D.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +more2: List<&2, V.Tried>, +ts: Turns(), +ts2: Turns(), +room: Bool, +room2: Bool,
  h: @+js: Names() -> Sa.More<V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, ts, room, js), V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more2, ts2, room2, js)>) ->
  Sa.More<V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, ts, room), V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more2, ts2, room2)>:
  match a:
    case V.Ask.bad{_}:
      Sa.More{h => h, h => h}
    case V.Ask.open{_, _}:
      Sa.More{h => h, h => h}
    case V.Ask.goals{+js}:
      -t1 = V.Tried.world(t)
      G.if_more(Te.all.parts(js, t), Te.all.parts(js, t), room, room2, t1, t1, u => V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, t1, more, ts, room, js),
        u => V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, t1, more2, ts2, room2, js), y => y, e => h(js))

def get_ks(ts: Turns(), +ks: Names()) -> {T.Turn.ks(T.Turns.get(ts, ks)) == ks : Names()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      By.bool.of(Te.same.ks(u, ks), b => {T.Turn.ks(T.Turns.get.if(b, u, T.Turns.get(more, ks))) == ks : Names()}, eb => G.same_eq(T.Turn.ks(u), ks, eb), eb => get_ks(more, ks))

def get_tells(ts: Turns(), +ks: Names(), +rest: Hints()) -> {V.Turns.hints(ts, ks, rest) == Tells(T.Turns.get(ts, ks), rest) : Hints()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      %Equal.sym(Hints(), V.Turns.hints(ts, ks, rest), V.Turn.hints.if(Te.same.ks(u, ks), v => Tells(u, rest), v => V.Turns.hints(more, ks, rest)), turn_hints(u, more, ks, rest)) : {_ == Tells(T.Turns.get(ts, ks), rest) : Hints()}
      By.bool(Te.same.ks(u, ks), b => {V.Turn.hints.if(b, v2 => Tells(u, rest), v2 => V.Turns.hints(more, ks, rest)) == Tells(T.Turns.get.if(b, u, T.Turns.get(more, ks)), rest) : Hints()}, {==}, get_tells(more, ks, rest))

def TurnsOk(+i: D.Instance, ts: Turns()) -> Data:
  Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u))

def get_ok(ts: Turns(), +ks: Names(), +i: D.Instance, h: TurnsOk(i, ts)) -> Sp.Turn.Ok(i, T.Turns.get(ts, ks)):
  match ts h:
    case Nil{} _:
      Sp.And{{==}, Sp.And{Unit{}, Sp.And{Unit{}, Unit{}}}}
    case Con{+u, +more} Sp.And{a, h}:
      By.bool(Te.same.ks(u, ks), b => Sp.Turn.Ok(i, T.Turns.get.if(b, u, T.Turns.get(more, ks))), a, get_ok(more, ks, i, h))

def drop_ok(ts: Turns(), +ks: Names(), +i: D.Instance, +h: TurnsOk(i, ts)) -> TurnsOk(i, T.Turns.drop(ts, ks)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, +more} Sp.And{a, h}:
      By.bool(Te.same.ks(u, ks), b => TurnsOk(i, T.Turns.drop.if(b, u, T.Turns.drop(more, ks))), drop_ok(more, ks, i, h), Sp.And{a, drop_ok(more, ks, i, h)})

# The turn u becomes t: it is of the same names, and it tells what u told
type Grown<-u: V.Turn, -t: V.Turn> is Type:
  Grown{ks: {T.Turn.ks(t) == T.Turn.ks(u) : Names()}, big: @+rest: Hints() -> K.Yes(Last(Tells(u, rest))) -> K.Yes(Last(Tells(t, rest)))}

def Went(+i: D.Instance, c: V.Compiled, +fuel: U32, c2: V.Compiled, +fuel2: U32) -> Type:
  Rw.Went<i, c, fuel, c2, fuel2>

# The compiled instance, taken apart
# ----------------------------------

def turns_ok(c: V.Compiled, -i: D.Instance, r: Sp.Represents(c, i)) -> TurnsOk(i, T.Compiled.turns(c)):
  match c r:
    case V.Compiled{_, _, _, _, _, _, _, _} Sp.Compiled.Of{_, _, _, _, _, _, _, _, us}:
      us

def Goal(+i: D.Instance, +t2: V.Turn, +fuel: U32, +fuel2: U32, +c: V.Compiled) -> Type:
  Went(i, c, fuel, T.Compiled.with(c, t2), fuel2)

# the turn of ks grew
def with_ok(+i: D.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +ks: Names(), +t2: V.Turn, ok: Sp.Turn.Ok(i, t2), le: K.Yes(U32.is_le(fuel2, fuel)), g: Grown<Te.get.turns(c, ks), t2>) -> Goal(i, t2, fuel, fuel2, c):
  +t1 = T.Compiled.turns(c)
  {\{V.Compiled: j => +names => +bad => +whole => +over => +t => +more => +turns => (-t3 = Te.bad.book(i, names); \{Sp.Compiled.Of: ei => en => eb => eg => ew => eo => tt => ts => us => big2 => (%Equal.sym(D.Instance, j, i, ei) : Goal(i, t2, fuel, fuel2, V.Compiled{_, names, bad, whole, over, t, more, turns}); %Equal.sym(Hints(), bad, t3, eb) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, _, whole, over, t, more, turns}); %Equal.sym(Bool, whole, Te.marked.open(i, names), ew) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, t3, _, over, t, more, turns}); %Equal.sym(Nm.Trie<Bool>, over, Te.over.open(i, t), eo) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, t3, Te.marked.open(i, names), _, t, more, turns}); %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Goal(i, t2, fuel, fuel2, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), Te.over.open(i, t), t, more, turns}); Rw.Went{Sp.Compiled.Of{{==}, {==}, {==}, eg, {==}, {==}, tt, ts, Sp.And{ok, drop_ok(turns, T.Turn.ks(t2), i, us)}}, le, q => +room => +room2 => ask_turns(V.Question.ask(q, Sp.Names.marked(i)), i, Co.Whole(i), t, more, more, turns, T.Turns.put(turns, t2), room, room2, +js => rest_say(G.Got(t, i, js), i, Co.Whole(i), V.Tried.world(t), more, more, turns, T.Turns.put(turns, t2), room, room2, js, hs => hs2 => h2 => G.rest_more(more, js, room, room2, u => V.Say.unknown{hs}, u => V.Say.unknown{hs2}, Sa.More{y => y, h2}), +rest2 => h2 => put_hints(turns, t2, js, rest2, e2 => big2(rest2), h2)))}); \{}}); \{}} : @c2: V.Compiled -> @r2: Sp.Represents(c2, i) -> @big2: (@+rest3: Hints() -> K.Yes(Last(V.Turns.hints(T.Compiled.turns(c2), T.Turn.ks(t2), rest3))) -> K.Yes(Last(Tells(t2, rest3)))) -> Goal(i, t2, fuel, fuel2, c2)}(c, r, +rest => h => {\{Grown: e => big => big(rest, (%get_tells(t1, ks, rest) : K.Yes(Last(_)); %get_ks(t1, ks) : K.Yes(Last(V.Turns.hints(t1, _, rest))); %e : K.Yes(Last(V.Turns.hints(t1, _, rest))); h)); \{}} : @g2: Grown<Te.get.turns(c, ks), t2> -> K.Yes(Last(Tells(t2, rest)))}(g))

# What is paid before a step is whole
# -----------------------------------

def pay_turn(t: V.Turn, -units: U32) -> Grown<t, T.Turn.pay(t, units)>:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      Grown{{==}, rest => h => h}

def pay_ok(t: V.Turn, -units: U32, -i: D.Instance, h: Sp.Turn.Ok(i, t)) -> Sp.Turn.Ok(i, T.Turn.pay(t, units)):
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      h

def give_ok(+i: D.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, +ks: Names(), +ps: List<&2, Pr.Proposal>) -> Rw.Went<i, c, fuel, T.Compiled.give(c, ks, ps), fuel>:
  +t = T.Turns.get(T.Compiled.turns(c), ks)
  with_ok(i, c, r, fuel, fuel, ks, T.Turn.give(T.Turn.is_kept(t), t, ps), {\{True: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}}; \{False: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => h2 => h2; \{}}; \{}}} : @kept3: Bool -> @t3: V.Turn -> @h2: Sp.Turn.Ok(i, t3) -> Sp.Turn.Ok(i, T.Turn.give(kept3, t3, ps))}(T.Turn.is_kept(t), t, get_ok(T.Compiled.turns(c), ks, i, turns_ok(c, i, r))), Nums.u32_le_refl(fuel), {\{True: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => Grown{{==}, rest => h => h}; \{}}; \{False: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => Grown{{==}, rest => h => h}; \{}}; \{}}} : @kept2: Bool -> @t2: V.Turn -> Grown<t2, T.Turn.give(kept2, t2, ps)>}(T.Turn.is_kept(t), t))

import Base
import ../../../solver_contract/proofs/nums.bend as Nums
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../laws.bend as Old
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../turns.bend as T
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ./conv_sucs.bend as Cs
import ./solver_core.bend as Co
import ./solver_failed.bend as Fd
import ./solver_fill.bend as Fi
import ./solver_goals.bend as Go
import ./solver_grow.bend as G
import ./solver_judged.bend as Jd
import ./solver_last.bend as Lt
import ./solver_named.bend as Bo
import ./solver_plain.bend as Pl
import ./solver_rows.bend as Rw
import ./solver_say.bend as Sa
import ./solver_trial.bend as Tr
import ./solver_turns.bend as Tu
import ./solver_verdict.bend as Vd
import ./solver_work.bend as W

# The turn of a question
# ======================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Worlds() -> Data:
  List<&2, V.Tried>

# A world that comes after the others
# -----------------------------------

def add(+more: Worlds(), +t: V.Tried) -> Worlds():
  List.append(&2, V.Tried, more, [t])

def if_there(b: Bool, -room: Bool, -w: List<&2, Bk.Term>, -rest: Unit -> V.Say, -y: V.Say, go: Sa.More<y, rest(Unit{})>) -> Sa.More<y, V.Say.if(b, room, w, rest)>:
  match b:
    case True{}:
      Sa.More{h => {==}, h => {==}}
    case False{}:
      go

def one_there(b: Bool, -room: Bool, -w: List<&2, Bk.Term>, -rest: Unit -> V.Say, -y: V.Say, h: Is(b)) -> Sa.More<y, V.Say.if(b, room, w, rest)>:
  match b:
    case True{}:
      Sa.More{h => {==}, h => {==}}
    case False{}:
      K.ff(Sa.More<y, rest(Unit{})>, h)

# what is asked is found there
def add_there(more: Worlds(), +t: V.Tried, +js: Names(), +room: Bool, -rest: Unit -> V.Say, -y: V.Say, h: Is(V.Tried.has(t, js))) -> Sa.More<y, V.Tried.say(add(more, t), js, room, rest)>:
  match more:
    case Nil{}:
      one_there(V.Tried.has(t, js), room, V.Tried.world(t), u => rest(Unit{}), y, h)
    case Con{+u, +us}:
      if_there(V.Tried.has(u, js), room, V.Tried.world(u), v => V.Tried.say(add(us, t), js, room, rest), y, add_there(us, t, js, room, rest, y, h))

def add_more(more: Worlds(), +t: V.Tried, +js: Names(), +room: Bool, +room2: Bool, -one: Unit -> V.Say, -two: Unit -> V.Say, h: Sa.More<one(Unit{}), two(Unit{})>) -> Sa.More<V.Tried.say(more, js, room, one), V.Tried.say(add(more, t), js, room2, two)>:
  match more:
    case Nil{}:
      if_there(V.Tried.has(t, js), room2, V.Tried.world(t), u => two(Unit{}), one(Unit{}), h)
    case Con{+u, +us}:
      G.if_more(V.Tried.has(u, js), V.Tried.has(u, js), room, room2, V.Tried.world(u), V.Tried.world(u), v => V.Tried.say(us, js, room, one), v => V.Tried.say(add(us, t), js, room2, two), y => y, e => add_more(us, t, js, room, room2, one, two, h))

def goal_there(g: V.Glance, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: Worlds(), +t: V.Tried, +ts2: List<&2, V.Turn>, +room: Bool, +js: Names(), -y: V.Say, h: Is(V.Tried.has(t, js))) -> Sa.More<y, V.Goals.say(g, i, Sp.Names.marked(i), whole, world, add(more, t), ts2, room, js)>:
  match g:
    case V.Glance{+ks, +clear, +hints}:
      if_there(clear, room, world, u => V.Tried.say(add(more, t), js, room, v => V.Say.unknown{G.Hs(G.Ok(i, whole, js), i, ts2, js, V.Glance{ks, clear, hints})}), y,
        add_there(more, t, js, room, v => V.Say.unknown{G.Hs(G.Ok(i, whole, js), i, ts2, js, V.Glance{ks, clear, hints})}, y, h))

def none_same(b: Bool, -A: Type, e: {b == False{} : Bool}, h: Is(b)) -> A:
  K.ft(A, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), e))

def goal_say(b: Bool, +g: V.Glance, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: Worlds(), +t: V.Tried, +ts: List<&2, V.Turn>, +t2: V.Turn, +room: Bool, +room2: Bool, +js: Names(), +e: {V.Names.same(T.Turn.ks(t2), js) == b : Bool}, h: Is(V.Tried.has(t, T.Turn.ks(t2)))) ->
  Sa.More<V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, ts, room, js), V.Goals.say(g, i, Sp.Names.marked(i), whole, world, add(more, t), T.Turns.put(ts, t2), room2, js)>:
  match b:
    case True{}:
      goal_there(g, i, whole, world, more, t, T.Turns.put(ts, t2), room2, js, V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, ts, room, js), (%G.same_eq(T.Turn.ks(t2), js, e) : Is(V.Tried.has(t, _)); h))
    case False{}:
      Tu.rest_say(g, i, whole, world, more, add(more, t), ts, T.Turns.put(ts, t2), room, room2, js, hs => hs2 => f => add_more(more, t, js, room, room2, u => V.Say.unknown{hs}, u => V.Say.unknown{hs2}, Sa.More{y => y, f}),
        +rest => y => Tu.put_hints(ts, t2, js, rest, s => none_same(V.Names.same(T.Turn.ks(t2), js), Is(Lt.Last(V.Turns.hints(ts, T.Turn.ks(t2), rest))) -> Is(Lt.Last(Tu.Tells(t2, rest))), e, s), y))

def app_ok(ts: Worlds(), +t: V.Tried, +i: S.Instance, h: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t)), ht: Sp.Tried.Ok(i, t)) -> Sp.Every(V.Tried, add(ts, t), t => Sp.Tried.Ok(i, t)):
  match ts h:
    case Nil{} _:
      Sp.And{ht, Unit{}}
    case Con{+u, +us} Sp.And{a, b}:
      Sp.And{a, app_ok(us, t, i, b, ht)}

def Empty.turn(+ks: Names()) -> V.Turn:
  V.Turn{ks, Nil{}, 0, U32.inc(T.LAST()), Nil{}, Nil{}, 0, T.Best.none(), T.Best.none()}

def found_at(+i: S.Instance, +at: V.Tried, +more: Worlds(), +turns: List<&2, V.Turn>, +fuel: U32, +fuel2: U32, eg: {V.Tried.world(at) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, tt: Sp.Tried.Ok(i, at), tm: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Tu.TurnsOk(i, turns),
  +t: V.Tried, +ks: Names(), ht: Sp.Tried.Ok(i, t), +hh: Is(V.Tried.has(t, ks)), le: Is(U32.is_le(fuel2, fuel))) -> Rw.Went<i, Co.At(i, at, more, turns), fuel, T.Compiled.found(Co.At(i, at, more, turns), t, ks), fuel2>:
  Rw.Went{Sp.Compiled.Of{{==}, {==}, {==}, eg, {==}, {==}, tt, app_ok(more, t, i, tm, ht), Sp.And{Sp.And{{==}, Sp.And{Unit{}, Sp.And{Unit{}, Unit{}}}}, Tu.drop_ok(turns, ks, i, us)}}, le,
    +q => +room => +room2 => Tu.ask_turns(V.Question.ask(q, Sp.Names.marked(i)), i, Co.Whole(i), at, more, add(more, t), turns, T.Turns.put(turns, Empty.turn(ks)), room, room2,
      +js => goal_say(V.Names.same(ks, js), G.Got(at, i, js), i, Co.Whole(i), V.Tried.world(at), more, t, turns, Empty.turn(ks), room, room2, js, {==}, hh))}

def Found(+i: S.Instance, +t: V.Tried, +ks: Names(), +fuel: U32, +fuel2: U32, +c: V.Compiled) -> Type:
  Rw.Went<i, c, fuel, T.Compiled.found(c, t, ks), fuel2>

def found_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +t: V.Tried, +ks: Names(), ht: Sp.Tried.Ok(i, t), hh: Is(V.Tried.has(t, ks)), le: Is(U32.is_le(fuel2, fuel))) -> Found(i, t, ks, fuel, fuel2, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +at, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      %Equal.sym(S.Instance, j, i, ei) : Found(i, t, ks, fuel, fuel2, V.Compiled{_, names, bad, whole, over, at, more, turns})
      %Equal.sym(Hints(), bad, V.Hints.bad(Old.Instance.book(i), names), eb) : Found(i, t, ks, fuel, fuel2, V.Compiled{i, names, _, whole, over, at, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Found(i, t, ks, fuel, fuel2, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), _, over, at, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(at)), eo) : Found(i, t, ks, fuel, fuel2, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, at, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Found(i, t, ks, fuel, fuel2, V.Compiled{i, _, V.Hints.bad(Old.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(at)), at, more, turns})
      found_at(i, at, more, turns, fuel, fuel2, eg, tt, ts, us, t, ks, ht, hh, le)

# What a try comes to is put in
# -----------------------------

def rest_ks(t: V.Turn, -left: List<&2, V.Try>) -> {T.Turn.ks(T.Turn.rest(t, left)) == T.Turn.ks(t) : Names()}:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def put_in(+j: T.Judged, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +ks: Names(), +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat,
  +g: Jd.Good(i, T.Turn.ks(T.Turns.get(T.Compiled.turns(c), ks)), T.Turn.stay(T.Turns.get(T.Compiled.turns(c), ks)), T.Turn.split(T.Turns.get(T.Compiled.turns(c), ks)), j), le: Is(U32.is_le(fuel2, fuel))) ->
  Rw.Went<i, c, fuel, T.Compiled.with(c, T.Judged.turn(j, T.Turn.rest(T.Turns.get(T.Compiled.turns(c), ks), left), cs, goals, step)), fuel2>:
  +t = T.Turns.get(T.Compiled.turns(c), ks)
  Tu.with_ok(i, c, r, fuel, fuel2, ks, T.Judged.turn(j, T.Turn.rest(t, left), cs, goals, step), Jd.turn_good(j, t, i, left, cs, goals, step, g, Tu.get_ok(T.Compiled.turns(c), ks, i, Tu.turns_ok(c, i, r))), le,
    Jd.turn_grown(j, t, i, T.Turn.ks(t), left, cs, goals, step, g))

def judged_ok(j: T.Judged, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +ks: Names(), +left: List<&2, V.Try>, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat,
  +g: Jd.Good(i, T.Turn.ks(T.Turns.get(T.Compiled.turns(c), ks)), T.Turn.stay(T.Turns.get(T.Compiled.turns(c), ks)), T.Turn.split(T.Turns.get(T.Compiled.turns(c), ks)), j), le: Is(U32.is_le(fuel2, fuel))) ->
  Rw.Went<i, c, fuel, T.Compiled.judged(j, c, T.Turn.rest(T.Turns.get(T.Compiled.turns(c), ks), left), cs, goals, step), fuel2>:
  match j g:
    case T.Judged.found{+w} Sp.And{ht, hh}:
      +t = T.Turns.get(T.Compiled.turns(c), ks)
      found_ok(i, c, r, fuel, fuel2, w, T.Turn.ks(T.Turn.rest(t, left)), ht, (%Equal.sym(Names(), T.Turn.ks(T.Turn.rest(t, left)), T.Turn.ks(t), rest_ks(t, left)) : Is(V.Tried.has(w, _)); hh), le)
    case T.Judged.stays{+a, +b, +hs} +g:
      put_in(T.Judged.stays{a, b, hs}, i, c, r, fuel, fuel2, ks, left, cs, goals, step, g, le)
    case T.Judged.split{+b} +g:
      put_in(T.Judged.split{b}, i, c, r, fuel, fuel2, ks, left, cs, goals, step, g, le)
    case T.Judged.more{} +g:
      put_in(T.Judged.more{}, i, c, r, fuel, fuel2, ks, left, cs, goals, step, g, le)
    case T.Judged.refused{+hs} +g:
      put_in(T.Judged.refused{hs}, i, c, r, fuel, fuel2, ks, left, cs, goals, step, g, le)

# The try of a turn
# -----------------

def marked_in(ks: Names(), +own: Names(), +h: Is(V.Names.marked(ks, V.Names.of(own)))) -> Pl.In(ks, own):
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Th.Names.has(own, k), Th.Names.within(rest, own), (%Bo.named(own, k) : Is(_); K.and.l(Y.Marks.has(k, V.Names.of(own)), V.Names.marked(rest, V.Names.of(own)), h)), marked_in(rest, own, K.and.r(Y.Marks.has(k, V.Names.of(own)), V.Names.marked(rest, V.Names.of(own)), h)))

def given_ok(+i: S.Instance, +x0: Sh.Shelf, +ps: List<&2, V.Part>, +cs: Fi.Choices(), +goals: List<&2, Bk.Def>, +filled: Fi.Choices(), +sf: Sp.Shelf.For<x0, Tr.Filled(i, Vd.G(i))>, hp: Pl.Parts.In(Tr.Filled(i, Vd.G(i)), ps), hw: Is(Co.Whole(i)), hf: Pl.In(Sh.Choices.names(filled), Sl.Instance.open(i)),
  t: Go.Taken<Tr.Own(i), Sp.Names.marked(i), T.Goals.new(goals, x0, Go.All(cs, filled, Sl.Instance.open(i)), Sp.Names.marked(i))>) -> Vd.Given<i, x0, Go.All(cs, filled, Sl.Instance.open(i)), T.Goals.new(goals, x0, Go.All(cs, filled, Sl.Instance.open(i)), Sp.Names.marked(i)), ps>:
  match t:
    case Go.Taken{+fit, places}:
      Vd.Given{Tr.Base{W.given_length(Sl.Instance.open(i), Old.Instance.book(i)), sf, Go.all_in(cs, filled, Sl.Instance.open(i), hf), marked_in(Sl.Instance.open(i), Tr.Own(i), hw), places,
        Go.fit_apart(T.Goals.new(goals, x0, Go.All(cs, filled, Sl.Instance.open(i)), Sp.Names.marked(i)), Tr.Own(i), Sp.Names.marked(i), {==}, fit)}, fit, hp}

def Trying(+i: S.Instance, +x: V.Try, +filled: Fi.Choices(), +ks: Names(), +stay: V.Best, +split: V.Best, +c: V.Compiled) -> Data:
  Jd.Good(i, ks, stay, split, T.Trial.judge(T.Compiled.trial(c, x, filled, ks), ks, V.Compiled.i(c), stay, split))

def trial_at(at: V.Tried, +i: S.Instance, +cs: Fi.Choices(), +goals: List<&2, Bk.Def>, +step: Nat, +filled: Fi.Choices(), +ks: Names(), +stay: V.Best, +split: V.Best, -bad: Hints(), -whole: Bool, -over: Nm.Trie<Bool>, -more: Worlds(), -turns: List<&2, V.Turn>,
  +eg: {V.Tried.world(at) == Vd.G(i) : List<&2, Bk.Term>}, tt: Sp.Tried.Ok(i, at), hw: Is(Co.Whole(i)), hf: Pl.In(Sh.Choices.names(filled), Sl.Instance.open(i))) ->
  Trying(i, V.Try{cs, goals, step}, filled, ks, stay, split, V.Compiled{i, Sp.Names.marked(i), bad, whole, over, at, more, turns}):
  match at tt:
    case V.Tried{+w, +x0, +ps, _, _, _, _} Sp.Tried.Of{_, ex, hp, _, _, _, _}:
      +all = Go.All(cs, filled, Sl.Instance.open(i))
      +new = T.Goals.new(goals, x0, all, Sp.Names.marked(i))
      +sf : Sp.Shelf.For<x0, Tr.Filled(i, Vd.G(i))> = (%eg : Sp.Shelf.For<x0, Tr.Filled(i, _)>; ex)
      %Equal.sym(List<&2, Bk.Term>, w, Vd.G(i), eg) : Jd.Good(i, ks, stay, split, T.Trial.judge(T.Trial.with(all, new, Sl.Instance.open(i), V.Tried{_, x0, ps, Nm.Trie.empty{}, Nil{}, Nil{}, Nm.Trie.empty{}}, ks, step), ks, i, stay, split))
      Vd.judge_ok(new, Vd.Heads(i, x0, all, new, ks), i, x0, all, ks, ps, step, stay, split,
        given_ok(i, x0, ps, cs, goals, filled, sf, (%eg : Pl.Parts.In(Tr.Filled(i, _), ps); hp), hw, hf, Go.goals_new(goals, x0, Tr.Filled(i, Vd.G(i)), sf, all, Tr.Own(i), Sp.Names.marked(i), Fd.names_fill(i, Vd.G(i)))), {==})

def trial_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +cs: Fi.Choices(), +goals: List<&2, Bk.Def>, +step: Nat, +filled: Fi.Choices(), +ks: Names(), +stay: V.Best, +split: V.Best, hw: Is(Co.Whole(i)), hf: Pl.In(Sh.Choices.names(filled), Sl.Instance.open(i))) ->
  Trying(i, V.Try{cs, goals, step}, filled, ks, stay, split, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +at, +more, +turns} Sp.Compiled.Of{ei, +en, _, +eg, _, _, tt, _, _}:
      %Equal.sym(S.Instance, j, i, ei) : Trying(i, V.Try{cs, goals, step}, filled, ks, stay, split, V.Compiled{_, names, bad, whole, over, at, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Trying(i, V.Try{cs, goals, step}, filled, ks, stay, split, V.Compiled{i, _, bad, whole, over, at, more, turns})
      trial_at(at, i, cs, goals, step, filled, ks, stay, split, bad, whole, over, more, turns, eg, tt, hw, hf)

# The turn that is taken
# ----------------------

def Turned(+i: S.Instance, +c: V.Compiled, +fuel: U32, x: T.Next) -> Type:
  match x:
    case T.Next.done{}:
      Unit
    case T.Next.wait{c2}:
      Rw.Went<i, c, fuel, c2, 0>
    case T.Next.went{c2, fuel2}:
      Rw.Went<i, c, fuel, c2, fuel2>
    case T.Next.ask{c2, fuel2, _}:
      Rw.Went<i, c, fuel, c2, fuel2>

type Picked<-ts: List<&2, V.Turn>, -t: V.Turn> is Data:
  Picked{ks: Names(), e: {t == T.Turns.get(ts, ks) : V.Turn}}

def Picks(-ts: List<&2, V.Turn>, m: Maybe<&2, V.Turn>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{t}:
      Picked<ts, t>

def one_of(b: Bool, -ts: List<&2, V.Turn>, -t: V.Turn, -u: V.Turn, a: Picked<ts, t>, h: Picked<ts, u>) -> Picked<ts, T.Turns.get.if(b, t, u)>:
  match b:
    case True{}:
      a
    case False{}:
      h

def least_of(live: Bool, +t: V.Turn, rest: Maybe<&2, V.Turn>, -ts: List<&2, V.Turn>, a: Picked<ts, t>, h: Picks(ts, rest)) -> Picks(ts, T.Turn.least(live, t, rest)):
  match live rest:
    case False{} rest:
      h
    case True{} None{}:
      a
    case True{} Some{+u}:
      one_of(U32.is_le(T.Turn.n(t), T.Turn.n(u)), ts, t, u, a, h)

def picks(asks: List<&2, Names()>, +ts: List<&2, V.Turn>) -> Picks(ts, T.Turns.pick(asks, ts)):
  match asks:
    case Nil{}:
      Unit{}
    case Con{+ks, +rest}:
      +t = T.Turns.get(ts, ks)
      least_of(T.Turn.is_live(t), t, T.Turns.pick(rest, ts), ts, Picked{ks, {==}}, picks(rest, ts))

# The fuel
# --------

def none_le(+a: U32) -> Is(U32.is_le(0, a)):
  %Equal.sym(Bool, U32.is_le(0, a), Nat.is_le(0n, U32.to_nat(a)), Nn.le.to(0, a)) : Is(_)
  K.le.of_zero(U32.to_nat(a))

def sub_le(+a: U32, +b: U32, h: Is(U32.is_le(b, a))) -> Is(U32.is_le(U32.sub(a, b), a)):
  +hn : Is(Nat.is_le(U32.to_nat(b), U32.to_nat(a))) = (%Nn.le.to(b, a) : Is(_); h)
  %Equal.sym(Bool, U32.is_le(U32.sub(a, b), a), Nat.is_le(U32.to_nat(U32.sub(a, b)), U32.to_nat(a)), Nn.le.to(U32.sub(a, b), a)) : Is(_)
  %Equal.sym(Nat, U32.to_nat(U32.sub(a, b)), Nat.sub(U32.to_nat(a), U32.to_nat(b)), Cs.sub_to(a, b, hn)) : Is(Nat.is_le(_, U32.to_nat(a)))
  Cs.nsub_le(U32.to_nat(a), U32.to_nat(b))

def Got(+c: V.Compiled, +ks: Names()) -> V.Turn:
  T.Turns.get(T.Compiled.turns(c), ks)

def got_ok(+i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +ks: Names()) -> Sp.Turn.Ok(i, Got(c, ks)):
  Tu.get_ok(T.Compiled.turns(c), ks, i, Tu.turns_ok(c, i, r))

def pay_if(enough: Bool, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +ks: Names(), +need: U32, +fuel: U32, -act: V.Compiled -> V.Turn -> U32 -> T.Next, e: {U32.is_le(need, fuel) == enough : Bool}, go: Is(U32.is_le(U32.sub(fuel, need), fuel)) -> Turned(i, c, fuel, act(c, Got(c, ks), U32.sub(fuel, need)))) ->
  Turned(i, c, fuel, T.Next.pay(enough, c, Got(c, ks), need, fuel, act)):
  match enough:
    case True{}:
      go(sub_le(fuel, need, e))
    case False{}:
      Tu.with_ok(i, c, r, fuel, 0, ks, T.Turn.pay(Got(c, ks), fuel), Tu.pay_ok(Got(c, ks), fuel, i, got_ok(i, c, r, ks)), none_le(fuel), Tu.pay_turn(Got(c, ks), fuel))

def filled_in(t: V.Turn, -i: S.Instance, h: Sp.Turn.Ok(i, t)) -> Pl.In(Sh.Choices.names(T.Turn.filled(t)), Sl.Instance.open(i)):
  match t h:
    case V.Turn{_, _, _, _, _, _, _, _, _} Sp.And{a, _}:
      a

def i_is(c: V.Compiled, -i: S.Instance, r: Sp.Represents(c, i)) -> {V.Compiled.i(c) == i : S.Instance}:
  match c r:
    case V.Compiled{_, _, _, _, _, _, _, _} Sp.Compiled.Of{ei, _, _, _, _, _, _, _, _}:
      ei

def try_ok(+i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +ks: Names(), +cs: Fi.Choices(), +goals: List<&2, Bk.Def>, +step: Nat, +rest: List<&2, V.Try>, +fuel: U32, +hw: Is(Co.Whole(i))) ->
  Turned(i, c, fuel, T.Next.try(T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(Got(c, ks)), T.Turn.ks(Got(c, ks))), cs, goals, step, rest, c, Got(c, ks), V.Compiled.i(c), fuel)):
  +t = Got(c, ks)
  +x = T.Compiled.trial(c, V.Try{cs, goals, step}, T.Turn.filled(t), T.Turn.ks(t))
  +need = T.U32.less(T.Trial.price(x), T.Turn.paid(t))
  +j = V.Compiled.i(c)
  pay_if(U32.is_le(need, fuel), i, c, r, ks, need, fuel, c => t => fuel => T.Next.went{T.Compiled.tried(x, c, t, cs, goals, step, rest, j), fuel}, {==},
    le => judged_ok(T.Trial.judge(x, T.Turn.ks(t), V.Compiled.i(c), T.Turn.stay(t), T.Turn.split(t)), i, c, r, fuel, U32.sub(fuel, need), ks, rest, cs, goals, step,
      trial_ok(i, c, r, cs, goals, step, T.Turn.filled(t), T.Turn.ks(t), T.Turn.stay(t), T.Turn.split(t), hw, filled_in(t, i, got_ok(i, c, r, ks))), le))

def left_ok(left: List<&2, V.Try>, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +ks: Names(), +fuel: U32, price: U32 -> U32, +hw: Is(Co.Whole(i)), same: @+f: U32 -> Is(U32.is_le(f, fuel)) -> Rw.Went<i, c, fuel, c, f>) -> Turned(i, c, fuel, T.Next.left(left, Got(c, ks), c, fuel, price)):
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      try_ok(i, c, r, ks, cs, goals, step, rest, fuel, hw)
    case Nil{}:
      +t = Got(c, ks)
      +need = T.U32.less(U32.max(1, price(T.With.n(T.Turn.with(T.Turn.is_kept(t), t)))), T.Turn.paid(t))
      pay_if(U32.is_le(need, fuel), i, c, r, ks, need, fuel, c => t => fuel => T.Next.asked(c, t, fuel), {==}, le => same(U32.sub(fuel, need), le))

# asks: none, or there is a def for each hole
def Asking(+i: S.Instance, asks: List<&2, Names()>) -> Data:
  match asks:
    case Nil{}:
      Unit
    case Con{_, _}:
      Is(Co.Whole(i))

def next_ok(m: Maybe<&2, V.Turn>, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, price: U32 -> U32, +hw: Is(Co.Whole(i)), same: @+f: U32 -> Is(U32.is_le(f, fuel)) -> Rw.Went<i, c, fuel, c, f>, p: Picks(T.Compiled.turns(c), m)) -> Turned(i, c, fuel, T.Next.of(m, c, fuel, price)):
  match m p:
    case None{} _:
      Unit{}
    case Some{+t} Picked{+ks, +e}:
      %Equal.sym(V.Turn, t, Got(c, ks), e) : Turned(i, c, fuel, T.Next.turn(_, c, fuel, price))
      left_ok(T.Turn.left(Got(c, ks)), i, c, r, ks, fuel, price, hw, same)

def turn_ok(asks: List<&2, Names()>, +i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, price: U32 -> U32, ha: Asking(i, asks), same: @+f: U32 -> Is(U32.is_le(f, fuel)) -> Rw.Went<i, c, fuel, c, f>) -> Turned(i, c, fuel, T.Compiled.turn(c, asks, fuel, price)):
  match asks ha:
    case Nil{} _:
      Unit{}
    case Con{+ks, +rest} hw:
      next_ok(T.Turns.pick(Con{ks, rest}, T.Compiled.turns(c)), i, c, r, fuel, price, hw, same, picks(Con{ks, rest}, T.Compiled.turns(c)))

def any_asks(asks: List<&2, Names()>, +i: S.Instance, h: Is(Co.Whole(i))) -> Asking(i, asks):
  match asks:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      h

# the questions that the search is for
def asks_if(whole: Bool, j: S.Instance, +i: S.Instance, +qs: List<&2, S.Question>, +names: Nm.Trie<Bool>, +over: Nm.Trie<Bool>, +t: V.Tried, +more: Worlds(), e: Is(whole) -> Is(Co.Whole(i))) -> Asking(i, T.Asks.if(whole, j, qs, names, over, t, more)):
  match whole j:
    case True{} S.Instance{+ds, Con{_, _}}:
      any_asks(T.Asks.of(qs, names, over, V.Names.are_once(Sl.Defs.names(ds), names), t, more), i, e({==}))
    case True{} S.Instance{_, Nil{}}:
      Unit{}
    case False{} _:
      Unit{}

def asks_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +qs: List<&2, S.Question>) -> Asking(i, T.Compiled.asks(c, qs)):
  match c r:
    case V.Compiled{+j, +names, _, +whole, +over, +t, +more, _} Sp.Compiled.Of{_, +en, _, _, +ew, _, _, _, _}:
      asks_if(whole, j, i, qs, names, over, t, more, h => (%en : Is(V.Names.marked(Sl.Instance.open(i), _)); %ew : Is(_); h))

import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../spec.bend as S
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ./checks_go.bend as Go
import ./checks_say.bend as Sa
import ./checks_state.bend as St
import ./checks_tell.bend as Tl
import ./keep_known.bend as Kk
import ./solver_core.bend as Co
import ./solver_every.bend as Se
import ./solver_found.bend as F
import ./solver_say.bend as Ys

# What is known of a question comes out in its answer
# ===================================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Glance.hints(g: V.Glance) -> Hints():
  match g:
    case V.Glance{_, _, hints}:
      hints

# found, or with the hint
def Answer(y: V.Say, h: Sl.Hint) -> Type:
  Either<Kk.Found(y), Tl.Lists(Ys.Say.hints(y), h)>

# The hints of a glance
# ---------------------

def twice_put(m: Maybe<&2, V.Misnamed>, -hs: Hints(), -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Twice.put(m, hs), h):
  match m:
    case Some{_}:
      Inr{l}
    case None{}:
      l

def or_limit(hs: Hints(), -limit: Unit -> Hints(), -fuel: Unit -> Sl.Hint, -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Fuel.if(True{}, hs, limit, fuel), h):
  match hs:
    case Nil{}:
      Empty.absurd(Tl.Lists(limit(Unit{}), h), l)
    case Con{_, _}:
      l

def tried_lists(t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), +c: V.Part, -h: Sl.Hint, +ht: {V.Fails.told(V.Tried.fails(t), ks, c, open) == True{} : Bool}, l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, c, open), h)) ->
  Tl.Lists(V.Tried.hints(t, open, names, bad, ks, c), h):
  match t:
    case V.Tried{_, +x, +ps, +ones, +fs, +runs, _}:
      %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), True{}, ht) : Tl.Lists(V.Fuel.if(_, V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))}), h)
      or_limit(V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, open, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, ones, c)))))}, h, twice_put(V.Names.twice(ks, names), List.append(&2, Sl.Hint, V.Fails.hints(fs, ks, c, open), V.Hints.within(bad, V.Part.s(c))), h, Tl.app_l(V.Fails.hints(fs, ks, c, open), V.Hints.within(bad, V.Part.s(c)), h, l)))

def of_lists(+t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), -h: Sl.Hint, +hc: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool},
  +ht: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == True{} : Bool}, l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open), h)) -> Tl.Lists(Glance.hints(V.Glance.of(t, open, names, bad, ks)), h):
  +c = V.Names.part(ks, V.Tried.x(t))
  %Equal.sym(Bool, V.Fails.clear(V.Tried.fails(t), ks, c), False{}, hc) : Tl.Lists(Glance.hints(V.Glance.if(_, ks, u => V.Tried.hints(t, open, names, bad, ks, c))), h)
  tried_lists(t, open, names, bad, ks, c, h, ht, l)

def Plain(+i: S.Instance, t: V.Tried, ks: Names()) -> V.Glance:
  V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

def Alone(x: Sh.Shelf, fs: List<&2, V.Failed>) -> V.Tried:
  V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}

def pick_lists(same: Bool, +js: Names(), +clear: Bool, +hints: Hints(), +ks: Names(), +i: S.Instance, +t: V.Tried, -h: Sl.Hint, es: {V.Names.same(js, ks) == same : Bool}, ok: Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), V.Glance{js, clear, hints}),
  +hc: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, +ht: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)) == True{} : Bool},
  l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), h)) -> Tl.Lists(Glance.hints(V.Glance.pick(same, V.Glance{js, clear, hints}, u => Plain(i, t, ks))), h):
  match same ok:
    case True{} Sp.And{_, e}:
      +a = Alone(V.Tried.x(t), V.Tried.fails(t))
      %Equal.sym(V.Glance, V.Glance{js, clear, hints}, Plain(i, a, js), e) : Tl.Lists(Glance.hints(_), h)
      %Equal.sym(Names(), js, ks, Go.names_eq(js, ks, es)) : Tl.Lists(Glance.hints(Plain(i, a, _)), h)
      of_lists(a, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)
    case False{} _:
      of_lists(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)

def or_lists(m: Maybe<&2, V.Glance>, +ks: Names(), +i: S.Instance, +t: V.Tried, -h: Sl.Hint, ok: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g)),
  +hc: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, +ht: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)) == True{} : Bool},
  l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), h)) -> Tl.Lists(Glance.hints(V.Glance.or(m, ks, u => Plain(i, t, ks))), h):
  match m:
    case None{}:
      of_lists(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)
    case Some{V.Glance{+js, +clear, +hints}}:
      pick_lists(V.Names.same(js, ks), js, clear, hints, ks, i, t, h, {==}, ok, hc, ht, l)

def looks_ok(t: V.Tried, +i: S.Instance, +ks: Names(), ok: Sp.Tried.Ok(i, t)) -> Sp.Maybe.Every(V.Glance, Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), g => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g)):
  match t ok:
    case V.Tried{_, +x, _, _, +fs, _, +gs} Sp.Tried.Of{_, _, _, _, _, _, og}:
      Se.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), og)

# The answer
# ----------

def say_or(b: Bool, -room: Bool, -w: List<&2, Bk.Term>, -rest: Unit -> V.Say, -h: Sl.Hint, a: Answer(rest(Unit{}), h)) -> Answer(V.Say.if(b, room, w, rest), h):
  match b:
    case True{}:
      Inl{{==}}
    case False{}:
      a

def more_or(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, -rest: Unit -> V.Say, -h: Sl.Hint, a: Answer(rest(Unit{}), h)) -> Answer(V.Tried.say(ts, ks, room, rest), h):
  match ts:
    case Nil{}:
      a
    case Con{+t, +more}:
      say_or(V.Tried.has(t, ks), room, V.Tried.world(t), u => V.Tried.say(more, ks, room, rest), h, more_or(more, ks, room, rest, h, a))

def goals_put(b: Bool, -i: S.Instance, -hs: Hints(), -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Goals.put(b, i, hs), h):
  match b:
    case True{}:
      Inr{l}
    case False{}:
      l

def best_put(b: V.Best, -hs: Hints(), -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Best.put(b, hs), h):
  match b:
    case V.Best{_, Some{_}}:
      Inr{l}
    case V.Best{_, None{}}:
      l

def turn_pick(is_it: Bool, +stay: V.Best, +split: V.Best, +hints: Hints(), -more: List<&2, V.Turn>, -ks: Names(), +rest: Hints(), -h: Sl.Hint, l: Tl.Lists(rest, h), go: Tl.Lists(rest, h) -> Tl.Lists(V.Turns.hints(more, ks, rest), h)) ->
  Tl.Lists(V.Turn.hints.if(is_it, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest)), h):
  match is_it:
    case True{}:
      best_put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), h, best_put(split, List.append(&2, Sl.Hint, hints, rest), h, Tl.app_r(hints, rest, h, l)))
    case False{}:
      go(l)

def turns_put(ts: List<&2, V.Turn>, +ks: Names(), +rest: Hints(), -h: Sl.Hint, l: Tl.Lists(rest, h)) -> Tl.Lists(V.Turns.hints(ts, ks, rest), h):
  match ts:
    case Nil{}:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      turn_pick(V.Names.same(js, ks), stay, split, hints, more, ks, rest, h, l, m => turns_put(more, ks, rest, h, m))

def say_true(b: Bool, -room: Bool, -w: List<&2, Bk.Term>, -rest: Unit -> V.Say, h: {b == True{} : Bool}) -> Kk.Found(V.Say.if(b, room, w, rest)):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(Kk.Found(rest(Unit{})), h)

def Says(+k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names()) -> V.Say:
  V.Goals.say(k, i, names, whole, world, more, turns, room, ks)

def goals_clear(k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), h: {F.Glance.clear(k) == True{} : Bool}) -> Kk.Found(Says(k, i, names, whole, world, more, turns, room, ks)):
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i)))), i, V.Turns.hints(turns, ks, hints))
      say_true(clear, room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs}), h)

def goals_lists(k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), -h: Sl.Hint, l: Tl.Lists(Glance.hints(k), h)) -> Answer(Says(k, i, names, whole, world, more, turns, room, ks), h):
  match k:
    case V.Glance{_, +clear, +hints}:
      +ok = Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i))))
      +hs = V.Goals.put(ok, i, V.Turns.hints(turns, ks, hints))
      say_or(clear, room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs}), h, more_or(more, ks, room, v => V.Say.unknown{hs}, h, Inr{goals_put(ok, i, V.Turns.hints(turns, ks, hints), h, turns_put(turns, ks, hints, h, l))}))

# with all names proven the answer is found
def found_at(all: Bool, +t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), ok: Sp.Tried.Ok(i, t), h: {Bool.or(all, V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)))) == True{} : Bool}) ->
  Kk.Found(V.Say.if(all, room, V.Tried.world(t), u => Says(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks))):
  match all:
    case True{}:
      {==}
    case False{}:
      +k = V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)
      goals_clear(k, i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks,
        Equal.trans(Bool, F.Glance.clear(k), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), True{}, Kk.look_is(t, i, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, ok), h))

def row_goals(clear: Bool, +t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +ok: Sp.Tried.Ok(i, t), -h: Sl.Hint, ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == clear : Bool},
  ht: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)) == True{} : Bool}, l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), h)) ->
  Answer(Says(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), h):
  match clear:
    case True{}:
      +k = V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)
      Inl{goals_clear(k, i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks,
        Equal.trans(Bool, F.Glance.clear(k), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), True{}, Kk.look_is(t, i, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, ok), ec))}
    case False{}:
      goals_lists(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks, h,
        or_lists(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks, i, t, h, looks_ok(t, i, ks, ok), ec, ht, l))

def row_at(+t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +ok: Sp.Tried.Ok(i, t), +k: List<&2, Word(8n)>, +b: Word(8n), r: Sa.Row(t, Sl.Instance.open(i), ks, k, b)) ->
  Answer(V.Say.if(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), room, V.Tried.world(t), u => Says(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks)), Tl.R(k, b)):
  match r:
    case Tuple{ht, l}:
      say_or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), room, V.Tried.world(t), u => Says(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks), Tl.R(k, b),
        row_goals(V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), t, i, whole, more, turns, room, ks, ok, Tl.R(k, b), {==}, ht, l))

# The answer of a compiled instance of the instance
# -------------------------------------------------

def asked_say(c: V.Compiled, +i: S.Instance, +q: S.Question, +room: Bool, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), rep: Sp.Represents(c, i), -G: V.Say -> Type,
  go: @+t: V.Tried -> @+whole: Bool -> @+more: List<&2, V.Tried> -> @+turns: List<&2, V.Turn> -> Sp.Tried.Ok(i, t) -> {t == St.Compiled.t(c) : V.Tried} ->
    G(V.Say.if(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), room, V.Tried.world(t), u => Says(V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks)))) -> G(V.Say.of(c, q, room)):
  match c rep:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, _, _, _, tt, _, _}:
      %Equal.sym(S.Instance, j, i, ei) : G(V.Say.of(V.Compiled{_, names, bad, whole, over, t, more, turns}, q, room))
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : G(V.Say.of(V.Compiled{i, names, _, whole, over, t, more, turns}, q, room))
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : G(V.Say.of(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), whole, over, t, more, turns}, q, room))
      %Equal.sym(V.Ask, V.Question.ask(q, Sp.Names.marked(i)), V.Ask.goals{ks}, ea) : G(V.Ask.say(_, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, turns, room))
      go(t, whole, more, turns, tt, {==})

def found_say(+c: V.Compiled, +i: S.Instance, +q: S.Question, +room: Bool, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), rep: Sp.Represents(c, i), +h: Sa.Clears(St.Compiled.t(c), ks)) -> Kk.Found(V.Say.of(c, q, room)):
  asked_say(c, i, q, room, ks, ea, rep, y => Kk.Found(y), +t => +whole => +more => +turns => ok => e =>
    (found_at(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), t, i, whole, more, turns, room, ks, ok, Kk.known_has(V.Parts.all(ks, V.Tried.parts(t)), ks, V.Tried.parts(t), V.Tried.ones(t), V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), {==}, (%Equal.sym(V.Tried, t, St.Compiled.t(c), e) : Sa.Clears(_, ks); h)))))

def row_say(+c: V.Compiled, +i: S.Instance, +q: S.Question, +room: Bool, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), rep: Sp.Represents(c, i), +k: List<&2, Word(8n)>, +b: Word(8n), h: Sa.Row(St.Compiled.t(c), Sl.Instance.open(i), ks, k, b)) -> Answer(V.Say.of(c, q, room), Tl.R(k, b)):
  asked_say(c, i, q, room, ks, ea, rep, y => Answer(y, Tl.R(k, b)), +t => +whole => +more => +turns => +ok => e =>
    (row_at(t, i, whole, more, turns, room, ks, ok, k, b, (%Equal.sym(V.Tried, t, St.Compiled.t(c), e) : Sa.Row(_, Sl.Instance.open(i), ks, k, b); h))))

import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By
import ./solver_grow.bend as Ssolver
import ./terms.bend as Te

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

def or_limit(hs: Hints(), -limit: Unit -> Hints(), -fuel: Unit -> Sl.Hint, -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Fuel.if(True{}, hs, limit, fuel), h):
  match hs:
    case Nil{}:
      Empty.absurd(Tl.Lists(limit(Unit{}), h), l)
    case Con{_, _}:
      l

def tried_lists(t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), +c: V.Part, -h: Sl.Hint, +ht: K.Yes(V.Fails.told(V.Tried.fails(t), ks, c, open)), l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, c, open), h)) ->
  Tl.Lists(V.Tried.hints(t, open, names, bad, ks, c), h):
  match t:
    case V.Tried{_, +x, +ps, +ones, +fs, +runs, _}:
      +t2 = V.Fails.hints(fs, ks, c, open)
      -t1 = V.Hints.within(bad, V.Part.s(c))
      %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), True{}, ht) : Tl.Lists(V.Fuel.if(_, V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Te.fuel.first(ks, runs, c, open, ps, ones)), h)
      or_limit(V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Te.fuel.first(ks, runs, c, open, ps, ones), h, {\{Some: _ => Inr{Tl.app_l(t2, t1, h, l)}; \{None: Tl.app_l(t2, t1, h, l); \{}}} : @m2: Maybe<&2, V.Misnamed> -> Tl.Lists(V.Twice.put(m2, List.append(&2, Sl.Hint, t2, t1)), h)}(V.Names.twice(ks, names)))

def of_lists(+t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), -h: Sl.Hint, +hc: K.No(Te.clear.fails(t, ks)),
  +ht: K.Yes(V.Fails.told(V.Tried.fails(t), ks, Te.part.x(ks, t), open)), l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, Te.part.x(ks, t), open), h)) -> Tl.Lists(Glance.hints(V.Glance.of(t, open, names, bad, ks)), h):
  +c = Te.part.x(ks, t)
  %Equal.sym(Bool, V.Fails.clear(V.Tried.fails(t), ks, c), False{}, hc) : Tl.Lists(Glance.hints(V.Glance.if(_, ks, u => V.Tried.hints(t, open, names, bad, ks, c))), h)
  tried_lists(t, open, names, bad, ks, c, h, ht, l)

def Plain(+i: S.Instance, t: V.Tried, ks: Names()) -> V.Glance:
  V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

def pick_lists(same: Bool, +js: Names(), +clear: Bool, +hints: Hints(), +ks: Names(), +i: S.Instance, +t: V.Tried, -h: Sl.Hint, es: {V.Names.same(js, ks) == same : Bool}, ok: Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), V.Glance{js, clear, hints}),
  +hc: K.No(Te.clear.fails(t, ks)), +ht: K.Yes(Te.told.fails(t, ks, i)),
  l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, Te.part.x(ks, t), Sl.Instance.open(i)), h)) -> Tl.Lists(Glance.hints(V.Glance.pick(same, V.Glance{js, clear, hints}, u => Plain(i, t, ks))), h):
  match same ok:
    case True{} Sp.And{_, e}:
      +a = {V.Tried{Nil{}, V.Tried.x(t), Nil{}, Nm.Trie.empty{}, V.Tried.fails(t), Nil{}, Nm.Trie.empty{}} : V.Tried}
      %Equal.sym(V.Glance, V.Glance{js, clear, hints}, Plain(i, a, js), e) : Tl.Lists(Glance.hints(_), h)
      %Equal.sym(Names(), js, ks, Ssolver.same_eq(js, ks, es)) : Tl.Lists(Glance.hints(Plain(i, a, _)), h)
      of_lists(a, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)
    case False{} _:
      of_lists(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)

def or_lists(m: Maybe<&2, V.Glance>, +ks: Names(), +i: S.Instance, +t: V.Tried, -h: Sl.Hint, ok: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g)),
  +hc: K.No(Te.clear.fails(t, ks)), +ht: K.Yes(Te.told.fails(t, ks, i)),
  l: Tl.Lists(V.Fails.hints(V.Tried.fails(t), ks, Te.part.x(ks, t), Sl.Instance.open(i)), h)) -> Tl.Lists(Glance.hints(V.Glance.or(m, ks, u => Plain(i, t, ks))), h):
  match m:
    case None{}:
      of_lists(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, h, hc, ht, l)
    case Some{V.Glance{+js, +clear, +hints}}:
      pick_lists(V.Names.same(js, ks), js, clear, hints, ks, i, t, h, {==}, ok, hc, ht, l)

def looks_ok(t: V.Tried, +i: S.Instance, +ks: Names(), ok: Sp.Tried.Ok(i, t)) -> Sp.Maybe.Every(V.Glance, Te.get.key(ks, t), g => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g)):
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

def best_put(b: V.Best, -hs: Hints(), -h: Sl.Hint, l: Tl.Lists(hs, h)) -> Tl.Lists(V.Best.put(b, hs), h):
  match b:
    case V.Best{_, Some{_}}:
      Inr{l}
    case V.Best{_, None{}}:
      l

def turns_put(ts: List<&2, V.Turn>, +ks: Names(), +rest: Hints(), -h: Sl.Hint, l: Tl.Lists(rest, h)) -> Tl.Lists(V.Turns.hints(ts, ks, rest), h):
  match ts:
    case Nil{}:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      -t1 = Te.append.of2(hints, rest)
      {\{True: best_put(stay, V.Best.put(split, t1), h, best_put(split, t1, h, Tl.app_r(hints, rest, h, l))); \{False: turns_put(more, ks, rest, h, l); \{}}} : @is_it2: Bool -> Tl.Lists(V.Turn.hints.if(is_it2, u => V.Best.put(stay, V.Best.put(split, t1)), v => V.Turns.hints(more, ks, rest)), h)}(V.Names.same(js, ks))

def Says(+k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names()) -> V.Say:
  V.Goals.say(k, i, names, whole, world, more, turns, room, ks)

def goals_clear(k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), h: K.Yes(F.Glance.clear(k))) -> Kk.Found(Says(k, i, names, whole, world, more, turns, room, ks)):
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i)))), i, V.Turns.hints(turns, ks, hints))
      -t1 = V.Tried.say(more, ks, room, v => V.Say.unknown{hs})
      By.bool(clear, b => @h2: K.Yes(b) -> Kk.Found(V.Say.if(b, room, world, u => t1)), h2 => {==}, h2 => K.ff(Kk.Found(t1), h2))(h)

def goals_lists(k: V.Glance, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), -h: Sl.Hint, l: Tl.Lists(Glance.hints(k), h)) -> Answer(Says(k, i, names, whole, world, more, turns, room, ks), h):
  match k:
    case V.Glance{_, +clear, +hints}:
      +ok = Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i))))
      +hs = V.Goals.put(ok, i, V.Turns.hints(turns, ks, hints))
      say_or(clear, room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs}), h, more_or(more, ks, room, v => V.Say.unknown{hs}, h, Inr{{\{True: Inr{turns_put(turns, ks, hints, h, l)}; \{False: turns_put(turns, ks, hints, h, l); \{}}} : @b2: Bool -> Tl.Lists(V.Goals.put(b2, i, V.Turns.hints(turns, ks, hints)), h)}(ok)}))

def row_at(+t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +ok: Sp.Tried.Ok(i, t), +k: List<&2, Word(8n)>, +b: Word(8n), r: Sa.Row(t, Sl.Instance.open(i), ks, k, b)) ->
  Answer(V.Say.if(Te.all.parts(ks, t), room, V.Tried.world(t), u => Says(Co.get.open(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks)), Tl.R(k, b)):
  match r:
    case Tuple{ht, l}:
      +t3 = V.Tried.world(t)
      +t2 = Sp.Names.marked(i)
      -t1 = Says(Co.get.open(t, i, ks), i, t2, whole, t3, more, turns, room, ks)
      say_or(Te.all.parts(ks, t), room, t3, u => t1, Tl.R(k, b),
        By.bool.of(Te.clear.fails(t, ks), clear => Answer(t1, Tl.R(k, b)), ec => (+k2 = Co.get.open(t, i, ks); Inl{goals_clear(k2, i, t2, whole, t3, more, turns, room, ks, (%ec : {F.Glance.clear(k2) == _ : Bool}; Kk.look_is(t, i, Sl.Instance.open(i), t2, Co.Bad(i), ks, ok)))}), ec => goals_lists(Co.get.open(t, i, ks), i, t2, whole, t3, more, turns, room, ks, Tl.R(k, b), or_lists(Te.get.key(ks, t), ks, i, t, Tl.R(k, b), looks_ok(t, i, ks, ok), ec, ht, l))))

# The answer of a compiled instance of the instance
# -------------------------------------------------

def asked_say(c: V.Compiled, +i: S.Instance, +q: S.Question, +room: Bool, +ks: Names(), +ea: Go.Asks(q, Sp.Names.marked(i), ks), rep: Sp.Represents(c, i), -G: V.Say -> Type,
  go: @+t: V.Tried -> @+whole: Bool -> @+more: List<&2, V.Tried> -> @+turns: List<&2, V.Turn> -> Sp.Tried.Ok(i, t) -> {t == St.Compiled.t(c) : V.Tried} ->
    G(V.Say.if(Te.all.parts(ks, t), room, V.Tried.world(t), u => Says(Co.get.open(t, i, ks), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, turns, room, ks)))) -> G(V.Say.of(c, q, room)):
  match c rep:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, _, _, _, tt, _, _}:
      %Equal.sym(S.Instance, j, i, ei) : G(V.Say.of(V.Compiled{_, names, bad, whole, over, t, more, turns}, q, room))
      %Equal.sym(List<&2, Sl.Hint>, bad, Te.bad.book(i, names), eb) : G(V.Say.of(V.Compiled{i, names, _, whole, over, t, more, turns}, q, room))
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : G(V.Say.of(V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), whole, over, t, more, turns}, q, room))
      %Equal.sym(V.Ask, V.Question.ask(q, Sp.Names.marked(i)), V.Ask.goals{ks}, ea) : G(V.Ask.say(_, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, turns, room))
      go(t, whole, more, turns, tt, {==})

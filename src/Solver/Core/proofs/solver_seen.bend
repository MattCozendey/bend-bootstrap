import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ./edit_refs.bend as R
import ./look_near.bend as Ln

# A look at a question
# ====================
#
# The look at a question changes nothing that is said of it: what is kept is what a new look gives.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def same_refl(ks: Names()) -> {V.Names.same(ks, ks) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      K.and.i(Sd.Name.is_eq(k, k), V.Names.same(rest, rest), Np.name.refl(k), same_refl(rest))

def pick_same(-ks: Names(), -g: V.Glance, -new: Unit -> V.Glance, e: {V.Names.same(ks, ks) == True{} : Bool}) -> {V.Glance.pick(V.Names.same(ks, ks), g, new) == g : V.Glance}:
  %Equal.sym(Bool, V.Names.same(ks, ks), True{}, e) : {V.Glance.pick(_, g, new) == g : V.Glance}
  {==}

# a kept look for the same names is taken
def or_kept(clear: Bool, +ks: Names(), +hs: List<&2, Sl.Hint>, -new: Unit -> V.Glance) -> {V.Glance.or(Some{V.Glance.if(clear, ks, u => hs)}, ks, new) == V.Glance.if(clear, ks, u => hs) : V.Glance}:
  match clear:
    case True{}:
      pick_same(ks, V.Glance{ks, True{}, Nil{}}, new, same_refl(ks))
    case False{}:
      pick_same(ks, V.Glance{ks, False{}, hs}, new, same_refl(ks))

def or_new(m: Maybe<&2, V.Glance>, +ks: Names(), -new: Unit -> V.Glance, h: {V.Glance.is_for(m, ks) == False{} : Bool}) -> {V.Glance.or(m, ks, new) == new(Unit{}) : V.Glance}:
  match m:
    case None{}:
      {==}
    case Some{V.Glance{+js, +clear, +hs}}:
      %Equal.sym(Bool, V.Names.same(js, ks), False{}, h) : {V.Glance.pick(_, V.Glance{js, clear, hs}, new) == new(Unit{}) : V.Glance}
      {==}

def look_same(+t: V.Tried, +g: Nm.Trie<V.Glance>, +open: Names(), +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +ks: Names(), +t2: V.Tried, et: {V.Tried.glances(t2) == Nm.Trie.set(V.Glance, V.Names.key(ks), Some{V.Glance.of(t, open, names, bad, ks)}, g) : Nm.Trie<V.Glance>},
  h: {V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks) == False{} : Bool}) -> {V.Glance.get(t2, open, names, bad, ks) == V.Glance.get(t, open, names, bad, ks) : V.Glance}:
  Equal.trans(V.Glance, V.Glance.get(t2, open, names, bad, ks), V.Glance.of(t, open, names, bad, ks), V.Glance.get(t, open, names, bad, ks),
    (%Equal.sym(Nm.Trie<V.Glance>, V.Tried.glances(t2), Nm.Trie.set(V.Glance, V.Names.key(ks), Some{V.Glance.of(t, open, names, bad, ks)}, g), et) :
       {V.Glance.or(Nm.Trie.get(V.Glance, V.Names.key(ks), _), ks, u => V.Glance.of(t2, open, names, bad, ks)) == V.Glance.of(t, open, names, bad, ks) : V.Glance};
     %Equal.sym(Maybe<&2, V.Glance>, Nm.Trie.get(V.Glance, V.Names.key(ks), Nm.Trie.set(V.Glance, V.Names.key(ks), Some{V.Glance.of(t, open, names, bad, ks)}, g)), Some{V.Glance.of(t, open, names, bad, ks)}, Np.get.same(V.Glance, V.Names.key(ks), Some{V.Glance.of(t, open, names, bad, ks)}, g)) :
       {V.Glance.or(_, ks, u => V.Glance.of(t2, open, names, bad, ks)) == V.Glance.of(t, open, names, bad, ks) : V.Glance};
     or_kept(V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), ks, V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t))), u => V.Glance.of(t2, open, names, bad, ks))),
    Equal.sym(V.Glance, V.Glance.get(t, open, names, bad, ks), V.Glance.of(t, open, names, bad, ks), or_new(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks, u => V.Glance.of(t, open, names, bad, ks), h)))

# The answer
# ----------

def put_same(told: Bool, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(),
  h: {V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks) == False{} : Bool}) ->
  {V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, V.Tried.glance.put(told, u => V.Glance.of(t, Sl.Instance.open(i), names, bad, ks), t, ks), more, turns, room) == V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, t, more, turns, room) : V.Say}:
  match told t:
    case False{} t:
      {==}
    case True{} V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs}:
      +t0 : V.Tried = V.Tried{w, x, ps, os, fs, runs, gs}
      +t2 : V.Tried = V.Tried{w, x, ps, os, fs, runs, Nm.Trie.set(V.Glance, V.Names.key(ks), Some{V.Glance.of(t0, Sl.Instance.open(i), names, bad, ks)}, gs)}
      Equal.cong(V.Glance, V.Say, z => V.Say.if(V.Known.all(ks, ps, os), room, w, u => V.Goals.say(z, i, names, whole, w, more, turns, room, ks)),
        V.Glance.get(t2, Sl.Instance.open(i), names, bad, ks), V.Glance.get(t0, Sl.Instance.open(i), names, bad, ks), look_same(t0, gs, Sl.Instance.open(i), names, bad, ks, t2, {==}, h))

def new_same(seen: Bool, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(),
  e: {Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks)) == seen : Bool}) ->
  {V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, V.Tried.glance.new(seen, t, Sl.Instance.open(i), names, bad, None{}, ks), more, turns, room) == V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, t, more, turns, room) : V.Say}:
  match seen:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(V.Tried, V.Tried.glance.new(False{}, t, Sl.Instance.open(i), names, bad, None{}, ks), V.Tried.glance.put(Ln.Told(t, Sl.Instance.open(i), ks), u => V.Glance.of(t, Sl.Instance.open(i), names, bad, ks), t, ks), Ln.new_part(t, Sl.Instance.open(i), names, bad, ks)) :
        {V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, _, more, turns, room) == V.Ask.say(V.Ask.goals{ks}, i, names, bad, whole, t, more, turns, room) : V.Say}
      put_same(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), t, i, names, bad, whole, more, turns, room, ks,
        R.or_r(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks), e))

# after the look at the question a, it is answered as before
def ask_same(a: V.Ask, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool) ->
  {V.Ask.say(a, i, names, bad, whole, V.Ask.glance(a, t, Sl.Instance.open(i), names, bad, None{}), more, turns, room) == V.Ask.say(a, i, names, bad, whole, t, more, turns, room) : V.Say}:
  match a:
    case V.Ask.bad{m}:
      {==}
    case V.Ask.open{at, tag}:
      {==}
    case V.Ask.goals{+ks}:
      new_same(Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks)), t, i, names, bad, whole, more, turns, room, ks, {==})

def none_left(m: Nat, -t: V.Tried, -open: Names(), -names: Nm.Trie<Bool>, -bad: List<&2, Sl.Hint>) -> {V.Tried.glance(m, Nil{}, t, open, names, bad, None{}) == t : V.Tried}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      {==}

def one_same(any: Bool, m: Nat, +q: S.Question, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool) ->
  {V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, V.Tried.glance.if(any, m, [q], t, Sl.Instance.open(i), names, bad), more, turns, room) == V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, t, more, turns, room) : V.Say}:
  match any m:
    case False{} _:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n++p:
      +ns = V.Told.names(V.Tried.fails(t), Sl.Instance.open(i), bad)
      +n = List.length(&2, List<&2, Word(8n)>, ns)
      %Equal.sym(Ln.Near(), V.Tried.near(1n+p, [q], t, Sl.Instance.open(i), names, bad), None{}, Ln.near_one(Nat.is_le(n, V.NEAR()), V.Ask.is_new(V.Question.ask(q, names), t), p, ns, V.Tried.x(t), Nat.add(7n, n), t, names)) :
        {V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, V.Tried.glance(1n+p, [q], t, Sl.Instance.open(i), names, bad, _), more, turns, room) == V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, t, more, turns, room) : V.Say}
      %Equal.sym(V.Tried, V.Tried.glance(p, Nil{}, V.Ask.glance(V.Question.ask(q, names), t, Sl.Instance.open(i), names, bad, None{}), Sl.Instance.open(i), names, bad, None{}), V.Ask.glance(V.Question.ask(q, names), t, Sl.Instance.open(i), names, bad, None{}),
        none_left(p, V.Ask.glance(V.Question.ask(q, names), t, Sl.Instance.open(i), names, bad, None{}), Sl.Instance.open(i), names, bad)) :
        {V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, _, more, turns, room) == V.Ask.say(V.Question.ask(q, names), i, names, bad, whole, t, more, turns, room) : V.Say}
      ask_same(V.Question.ask(q, names), t, i, names, bad, whole, more, turns, room)

# the page of one question looks at it only
def seen_same(c: V.Compiled, +m: Nat, +q: S.Question, +room: Bool) -> {V.Say.of(V.Compiled.glance(c, m, [q]), q, room) == V.Say.of(c, q, room) : V.Say}:
  match c:
    case V.Compiled{+i, +names, +bad, +whole, +over, +t, +more, +turns}:
      one_same(V.Fails.any(V.Tried.fails(t)), m, q, t, i, names, bad, whole, more, turns, room)

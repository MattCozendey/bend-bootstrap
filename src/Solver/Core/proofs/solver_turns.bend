import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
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

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Last(hs: Hints()) -> Bool:
  Lt.Last(hs)

# what the turn tells of its question
def Tells(t: V.Turn, rest: Hints()) -> Hints():
  match t:
    case V.Turn{_, _, _, _, _, hints, _, stay, split}:
      V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)))

def no_same(+a: Names(), +b: Names(), +c: Names(), e: {a == b : Names()}, h: {V.Names.same(b, c) == False{} : Bool}) -> {V.Names.same(a, c) == False{} : Bool}:
  %Equal.sym(Names(), a, b, e) : {V.Names.same(_, c) == False{} : Bool}
  h

def skip(b: Bool, +a: Hints(), +c: Hints(), e: {b == False{} : Bool}) -> {c == V.Turn.hints.if(b, u => a, u => c) : Hints()}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({c == a : Hints()}, Equal.sym(Bool, True{}, False{}, e))

def keep_if(b: Bool, +a: Hints(), -c: Hints(), -d: Hints(), e: {c == d : Hints()}) -> {V.Turn.hints.if(b, u => a, u => c) == V.Turn.hints.if(b, u => a, u => d) : Hints()}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def turn_hints(t: V.Turn, +more: Turns(), +js: Names(), +rest: Hints()) -> {V.Turns.hints(Con{t, more}, js, rest) == V.Turn.hints.if(V.Names.same(T.Turn.ks(t), js), u => Tells(t, rest), u => V.Turns.hints(more, js, rest)) : Hints()}:
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      {==}

def drop_if(b: Bool, +u: V.Turn, +more: Turns(), +ks: Names(), +js: Names(), +rest: Hints(), +eb: {V.Names.same(T.Turn.ks(u), ks) == b : Bool}, +hn: {V.Names.same(ks, js) == False{} : Bool},
  +ih: {V.Turns.hints(T.Turns.drop(more, ks), js, rest) == V.Turns.hints(more, js, rest) : Hints()}) -> {V.Turns.hints(T.Turns.drop.if(b, u, T.Turns.drop(more, ks)), js, rest) == V.Turns.hints(Con{u, more}, js, rest) : Hints()}:
  match b:
    case True{}:
      %Equal.sym(Hints(), V.Turns.hints(Con{u, more}, js, rest), V.Turn.hints.if(V.Names.same(T.Turn.ks(u), js), v => Tells(u, rest), v => V.Turns.hints(more, js, rest)), turn_hints(u, more, js, rest)) : {V.Turns.hints(T.Turns.drop(more, ks), js, rest) == _ : Hints()}
      %skip(V.Names.same(T.Turn.ks(u), js), Tells(u, rest), V.Turns.hints(more, js, rest), no_same(T.Turn.ks(u), ks, js, G.same_eq(T.Turn.ks(u), ks, eb), hn)) : {V.Turns.hints(T.Turns.drop(more, ks), js, rest) == _ : Hints()}
      ih
    case False{}:
      %Equal.sym(Hints(), V.Turns.hints(Con{u, more}, js, rest), V.Turn.hints.if(V.Names.same(T.Turn.ks(u), js), v => Tells(u, rest), v => V.Turns.hints(more, js, rest)), turn_hints(u, more, js, rest)) : {V.Turns.hints(Con{u, T.Turns.drop(more, ks)}, js, rest) == _ : Hints()}
      %Equal.sym(Hints(), V.Turns.hints(Con{u, T.Turns.drop(more, ks)}, js, rest), V.Turn.hints.if(V.Names.same(T.Turn.ks(u), js), v => Tells(u, rest), v => V.Turns.hints(T.Turns.drop(more, ks), js, rest)), turn_hints(u, T.Turns.drop(more, ks), js, rest)) :
        {_ == V.Turn.hints.if(V.Names.same(T.Turn.ks(u), js), v => Tells(u, rest), v => V.Turns.hints(more, js, rest)) : Hints()}
      keep_if(V.Names.same(T.Turn.ks(u), js), Tells(u, rest), V.Turns.hints(T.Turns.drop(more, ks), js, rest), V.Turns.hints(more, js, rest), ih)

# the turns of other names are not touched
def drop_hints(ts: Turns(), +ks: Names(), +js: Names(), +rest: Hints(), +hn: {V.Names.same(ks, js) == False{} : Bool}) -> {V.Turns.hints(T.Turns.drop(ts, ks), js, rest) == V.Turns.hints(ts, js, rest) : Hints()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      drop_if(V.Names.same(T.Turn.ks(u), ks), u, more, ks, js, rest, {==}, hn, drop_hints(more, ks, js, rest, hn))

# the new turn knows what the old ones knew of its names
def Big(+ts: Turns(), +t: V.Turn) -> Type:
  @+rest: Hints() -> Is(Last(V.Turns.hints(ts, T.Turn.ks(t), rest))) -> Is(Last(Tells(t, rest)))

def put_if(b: Bool, +ts: Turns(), +t: V.Turn, +js: Names(), +rest: Hints(), +eb: {V.Names.same(T.Turn.ks(t), js) == b : Bool}, big: {b == True{} : Bool} -> Is(Last(V.Turns.hints(ts, T.Turn.ks(t), rest))) -> Is(Last(Tells(t, rest))), h: Is(Last(V.Turns.hints(ts, js, rest)))) ->
  Is(Last(V.Turn.hints.if(b, u => Tells(t, rest), u => V.Turns.hints(T.Turns.drop(ts, T.Turn.ks(t)), js, rest)))):
  match b:
    case True{}:
      big({==}, (%Equal.sym(Names(), T.Turn.ks(t), js, G.same_eq(T.Turn.ks(t), js, eb)) : Is(Last(V.Turns.hints(ts, _, rest))); h))
    case False{}:
      %Equal.sym(Hints(), V.Turns.hints(T.Turns.drop(ts, T.Turn.ks(t)), js, rest), V.Turns.hints(ts, js, rest), drop_hints(ts, T.Turn.ks(t), js, rest, eb)) : Is(Last(_))
      h

def put_hints(+ts: Turns(), +t: V.Turn, +js: Names(), +rest: Hints(), big: Is(V.Names.same(T.Turn.ks(t), js)) -> Is(Last(V.Turns.hints(ts, T.Turn.ks(t), rest))) -> Is(Last(Tells(t, rest))), h: Is(Last(V.Turns.hints(ts, js, rest)))) -> Is(Last(V.Turns.hints(T.Turns.put(ts, t), js, rest))):
  %Equal.sym(Hints(), V.Turns.hints(Con{t, T.Turns.drop(ts, T.Turn.ks(t))}, js, rest), V.Turn.hints.if(V.Names.same(T.Turn.ks(t), js), u => Tells(t, rest), u => V.Turns.hints(T.Turns.drop(ts, T.Turn.ks(t)), js, rest)), turn_hints(t, T.Turns.drop(ts, T.Turn.ks(t)), js, rest)) : Is(Last(_))
  put_if(V.Names.same(T.Turn.ks(t), js), ts, t, js, rest, {==}, big, h)

# The answers
# -----------

def rest_say(g: V.Glance, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +more2: List<&2, V.Tried>, +ts: Turns(), +ts2: Turns(), +room: Bool, +room2: Bool, +js: Names(),
  go: @hs: Hints() -> @hs2: Hints() -> (Is(Last(hs)) -> Is(Last(hs2))) -> Sa.More<V.Tried.say(more, js, room, u => V.Say.unknown{hs}), V.Tried.say(more2, js, room2, u => V.Say.unknown{hs2})>,
  hh: @+rest: Hints() -> Is(Last(V.Turns.hints(ts, js, rest))) -> Is(Last(V.Turns.hints(ts2, js, rest)))) ->
  Sa.More<V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, ts, room, js), V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more2, ts2, room2, js)>:
  match g:
    case V.Glance{+ks, +clear, +hints}:
      +ok = G.Ok(i, whole, js)
      G.if_more(clear, clear, room, room2, world, world, u => V.Tried.say(more, js, room, v => V.Say.unknown{G.Hs(ok, i, ts, js, V.Glance{ks, clear, hints})}), u => V.Tried.say(more2, js, room2, v => V.Say.unknown{G.Hs(ok, i, ts2, js, V.Glance{ks, clear, hints})}),
        y => y, e => go(V.Goals.put(ok, i, V.Turns.hints(ts, js, hints)), V.Goals.put(ok, i, V.Turns.hints(ts2, js, hints)), y => G.goals_more(ok, i, V.Turns.hints(ts, js, hints), V.Turns.hints(ts2, js, hints), z => hh(hints, z), y)))

# what is said when only the turns change, and worlds come after the ones that are there
def ask_turns(a: V.Ask, +i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +more2: List<&2, V.Tried>, +ts: Turns(), +ts2: Turns(), +room: Bool, +room2: Bool,
  h: @+js: Names() -> Sa.More<V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, ts, room, js), V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more2, ts2, room2, js)>) ->
  Sa.More<V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, ts, room), V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more2, ts2, room2)>:
  match a:
    case V.Ask.bad{+m}:
      Sa.More{h => h, h => h}
    case V.Ask.open{+at, +tag}:
      Sa.More{h => h, h => h}
    case V.Ask.goals{+js}:
      G.if_more(V.Parts.all(js, V.Tried.parts(t)), V.Parts.all(js, V.Tried.parts(t)), room, room2, V.Tried.world(t), V.Tried.world(t), u => V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, ts, room, js),
        u => V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more2, ts2, room2, js), y => y, e => h(js))

# The turn of the names
# ---------------------

def get_ks_if(b: Bool, +u: V.Turn, -r: V.Turn, +ks: Names(), eb: {V.Names.same(T.Turn.ks(u), ks) == b : Bool}, ih: {T.Turn.ks(r) == ks : Names()}) -> {T.Turn.ks(T.Turns.get.if(b, u, r)) == ks : Names()}:
  match b:
    case True{}:
      G.same_eq(T.Turn.ks(u), ks, eb)
    case False{}:
      ih

def get_ks(ts: Turns(), +ks: Names()) -> {T.Turn.ks(T.Turns.get(ts, ks)) == ks : Names()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      get_ks_if(V.Names.same(T.Turn.ks(u), ks), u, T.Turns.get(more, ks), ks, {==}, get_ks(more, ks))

def get_tells_if(b: Bool, +u: V.Turn, +r: V.Turn, -hs: Hints(), +rest: Hints(), ih: {hs == Tells(r, rest) : Hints()}) -> {V.Turn.hints.if(b, v => Tells(u, rest), v => hs) == Tells(T.Turns.get.if(b, u, r), rest) : Hints()}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih

def get_tells(ts: Turns(), +ks: Names(), +rest: Hints()) -> {V.Turns.hints(ts, ks, rest) == Tells(T.Turns.get(ts, ks), rest) : Hints()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+u, +more}:
      %Equal.sym(Hints(), V.Turns.hints(Con{u, more}, ks, rest), V.Turn.hints.if(V.Names.same(T.Turn.ks(u), ks), v => Tells(u, rest), v => V.Turns.hints(more, ks, rest)), turn_hints(u, more, ks, rest)) : {_ == Tells(T.Turns.get(Con{u, more}, ks), rest) : Hints()}
      get_tells_if(V.Names.same(T.Turn.ks(u), ks), u, T.Turns.get(more, ks), V.Turns.hints(more, ks, rest), rest, get_tells(more, ks, rest))

def TurnsOk(+i: S.Instance, ts: Turns()) -> Data:
  Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u))

def get_ok_if(b: Bool, -u: V.Turn, -r: V.Turn, -i: S.Instance, a: Sp.Turn.Ok(i, u), h: Sp.Turn.Ok(i, r)) -> Sp.Turn.Ok(i, T.Turns.get.if(b, u, r)):
  match b:
    case True{}:
      a
    case False{}:
      h

def get_ok(ts: Turns(), +ks: Names(), +i: S.Instance, h: TurnsOk(i, ts)) -> Sp.Turn.Ok(i, T.Turns.get(ts, ks)):
  match ts h:
    case Nil{} _:
      Sp.And{{==}, Sp.And{Unit{}, Sp.And{Unit{}, Unit{}}}}
    case Con{+u, +more} Sp.And{a, h}:
      get_ok_if(V.Names.same(T.Turn.ks(u), ks), u, T.Turns.get(more, ks), i, a, get_ok(more, ks, i, h))

def drop_ok_if(b: Bool, -u: V.Turn, -r: Turns(), -i: S.Instance, a: Sp.Turn.Ok(i, u), h: TurnsOk(i, r)) -> TurnsOk(i, T.Turns.drop.if(b, u, r)):
  match b:
    case True{}:
      h
    case False{}:
      Sp.And{a, h}

def drop_ok(ts: Turns(), +ks: Names(), +i: S.Instance, h: TurnsOk(i, ts)) -> TurnsOk(i, T.Turns.drop(ts, ks)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, +more} Sp.And{a, h}:
      drop_ok_if(V.Names.same(T.Turn.ks(u), ks), u, T.Turns.drop(more, ks), i, a, drop_ok(more, ks, i, h))

# The turn u becomes t: it is of the same names, and it tells what u told
type Grown<-u: V.Turn, -t: V.Turn> is Type:
  Grown{ks: {T.Turn.ks(t) == T.Turn.ks(u) : Names()}, big: @+rest: Hints() -> Is(Last(Tells(u, rest))) -> Is(Last(Tells(t, rest)))}

def grown_then(-u: V.Turn, -t: V.Turn, -v: V.Turn, a: Grown<u, t>, b: Grown<t, v>) -> Grown<u, v>:
  match a b:
    case Grown{k, f} Grown{k2, f2}:
      Grown{Equal.trans(Names(), T.Turn.ks(v), T.Turn.ks(t), T.Turn.ks(u), k2, k), +rest => h => f2(rest, f(rest, h))}

# the turn of a question of the compiled instance is put back
def put_say(+i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +ts: Turns(), +t2: V.Turn, +room: Bool, +room2: Bool, big: @+rest: Hints() -> Is(Last(V.Turns.hints(ts, T.Turn.ks(t2), rest))) -> Is(Last(Tells(t2, rest))), +js: Names()) ->
  Sa.More<V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, ts, room, js), V.Goals.say(G.Got(t, i, js), i, Sp.Names.marked(i), whole, V.Tried.world(t), more, T.Turns.put(ts, t2), room2, js)>:
  rest_say(G.Got(t, i, js), i, whole, V.Tried.world(t), more, more, ts, T.Turns.put(ts, t2), room, room2, js, hs => hs2 => h => G.rest_more(more, js, room, room2, u => V.Say.unknown{hs}, u => V.Say.unknown{hs2}, Sa.More{y => y, h}),
    +rest => h => put_hints(ts, t2, js, rest, e => big(rest), h))

def big_of(+ts: Turns(), +ks: Names(), +t2: V.Turn, g: Grown<T.Turns.get(ts, ks), t2>, +rest: Hints(), h: Is(Last(V.Turns.hints(ts, T.Turn.ks(t2), rest)))) -> Is(Last(Tells(t2, rest))):
  match g:
    case Grown{+e, big}:
      big(rest, (%get_tells(ts, ks, rest) : Is(Last(_)); %Equal.trans(Names(), T.Turn.ks(t2), T.Turn.ks(T.Turns.get(ts, ks)), ks, e, get_ks(ts, ks)) : Is(Last(V.Turns.hints(ts, _, rest))); h))

def Went(+i: S.Instance, c: V.Compiled, +fuel: U32, c2: V.Compiled, +fuel2: U32) -> Type:
  Rw.Went<i, c, fuel, c2, fuel2>

def with_at(+i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: Turns(), +fuel: U32, +fuel2: U32, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Old.Instance.book(i)) : List<&2, Bk.Term>}, tt: Sp.Tried.Ok(i, t), tm: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: TurnsOk(i, turns),
  +t2: V.Turn, ok: Sp.Turn.Ok(i, t2), le: {U32.is_le(fuel2, fuel) == True{} : Bool}, big: @+rest: Hints() -> Is(Last(V.Turns.hints(turns, T.Turn.ks(t2), rest))) -> Is(Last(Tells(t2, rest)))) ->
  Went(i, Co.At(i, t, more, turns), fuel, T.Compiled.with(Co.At(i, t, more, turns), t2), fuel2):
  Rw.Went{Sp.Compiled.Of{{==}, {==}, {==}, eg, {==}, {==}, tt, tm, Sp.And{ok, drop_ok(turns, T.Turn.ks(t2), i, us)}}, le,
    +q => +room => +room2 => ask_turns(V.Question.ask(q, Sp.Names.marked(i)), i, Co.Whole(i), t, more, more, turns, T.Turns.put(turns, t2), room, room2, +js => put_say(i, Co.Whole(i), t, more, turns, t2, room, room2, big, js))}

# The compiled instance, taken apart
# ----------------------------------

def turns_ok(c: V.Compiled, -i: S.Instance, r: Sp.Represents(c, i)) -> TurnsOk(i, T.Compiled.turns(c)):
  match c r:
    case V.Compiled{_, _, _, _, _, _, _, _} Sp.Compiled.Of{_, _, _, _, _, _, _, _, us}:
      us

def Goal(+i: S.Instance, +t2: V.Turn, +fuel: U32, +fuel2: U32, +c: V.Compiled) -> Type:
  Went(i, c, fuel, T.Compiled.with(c, t2), fuel2)

def with_go(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +t2: V.Turn, ok: Sp.Turn.Ok(i, t2), le: {U32.is_le(fuel2, fuel) == True{} : Bool}, big: @+rest: Hints() -> Is(Last(V.Turns.hints(T.Compiled.turns(c), T.Turn.ks(t2), rest))) -> Is(Last(Tells(t2, rest)))) -> Goal(i, t2, fuel, fuel2, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, t2, fuel, fuel2, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(Hints(), bad, V.Hints.bad(Old.Instance.book(i), names), eb) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, t2, fuel, fuel2, V.Compiled{i, names, V.Hints.bad(Old.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Goal(i, t2, fuel, fuel2, V.Compiled{i, _, V.Hints.bad(Old.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
      with_at(i, t, more, turns, fuel, fuel2, eg, tt, ts, us, t2, ok, le, big)

# the turn of ks grew
def with_ok(+i: S.Instance, +c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +fuel2: U32, +ks: Names(), +t2: V.Turn, ok: Sp.Turn.Ok(i, t2), le: {U32.is_le(fuel2, fuel) == True{} : Bool}, g: Grown<T.Turns.get(T.Compiled.turns(c), ks), t2>) -> Goal(i, t2, fuel, fuel2, c):
  with_go(i, c, r, fuel, fuel2, t2, ok, le, +rest => h => big_of(T.Compiled.turns(c), ks, t2, g, rest, h))

# What a proposer gives
# ---------------------

def give_turn(kept: Bool, t: V.Turn, -ps: List<&2, Pr.Proposal>) -> Grown<t, T.Turn.give(kept, t, ps)>:
  match kept t:
    case True{} V.Turn{+ks, +filled, +n, +m, +left, +hints, +paid, +stay, +split}:
      Grown{{==}, rest => h => h}
    case False{} V.Turn{+ks, +filled, +n, +m, +left, +hints, +paid, +stay, +split}:
      Grown{{==}, rest => h => h}

def give_turn_ok(kept: Bool, t: V.Turn, -ps: List<&2, Pr.Proposal>, -i: S.Instance, h: Sp.Turn.Ok(i, t)) -> Sp.Turn.Ok(i, T.Turn.give(kept, t, ps)):
  match kept t:
    case True{} V.Turn{_, _, _, _, _, _, _, _, _}:
      h
    case False{} V.Turn{_, _, _, _, _, _, _, _, _}:
      h

def give_ok(+i: S.Instance, +c: V.Compiled, +r: Sp.Represents(c, i), +fuel: U32, +ks: Names(), +ps: List<&2, Pr.Proposal>) -> Rw.Went<i, c, fuel, T.Compiled.give(c, ks, ps), fuel>:
  +t = T.Turns.get(T.Compiled.turns(c), ks)
  with_ok(i, c, r, fuel, fuel, ks, T.Turn.give(T.Turn.is_kept(t), t, ps), give_turn_ok(T.Turn.is_kept(t), t, ps, i, get_ok(T.Compiled.turns(c), ks, i, turns_ok(c, i, r))), Nums.u32_le_refl(fuel), give_turn(T.Turn.is_kept(t), t, ps))

# What is paid before a step is whole
# -----------------------------------

def pay_turn(t: V.Turn, -units: U32) -> Grown<t, T.Turn.pay(t, units)>:
  match t:
    case V.Turn{+ks, +filled, +n, +m, +left, +hints, +paid, +stay, +split}:
      Grown{{==}, rest => h => h}

def pay_ok(t: V.Turn, -units: U32, -i: S.Instance, h: Sp.Turn.Ok(i, t)) -> Sp.Turn.Ok(i, T.Turn.pay(t, units)):
  match t:
    case V.Turn{_, _, _, _, _, _, _, _, _}:
      h

import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_once.bend as O
import ./solver_page.bend as P
import ./solver_say.bend as Y

# All work adds to what is known
# ==============================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

def Tried.parts(t: V.Tried) -> List<&2, V.Part>:
  match t:
    case V.Tried{_, ps, _, _}:
      ps

def Tried.fails(t: V.Tried) -> List<&2, V.Failed>:
  match t:
    case V.Tried{_, _, fs, _}:
      fs

# the world is the same, and what is known of the names stays: that all are proven, a hint that lasts, and that there is a hint
type Grows<-t: V.Tried, -u: V.Tried> is Type:
  Grows{
    wo: {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>},
    ps: @ks: Names() -> Is(V.Parts.all(ks, Tried.parts(t))) -> Is(V.Parts.all(ks, Tried.parts(u))),
    fs: @ks: Names() -> Is(O.Last(V.Fails.hints(Tried.fails(t), ks))) -> Is(O.Last(V.Fails.hints(Tried.fails(u), ks))),
    an: @ks: Names() -> Is(V.Hints.any(V.Fails.hints(Tried.fails(t), ks))) -> Is(V.Hints.any(V.Fails.hints(Tried.fails(u), ks)))}

def same(-t: V.Tried) -> Grows<t, t>:
  Grows{{==}, ks => h => h, ks => h => h, ks => h => h}

def then(-t: V.Tried, -u: V.Tried, -v: V.Tried, a: Grows<t, u>, b: Grows<u, v>) -> Grows<t, v>:
  match a b:
    case Grows{wt, p, f, a} Grows{wu, q, g, b}:
      Grows{Equal.trans(List<&2, Bk.Term>, V.Tried.world(v), V.Tried.world(u), V.Tried.world(t), wu, wt), +ks => h => q(ks, p(ks, h)), +ks => h => g(ks, f(ks, h)), +ks => h => b(ks, a(ks, h))}

def both_in(a: Bool, -b: Bool, -c: Bool, -d: Bool, h: Is(Bool.and(a, b)), l: Is(a) -> Is(c), r: Is(b) -> Is(d)) -> Is(Bool.and(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, True{}, l({==})) : Is(Bool.and(_, d))
      r(h)
    case False{}:
      K.ff(Is(Bool.and(c, d)), h)

def parts_more(ks: Names(), +p: V.Part, +ps: List<&2, V.Part>, h: Is(V.Parts.all(ks, ps))) -> Is(V.Parts.all(ks, Con{p, ps})):
  match ks:
    case Nil{}:
      h
    case Con{+k, +rest}:
      both_in(V.Parts.has(ps, k), V.Parts.all(rest, ps), Bool.or(V.Part.has(p, k), V.Parts.has(ps, k)), V.Parts.all(rest, Con{p, ps}), h, x => O.or_right(V.Part.has(p, k), V.Parts.has(ps, k), x), x => parts_more(rest, p, ps, x))

def heard(x: V.Heard, +big: Bool, +asked: Names(), +p: V.Part, +ds: List<&2, Bk.Def>, +i: S.Instance, +names: Nm.Trie<Bool>, t: V.Tried) -> Grows<t, V.Tried.heard(x, big, asked, p, ds, i, names, t)>:
  match x t:
    case V.Heard{_, True{}, _} V.Tried{world, +parts, fails, runs}:
      Grows{{==}, +ks => h => parts_more(ks, p, parts, h), ks => h => h, ks => h => h}
    case V.Heard{+why, False{}, +gave_up} V.Tried{world, parts, +fails, runs}:
      Grows{{==}, ks => h => h, +ks => h => O.fails_more(fails, V.Failed.of(asked, Bool.or(big, Bool.not(gave_up)), p, ds, i, names, why), ks, h),
        +ks => h => O.fails_any(fails, V.Failed.of(asked, Bool.or(big, Bool.not(gave_up)), p, ds, i, names, why), ks, h)}

def Grows.world(-t: V.Tried, -u: V.Tried, g: Grows<t, u>) -> {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}:
  match g:
    case Grows{wo, _, _, _}:
      wo

# One unit after the other
# ------------------------

def Work.t(w: V.Work) -> V.Tried:
  match w:
    case V.Work.idle{t}:
      t
    case V.Work.run{t, _}:
      t

def taken(x: V.Taken, -world: List<&2, Bk.Term>, -parts: List<&2, V.Part>, -fails: List<&2, V.Failed>, -runs: List<&2, V.Run>) -> Grows<V.Tried{world, parts, fails, runs}, Work.t(V.Work.taken(x, world, parts, fails))>:
  match x:
    case V.Taken{r, more}:
      Grows{{==}, ks => h => h, ks => h => h, ks => h => h}

def want(ks: Names(), +i: S.Instance, +world: List<&2, Bk.Term>, -parts: List<&2, V.Part>, +fails: List<&2, V.Failed>, +runs: List<&2, V.Run>) -> Grows<V.Tried{world, parts, fails, runs}, Work.t(V.Work.want(ks, i, world, parts, fails, runs))>:
  match ks:
    case Nil{}:
      Grows{{==}, ks => h => h, ks => h => h, ks => h => h}
    case Con{+k, +rest}:
      taken(V.Runs.take(runs, Con{k, rest}, V.Run.new(Con{k, rest}, fails, i, world)), world, parts, fails, runs)

def work_of(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Grows<t, Work.t(V.Work.of(t, i, names, qs, again))>:
  match t:
    case V.Tried{+world, +parts, +fails, +runs}:
      want(V.Want.of(again, qs, names, parts, fails), i, world, parts, fails, runs)

def run(+asked: Names(), +p: V.Part, +big: Bool, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>) -> Grows<t, V.Tried.run(asked, p, big, t, i, names)>:
  heard(V.Part.heard(p, big, i, V.Tried.world(t)), big, asked, p, V.Part.book(p, i, V.Tried.world(t)), i, names, t)

def ran(+asked: Names(), +p: V.Part, +big: Bool, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) ->
  Grows<t, Work.t(V.Work.of(V.Tried.run(asked, p, big, t, i, names), i, names, qs, again))>:
  then(t, V.Tried.run(asked, p, big, t, i, names), Work.t(V.Work.of(V.Tried.run(asked, p, big, t, i, names), i, names, qs, again)),
    run(asked, p, big, t, i, names), work_of(V.Tried.run(asked, p, big, t, i, names), i, names, qs, again))

def pay(r: V.Run, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Grows<t, Work.t(V.Work.pay(r, t, i, names, qs, again))>:
  match r:
    case V.Run{_, _, _, 1n+(1n+left)}:
      same(t)
    case V.Run{+asked, +p, +big, 1n}:
      ran(asked, p, big, t, i, names, qs, again)
    case V.Run{+asked, +p, +big, 0n}:
      ran(asked, p, big, t, i, names, qs, again)

def Worked.t(x: V.Worked) -> V.Tried:
  match x:
    case V.Worked{_, t}:
      t

def wait(t: V.Tried, -r: V.Run) -> Grows<t, V.Tried.wait(t, r)>:
  match t:
    case V.Tried{_, _, _, _}:
      Grows{{==}, ks => h => h, ks => h => h, ks => h => h}

def go(n: Nat, w: V.Work, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Grows<Work.t(w), Worked.t(V.Work.go(n, w, i, names, qs, again))>:
  match n w:
    case n V.Work.idle{+t}:
      same(t)
    case 0n V.Work.run{+t, r}:
      wait(t, r)
    case 1n+m V.Work.run{+t, +r}:
      then(t, Work.t(V.Work.pay(r, t, i, names, qs, again)), Worked.t(V.Work.go(m, V.Work.pay(r, t, i, names, qs, again), i, names, qs, again)),
        pay(r, t, i, names, qs, again), go(m, V.Work.pay(r, t, i, names, qs, again), i, names, qs, again))

def all(n: Nat, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +qs: List<&2, S.Question>, +again: Bool) -> Grows<t, Worked.t(V.Work.all(n, t, i, names, qs, again))>:
  match n:
    case 0n:
      same(t)
    case 1n+(+m):
      then(t, Work.t(V.Work.of(t, i, names, qs, again)), Worked.t(V.Work.go(1n+m, V.Work.of(t, i, names, qs, again), i, names, qs, again)),
        work_of(t, i, names, qs, again), go(1n+m, V.Work.of(t, i, names, qs, again), i, names, qs, again))

# What is said of a question
# --------------------------

def Is.found(y: V.Say) -> Bool:
  match y:
    case V.Say.found{_}:
      True{}
    case V.Say.unknown{_}:
      False{}

# y2 tells all that lasts of y
type More<-y: V.Say, -y2: V.Say> is Type:
  More{f: Is(Is.found(y)) -> Is(Is.found(y2)), g: Is(Y.Good(y)) -> Is(Y.Good(y2))}

def Found.in(ts: List<&2, V.Tried>, +ks: Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{V.Tried{_, ps, _, _}, more}:
      Bool.or(V.Parts.all(ks, ps), Found.in(more, ks))

def found_step(b: Bool, -room: Bool, -world: List<&2, Bk.Term>, -y: V.Say, -r: Bool, e: {Is.found(y) == r : Bool}) -> {Is.found(V.Say.if(b, room, world, u => y)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def good_step(b: Bool, -room: Bool, -world: List<&2, Bk.Term>, -y: V.Say, -r: Bool, e: {Y.Good(y) == r : Bool}) -> {Y.Good(V.Say.if(b, room, world, u => y)) == Bool.or(b, r) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      e

def said_found(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +hs: List<&2, Sl.Hint>) -> {Is.found(V.Tried.say(ts, ks, room, u => V.Say.unknown{hs})) == Found.in(ts, ks) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{V.Tried{+world, +ps, _, _}, +more}:
      found_step(V.Parts.all(ks, ps), room, world, V.Tried.say(more, ks, room, u => V.Say.unknown{hs}), Found.in(more, ks), said_found(more, ks, room, hs))

def said_good(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +hs: List<&2, Sl.Hint>) -> {Y.Good(V.Tried.say(ts, ks, room, u => V.Say.unknown{hs})) == Bool.or(Found.in(ts, ks), O.Last(hs)) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{V.Tried{+world, +ps, _, _}, +more}:
      Equal.trans(Bool, Y.Good(V.Say.if(V.Parts.all(ks, ps), room, world, u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs}))), Bool.or(V.Parts.all(ks, ps), Bool.or(Found.in(more, ks), O.Last(hs))), Bool.or(Bool.or(V.Parts.all(ks, ps), Found.in(more, ks)), O.Last(hs)),
        good_step(V.Parts.all(ks, ps), room, world, V.Tried.say(more, ks, room, u => V.Say.unknown{hs}), Bool.or(Found.in(more, ks), O.Last(hs)), said_good(more, ks, room, hs)),
        O.or_assoc(V.Parts.all(ks, ps), Found.in(more, ks), O.Last(hs)))

def last_goals(ok: Bool, -i: S.Instance, -hs: List<&2, Sl.Hint>) -> {O.Last(V.Goals.put(ok, i, hs)) == Bool.or(ok, O.Last(hs)) : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def last_fuel(hs: List<&2, Sl.Hint>, -k: List<&2, Word(8n)>, -units: U32) -> {O.Last(V.Fuel.if(hs, u => Sl.Hint.fuel{k, units})) == O.Last(hs) : Bool}:
  match hs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def last_twice(m: Maybe<&2, V.Misnamed>, -hs: List<&2, Sl.Hint>) -> {O.Last(V.Twice.put(m, hs)) == O.Last(hs) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{V.Misnamed{True{}, k}}:
      {==}
    case Some{V.Misnamed{False{}, k}}:
      {==}

def last_tried(t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names()) -> {O.Last(V.Tried.hints(t, i, names, ks)) == O.Last(V.Fails.hints(Tried.fails(t), ks)) : Bool}:
  match t:
    case V.Tried{+world, _, +fs, +runs}:
      Equal.trans(Bool, O.Last(V.Tried.hints(V.Tried{world, Nil{}, fs, runs}, i, names, ks)), O.Last(V.Names.hints(ks, names, fs)), O.Last(V.Fails.hints(fs, ks)),
        last_fuel(V.Names.hints(ks, names, fs), V.Name.first(ks), V.Run.units(V.Taken.r(V.Runs.take(runs, ks, V.Run.new(ks, fs, i, world))))),
        last_twice(V.Names.twice(ks, names), V.Fails.hints(fs, ks)))

def found_more(t: V.Tried, u: V.Tried, +more: List<&2, V.Tried>, +ks: Names(), g: Is(V.Parts.all(ks, Tried.parts(t))) -> Is(V.Parts.all(ks, Tried.parts(u))), h: Is(Found.in(Con{t, more}, ks))) -> Is(Found.in(Con{u, more}, ks)):
  match t u:
    case V.Tried{_, +ps, _, _} V.Tried{_, +qs, _, _}:
      O.or_in(V.Parts.all(ks, ps), Found.in(more, ks), V.Parts.all(ks, qs), Found.in(more, ks), h, g, x => x)

def Hints.are(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), t: V.Tried) -> List<&2, Sl.Hint>:
  V.Goals.put(ok, i, V.Tried.hints(t, i, names, ks))

def Lasting(+ok: Bool, t: V.Tried, +ks: Names()) -> Bool:
  Bool.or(ok, O.Last(V.Fails.hints(Tried.fails(t), ks)))

def last_are(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), +t: V.Tried) -> {O.Last(Hints.are(ok, i, names, ks, t)) == Lasting(ok, t, ks) : Bool}:
  Equal.trans(Bool, O.Last(Hints.are(ok, i, names, ks, t)), Bool.or(ok, O.Last(V.Tried.hints(t, i, names, ks))), Lasting(ok, t, ks),
    last_goals(ok, i, V.Tried.hints(t, i, names, ks)),
    Equal.cong(Bool, Bool, b => Bool.or(ok, b), O.Last(V.Tried.hints(t, i, names, ks)), O.Last(V.Fails.hints(Tried.fails(t), ks)), last_tried(t, i, names, ks)))

def Goals.say(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), +t: V.Tried, +more: List<&2, V.Tried>, +room: Bool) -> V.Say:
  V.Tried.say(Con{t, more}, ks, room, u => V.Say.unknown{Hints.are(ok, i, names, ks, t)})

def say_good(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), +t: V.Tried, +more: List<&2, V.Tried>, +room: Bool) ->
  {Y.Good(Goals.say(ok, i, names, ks, t, more, room)) == Bool.or(Found.in(Con{t, more}, ks), Lasting(ok, t, ks)) : Bool}:
  Equal.trans(Bool, Y.Good(Goals.say(ok, i, names, ks, t, more, room)), Bool.or(Found.in(Con{t, more}, ks), O.Last(Hints.are(ok, i, names, ks, t))), Bool.or(Found.in(Con{t, more}, ks), Lasting(ok, t, ks)),
    said_good(Con{t, more}, ks, room, Hints.are(ok, i, names, ks, t)),
    Equal.cong(Bool, Bool, b => Bool.or(Found.in(Con{t, more}, ks), b), O.Last(Hints.are(ok, i, names, ks, t)), Lasting(ok, t, ks), last_are(ok, i, names, ks, t)))

def is_eq(-a: Bool, -b: Bool, e: {a == b : Bool}, h: Is(a)) -> Is(b):
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

def goals_found(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +room: Bool, +room2: Bool, g: Grows<t, u>, h: Is(Is.found(Goals.say(ok, i, names, ks, t, more, room)))) ->
  Is(Is.found(Goals.say(ok, i, names, ks, u, more, room2))):
  match g:
    case Grows{_, gp, _, _}:
      is_eq(Found.in(Con{u, more}, ks), Is.found(Goals.say(ok, i, names, ks, u, more, room2)),
        Equal.sym(Bool, Is.found(Goals.say(ok, i, names, ks, u, more, room2)), Found.in(Con{u, more}, ks), said_found(Con{u, more}, ks, room2, Hints.are(ok, i, names, ks, u))),
        found_more(t, u, more, ks, gp(ks), is_eq(Is.found(Goals.say(ok, i, names, ks, t, more, room)), Found.in(Con{t, more}, ks), said_found(Con{t, more}, ks, room, Hints.are(ok, i, names, ks, t)), h)))

def goals_good(+ok: Bool, +i: S.Instance, +names: Nm.Trie<Bool>, +ks: Names(), +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +room: Bool, +room2: Bool, g: Grows<t, u>, h: Is(Y.Good(Goals.say(ok, i, names, ks, t, more, room)))) ->
  Is(Y.Good(Goals.say(ok, i, names, ks, u, more, room2))):
  match g:
    case Grows{_, gp, gf, _}:
      is_eq(Bool.or(Found.in(Con{u, more}, ks), Lasting(ok, u, ks)), Y.Good(Goals.say(ok, i, names, ks, u, more, room2)),
        Equal.sym(Bool, Y.Good(Goals.say(ok, i, names, ks, u, more, room2)), Bool.or(Found.in(Con{u, more}, ks), Lasting(ok, u, ks)), say_good(ok, i, names, ks, u, more, room2)),
        O.or_in(Found.in(Con{t, more}, ks), Lasting(ok, t, ks), Found.in(Con{u, more}, ks), Lasting(ok, u, ks),
          is_eq(Y.Good(Goals.say(ok, i, names, ks, t, more, room)), Bool.or(Found.in(Con{t, more}, ks), Lasting(ok, t, ks)), say_good(ok, i, names, ks, t, more, room), h),
          x => found_more(t, u, more, ks, gp(ks), x),
          x => O.or_in(ok, O.Last(V.Fails.hints(Tried.fails(t), ks)), ok, O.Last(V.Fails.hints(Tried.fails(u), ks)), x, a => a, gf(ks))))

def ask_more(ask: V.Ask, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +room: Bool, +room2: Bool, a: Grows<t, u>, b: Grows<t, u>) ->
  More<V.Ask.say(ask, i, names, whole, t, more, room), V.Ask.say(ask, i, names, whole, u, more, room2)>:
  match ask:
    case V.Ask.bad{m}:
      More{h => h, h => h}
    case V.Ask.open{at, tag}:
      More{h => h, h => h}
    case V.Ask.goals{+ks}:
      More{
        h => goals_found(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i)))), i, names, ks, t, u, more, room, room2, a, h),
        h => goals_good(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(i)))), i, names, ks, t, u, more, room, room2, b, h)}

def paid_more(x: V.Worked, +t: V.Tried, +i: S.Instance, +names: Nm.Trie<Bool>, +whole: Bool, +more: List<&2, V.Tried>, -fuel: U32, +q: S.Question, +room: Bool, +room2: Bool, a: Grows<t, Worked.t(x)>, b: Grows<t, Worked.t(x)>) ->
  More<V.Say.of(V.Compiled{i, names, whole, t, more}, q, room), V.Say.of(P.Paid.c(V.Paid.of(x, i, names, whole, more, fuel)), q, room2)>:
  match x:
    case V.Worked{n, +u}:
      ask_more(V.Question.ask(q, names), i, names, whole, t, u, more, room, room2, a, b)

# what is said of any question stays when any work is done
def work_more(c: V.Compiled, +fuel: U32, +qs: List<&2, S.Question>, +again: Bool, +q: S.Question, +room: Bool, +room2: Bool) -> More<V.Say.of(c, q, room), V.Say.of(P.Paid.c(V.Compiled.work(c, fuel, qs, again)), q, room2)>:
  match c:
    case V.Compiled{+i, +names, +whole, +t, +more}:
      paid_more(V.Work.all(U32.to_nat(fuel), t, i, names, qs, again), t, i, names, whole, more, fuel, q, room, room2,
        all(U32.to_nat(fuel), t, i, names, qs, again), all(U32.to_nat(fuel), t, i, names, qs, again))

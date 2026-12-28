import Base
import ../ones.bend as Oo
import ../../../Compiler/shared/wasm/kit.bend as K
import ./solver_every.bend as E
import ./solver_last.bend as Lt
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./look_near.bend as Ln
import ./solver_grow.bend as G
import ./solver_page.bend as P
import ./solver_rows.bend as Rw
import ./solver_say.bend as Y
import ./solver_work.bend as W
import ./solver_core.bend as Co
import ../../../solver_contract/proofs/nums.bend as Nums

# A look at a question that is kept
# =================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

# only what is kept of the looks changed
type Looks<-t: V.Tried, -u: V.Tried> is Data:
  Looks{w: {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}, x: {V.Tried.x(u) == V.Tried.x(t) : Sh.Shelf}, p: {V.Tried.parts(u) == V.Tried.parts(t) : List<&2, V.Part>}, f: {V.Tried.fails(u) == V.Tried.fails(t) : List<&2, V.Failed>},
    o: {V.Tried.ones(u) == V.Tried.ones(t) : Nm.Trie<Oo.One>}}

def grows(-t: V.Tried, -u: V.Tried, l: Looks<t, u>) -> G.Grows<t, u>:
  match l:
    case Looks{w, x, +p, +f, +o}:
      G.Grows{w, x,
        ks => h => (%Equal.sym(List<&2, V.Part>, V.Tried.parts(u), V.Tried.parts(t), p) : Is(V.Parts.all(ks, _)); h),
        ks => c => h => (%Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : Is(V.Fails.clear(_, ks, c)); h),
        ks => c => open => h => (%Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : Is(Lt.Last(V.Fails.hints(_, ks, c, open))); h),
        ks => h => (%Equal.sym(List<&2, V.Part>, V.Tried.parts(u), V.Tried.parts(t), p) : Is(V.Known.all(ks, _, V.Tried.ones(u))); %Equal.sym(Nm.Trie<Oo.One>, V.Tried.ones(u), V.Tried.ones(t), o) : Is(V.Known.all(ks, V.Tried.parts(t), _)); h)}

def then(-t: V.Tried, -u: V.Tried, -v: V.Tried, a: Looks<t, u>, b: Looks<u, v>) -> Looks<t, v>:
  match a b:
    case Looks{w, x, p, f, o} Looks{w2, x2, p2, f2, o2}:
      Looks{Equal.trans(List<&2, Bk.Term>, V.Tried.world(v), V.Tried.world(u), V.Tried.world(t), w2, w), Equal.trans(Sh.Shelf, V.Tried.x(v), V.Tried.x(u), V.Tried.x(t), x2, x),
        Equal.trans(List<&2, V.Part>, V.Tried.parts(v), V.Tried.parts(u), V.Tried.parts(t), p2, p), Equal.trans(List<&2, V.Failed>, V.Tried.fails(v), V.Tried.fails(u), V.Tried.fails(t), f2, f),
        Equal.trans(Nm.Trie<Oo.One>, V.Tried.ones(v), V.Tried.ones(u), V.Tried.ones(t), o2, o)}

def Glance.ks(g: V.Glance) -> Names():
  match g:
    case V.Glance{ks, _, _}:
      ks

def Next(i: S.Instance, t: V.Tried, u: V.Tried) -> Data:
  Sp.And<Looks<t, u>, Sp.Tried.Ok(i, u)>

# what waits changes nothing of a look at names of which a run told
def told_same(told: Bool, -clear: Bool, -ks: Names(), hs: List<&2, Sl.Hint>, -l: Unit -> List<&2, Sl.Hint>, -a: Unit -> Sl.Hint, -b: Unit -> Sl.Hint, h: Is(told)) -> {V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, a)) == V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, b)) : V.Glance}:
  match told hs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} hs:
      K.ff({V.Glance.if(clear, ks, u => V.Fuel.if(False{}, hs, l, a)) == V.Glance.if(clear, ks, u => V.Fuel.if(False{}, hs, l, b)) : V.Glance}, h)

def Bare(+x: Sh.Shelf, +fs: List<&2, V.Failed>) -> V.Tried:
  V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}

def Look(+i: S.Instance, t: V.Tried, +ks: Names()) -> V.Glance:
  V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

# a glance is one of its names, so its value says that it is kept well
def kept_ok(g: V.Glance, +i: S.Instance, +x: Sh.Shelf, +fs: List<&2, V.Failed>, +ks: Names(), ek: {Glance.ks(g) == ks : Names()}, h: Is(V.Fails.told(fs, ks, V.Names.part(ks, x), Sl.Instance.open(i))), e: {g == Look(i, Bare(x, fs), ks) : V.Glance}) -> Sp.Glance.Ok(i, x, fs, g):
  match g:
    case V.Glance{+js, clear, hints}:
      +ek = ek
      Sp.And{(%Equal.sym(Names(), js, ks, ek) : Is(V.Fails.told(fs, _, V.Names.part(_, x), Sl.Instance.open(i))); h), (%Equal.sym(Names(), js, ks, ek) : {V.Glance{_, clear, hints} == Look(i, Bare(x, fs), _) : V.Glance}; %ek : {V.Glance{_, clear, hints} == Look(i, Bare(x, fs), ks) : V.Glance}; e)}

def names_if(clear: Bool, -ks: Names(), -hs: Unit -> List<&2, Sl.Hint>) -> {Glance.ks(V.Glance.if(clear, ks, hs)) == ks : Names()}:
  match clear:
    case True{}:
      {==}
    case False{}:
      {==}

def put(told: Bool, +i: S.Instance, t: V.Tried, +ks: Names(), et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)) == told : Bool}, ok: Sp.Tried.Ok(i, t)) -> Next(i, t, V.Tried.glance.put(told, u => Look(i, t, ks), t, ks)):
  match told t ok:
    case False{} t ok:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case True{} V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{en, ex, okp, oko, okf, okr, okg}:
      +c = V.Names.part(ks, x)
      +et = et
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, Sp.Tried.Of{en, ex, okp, oko, okf, okr, E.set(V.Glance, V.Names.key(ks), Look(i, V.Tried{w, x, ps, os, fs, runs, gs}, ks), gs, g => Sp.Glance.Ok(i, x, fs, g),
        kept_ok(Look(i, V.Tried{w, x, ps, os, fs, runs, gs}, ks), i, x, fs, ks, names_if(V.Fails.clear(fs, ks, c), ks, u => V.Tried.hints(V.Tried{w, x, ps, os, fs, runs, gs}, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, c)), et,
          told_same(V.Fails.told(fs, ks, c, Sl.Instance.open(i)), V.Fails.clear(fs, ks, c), ks, V.Names.hints(ks, Sp.Names.marked(i), Co.Bad(i), fs, c, Sl.Instance.open(i)), u => V.Limit.hints(V.Part.book(c, x), Sl.Instance.open(i)),
            u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, Sl.Instance.open(i), U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, os, c)))))},
            u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(Nil{}, 0n, ks, c, Sl.Instance.open(i), U32.to_nat(V.Part.units(c, V.Part.known(0n, Nil{}, Nm.Trie.empty{}, c)))))}, et)), okg)}}

def Good(-near: Ln.Near(), +i: S.Instance, t: V.Tried) -> Data:
  Ln.Good<near, V.Tried.x(t), V.Tried.fails(t), Sl.Instance.open(i), Co.Bad(i)>

def shelf_for(+i: S.Instance, t: V.Tried, ok: Sp.Tried.Ok(i, t)) -> Sp.Shelf.For<V.Tried.x(t), S.Instance.fill(i, V.Tried.world(t))>:
  match t ok:
    case V.Tried{_, _, _, _, _, _, _} Sp.Tried.Of{_, ex, _, _, _, _, _}:
      ex

def new(seen: Bool, +i: S.Instance, +t: V.Tried, +near: Ln.Near(), +ks: Names(), +ok: Sp.Tried.Ok(i, t), g: Good(near, i, t)) -> Next(i, t, V.Tried.glance.new(seen, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near, ks)):
  match seen:
    case True{}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case False{}:
      +told = V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i))
      %Equal.sym(V.Tried, V.Tried.glance.new(False{}, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near, ks), V.Tried.glance.put(told, u => Look(i, t, ks), t, ks),
        Ln.new_is(near, t, S.Instance.fill(i, V.Tried.world(t)), shelf_for(i, t, ok), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, g)) : Next(i, t, _)
      put(told, i, t, ks, {==}, ok)

def ask(a: V.Ask, +i: S.Instance, +t: V.Tried, +near: Ln.Near(), +ok: Sp.Tried.Ok(i, t), g: Good(near, i, t)) -> Next(i, t, V.Ask.glance(a, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near)):
  match a:
    case V.Ask.goals{+ks}:
      new(Bool.or(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), V.Glance.is_for(Nm.Trie.get(V.Glance, V.Names.key(ks), V.Tried.glances(t)), ks)), i, t, near, ks, ok, g)
    case V.Ask.bad{_}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case V.Ask.open{_, _}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}

# a look changes nothing that near depends on
def good_on(-near: Ln.Near(), +i: S.Instance, -t: V.Tried, -u: V.Tried, l: Looks<t, u>, g: Good(near, i, t)) -> Good(near, i, u):
  match l:
    case Looks{_, x, _, f, _}:
      %Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), x) : Ln.Good<near, _, V.Tried.fails(u), Sl.Instance.open(i), Co.Bad(i)>
      %Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : Ln.Good<near, V.Tried.x(t), _, Sl.Instance.open(i), Co.Bad(i)>
      g

def then_next(-i: S.Instance, -t: V.Tried, -u: V.Tried, -v: V.Tried, a: Looks<t, u>, b: Next(i, u, v)) -> Next(i, t, v):
  match b:
    case Sp.And{b, ok}:
      Sp.And{then(t, u, v, a, b), ok}

def look_on(-i: S.Instance, -t: V.Tried, +u: V.Tried, -v: V.Tried, a: Next(i, t, u), go: Looks<t, u> -> Sp.Tried.Ok(i, u) -> Next(i, u, v)) -> Next(i, t, v):
  match a:
    case Sp.And{+l, ok}:
      then_next(i, t, u, v, l, go(l, ok))

def all(m: Nat, qs: List<&2, S.Question>, +i: S.Instance, +t: V.Tried, +near: Ln.Near(), +ok: Sp.Tried.Ok(i, t), +g: Good(near, i, t)) -> Next(i, t, V.Tried.glance(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near)):
  match m qs:
    case 0n _:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case 1n+m Nil{}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case 1n++m Con{+q, +rest}:
      +u = V.Ask.glance(V.Question.ask(q, Sp.Names.marked(i)), t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near)
      look_on(i, t, u, V.Tried.glance(m, rest, u, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near), ask(V.Question.ask(q, Sp.Names.marked(i)), i, t, near, ok, g), l => ok2 => all(m, rest, i, u, near, ok2, good_on(near, i, t, u, l, g)))

def all_if(any: Bool, +m: Nat, +qs: List<&2, S.Question>, +i: S.Instance, +t: V.Tried, ok: Sp.Tried.Ok(i, t)) -> Next(i, t, V.Tried.glance.if(any, m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))):
  match any:
    case True{}:
      all(m, qs, i, t, V.Tried.near(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), ok, Ln.good(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)))
    case False{}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}

# The compiled instance
# ---------------------

def With(+i: S.Instance, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), u, more, turns}

def world_same(-t: V.Tried, -u: V.Tried, -w: List<&2, Bk.Term>, l: Looks<t, u>, e: {V.Tried.world(t) == w : List<&2, Bk.Term>}) -> {V.Tried.world(u) == w : List<&2, Bk.Term>}:
  match l:
    case Looks{ew, _, _, _, _}:
      Equal.trans(List<&2, Bk.Term>, V.Tried.world(u), V.Tried.world(t), w, ew, e)

def over_same(-open: Names(), -t: V.Tried, -u: V.Tried, l: Looks<t, u>) -> {V.Open.over(open, V.Tried.x(t)) == V.Open.over(open, V.Tried.x(u)) : Nm.Trie<Bool>}:
  match l:
    case Looks{_, ex, _, _, _}:
      Equal.cong(Sh.Shelf, Nm.Trie<Bool>, x => V.Open.over(open, x), V.Tried.x(t), V.Tried.x(u), Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), ex))

def went(+i: S.Instance, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), n: Next(i, t, u)) -> Rw.Went<i, With(i, t, t, more, turns), fuel, With(i, t, u, more, turns), fuel>:
  match n:
    case Sp.And{+l, +ok}:
      Rw.Went{
        Sp.Compiled.Of{{==}, {==}, {==}, world_same(t, u, V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)), l, eg), {==},
          over_same(Sl.Instance.open(i), t, u, l), ok, ts, us},
        Nums.u32_le_refl(fuel),
        +q => +room => +room2 => G.ask_more(V.Question.ask(q, Sp.Names.marked(i)), t, u, i, Co.Whole(i), more, turns, room, room2, tt, ok, grows(t, u, l))}

def look_at(+i: S.Instance, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, +m: Nat, +qs: List<&2, S.Question>, eg: {V.Tried.world(t) == V.World.given(Sl.Instance.open(i), Sl.Instance.book(i)) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u))) -> Rw.Went<i, Co.At(i, t, more, turns), fuel, V.Compiled.glance(Co.At(i, t, more, turns), m, qs), fuel>:
  went(i, t, V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), more, turns, fuel, eg, tt, ts, us, all_if(V.Fails.any(V.Tried.fails(t)), m, qs, i, t, tt))

def Goal(+i: S.Instance, +fuel: U32, +m: Nat, +qs: List<&2, S.Question>, +c: V.Compiled) -> Type:
  Rw.Went<i, c, fuel, V.Compiled.glance(c, m, qs), fuel>

# the looks at the questions of a page change nothing of what is said
def look_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +m: Nat, +qs: List<&2, S.Question>) -> Goal(i, fuel, m, qs, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, tt, ts, us}:
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, fuel, m, qs, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, V.Hints.bad(Sl.Instance.book(i), names), eb) : Goal(i, fuel, m, qs, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, V.Names.marked(Sl.Instance.open(i), names), ew) : Goal(i, fuel, m, qs, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), eo) : Goal(i, fuel, m, qs, V.Compiled{i, names, V.Hints.bad(Sl.Instance.book(i), names), V.Names.marked(Sl.Instance.open(i), names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Goal(i, fuel, m, qs, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), V.Open.over(Sl.Instance.open(i), V.Tried.x(t)), t, more, turns})
      look_at(i, t, more, turns, fuel, m, qs, eg, tt, ts, us)

import Base
import ../ones.bend as Oo
import ../../../Shared/proofs/kit.bend as K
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/shared.bend as Sha
import ./terms.bend as Te

# A look at a question that is kept
# =================================

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>


# only what is kept of the looks changed
type Looks<-t: V.Tried, -u: V.Tried> is Data:
  Looks{w: {V.Tried.world(u) == V.Tried.world(t) : List<&2, Bk.Term>}, x: {V.Tried.x(u) == V.Tried.x(t) : Sh.Shelf}, p: {V.Tried.parts(u) == V.Tried.parts(t) : List<&2, V.Part>}, f: {V.Tried.fails(u) == V.Tried.fails(t) : List<&2, V.Failed>},
    o: {V.Tried.ones(u) == V.Tried.ones(t) : Nm.Trie<Oo.One>}}

def grows(-t: V.Tried, -u: V.Tried, l: Looks<t, u>) -> G.Grows<t, u>:
  match l:
    case Looks{w, x, +p, +f, +o}:
      G.Grows{w, x,
        ks => h => (%Equal.sym(List<&2, V.Part>, V.Tried.parts(u), V.Tried.parts(t), p) : K.Yes(V.Parts.all(ks, _)); h),
        ks => c => h => (%Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : K.Yes(V.Fails.clear(_, ks, c)); h),
        ks => c => open => h => (%Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : K.Yes(Lt.Last(V.Fails.hints(_, ks, c, open))); h),
        ks => h => (%Equal.sym(List<&2, V.Part>, V.Tried.parts(u), V.Tried.parts(t), p) : K.Yes(V.Known.all(ks, _, V.Tried.ones(u))); %Equal.sym(Nm.Trie<Oo.One>, V.Tried.ones(u), V.Tried.ones(t), o) : K.Yes(V.Known.all(ks, V.Tried.parts(t), _)); h)}

def Glance.ks(g: V.Glance) -> Names():
  match g:
    case V.Glance{ks, _, _}:
      ks

def Next(i: S.Instance, t: V.Tried, u: V.Tried) -> Data:
  Sp.And<Looks<t, u>, Sp.Tried.Ok(i, u)>

# what waits changes nothing of a look at names of which a run told
def told_same(told: Bool, -clear: Bool, -ks: Names(), hs: List<&2, Sl.Hint>, -l: Unit -> List<&2, Sl.Hint>, -a: Unit -> Sl.Hint, -b: Unit -> Sl.Hint, h: K.Yes(told)) -> {V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, a)) == V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, b)) : V.Glance}:
  match told hs:
    case True{} Nil{}:
      {==}
    case True{} Con{_, _}:
      {==}
    case False{} hs:
      K.ff({V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, a)) == V.Glance.if(clear, ks, u => V.Fuel.if(told, hs, l, b)) : V.Glance}, h)

def Bare(+x: Sh.Shelf, +fs: List<&2, V.Failed>) -> V.Tried:
  V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}

def Look(+i: S.Instance, t: V.Tried, +ks: Names()) -> V.Glance:
  V.Glance.of(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

def put(told: Bool, +i: S.Instance, t: V.Tried, +ks: Names(), et: {Te.told.fails(t, ks, i) == told : Bool}, ok: Sp.Tried.Ok(i, t)) -> Next(i, t, V.Tried.glance.put(told, u => Look(i, t, ks), t, ks)):
  match told t ok:
    case False{} t ok:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case True{} V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{en, ex, okp, oko, okf, okr, okg}:
      +t1 = Sl.Instance.open(i)
      +c = V.Names.part(ks, x)
      +et = et
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, Sp.Tried.Of{en, ex, okp, oko, okf, okr, E.put(V.Glance, gs, Nm.Name.hash(V.Names.key(ks)), Nm.Name.hash(V.Names.key(ks)), V.Names.key(ks), Look(i, t, ks), g => Sp.Glance.Ok(i, x, fs, g), ({\{V.Glance: +js => clear2 => hints => ek3 => e2 => (+ek2 = ek3; Sp.And{(%Equal.sym(Names(), js, ks, ek2) : K.Yes(V.Fails.told(fs, _, V.Names.part(_, x), t1)); et), (%Equal.sym(Names(), js, ks, ek2) : {V.Glance{_, clear2, hints} == Look(i, Bare(x, fs), _) : V.Glance}; %ek2 : {V.Glance{_, clear2, hints} == Look(i, Bare(x, fs), ks) : V.Glance}; e2)}); \{}} : @g2: V.Glance -> @ek3: {Glance.ks(g2) == ks : Names()} -> @e2: {g2 == Look(i, Bare(x, fs), ks) : V.Glance} -> Sp.Glance.Ok(i, x, fs, g2)}(Look(i, t, ks), By.bool(V.Fails.clear(fs, ks, c), clear => {Glance.ks(V.Glance.if(clear, ks, u => V.Tried.hints(t, t1, Sp.Names.marked(i), Co.Bad(i), ks, c))) == ks : Names()}, {==}, {==}), told_same(V.Fails.told(fs, ks, c, t1), V.Fails.clear(fs, ks, c), ks, V.Names.hints(ks, Sp.Names.marked(i), Co.Bad(i), fs, c, t1), u => V.Limit.hints(V.Part.book(c, x), t1), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(runs, 0n, ks, c, t1, U32.to_nat(V.Part.units(c, V.Part.known(0n, ps, os, c)))))}, u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(Nil{}, 0n, ks, c, t1, U32.to_nat(V.Part.units(c, V.Part.known(0n, Nil{}, Nm.Trie.empty{}, c)))))}, et))), okg)}}

def Good(-near: Ln.Near(), +i: S.Instance, t: V.Tried) -> Data:
  Ln.Good<near, V.Tried.x(t), V.Tried.fails(t), Sl.Instance.open(i), Co.Bad(i)>

def ask(a: V.Ask, +i: S.Instance, +t: V.Tried, +near: Ln.Near(), +ok: Sp.Tried.Ok(i, t), g: Good(near, i, t)) -> Next(i, t, V.Ask.glance(a, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near)):
  match a:
    case V.Ask.goals{+ks}:
      By.bool(Bool.or(Te.all.parts(ks, t), V.Glance.is_for(Te.get.key(ks, t), ks)), seen => Next(i, t, V.Tried.glance.new(seen, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near, ks)), Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}, (+told = Te.told.fails(t, ks, i); %Equal.sym(V.Tried, V.Tried.glance.new(False{}, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near, ks), V.Tried.glance.put(told, u => Look(i, t, ks), t, ks), Ln.new_is(near, t, S.Instance.fill(i, V.Tried.world(t)), {\{V.Tried: _ => _ => _ => _ => _ => _ => _ => \{Sp.Tried.Of: _ => ex => _ => _ => _ => _ => _ => ex; \{}}; \{}} : @t2: V.Tried -> @ok2: Sp.Tried.Ok(i, t2) -> Sp.Shelf.For<V.Tried.x(t2), S.Instance.fill(i, V.Tried.world(t2))>}(t, ok), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, g)) : Next(i, t, _); put(told, i, t, ks, {==}, ok)))
    case V.Ask.bad{_}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case V.Ask.open{_, _}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}

def look_on(-i: S.Instance, -t: V.Tried, +u: V.Tried, -v: V.Tried, a: Next(i, t, u), go: Looks<t, u> -> Sp.Tried.Ok(i, u) -> Next(i, u, v)) -> Next(i, t, v):
  match a:
    case Sp.And{+l, ok}:
      {\{Sp.And: b3 => ok2 => Sp.And{{\{Looks: w => x => p => f => o => \{Looks: w2 => x2 => p2 => f2 => o2 => Looks{Equal.trans(List<&2, Bk.Term>, V.Tried.world(v), V.Tried.world(u), V.Tried.world(t), w2, w), (%x : {V.Tried.x(v) == _ : Sh.Shelf}; x2), (%p : {V.Tried.parts(v) == _ : List<&2, V.Part>}; p2), (%f : {V.Tried.fails(v) == _ : List<&2, V.Failed>}; f2), (%o : {V.Tried.ones(v) == _ : Nm.Trie<Oo.One>}; o2)}; \{}}; \{}} : @a2: Looks<t, u> -> @b2: Looks<u, v> -> Looks<t, v>}(l, b3), ok2}; \{}} : @b4: Next(i, u, v) -> Next(i, t, v)}(go(l, ok))

def all(m: Nat, qs: List<&2, S.Question>, +i: S.Instance, +t: V.Tried, +near: Ln.Near(), +ok: Sp.Tried.Ok(i, t), +g: Good(near, i, t)) -> Next(i, t, V.Tried.glance(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), near)):
  match m qs:
    case 0n _:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case 1n+m Nil{}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}
    case 1n++m Con{+q, +rest}:
      +t2 = Sp.Names.marked(i)
      +t1 = Sl.Instance.open(i)
      +u = V.Ask.glance(V.Question.ask(q, t2), t, t1, t2, Co.Bad(i), near)
      look_on(i, t, u, V.Tried.glance(m, rest, u, t1, t2, Co.Bad(i), near), ask(V.Question.ask(q, t2), i, t, near, ok, g), l => ok2 => all(m, rest, i, u, near, ok2, {\{Looks: _ => x => _ => f => _ => (%Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), x) : Ln.Good<near, _, V.Tried.fails(u), t1, Co.Bad(i)>; %Equal.sym(List<&2, V.Failed>, V.Tried.fails(u), V.Tried.fails(t), f) : Ln.Good<near, V.Tried.x(t), _, t1, Co.Bad(i)>; g); \{}} : @l2: Looks<t, u> -> Good(near, i, u)}(l)))

def all_if(any: Bool, +m: Nat, +qs: List<&2, S.Question>, +i: S.Instance, +t: V.Tried, ok: Sp.Tried.Ok(i, t)) -> Next(i, t, V.Tried.glance.if(any, m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i))):
  match any:
    case True{}:
      all(m, qs, i, t, V.Tried.near(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), ok, Ln.good(m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)))
    case False{}:
      Sp.And{Looks{{==}, {==}, {==}, {==}, {==}}, ok}

# The compiled instance
# ---------------------

def With(+i: S.Instance, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>) -> V.Compiled:
  V.Compiled{i, Sp.Names.marked(i), Co.Bad(i), Co.Whole(i), Te.over.open(i, t), u, more, turns}

def went(+i: S.Instance, +t: V.Tried, +u: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +fuel: U32, eg: {V.Tried.world(t) == Te.given.open(i) : List<&2, Bk.Term>}, +tt: Sp.Tried.Ok(i, t),
  ts: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t)), us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), n: Next(i, t, u)) -> Rw.Went<i, With(i, t, t, more, turns), fuel, With(i, t, u, more, turns), fuel>:
  match n:
    case Sp.And{+l, +ok}:
      Rw.Went{
        Sp.Compiled.Of{{==}, {==}, {==}, {\{Looks: ew => _ => _ => _ => _ => (%eg : {V.Tried.world(u) == _ : List<&2, Bk.Term>}; ew); \{}} : @l2: Looks<t, u> -> {V.Tried.world(u) == Te.given.open(i) : List<&2, Bk.Term>}}(l), {==},
          {\{Looks: _ => ex => _ => _ => _ => Equal.cong(Sh.Shelf, Nm.Trie<Bool>, x => V.Open.over(Sl.Instance.open(i), x), V.Tried.x(t), V.Tried.x(u), Equal.sym(Sh.Shelf, V.Tried.x(u), V.Tried.x(t), ex)); \{}} : @l3: Looks<t, u> -> {Te.over.open(i, t) == Te.over.open(i, u) : Nm.Trie<Bool>}}(l), ok, ts, us},
        Nums.u32_le_refl(fuel),
        q => room => room2 => G.ask_more(V.Question.ask(q, Sp.Names.marked(i)), t, u, i, Co.Whole(i), more, turns, room, room2, tt, ok, grows(t, u, l))}

def Goal(+i: S.Instance, +fuel: U32, +m: Nat, +qs: List<&2, S.Question>, +c: V.Compiled) -> Type:
  Rw.Went<i, c, fuel, V.Compiled.glance(c, m, qs), fuel>

# the looks at the questions of a page change nothing of what is said
def look_ok(+i: S.Instance, c: V.Compiled, r: Sp.Represents(c, i), +fuel: U32, +m: Nat, +qs: List<&2, S.Question>) -> Goal(i, fuel, m, qs, c):
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, +over, +t, +more, +turns} Sp.Compiled.Of{ei, +en, eb, eg, ew, eo, +tt, ts, us}:
      %Equal.sym(S.Instance, j, i, ei) : Goal(i, fuel, m, qs, V.Compiled{_, names, bad, whole, over, t, more, turns})
      %Equal.sym(List<&2, Sl.Hint>, bad, Te.bad.book(i, names), eb) : Goal(i, fuel, m, qs, V.Compiled{i, names, _, whole, over, t, more, turns})
      %Equal.sym(Bool, whole, Te.marked.open(i, names), ew) : Goal(i, fuel, m, qs, V.Compiled{i, names, Te.bad.book(i, names), _, over, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, over, Te.over.open(i, t), eo) : Goal(i, fuel, m, qs, V.Compiled{i, names, Te.bad.book(i, names), Te.marked.open(i, names), _, t, more, turns})
      %Equal.sym(Nm.Trie<Bool>, names, Sp.Names.marked(i), en) : Goal(i, fuel, m, qs, V.Compiled{i, _, V.Hints.bad(Sl.Instance.book(i), _), V.Names.marked(Sl.Instance.open(i), _), Te.over.open(i, t), t, more, turns})
      went(i, t, V.Tried.glance.if(V.Fails.any(V.Tried.fails(t)), m, qs, t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i)), more, turns, fuel, eg, tt, ts, us, all_if(V.Fails.any(V.Tried.fails(t)), m, qs, i, t, tt))

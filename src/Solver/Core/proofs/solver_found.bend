import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_every.bend as Se
import ./solver_check.bend as Ck
import ./solver_part.bend as Pt
import ./fails_known.bend as Fk
import ./keep_parts.bend as Kp
import ./hint_part.bend as Hq
import ./ones_known.bend as Ok
import ./laws.bend as La
import ../ones.bend as O
import ../../../Theory/proofs/part.bend as Pa
import ./part_proof.bend as Pp
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# A found is true
# ===============
#
# A question that gets a found asks only that some defs are proven, and each of them is in a part that the core accepts
# in one world. Law.Piece makes this part a good book.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

def position_eq(p: D.Position, q: D.Position, +e: K.Yes(D.Position.is_eq(p, q))) -> {p == q : D.Position}:
  match p q:
    case D.Position{+k, +c} D.Position{+n, +d}:
      %Np.name.eq(k, n, K.and.l(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {p == D.Position{_, d} : D.Position}
      %{\{D.Claim.Proven: \{D.Claim.Proven: e2 => {==}; \{D.Claim.True: e2 => K.ff({D.Claim.Proven{} == D.Claim.True{} : D.Claim}, e2); \{}}}; \{D.Claim.True: \{D.Claim.True: e2 => {==}; \{D.Claim.Proven: e2 => K.ff({D.Claim.True{} == D.Claim.Proven{} : D.Claim}, e2); \{}}}; \{}}} : @a2: D.Claim -> @b2: D.Claim -> @e2: K.Yes(D.Claim.is_eq(a2, b2)) -> {a2 == b2 : D.Claim}}(c, d, K.and.r(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {p == D.Position{k, _} : D.Position}
      {==}

def Position.k(p: D.Position) -> Name():
  match p:
    case D.Position{k, _}:
      k

# What a question asks
# --------------------

def Ask.is_goals(a: V.Ask) -> Bool:
  match a:
    case V.Ask.goals{_}:
      True{}
    case V.Ask.bad{_}:
      False{}
    case V.Ask.open{_, _}:
      False{}

def Ask.ks(a: V.Ask) -> Names():
  match a:
    case V.Ask.goals{ks}:
      ks
    case _:
      Nil{}
def not_goals(-G: Type, -a: V.Ask, -ks: Names(), e: {a == V.Ask.goals{ks} : V.Ask}, f: K.No(Ask.is_goals(a))) -> G:
  K.ft(G, (%e : {Ask.is_goals(_) == False{} : Bool}; f))

def Tag.is_goal(p: D.Position, t: Contract.Tag) -> Bool:
  match p t:
    case D.Position{_, D.Claim.Proven{}} Contract.Obey{}:
      True{}
    case _ _:
      False{}

# the names of a goal and of the rest
type Goal<-p: D.Position, -t: Contract.Tag, -rest: V.Ask, -ks: Names()> is Data:
  Goal{more: Names(), er: {rest == V.Ask.goals{more} : V.Ask}, es: {ks == Sd.Names.put_if(Tag.is_goal(p, t), Position.k(p), more) : Names()}}

def goal(p: D.Position, t: Contract.Tag, +rest: V.Ask, +ks: Names(), e: {V.Ask.goal(p, t, rest) == V.Ask.goals{ks} : V.Ask}) -> Goal<p, t, rest, ks>:
  match p t:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}:
      match rest:
        case V.Ask.goals{+more}:
          Goal{more, {==}, Equal.sym(Names(), Con{k, more}, ks, (%e : {Ask.ks(V.Ask.goals{Con{k, more}}) == Ask.ks(_) : Names()}; {==}))}
        case V.Ask.bad{+m}:
          not_goals(Goal<D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest, ks>, rest, ks, e, {==})
        case V.Ask.open{+at, +tag}:
          not_goals(Goal<D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest, ks>, rest, ks, e, {==})
    case D.Position{_, D.Claim.Proven{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case D.Position{_, D.Claim.Proven{}} Contract.Ignore{}:
      Goal{ks, e, {==}}
    case D.Position{_, D.Claim.True{}} Contract.Obey{}:
      Goal{ks, e, {==}}
    case D.Position{_, D.Claim.True{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case D.Position{_, D.Claim.True{}} Contract.Ignore{}:
      Goal{ks, e, {==}}

# a tag that looks hard is not hard when it is read again
type Strip<-looks: Bool, -p: D.Position, -q: D.Question, -rest: V.Ask, -ks: Names()> is Data:
  Strip{e: {rest == V.Ask.goals{ks} : V.Ask}, f: K.No(Bool.and(looks, V.Tag.is_hard(p, D.tag(q, p))))}

def strip(looks: Bool, +p: D.Position, +q: D.Question, -rest: V.Ask, +ks: Names(), e: {V.Hard.again(looks, p, q, rest) == V.Ask.goals{ks} : V.Ask}) -> Strip<looks, p, q, rest, ks>:
  match looks:
    case False{}:
      Strip{e, {==}}
    case True{}:
      -t2: V.Ask = V.Ask.goals{ks}
      +t1 = V.Tag.is_hard(p, D.tag(q, p))
      +x = By.bool(t1, b => @e2: {V.Ask.if(b, p, D.tag(q, p), rest) == t2 : V.Ask} -> Sp.And<{rest == t2 : V.Ask}, K.No(b)>, e2 => not_goals(Sp.And<{rest == t2 : V.Ask}, K.No(True{})>, V.Ask.open{p, D.tag(q, p)}, ks, e2, {==}), e2 => Sp.And{e2, {==}})(e)
      Strip{Se.And.l({rest == t2 : V.Ask}, K.No(t1), x), Se.And.r({rest == t2 : V.Ask}, K.No(t1), x)}

# the tag t of the position asks nothing, or it asks that a def of the names is proven
type Asks<-ks: Names(), -at: D.Position, -t: Contract.Tag> is Data:
  Asks.none{e: {Contract.Ignore{} == t : Contract.Tag}}
  Asks.goal{k: Name(), ep: {D.Position{k, D.Claim.Proven{}} == at : D.Position}, et: {Contract.Obey{} == t : Contract.Tag}, h: K.Yes(Th.Names.has(ks, k))}

def Has(ks: Names(), k: Name()) -> Data:
  K.Yes(Th.Names.has(ks, k))
def sub(b: Bool, +k: Name(), +more: Names(), -ks: Names(), es: {ks == Sd.Names.put_if(b, k, more) : Names()}, +j: Name(), +h: Has(more, j)) -> Has(ks, j):
  %Equal.sym(Names(), ks, Sd.Names.put_if(b, k, more), es) : Has(_, j)
  By.bool(b, b2 => Has(Sd.Names.put_if(b2, k, more), j), Bo.or.r(Sd.Name.is_eq(k, j), Th.Names.has(more, j), h), h)

def wider(-more: Names(), -ks: Names(), -at: D.Position, -t: Contract.Tag, x: Asks<more, at, t>, sub: @j: Name() -> Has(more, j) -> Has(ks, j)) -> Asks<ks, at, t>:
  match x:
    case Asks.none{_}:
      x
    case Asks.goal{+k, ep, et, h}:
      Asks.goal{k, ep, et, sub(k, h)}

# the tag of the first one of the question that names the position
def here(p: D.Position, t: Contract.Tag, +ks: Names(), +more: Names(), f: K.No(Bool.and(V.Tag.is_hard(p, t), V.Tag.is_hard(p, t))), es: {ks == Sd.Names.put_if(Tag.is_goal(p, t), Position.k(p), more) : Names()}) -> Asks<ks, p, t>:
  match p t:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}:
      Asks.goal{k, {==}, {==}, (%Equal.sym(Names(), ks, Con{k, more}, es) : Has(_, k); Bo.or.l(Sd.Name.is_eq(k, k), Th.Names.has(more, k), Np.name.refl(k)))}
    case D.Position{+k, D.Claim.Proven{}} Contract.Break{}:
      K.ft(Asks<ks, p, t>, f)
    case D.Position{_, D.Claim.Proven{}} Contract.Ignore{}:
      Asks.none{{==}}
    case D.Position{+k, D.Claim.True{}} Contract.Obey{}:
      K.ft(Asks<ks, p, t>, f)
    case D.Position{+k, D.Claim.True{}} Contract.Break{}:
      K.ft(Asks<ks, p, t>, f)
    case D.Position{_, D.Claim.True{}} Contract.Ignore{}:
      Asks.none{{==}}

def tags_goal(+p: D.Position, +t0: Contract.Tag, +rest: List<&2, D.Asked>, +q: D.Question, +ks: Names(), +at: D.Position, -t: Contract.Tag,
  f: K.No(Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, D.tag(q, p)))), g: Goal<p, t0, V.Asked.ask(rest, q), ks>,
  et: {D.Asked.tag(Con{D.Asked{p, t0}, rest}, at, Contract.Ignore{}) == t : Contract.Tag}, +eq: {D.tag(q, at) == t : Contract.Tag},
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> {D.Asked.tag(rest, at, Contract.Ignore{}) == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match g:
    case Goal{+more, er, +es}:
      By.bool.of(D.Position.is_eq(p, at), b => @+et2: {D.Asked.tag.if(b, t0, D.Asked.tag(rest, at, Contract.Ignore{})) == t : Contract.Tag} -> Asks<ks, at, t>, eb => +et2 => (+pe = position_eq(p, at, eb); +te : {D.tag(q, p) == t0 : Contract.Tag} = (%Equal.sym(D.Position, p, at, pe) : {D.tag(q, _) == t0 : Contract.Tag}; (%Equal.sym(Contract.Tag, t0, t, et2) : {D.tag(q, at) == _ : Contract.Tag}; eq)); %et2 : Asks<ks, at, _>; %pe : Asks<ks, _, t0>; here(p, t0, ks, more, (%te : K.No(Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, _))); f), es)), eb => et2 => wider(more, ks, at, t, ih(more, er)(et2, eq), j => h => sub(Tag.is_goal(p, t0), Position.k(p), more, ks, es, j, h)))(et)

def tags_strip(+p: D.Position, +t0: Contract.Tag, +rest: List<&2, D.Asked>, +q: D.Question, +ks: Names(), +at: D.Position, -t: Contract.Tag,
  s: Strip<V.Tag.is_hard(p, t0), p, q, V.Ask.goal(p, t0, V.Asked.ask(rest, q)), ks>,
  et: {D.Asked.tag(Con{D.Asked{p, t0}, rest}, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> {D.Asked.tag(rest, at, Contract.Ignore{}) == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match s:
    case Strip{e, f}:
      tags_goal(p, t0, rest, q, ks, at, t, f, goal(p, t0, V.Asked.ask(rest, q), ks, e), et, eq, ih)

def tags(asked: List<&2, D.Asked>, +q: D.Question, +ks: Names(), +at: D.Position, -t: Contract.Tag, e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask},
  et: {D.Asked.tag(asked, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag}) -> Asks<ks, at, t>:
  match asked:
    case Nil{}:
      Asks.none{et}
    case Con{D.Asked{+p, +t0}, +rest}:
      tags_strip(p, t0, rest, q, ks, at, t, strip(V.Tag.is_hard(p, t0), p, q, V.Ask.goal(p, t0, V.Asked.ask(rest, q)), ks, e), et, eq,
        more => er => e1 => e2 => tags(rest, q, more, at, t, er, e1, e2))

def rest_goals(m: Maybe<&2, V.Misnamed>, +asked: List<&2, D.Asked>, r: Contract.Tag, +ks: Names(), +at: D.Position, e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> Asks<ks, at, D.tag(D.Question{asked, r}, at)>:
  match m r:
    case Some{+m} +r:
      not_goals(Asks<ks, at, D.tag(D.Question{asked, r}, at)>, V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      tags(asked, D.Question{asked, r}, ks, at, D.tag(D.Question{asked, r}, at), e, {==}, {==})
    case None{} Contract.Obey{}:
      not_goals(Asks<ks, at, D.tag(D.Question{asked, r}, at)>, V.Ask.open{V.Asked.other(asked), r}, ks, e, {==})
    case None{} Contract.Break{}:
      not_goals(Asks<ks, at, D.tag(D.Question{asked, r}, at)>, V.Ask.open{V.Asked.other(asked), r}, ks, e, {==})

# a question that asks for the defs ks asks nothing else
def question(q: D.Question, +names: Nm.Trie<Bool>, +ks: Names(), +at: D.Position, e: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> Asks<ks, at, D.tag(q, at)>:
  match q:
    case D.Question{+asked, r}:
      rest_goals(V.Asked.bad(asked, names), asked, r, ks, at, e)

# The part of a def
# -----------------

# where the proof of a name comes from: a part that has it, or a 1 of its own
type Home<-i: D.Instance, -w: List<&2, Bk.Term>, -j: Name()> is Type:
  Home{p: V.Part, has: K.Yes(V.Part.has(p, j)), ok: Sp.Part.Ok(i, w, p)}
  Home.one{s: Nm.Trie<Bool>, x: Sp.Stood<D.Instance.fill(i, w), j, s>}

def home(ps: List<&2, V.Part>, -i: D.Instance, -w: List<&2, Bk.Term>, +j: Name(), h: K.Yes(V.Parts.has(ps, j)), ev: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) -> Home<i, w, j>:
  match ps ev:
    case Nil{} ev:
      K.ff(Home<i, w, j>, h)
    case Con{+p, +rest} Sp.And{ok, more}:
      By.bool.of(V.Part.has(p, j), b => @h2: K.Yes(Bool.or(b, V.Parts.has(rest, j))) -> Home<i, w, j>, eb => h2 => Home{p, eb, ok}, eb => h2 => home(rest, i, w, j, h2, more))(h)

# The def in its part
# -------------------

def Named(ds: List<&2, Bk.Def>, +j: Name()) -> Data:
  K.Yes(Te.is_some.of2(ds, j))

def fill_named(ds: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +j: Name(), h: Named(ds, j)) -> Named(D.Defs.fill(ds, open, w), j):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Sd.Name.is_eq(k, j), b => @h2: K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{k, T, v, o}, Ev.Book.get(rest, j)))) -> K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Te.Def.body(k, T, open, w, v, o), Ev.Book.get(D.Defs.fill(rest, open, w), j)))), h2 => {==}, h2 => fill_named(rest, open, w, j, h2))(h)

def keep_step(b: Bool, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: List<&2, Bk.Def>, +ks: Names(), +j: Name(), +eb: {Sd.Name.is_eq(k, j) == b : Bool}, hk: Has(ks, j),
  h: K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{k, T, v, o}, Ev.Book.get(rest, j)))), ih: Named(rest, j) -> Named(D.Defs.keep(rest, ks), j)) ->
  Named(Te.if.has(ks, k, T, v, o, rest), j):
  match b:
    case True{}:
      +hk2 : Has(ks, k) = (%Equal.sym(Name(), k, j, Np.name.eq(k, j, eb)) : Has(ks, _); hk)
      %Equal.sym(Bool, Th.Names.has(ks, k), b, hk2) : Named(D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), j)
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), b, eb) : {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(_, Bk.Def{k, T, v, o}, Ev.Book.get(D.Defs.keep(rest, ks), j))) == b : Bool}
      {==}
    case False{}:
      {\{True: (%Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, eb) : K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(_, Bk.Def{k, T, v, o}, Ev.Book.get(D.Defs.keep(rest, ks), j)))); ih(h)); \{False: ih(h); \{}}} : @m2: Bool -> Named(Te.if.Def(m2, k, T, v, o, rest, ks), j)}(Th.Names.has(ks, k))

def keep_named(ds: List<&2, Bk.Def>, +ks: Names(), +j: Name(), +hk: Has(ks, j), h: Named(ds, j)) -> Named(D.Defs.keep(ds, ks), j):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_step(Sd.Name.is_eq(k, j), k, T, v, o, rest, ks, j, {==}, hk, h, a => keep_named(rest, ks, j, hk, a))

# the def of the name k is proven when the core that stays said 1 of it: at the index of its def, what the core said is known
def kept_pick(+ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +i: Nat, +k: Name(), +e: {Pa.drop(ds, i) == rest : List<&2, Bk.Def>},
  m: K.Yes(Te.is_some.of2(rest, k)), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>) -> D.Proven<ds, k>:
  match rest:
    case Nil{}:
      K.ff(D.Proven<ds, k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      By.bool.of(Sd.Name.is_eq(n, k), b => @m2: K.Yes(Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k)))) -> D.Proven<ds, k>, +eb => m2 => (+en : {n == k : Name()} = Np.name.eq(n, k, eb); +at = Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e); Hq.of_at(ds, i, k, n, T, v, o, at, en, La.good_of(ds, i, Hq.of_known(ds, i, Ok.stood_known(ds, i, k, Bk.Def{n, T, v, o}, s, en, at, x))))), eb => m2 => kept_pick(ds, r, 1n+i, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), m2, s, x))(m)

def kept_proven(+ds: List<&2, Bk.Def>, +k: Name(), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, m: K.Yes(Te.is_some.of2(ds, k))) -> D.Proven<ds, k>:
  kept_pick(ds, ds, 0n, k, Pa.drop_zero(ds), m, s, x)

def part_proven(+i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), x: Home<i, w, j>, h: Named(D.Instance.fill(i, w), j)) -> D.Proven<D.Instance.fill(i, w), j>:
  match x:
    case Home.one{+s, y}:
      kept_proven(D.Instance.fill(i, w), j, s, y, h)
    case Home{V.Part{+ks, _}, has, Sp.And{+em, g}}:
      +hk : Has(ks, j) = (%Ck.marks(ks, j) : K.Yes(_); %em : K.Yes(Y.Marks.has(j, _)); has)
      Hq.piece_proven(D.Instance.fill(i, w), ks, j, hk, h, g)

# A 1 that stands
# ---------------

# a 1 that stands is one of a small book, or one of the core that stays, which is one of a small book too
def one_home(m: Maybe<&2, O.One>, +i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), h: K.Yes(O.One.stands(m)), x: Sp.One.Ok(D.Instance.fill(i, w), j, m)) -> Home<i, w, j>:
  match m:
    case Some{O.One{+s, _, True{}}}:
      Home.one{s, x}
    case Some{O.One{_, _, False{}}}:
      K.ff(Home<i, w, j>, h)
    case Some{O.One.kept{}}:
      +y : Sp.Kept.At<D.Instance.fill(i, w), j> = x
      Home.one{V.Marks.of(Sp.Kept.At.ks(D.Instance.fill(i, w), j, y)), Ok.kept_stood(D.Instance.fill(i, w), j, y)}
    case None{}:
      K.ff(Home<i, w, j>, h)

# each name of the question is in a part, or has a 1 that stands
def known_has(ks: Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +j: Name(), +all: K.Yes(V.Known.all(ks, ps, os)), h: Has(ks, j)) -> K.Yes(Te.or.has(ps, j, os)):
  match ks:
    case Nil{}:
      K.ff(K.Yes(Te.or.has(ps, j, os)), h)
    case Con{+k, +rest}:
      By.bool.of(Sd.Name.is_eq(k, j), b2 => @h2: K.Yes(Te.or.of2(b2, rest, j)) -> K.Yes(Te.or.has(ps, j, os)), eb => h2 => (%Np.name.eq(k, j, eb) : K.Yes(Bool.or(V.Parts.has(ps, _), O.Ones.has(os, _))); K.and.l(Te.or.has(ps, k, os), V.Known.all(rest, ps, os), all)), eb => h2 => known_has(rest, ps, os, j, K.and.r(Te.or.has(ps, k, os), V.Known.all(rest, ps, os), all), h2))(h)

# The question in the world
# -------------------------

# the question asks for the defs of some names, and each one is in a part that the core accepts in the world
type Valid<-i: D.Instance, -q: D.Question, -w: List<&2, Bk.Term>> is Data:
  Valid{
    names: Nm.Trie<Bool>, en: {names == V.Names.of(Sl.Defs.names(Sl.Instance.book(i))) : Nm.Trie<Bool>}, ks: Names(), x: Sh.Shelf, sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, ps: List<&2, V.Part>,
    os: Nm.Trie<O.One>, fs: List<&2, V.Failed>,
    ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, has: K.Yes(Bool.or(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x)))),
    okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))}

def home_of(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ks: Names(), +j: Name(), +hj: Has(ks, j), hb: Named(D.Instance.fill(i, w), j),
  okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), h: K.Yes(Bool.or(V.Known.all(ks, ps, os), Te.clear.part(fs, ks, x)))) -> Home<i, w, j>:
  +t1 = D.Instance.fill(i, w)
  By.bool.of(V.Known.all(ks, ps, os), b => @h3: K.Yes(Bool.or(b, Te.clear.part(fs, ks, x))) -> Home<i, w, j>, eb => h3 => By.bool.of(V.Parts.has(ps, j), b2 => @h2: K.Yes(Bool.or(b2, O.Ones.has(os, j))) -> Home<i, w, j>, eb2 => h2 => home(ps, i, w, j, eb2, okp), eb2 => h2 => one_home(Nm.Trie.get(O.One, j, os), i, w, j, h2, Ok.get_ok(os, t1, j, oko)))(known_has(ks, ps, os, j, eb, hj)), eb => h3 => (+cs = Pt.C(x, ks); Home{V.Part{cs, V.Marks.of(cs)}, (%Equal.sym(Bool, Y.Marks.has(j, V.Marks.of(cs)), Th.Names.has(cs, j), Ck.marks(cs, j)) : K.Yes(_); Pt.asked(x, t1, sf, ks, j, hj, (%Kp.get_named(t1, j) : K.Yes(_); hb))), Sp.And{{==}, Fk.clear_go(fs, i, w, x, sf, ks, okf, (%Pt.part_is(x, t1, sf, ks) : K.Yes(V.Fails.clear(fs, ks, _)); h3))}}))(h)

def Holds.some(m: Maybe<&1, D.Constraint>, w: List<&2, Bk.Term>) -> Type:
  match m:
    case Some{c}:
      D.Holds(c, w)
    case None{}:
      Unit

def holds_if(-w: List<&2, Bk.Term>, -i: D.Instance, -k: Name(), m: Maybe<Bk.Def>, -constraint: D.Constraint, h: {D.constraint_at.if(m, D.Constraint{i, D.Position{k, D.Claim.Proven{}}}) == Some{constraint} : Maybe<&1, D.Constraint>},
  pr: K.Yes(Maybe.is_some(&1, Bk.Def, m)) -> D.Proven<D.Instance.fill(i, w), k>) -> D.Holds(constraint, w):
  match m:
    case None{}:
      K.ff(D.Holds(constraint, w), (%h : {Maybe.is_some(&1, D.Constraint, m) == Maybe.is_some(&1, D.Constraint, _) : Bool}; {==}))
    case Some{_}:
      %h : Holds.some(_, w)
      pr({==})

def holds(i: D.Instance, +w: List<&2, Bk.Term>, +k: Name(), -constraint: D.Constraint, x: Named(D.Instance.fill(i, w), k) -> Home<i, w, k>, h: {D.constraint_at(i, D.Position{k, D.Claim.Proven{}}) == Some{constraint} : Maybe<&1, D.Constraint>}) -> D.Holds(constraint, w):
  match i:
    case D.Instance{+ds, +open}:
      holds_if(w, i, k, Ev.Book.get(ds, k), constraint, h, +n => part_proven(i, w, k, x(fill_named(ds, open, w, k, n)), fill_named(ds, open, w, k, n)))

def matches(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: Valid<i, q, w>, ats: List<&2, D.Position>) -> Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{+at, more}:
      Tuple{{\{Valid: names => _ => +ks => x => sf => ps => os => fs => ea => all => okp => oko => okf => (constraint => h => (-t1 = D.Holds(constraint, w); {\{Asks.none: e => (%e : Contract.Agrees(_, t1); Unit{}); \{Asks.goal: +k => ep => et => hk => (%et : Contract.Agrees(_, t1); holds(i, w, k, constraint, n => home_of(i, w, x, sf, ps, os, fs, ks, k, hk, n, okp, oko, okf, all), (%Equal.sym(D.Position, D.Position{k, D.Claim.Proven{}}, at, ep) : {D.constraint_at(i, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h))); \{}}} : @a2: Asks<ks, at, D.tag(q, at)> -> Contract.Agrees(D.tag(q, at), t1)}(question(q, names, ks, at, ea)))); \{}} : @v2: Valid<i, q, w> -> Contract.Matches.At(D.domain(), i, q, w, at)}(v), matches(i, q, w, v, more)}

# What a found says
# -----------------

type Found<-i: D.Instance, -q: D.Question, -room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>> is Data:
  Found{w: List<&2, Bk.Term>, v: Valid<i, q, w>, len: {List.length(&2, Bk.Term, w) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, et: {V.Told.of(room, w) == told : Maybe<&2, List<&2, Bk.Term>>}}

def Say.is_found(y: V.Say) -> Bool:
  match y:
    case V.Say.found{_}:
      True{}
    case V.Say.unknown{_}:
      False{}

def Say.told(y: V.Say) -> Maybe<&2, List<&2, Bk.Term>>:
  match y:
    case V.Say.found{told}:
      told
    case V.Say.unknown{_}:
      None{}

def not_found(-G: Type, -hs: List<&2, Sl.Hint>, -told: Maybe<&2, List<&2, Bk.Term>>, e: {V.Say.unknown{hs} == V.Say.found{told} : V.Say}) -> G:
  K.ff(G, (%e : {Say.is_found(V.Say.unknown{hs}) == Say.is_found(_) : Bool}; {==}))

def say_step(b: Bool, -i: D.Instance, -q: D.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, +w: List<&2, Bk.Term>, -rest: V.Say, en: {List.length(&2, Bk.Term, w) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, e: {V.Say.if(b, room, w, u => rest) == V.Say.found{told} : V.Say},
  v: K.Yes(b) -> Valid<i, q, w>, ih: {rest == V.Say.found{told} : V.Say} -> Found<i, q, room, told>) -> Found<i, q, room, told>:
  match b:
    case True{}:
      Found{w, v({==}), en, (%e : {Say.told(V.Say.found{V.Told.of(room, w)}) == Say.told(_) : Maybe<&2, List<&2, Bk.Term>>}; {==})}
    case False{}:
      ih(e)

def KnownNames(+names: Nm.Trie<Bool>, i: D.Instance) -> Data:
  {names == V.Names.of(Te.names.book(i)) : Nm.Trie<Bool>}

def valid(t: V.Tried, -i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, ok: Sp.Tried.Ok(i, t), h: K.Yes(V.Tried.has(t, ks))) -> Valid<i, q, V.Tried.world(t)>:
  match t ok:
    case V.Tried{_, +x, +ps, +os, +fs, _, _} Sp.Tried.Of{_, sf, okp, oko, okf, _, _}:
      Valid{names, en, ks, x, sf, ps, os, fs, ea, h, okp, oko, okf}

def fits(t: V.Tried, -i: D.Instance, ok: Sp.Tried.Ok(i, t)) -> {List.length(&2, Bk.Term, V.Tried.world(t)) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}:
  match t ok:
    case V.Tried{_, _, _, _, _, _, _} Sp.Tried.Of{en, _, _, _, _, _, _}:
      en

def tried_found(ts: List<&2, V.Tried>, -i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +ks: Names(), +room: Bool, -hs: List<&2, Sl.Hint>, -told: Maybe<&2, List<&2, Bk.Term>>, +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask},
  e: {V.Tried.say(ts, ks, room, u => V.Say.unknown{hs}) == V.Say.found{told} : V.Say}, ev: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match ts ev:
    case Nil{} ev:
      not_found(Found<i, q, room, told>, hs, told, e)
    case Con{+t, +more} Sp.And{ok0, rest}:
      +ok : Sp.Tried.Ok(i, t) = ok0
      say_step(V.Tried.has(t, ks), i, q, room, told, V.Tried.world(t), V.Tried.say(more, ks, room, u => V.Say.unknown{hs}), fits(t, i, ok), e,
        h => valid(t, i, q, names, en, ks, ea, ok, h), e2 => tried_found(more, i, q, names, en, ks, room, hs, told, ea, e2, rest))

# a look that is kept tells what a new one tells
# ----------------------------------------------

def names_eq(a: Names(), b: Names(), +h: K.Yes(V.Names.same(a, b))) -> {a == b : Names()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{k, b}:
      K.ff({a == Con{k, b} : Names()}, h)
    case Con{j, a} Nil{}:
      K.ff({Con{j, a} == b : Names()}, h)
    case Con{+j, +a} Con{+k, +b}:
      %Np.name.eq(j, k, K.and.l(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{_, b} : Names()}
      %names_eq(a, b, K.and.r(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{j, _} : Names()}
      {==}

def Glance.clear(g: V.Glance) -> Bool:
  match g:
    case V.Glance{_, clear, _}:
      clear

def new_clear(b: Bool, -ks: Names(), -hs: Unit -> List<&2, Sl.Hint>) -> {Glance.clear(V.Glance.if(b, ks, hs)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Bare(x: Sh.Shelf, fs: List<&2, V.Failed>) -> V.Tried:
  V.Tried{Nil{}, x, Nil{}, Nm.Trie.empty{}, fs, Nil{}, Nm.Trie.empty{}}

def Kept(+i: D.Instance, +x: Sh.Shelf, +fs: List<&2, V.Failed>, +js: Names()) -> V.Glance:
  V.Glance.of(Bare(x, fs), Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), js)

def look_or(m: Maybe<&2, V.Glance>, +i: D.Instance, +ks: Names(), +x: Sh.Shelf, +fs: List<&2, V.Failed>, -new: Unit -> V.Glance, ok: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, x, fs, g)), hn: {Glance.clear(new(Unit{})) == Te.clear.part(fs, ks, x) : Bool}) ->
  {Glance.clear(V.Glance.or(m, ks, new)) == Te.clear.part(fs, ks, x) : Bool}:
  match m ok:
    case None{} _:
      hn
    case Some{V.Glance{+js, +clear, +hints}} Sp.And{_, e}:
      By.bool.of(V.Names.same(js, ks), b => @eq: (K.Yes(b) -> {js == ks : Names()}) -> {Glance.clear(V.Glance.pick(b, V.Glance{js, clear, hints}, new)) == Te.clear.part(fs, ks, x) : Bool}, eb => eq => (%eq({==}) : {clear == V.Fails.clear(fs, _, V.Names.part(_, x)) : Bool}; (%new_clear(Te.clear.part(fs, js, x), js, u => V.Tried.hints(Bare(x, fs), Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), js, V.Names.part(js, x))) : {clear == _ : Bool}; %e : {Glance.clear(V.Glance{js, clear, hints}) == Glance.clear(_) : Bool}; {==})), eb => eq => hn)(h => names_eq(js, ks, h))

def look_clear(t: V.Tried, +i: D.Instance, +open: Names(), +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +ks: Names(), ok: Sp.Tried.Ok(i, t), h: K.Yes(Glance.clear(V.Glance.get(t, open, names, bad, ks)))) -> K.Yes(V.Tried.has(t, ks)):
  match t ok:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, og}:
      +t : V.Tried = t
      Bo.or.r(V.Known.all(ks, ps, os), Te.clear.part(fs, ks, x), (%look_or(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), i, ks, x, fs, u => V.Glance.of(t, open, names, bad, ks), Se.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), og),
           new_clear(Te.clear.part(fs, ks, x), ks, u => V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, x)))) : K.Yes(_); h))

def goals_found(k: V.Glance, +t: V.Tried, -i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +j: D.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +ks: Names(), +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>,
  +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, hc: K.Yes(Glance.clear(k)) -> K.Yes(V.Tried.has(t, ks)), e: {V.Goals.say(k, j, names, whole, V.Tried.world(t), more, turns, room, ks) == V.Say.found{told} : V.Say}, +ok: Sp.Tried.Ok(i, t), ev: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(j)))), j, V.Turns.hints(turns, ks, hints))
      say_step(clear, i, q, room, told, V.Tried.world(t), V.Tried.say(more, ks, room, u => V.Say.unknown{hs}), fits(t, i, ok), e,
        h => valid(t, i, q, names, en, ks, ea, ok, hc(h)), e2 => tried_found(more, i, q, names, en, ks, room, hs, told, ea, e2, ev))

def parts_say(t: V.Tried, +ks: Names(), h: K.Yes(Te.all.parts(ks, t))) -> K.Yes(V.Tried.has(t, ks)):
  match t:
    case V.Tried{_, +x, +ps, +os, +fs, _, _}:
      Bo.or.l(V.Known.all(ks, ps, os), Te.clear.part(fs, ks, x), h)

def ask_found(a: V.Ask, +i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +j: D.Instance, +bad: List<&2, Sl.Hint>, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, +ea: {V.Question.ask(q, names) == a : V.Ask},
  e: {V.Ask.say(a, j, names, bad, whole, t, more, turns, room) == V.Say.found{told} : V.Say}, +ok: Sp.Tried.Ok(i, t), ev: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match a:
    case V.Ask.bad{m}:
      not_found(Found<i, q, room, told>, [V.Misnamed.hint(m, None{})], told, e)
    case V.Ask.open{at, tag}:
      not_found(Found<i, q, room, told>, [Sl.Hint.open{at, tag}], told, e)
    case V.Ask.goals{+ks}:
      +t1 = V.Glance.get(t, Sl.Instance.open(j), names, bad, ks)
      say_step(Te.all.parts(ks, t), i, q, room, told, V.Tried.world(t), V.Goals.say(t1, j, names, whole, V.Tried.world(t), more, turns, room, ks), fits(t, i, ok), e,
        h => valid(t, i, q, names, en, ks, ea, ok, parts_say(t, ks, h)),
        e2 => goals_found(t1, t, i, q, names, en, j, whole, more, turns, ks, room, told, ea, h => look_clear(t, i, Sl.Instance.open(j), names, bad, ks, ok, h), e2, ok, ev))

def found(c: V.Compiled, +i: D.Instance, +q: D.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, e: {V.Say.of(c, q, room) == V.Say.found{told} : V.Say}, r: Sp.Represents(c, i)) -> Found<i, q, room, told>:
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Sp.Compiled.Of{_, en, _, _, _, _, tt, ts, _}:
      ask_found(V.Question.ask(q, names), i, q, names, en, j, bad, whole, t, more, turns, room, told, {==}, e, tt, ts)

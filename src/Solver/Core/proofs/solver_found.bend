import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../impl.bend as S
import ../../spec.bend as D
import ../../laws.bend as Old
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_every.bend as Se
import ./solver_check.bend as Ck
import ./part_law.bend as Pl

# A found is true
# ===============
#
# A question that gets a found asks only that some defs are proven, and each of them is in a part that the core accepts
# in one world. Law.Book makes this part a good book.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

# Positions
# ---------

def claim_eq(a: S.Claim, b: S.Claim, e: {D.Claim.is_eq(a, b) == True{} : Bool}) -> {a == b : S.Claim}:
  match a b:
    case S.Claim.Proven{} S.Claim.Proven{}:
      {==}
    case S.Claim.True{} S.Claim.True{}:
      {==}
    case S.Claim.Proven{} S.Claim.True{}:
      Np.ft({S.Claim.Proven{} == S.Claim.True{} : S.Claim}, e)
    case S.Claim.True{} S.Claim.Proven{}:
      Np.ft({S.Claim.True{} == S.Claim.Proven{} : S.Claim}, e)

def position_eq(p: S.Position, q: S.Position, +e: {D.Position.is_eq(p, q) == True{} : Bool}) -> {p == q : S.Position}:
  match p q:
    case S.Position{+k, +c} S.Position{+n, +d}:
      %Np.name.eq(k, n, Np.and.l(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {S.Position{k, c} == S.Position{_, d} : S.Position}
      %claim_eq(c, d, Np.and.r(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {S.Position{k, c} == S.Position{k, _} : S.Position}
      {==}

def Position.k(p: S.Position) -> Name():
  match p:
    case S.Position{k, _}:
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
    case V.Ask.bad{_}:
      Nil{}
    case V.Ask.open{_, _}:
      Nil{}

def not_goals(-G: Type, -a: V.Ask, -ks: Names(), e: {a == V.Ask.goals{ks} : V.Ask}, f: {Ask.is_goals(a) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Ask.is_goals(a), False{}, Equal.sym(Bool, Ask.is_goals(a), True{}, Equal.cong(V.Ask, Bool, x => Ask.is_goals(x), a, V.Ask.goals{ks}, e)), f))

def Tag.is_goal(p: S.Position, t: Contract.Tag) -> Bool:
  match p t:
    case S.Position{_, S.Claim.Proven{}} Contract.Obey{}:
      True{}
    case _ _:
      False{}

def Names.put(b: Bool, k: Name(), ks: Names()) -> Names():
  match b:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

# the names of a goal and of the rest
type Goal<-p: S.Position, -t: Contract.Tag, -rest: V.Ask, -ks: Names()> is Data:
  Goal{more: Names(), er: {rest == V.Ask.goals{more} : V.Ask}, es: {ks == Names.put(Tag.is_goal(p, t), Position.k(p), more) : Names()}}

def goal_put(+k: Name(), rest: V.Ask, +ks: Names(), e: {V.Ask.goal(S.Position{k, S.Claim.Proven{}}, Contract.Obey{}, rest) == V.Ask.goals{ks} : V.Ask}) -> Goal<S.Position{k, S.Claim.Proven{}}, Contract.Obey{}, rest, ks>:
  match rest:
    case V.Ask.goals{+more}:
      Goal{more, {==}, Equal.sym(Names(), Con{k, more}, ks, Equal.cong(V.Ask, Names(), x => Ask.ks(x), V.Ask.goals{Con{k, more}}, V.Ask.goals{ks}, e))}
    case V.Ask.bad{+m}:
      not_goals(Goal<S.Position{k, S.Claim.Proven{}}, Contract.Obey{}, V.Ask.bad{m}, ks>, V.Ask.bad{m}, ks, e, {==})
    case V.Ask.open{+at, +tag}:
      not_goals(Goal<S.Position{k, S.Claim.Proven{}}, Contract.Obey{}, V.Ask.open{at, tag}, ks>, V.Ask.open{at, tag}, ks, e, {==})

def goal(p: S.Position, t: Contract.Tag, +rest: V.Ask, +ks: Names(), e: {V.Ask.goal(p, t, rest) == V.Ask.goals{ks} : V.Ask}) -> Goal<p, t, rest, ks>:
  match p t:
    case S.Position{+k, S.Claim.Proven{}} Contract.Obey{}:
      goal_put(k, rest, ks, e)
    case S.Position{+k, S.Claim.Proven{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case S.Position{+k, S.Claim.Proven{}} Contract.Ignore{}:
      Goal{ks, e, {==}}
    case S.Position{+k, S.Claim.True{}} Contract.Obey{}:
      Goal{ks, e, {==}}
    case S.Position{+k, S.Claim.True{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case S.Position{+k, S.Claim.True{}} Contract.Ignore{}:
      Goal{ks, e, {==}}

# a tag that looks hard is not hard when it is read again
type Strip<-looks: Bool, -p: S.Position, -q: S.Question, -rest: V.Ask, -ks: Names()> is Data:
  Strip{e: {rest == V.Ask.goals{ks} : V.Ask}, f: {Bool.and(looks, V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}}

def strip_if(b: Bool, +p: S.Position, +t: Contract.Tag, -rest: V.Ask, +ks: Names(), e: {V.Ask.if(b, p, t, rest) == V.Ask.goals{ks} : V.Ask}) -> Sp.And<{rest == V.Ask.goals{ks} : V.Ask}, {b == False{} : Bool}>:
  match b:
    case True{}:
      not_goals(Sp.And<{rest == V.Ask.goals{ks} : V.Ask}, {True{} == False{} : Bool}>, V.Ask.open{p, t}, ks, e, {==})
    case False{}:
      Sp.And{e, {==}}

def strip(looks: Bool, +p: S.Position, +q: S.Question, -rest: V.Ask, +ks: Names(), e: {V.Hard.again(looks, p, q, rest) == V.Ask.goals{ks} : V.Ask}) -> Strip<looks, p, q, rest, ks>:
  match looks:
    case False{}:
      Strip{e, {==}}
    case True{}:
      +x = strip_if(V.Tag.is_hard(p, D.tag(q, p)), p, D.tag(q, p), rest, ks, e)
      Strip{Se.And.l({rest == V.Ask.goals{ks} : V.Ask}, {V.Tag.is_hard(p, D.tag(q, p)) == False{} : Bool}, x), Se.And.r({rest == V.Ask.goals{ks} : V.Ask}, {V.Tag.is_hard(p, D.tag(q, p)) == False{} : Bool}, x)}

# the tag t of the position asks nothing, or it asks that a def of the names is proven
type Asks<-ks: Names(), -at: S.Position, -t: Contract.Tag> is Data:
  Asks.none{e: {Contract.Ignore{} == t : Contract.Tag}}
  Asks.goal{k: Name(), ep: {S.Position{k, S.Claim.Proven{}} == at : S.Position}, et: {Contract.Obey{} == t : Contract.Tag}, h: {Th.Names.has(ks, k) == True{} : Bool}}

def Has(ks: Names(), k: Name()) -> Data:
  {Th.Names.has(ks, k) == True{} : Bool}

def or_r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_l(-a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def has_put(b: Bool, +k: Name(), +more: Names(), +j: Name(), h: Has(more, j)) -> Has(Names.put(b, k, more), j):
  match b:
    case True{}:
      or_r(Sd.Name.is_eq(k, j), Th.Names.has(more, j), h)
    case False{}:
      h

def wider(-more: Names(), -ks: Names(), -at: S.Position, -t: Contract.Tag, x: Asks<more, at, t>, sub: @j: Name() -> Has(more, j) -> Has(ks, j)) -> Asks<ks, at, t>:
  match x:
    case Asks.none{e}:
      Asks.none{e}
    case Asks.goal{+k, ep, et, h}:
      Asks.goal{k, ep, et, sub(k, h)}

def sub(b: Bool, +k: Name(), +more: Names(), -ks: Names(), es: {ks == Names.put(b, k, more) : Names()}, +j: Name(), h: Has(more, j)) -> Has(ks, j):
  %Equal.sym(Names(), ks, Names.put(b, k, more), es) : Has(_, j)
  has_put(b, k, more, j, h)

# the tag of the first one of the question that names the position
def here(p: S.Position, t: Contract.Tag, +ks: Names(), +more: Names(), f: {Bool.and(V.Tag.is_hard(p, t), V.Tag.is_hard(p, t)) == False{} : Bool}, es: {ks == Names.put(Tag.is_goal(p, t), Position.k(p), more) : Names()}) -> Asks<ks, p, t>:
  match p t:
    case S.Position{+k, S.Claim.Proven{}} Contract.Obey{}:
      Asks.goal{k, {==}, {==}, (%Equal.sym(Names(), ks, Con{k, more}, es) : Has(_, k); or_l(Sd.Name.is_eq(k, k), Th.Names.has(more, k), Np.name.refl(k)))}
    case S.Position{+k, S.Claim.Proven{}} Contract.Break{}:
      K.ft(Asks<ks, S.Position{k, S.Claim.Proven{}}, Contract.Break{}>, f)
    case S.Position{+k, S.Claim.Proven{}} Contract.Ignore{}:
      Asks.none{{==}}
    case S.Position{+k, S.Claim.True{}} Contract.Obey{}:
      K.ft(Asks<ks, S.Position{k, S.Claim.True{}}, Contract.Obey{}>, f)
    case S.Position{+k, S.Claim.True{}} Contract.Break{}:
      K.ft(Asks<ks, S.Position{k, S.Claim.True{}}, Contract.Break{}>, f)
    case S.Position{+k, S.Claim.True{}} Contract.Ignore{}:
      Asks.none{{==}}

def tag_step(b: Bool, +p: S.Position, +t0: Contract.Tag, -rest: Contract.Tag, +q: S.Question, +ks: Names(), +more: Names(), +at: S.Position, -t: Contract.Tag,
  eb: {D.Position.is_eq(p, at) == b : Bool}, +et: {D.Asked.tag.if(b, t0, rest) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  f: {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}, +es: {ks == Names.put(Tag.is_goal(p, t0), Position.k(p), more) : Names()},
  ih: {rest == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match b:
    case False{}:
      wider(more, ks, at, t, ih(et, eq), j => h => sub(Tag.is_goal(p, t0), Position.k(p), more, ks, es, j, h))
    case True{}:
      +pe = position_eq(p, at, eb)
      +te : {D.tag(q, p) == t0 : Contract.Tag} = (%Equal.sym(S.Position, p, at, pe) : {D.tag(q, _) == t0 : Contract.Tag}; Equal.trans(Contract.Tag, D.tag(q, at), t, t0, eq, Equal.sym(Contract.Tag, t0, t, et)))
      %et : Asks<ks, at, _>
      %pe : Asks<ks, _, t0>
      here(p, t0, ks, more, (%te : {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, _)) == False{} : Bool}; f), es)

def tags_goal(+p: S.Position, +t0: Contract.Tag, +rest: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +at: S.Position, -t: Contract.Tag,
  f: {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}, g: Goal<p, t0, V.Asked.ask(rest, q), ks>,
  et: {D.Asked.tag(Con{S.Asked{p, t0}, rest}, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> {D.Asked.tag(rest, at, Contract.Ignore{}) == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match g:
    case Goal{+more, er, +es}:
      tag_step(D.Position.is_eq(p, at), p, t0, D.Asked.tag(rest, at, Contract.Ignore{}), q, ks, more, at, t, {==}, et, eq, f, es, ih(more, er))

def tags_strip(+p: S.Position, +t0: Contract.Tag, +rest: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +at: S.Position, -t: Contract.Tag,
  s: Strip<V.Tag.is_hard(p, t0), p, q, V.Ask.goal(p, t0, V.Asked.ask(rest, q)), ks>,
  et: {D.Asked.tag(Con{S.Asked{p, t0}, rest}, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> {D.Asked.tag(rest, at, Contract.Ignore{}) == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match s:
    case Strip{e, f}:
      tags_goal(p, t0, rest, q, ks, at, t, f, goal(p, t0, V.Asked.ask(rest, q), ks, e), et, eq, ih)

def tags(asked: List<&2, S.Asked>, +q: S.Question, +ks: Names(), +at: S.Position, -t: Contract.Tag, e: {V.Asked.ask(asked, q) == V.Ask.goals{ks} : V.Ask},
  et: {D.Asked.tag(asked, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag}) -> Asks<ks, at, t>:
  match asked:
    case Nil{}:
      Asks.none{et}
    case Con{S.Asked{+p, +t0}, +rest}:
      tags_strip(p, t0, rest, q, ks, at, t, strip(V.Tag.is_hard(p, t0), p, q, V.Ask.goal(p, t0, V.Asked.ask(rest, q)), ks, e), et, eq,
        more => er => e1 => e2 => tags(rest, q, more, at, t, er, e1, e2))

def rest_goals(m: Maybe<&2, V.Misnamed>, +asked: List<&2, S.Asked>, r: Contract.Tag, +ks: Names(), +at: S.Position, e: {V.Ask.rest(m, asked, r) == V.Ask.goals{ks} : V.Ask}) -> Asks<ks, at, D.tag(S.Question{asked, r}, at)>:
  match m r:
    case Some{+m} +r:
      not_goals(Asks<ks, at, D.tag(S.Question{asked, r}, at)>, V.Ask.bad{m}, ks, e, {==})
    case None{} Contract.Ignore{}:
      tags(asked, S.Question{asked, Contract.Ignore{}}, ks, at, D.tag(S.Question{asked, Contract.Ignore{}}, at), e, {==}, {==})
    case None{} Contract.Obey{}:
      not_goals(Asks<ks, at, D.tag(S.Question{asked, Contract.Obey{}}, at)>, V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}:
      not_goals(Asks<ks, at, D.tag(S.Question{asked, Contract.Break{}}, at)>, V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

# a question that asks for the defs ks asks nothing else
def question(q: S.Question, +names: Nm.Trie<Bool>, +ks: Names(), +at: S.Position, e: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> Asks<ks, at, D.tag(q, at)>:
  match q:
    case S.Question{+asked, r}:
      rest_goals(V.Asked.bad(asked, names), asked, r, ks, at, e)

# The part of a def
# -----------------

def all_step(b: Bool, +k: Name(), +rest: Names(), +ps: List<&2, V.Part>, +j: Name(), +all: {Bool.and(V.Parts.has(ps, k), V.Parts.all(rest, ps)) == True{} : Bool}, eb: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool},
  ih: {V.Parts.all(rest, ps) == True{} : Bool} -> Has(rest, j) -> {V.Parts.has(ps, j) == True{} : Bool}) -> {V.Parts.has(ps, j) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(k, j, eb) : {V.Parts.has(ps, _) == True{} : Bool}
      Np.and.l(V.Parts.has(ps, k), V.Parts.all(rest, ps), all)
    case False{}:
      ih(Np.and.r(V.Parts.has(ps, k), V.Parts.all(rest, ps), all), h)

def all_has(ks: Names(), +ps: List<&2, V.Part>, +j: Name(), +all: {V.Parts.all(ks, ps) == True{} : Bool}, h: Has(ks, j)) -> {V.Parts.has(ps, j) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({V.Parts.has(ps, j) == True{} : Bool}, h)
    case Con{+k, +rest}:
      all_step(Sd.Name.is_eq(k, j), k, rest, ps, j, all, {==}, h, a => b => all_has(rest, ps, j, a, b))

type Home<-i: S.Instance, -w: List<&2, Bk.Term>, -j: Name()> is Data:
  Home{p: V.Part, has: {V.Part.has(p, j) == True{} : Bool}, ok: Sp.Part.Ok(i, w, p)}

def home_step(b: Bool, +p: V.Part, -rest: List<&2, V.Part>, -i: S.Instance, -w: List<&2, Bk.Term>, +j: Name(), eb: {V.Part.has(p, j) == b : Bool}, h: {Bool.or(b, V.Parts.has(rest, j)) == True{} : Bool}, ok: Sp.Part.Ok(i, w, p),
  ih: {V.Parts.has(rest, j) == True{} : Bool} -> Home<i, w, j>) -> Home<i, w, j>:
  match b:
    case True{}:
      Home{p, eb, ok}
    case False{}:
      ih(h)

def home(ps: List<&2, V.Part>, -i: S.Instance, -w: List<&2, Bk.Term>, +j: Name(), h: {V.Parts.has(ps, j) == True{} : Bool}, ev: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) -> Home<i, w, j>:
  match ps ev:
    case Nil{} ev:
      K.ff(Home<i, w, j>, h)
    case Con{+p, +rest} Sp.And{ok, more}:
      home_step(V.Part.has(p, j), p, rest, i, w, j, {==}, h, ok, a => home(rest, i, w, j, a, more))

# The def in its part
# -------------------

def Named(ds: List<&2, Bk.Def>, +j: Name()) -> Data:
  {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, j)) == True{} : Bool}

def fill_step(b: Bool, -d: Bk.Def, -e: Bk.Def, -r: Maybe<Bk.Def>, -s: Maybe<Bk.Def>, h: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, d, r)) == True{} : Bool},
  ih: {Maybe.is_some(&1, Bk.Def, r) == True{} : Bool} -> {Maybe.is_some(&1, Bk.Def, s) == True{} : Bool}) -> {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, e, s)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      ih(h)

def fill_named(ds: List<&2, Bk.Def>, +open: Names(), +w: List<&2, Bk.Term>, +j: Name(), h: Named(ds, j)) -> Named(D.Defs.fill(ds, open, w), j):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      fill_step(Sd.Name.is_eq(k, j), Bk.Def{k, T, v, o}, Bk.Def{k, T, D.World.body(open, w, k, v), o}, Ev.Book.get(rest, j), Ev.Book.get(D.Defs.fill(rest, open, w), j), h, a => fill_named(rest, open, w, j, a))

def keep_other(m: Bool, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: List<&2, Bk.Def>, +j: Name(), eb: {Sd.Name.is_eq(k, j) == False{} : Bool}, h: Named(rest, j)) -> Named(D.Defs.keep.if(m, Bk.Def{k, T, v, o}, rest), j):
  match m:
    case True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), False{}, eb) : {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(_, Bk.Def{k, T, v, o}, Ev.Book.get(rest, j))) == True{} : Bool}
      h
    case False{}:
      h

def keep_step(b: Bool, +k: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -rest: List<&2, Bk.Def>, +ks: Names(), +j: Name(), +eb: {Sd.Name.is_eq(k, j) == b : Bool}, hk: Has(ks, j),
  h: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{k, T, v, o}, Ev.Book.get(rest, j))) == True{} : Bool}, ih: Named(rest, j) -> Named(D.Defs.keep(rest, ks), j)) ->
  Named(D.Defs.keep.if(Th.Names.has(ks, k), Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), j):
  match b:
    case True{}:
      +hk2 : Has(ks, k) = (%Equal.sym(Name(), k, j, Np.name.eq(k, j, eb)) : Has(ks, _); hk)
      %Equal.sym(Bool, Th.Names.has(ks, k), True{}, hk2) : Named(D.Defs.keep.if(_, Bk.Def{k, T, v, o}, D.Defs.keep(rest, ks)), j)
      %Equal.sym(Bool, Sd.Name.is_eq(k, j), True{}, eb) : {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(_, Bk.Def{k, T, v, o}, Ev.Book.get(D.Defs.keep(rest, ks), j))) == True{} : Bool}
      {==}
    case False{}:
      keep_other(Th.Names.has(ks, k), k, T, v, o, D.Defs.keep(rest, ks), j, eb, ih(h))

def keep_named(ds: List<&2, Bk.Def>, +ks: Names(), +j: Name(), +hk: Has(ks, j), h: Named(ds, j)) -> Named(D.Defs.keep(ds, ks), j):
  match ds:
    case Nil{}:
      h
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      keep_step(Sd.Name.is_eq(k, j), k, T, v, o, rest, ks, j, {==}, hk, h, a => keep_named(rest, ks, j, hk, a))

type SomeDef<-m: Maybe<Bk.Def>> is Data:
  SomeDef{d: Bk.Def, e: {m == Some{d} : Maybe<Bk.Def>}}

def some_def(m: Maybe<Bk.Def>, h: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool}) -> SomeDef<m>:
  match m:
    case None{}:
      K.ff(SomeDef<None{}>, h)
    case Some{+d}:
      SomeDef{d, {==}}

def proven_of(-ds: List<&2, Bk.Def>, +ks: Names(), +j: Name(), x: SomeDef<Ev.Book.get(D.Defs.keep(ds, ks), j)>, good: D.Defs.Good(D.Defs.keep(ds, ks), 0n, D.Defs.keep(ds, ks))) -> D.Proven<ds, j>:
  match x:
    case SomeDef{d, e}:
      D.Proven{ks, d, e, good}

def good_own(-ds: List<&2, Bk.Def>, b: Sigma<D.Defs.Good(ds, 0n, ds), _ => L.Defs.Distinct(ds)>) -> D.Defs.Good(ds, 0n, ds):
  match b:
    case Tuple{good, _}:
      good

# the defs of a part are a good book
def part_good(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +ks: Names(), +ds: List<&2, Bk.Def>, x: Sp.Part.Good<ks, ds>) -> D.Defs.Good(ds, 0n, ds):
  match x:
    case Sp.Part.own{acc}:
      good_own(ds, book(ds, acc))
    case Sp.Part.cut{+bs, acc, eq, closed}:
      %Equal.sym(List<&2, Bk.Def>, ds, D.Defs.keep(bs, ks), eq) : D.Defs.Good(_, 0n, _)
      cut(bs, ks, acc, closed)

def part_proven(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +w: List<&2, Bk.Term>, +j: Name(), x: Home<i, w, j>, h: Named(D.Instance.fill(i, w), j)) -> D.Proven<D.Instance.fill(i, w), j>:
  match x:
    case Home{V.Part{+ks, +s}, has, Sp.And{+em, good}}:
      +ds = D.Instance.fill(i, w)
      +hk : Has(ks, j) = (%Ck.marks(ks, j) : {_ == True{} : Bool}; %em : {Y.Marks.has(j, _) == True{} : Bool}; has)
      +g : Sp.Part.Good<ks, D.Defs.keep(ds, ks)> = (%Ck.part_keep(ds, ks) : Sp.Part.Good<ks, _>; %em : Sp.Part.Good<ks, V.Defs.part(ds, _)>; good)
      proven_of(ds, ks, j, some_def(Ev.Book.get(D.Defs.keep(ds, ks), j), keep_named(ds, ks, j, hk, h)), part_good(book, cut, ks, D.Defs.keep(ds, ks), g))

# The question in the world
# -------------------------

# the question asks for the defs of some names, and each one is in a part that the core accepts in the world
type Valid<-i: S.Instance, -q: S.Question, -w: List<&2, Bk.Term>> is Data:
  Valid{names: Nm.Trie<Bool>, en: {names == V.Names.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>}, ks: Names(), ps: List<&2, V.Part>, ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, all: {V.Parts.all(ks, ps) == True{} : Bool}, ev: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))}

def Holds.some(m: Maybe<&1, D.Constraint>, w: List<&2, Bk.Term>) -> Type:
  match m:
    case Some{c}:
      D.Holds(c, w)
    case None{}:
      Unit

def holds_if(-w: List<&2, Bk.Term>, -i: S.Instance, -k: Name(), m: Maybe<Bk.Def>, -constraint: D.Constraint, h: {D.constraint_at.if(m, D.Constraint{i, S.Position{k, S.Claim.Proven{}}}) == Some{constraint} : Maybe<&1, D.Constraint>},
  pr: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool} -> D.Proven<D.Instance.fill(i, w), k>) -> D.Holds(constraint, w):
  match m:
    case None{}:
      K.ff(D.Holds(constraint, w), Equal.cong(Maybe<&1, D.Constraint>, Bool, x => Maybe.is_some(&1, D.Constraint, x), None{}, Some{constraint}, h))
    case Some{d}:
      %h : Holds.some(_, w)
      pr({==})

def holds(~book: L.Law.Book(), ~cut: Pl.Law.Part(), i: S.Instance, +w: List<&2, Bk.Term>, +k: Name(), -constraint: D.Constraint, x: Home<i, w, k>, h: {D.constraint_at(i, S.Position{k, S.Claim.Proven{}}) == Some{constraint} : Maybe<&1, D.Constraint>}) -> D.Holds(constraint, w):
  match i:
    case S.Instance{+ds, +open}:
      holds_if(w, S.Instance{ds, open}, k, Ev.Book.get(ds, k), constraint, h, n => part_proven(book, cut, S.Instance{ds, open}, w, k, x, fill_named(ds, open, w, k, n)))

def agrees(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +w: List<&2, Bk.Term>, +ks: Names(), +ps: List<&2, V.Part>, +all: {V.Parts.all(ks, ps) == True{} : Bool}, +ev: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)),
  +at: S.Position, -t: Contract.Tag, a: Asks<ks, at, t>, -constraint: D.Constraint, h: {D.constraint_at(i, at) == Some{constraint} : Maybe<&1, D.Constraint>}) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match a:
    case Asks.none{e}:
      %e : Contract.Agrees(_, D.Holds(constraint, w))
      Unit{}
    case Asks.goal{+k, ep, et, hk}:
      %et : Contract.Agrees(_, D.Holds(constraint, w))
      holds(book, cut, i, w, k, constraint, home(ps, i, w, k, all_has(ks, ps, k, all, hk), ev),
        (%Equal.sym(S.Position, S.Position{k, S.Claim.Proven{}}, at, ep) : {D.constraint_at(i, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h))

def valid_at(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +q: S.Question, +w: List<&2, Bk.Term>, v: Valid<i, q, w>, +at: S.Position) -> Contract.Matches.At(D.domain(), i, q, w, at):
  match v:
    case Valid{+names, en, +ks, +ps, +ea, +all, +ev}:
      constraint => h => agrees(book, cut, i, w, ks, ps, all, ev, at, D.tag(q, at), question(q, names, ks, at, ea), constraint, h)

def matches(~book: L.Law.Book(), ~cut: Pl.Law.Part(), +i: S.Instance, +q: S.Question, +w: List<&2, Bk.Term>, +v: Valid<i, q, w>, ats: List<&2, S.Position>) -> Contract.Every(&2, S.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{+at, more}:
      Tuple{valid_at(book, cut, i, q, w, v, at), matches(book, cut, i, q, w, v, more)}

# What a found says
# -----------------

type Found<-i: S.Instance, -q: S.Question, -room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>> is Data:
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
  K.ff(G, Equal.cong(V.Say, Bool, y => Say.is_found(y), V.Say.unknown{hs}, V.Say.found{told}, e))

def say_step(b: Bool, -i: S.Instance, -q: S.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, +w: List<&2, Bk.Term>, -rest: V.Say, en: {List.length(&2, Bk.Term, w) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, e: {V.Say.if(b, room, w, rest) == V.Say.found{told} : V.Say},
  v: {b == True{} : Bool} -> Valid<i, q, w>, ih: {rest == V.Say.found{told} : V.Say} -> Found<i, q, room, told>) -> Found<i, q, room, told>:
  match b:
    case True{}:
      Found{w, v({==}), en, Equal.cong(V.Say, Maybe<&2, List<&2, Bk.Term>>, y => Say.told(y), V.Say.found{V.Told.of(room, w)}, V.Say.found{told}, e)}
    case False{}:
      ih(e)

def tried_found(ts: List<&2, V.Tried>, -i: S.Instance, -q: S.Question, +names: Nm.Trie<Bool>, +en: {names == V.Names.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>}, +ks: Names(), +room: Bool, -hs: List<&2, Sl.Hint>, -told: Maybe<&2, List<&2, Bk.Term>>, +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask},
  e: {V.Tried.say(ts, ks, room, V.Say.unknown{hs}) == V.Say.found{told} : V.Say}, ev: Sp.Every(V.Tried, ts, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match ts ev:
    case Nil{} ev:
      not_found(Found<i, q, room, told>, hs, told, e)
    case Con{V.Tried{+w, +ps, fails, runs}, +more} Sp.And{Sp.Tried.Of{el, pe, fe, re}, rest}:
      say_step(V.Parts.all(ks, ps), i, q, room, told, w, V.Tried.say(more, ks, room, V.Say.unknown{hs}), el, e,
        all => Valid{names, en, ks, ps, ea, all, pe}, e2 => tried_found(more, i, q, names, en, ks, room, hs, told, ea, e2, rest))

def ask_found(a: V.Ask, -i: S.Instance, -q: S.Question, +names: Nm.Trie<Bool>, +en: {names == V.Names.of(Sl.Defs.names(Old.Instance.book(i))) : Nm.Trie<Bool>}, -j: S.Instance, -whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, ea: {V.Question.ask(q, names) == a : V.Ask},
  e: {V.Ask.say(a, j, names, whole, t, more, room) == V.Say.found{told} : V.Say}, ev: Sp.Every(V.Tried, Con{t, more}, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match a:
    case V.Ask.bad{m}:
      not_found(Found<i, q, room, told>, [V.Misnamed.hint(m, None{})], told, e)
    case V.Ask.open{at, tag}:
      not_found(Found<i, q, room, told>, [Sl.Hint.open{at, tag}], told, e)
    case V.Ask.goals{+ks}:
      tried_found(Con{t, more}, i, q, names, en, ks, room, V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(j)))), j, V.Tried.hints(t, j, names, ks)), told, ea, e, ev)

def found(c: V.Compiled, -i: S.Instance, +q: S.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, e: {V.Say.of(c, q, room) == V.Say.found{told} : V.Say}, r: Sp.Represents(c, i)) -> Found<i, q, room, told>:
  match c r:
    case V.Compiled{+j, +names, +whole, +t, +more} Sp.Compiled.Of{ei, en, ew, tt, ts}:
      ask_found(V.Question.ask(q, names), i, q, names, en, j, whole, t, more, room, told, {==}, e, Sp.And{tt, ts})

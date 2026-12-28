import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as D
import ../laws.bend as L
import ../rest.bend as Y
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../shelf.bend as Sh
import ./solver_every.bend as Se
import ./solver_check.bend as Ck
import ./part_known.bend as Pk
import ./solver_part.bend as Pt
import ./fails_known.bend as Fk
import ./keep_parts.bend as Kp
import ./hint_part.bend as Hq
import ./ones_known.bend as Ok
import ./laws.bend as La
import ../ones.bend as O
import ../../../Theory/proofs/part.bend as Pa
import ./part_proof.bend as Pp

# A found is true
# ===============
#
# A question that gets a found asks only that some defs are proven, and each of them is in a part that the core accepts
# in one world. Law.Piece makes this part a good book.

def Name() -> Data:
  List<&2, Word(8n)>

def Names() -> Data:
  List<&2, Name()>

# Positions
# ---------

def claim_eq(a: D.Claim, b: D.Claim, e: {D.Claim.is_eq(a, b) == True{} : Bool}) -> {a == b : D.Claim}:
  match a b:
    case D.Claim.Proven{} D.Claim.Proven{}:
      {==}
    case D.Claim.True{} D.Claim.True{}:
      {==}
    case D.Claim.Proven{} D.Claim.True{}:
      Np.ft({D.Claim.Proven{} == D.Claim.True{} : D.Claim}, e)
    case D.Claim.True{} D.Claim.Proven{}:
      Np.ft({D.Claim.True{} == D.Claim.Proven{} : D.Claim}, e)

def position_eq(p: D.Position, q: D.Position, +e: {D.Position.is_eq(p, q) == True{} : Bool}) -> {p == q : D.Position}:
  match p q:
    case D.Position{+k, +c} D.Position{+n, +d}:
      %Np.name.eq(k, n, Np.and.l(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {D.Position{k, c} == D.Position{_, d} : D.Position}
      %claim_eq(c, d, Np.and.r(Sd.Name.is_eq(k, n), D.Claim.is_eq(c, d), e)) : {D.Position{k, c} == D.Position{k, _} : D.Position}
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
    case V.Ask.bad{_}:
      Nil{}
    case V.Ask.open{_, _}:
      Nil{}

def not_goals(-G: Type, -a: V.Ask, -ks: Names(), e: {a == V.Ask.goals{ks} : V.Ask}, f: {Ask.is_goals(a) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Ask.is_goals(a), False{}, Equal.sym(Bool, Ask.is_goals(a), True{}, Equal.cong(V.Ask, Bool, x => Ask.is_goals(x), a, V.Ask.goals{ks}, e)), f))

def Tag.is_goal(p: D.Position, t: Contract.Tag) -> Bool:
  match p t:
    case D.Position{_, D.Claim.Proven{}} Contract.Obey{}:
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
type Goal<-p: D.Position, -t: Contract.Tag, -rest: V.Ask, -ks: Names()> is Data:
  Goal{more: Names(), er: {rest == V.Ask.goals{more} : V.Ask}, es: {ks == Names.put(Tag.is_goal(p, t), Position.k(p), more) : Names()}}

def goal_put(+k: Name(), rest: V.Ask, +ks: Names(), e: {V.Ask.goal(D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest) == V.Ask.goals{ks} : V.Ask}) -> Goal<D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, rest, ks>:
  match rest:
    case V.Ask.goals{+more}:
      Goal{more, {==}, Equal.sym(Names(), Con{k, more}, ks, Equal.cong(V.Ask, Names(), x => Ask.ks(x), V.Ask.goals{Con{k, more}}, V.Ask.goals{ks}, e))}
    case V.Ask.bad{+m}:
      not_goals(Goal<D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, V.Ask.bad{m}, ks>, V.Ask.bad{m}, ks, e, {==})
    case V.Ask.open{+at, +tag}:
      not_goals(Goal<D.Position{k, D.Claim.Proven{}}, Contract.Obey{}, V.Ask.open{at, tag}, ks>, V.Ask.open{at, tag}, ks, e, {==})

def goal(p: D.Position, t: Contract.Tag, +rest: V.Ask, +ks: Names(), e: {V.Ask.goal(p, t, rest) == V.Ask.goals{ks} : V.Ask}) -> Goal<p, t, rest, ks>:
  match p t:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}:
      goal_put(k, rest, ks, e)
    case D.Position{+k, D.Claim.Proven{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case D.Position{+k, D.Claim.Proven{}} Contract.Ignore{}:
      Goal{ks, e, {==}}
    case D.Position{+k, D.Claim.True{}} Contract.Obey{}:
      Goal{ks, e, {==}}
    case D.Position{+k, D.Claim.True{}} Contract.Break{}:
      Goal{ks, e, {==}}
    case D.Position{+k, D.Claim.True{}} Contract.Ignore{}:
      Goal{ks, e, {==}}

# a tag that looks hard is not hard when it is read again
type Strip<-looks: Bool, -p: D.Position, -q: D.Question, -rest: V.Ask, -ks: Names()> is Data:
  Strip{e: {rest == V.Ask.goals{ks} : V.Ask}, f: {Bool.and(looks, V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}}

def strip_if(b: Bool, +p: D.Position, +t: Contract.Tag, -rest: V.Ask, +ks: Names(), e: {V.Ask.if(b, p, t, rest) == V.Ask.goals{ks} : V.Ask}) -> Sp.And<{rest == V.Ask.goals{ks} : V.Ask}, {b == False{} : Bool}>:
  match b:
    case True{}:
      not_goals(Sp.And<{rest == V.Ask.goals{ks} : V.Ask}, {True{} == False{} : Bool}>, V.Ask.open{p, t}, ks, e, {==})
    case False{}:
      Sp.And{e, {==}}

def strip(looks: Bool, +p: D.Position, +q: D.Question, -rest: V.Ask, +ks: Names(), e: {V.Hard.again(looks, p, q, rest) == V.Ask.goals{ks} : V.Ask}) -> Strip<looks, p, q, rest, ks>:
  match looks:
    case False{}:
      Strip{e, {==}}
    case True{}:
      +x = strip_if(V.Tag.is_hard(p, D.tag(q, p)), p, D.tag(q, p), rest, ks, e)
      Strip{Se.And.l({rest == V.Ask.goals{ks} : V.Ask}, {V.Tag.is_hard(p, D.tag(q, p)) == False{} : Bool}, x), Se.And.r({rest == V.Ask.goals{ks} : V.Ask}, {V.Tag.is_hard(p, D.tag(q, p)) == False{} : Bool}, x)}

# the tag t of the position asks nothing, or it asks that a def of the names is proven
type Asks<-ks: Names(), -at: D.Position, -t: Contract.Tag> is Data:
  Asks.none{e: {Contract.Ignore{} == t : Contract.Tag}}
  Asks.goal{k: Name(), ep: {D.Position{k, D.Claim.Proven{}} == at : D.Position}, et: {Contract.Obey{} == t : Contract.Tag}, h: {Th.Names.has(ks, k) == True{} : Bool}}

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

def wider(-more: Names(), -ks: Names(), -at: D.Position, -t: Contract.Tag, x: Asks<more, at, t>, sub: @j: Name() -> Has(more, j) -> Has(ks, j)) -> Asks<ks, at, t>:
  match x:
    case Asks.none{e}:
      Asks.none{e}
    case Asks.goal{+k, ep, et, h}:
      Asks.goal{k, ep, et, sub(k, h)}

def sub(b: Bool, +k: Name(), +more: Names(), -ks: Names(), es: {ks == Names.put(b, k, more) : Names()}, +j: Name(), h: Has(more, j)) -> Has(ks, j):
  %Equal.sym(Names(), ks, Names.put(b, k, more), es) : Has(_, j)
  has_put(b, k, more, j, h)

# the tag of the first one of the question that names the position
def here(p: D.Position, t: Contract.Tag, +ks: Names(), +more: Names(), f: {Bool.and(V.Tag.is_hard(p, t), V.Tag.is_hard(p, t)) == False{} : Bool}, es: {ks == Names.put(Tag.is_goal(p, t), Position.k(p), more) : Names()}) -> Asks<ks, p, t>:
  match p t:
    case D.Position{+k, D.Claim.Proven{}} Contract.Obey{}:
      Asks.goal{k, {==}, {==}, (%Equal.sym(Names(), ks, Con{k, more}, es) : Has(_, k); or_l(Sd.Name.is_eq(k, k), Th.Names.has(more, k), Np.name.refl(k)))}
    case D.Position{+k, D.Claim.Proven{}} Contract.Break{}:
      K.ft(Asks<ks, D.Position{k, D.Claim.Proven{}}, Contract.Break{}>, f)
    case D.Position{+k, D.Claim.Proven{}} Contract.Ignore{}:
      Asks.none{{==}}
    case D.Position{+k, D.Claim.True{}} Contract.Obey{}:
      K.ft(Asks<ks, D.Position{k, D.Claim.True{}}, Contract.Obey{}>, f)
    case D.Position{+k, D.Claim.True{}} Contract.Break{}:
      K.ft(Asks<ks, D.Position{k, D.Claim.True{}}, Contract.Break{}>, f)
    case D.Position{+k, D.Claim.True{}} Contract.Ignore{}:
      Asks.none{{==}}

def tag_step(b: Bool, +p: D.Position, +t0: Contract.Tag, -rest: Contract.Tag, +q: D.Question, +ks: Names(), +more: Names(), +at: D.Position, -t: Contract.Tag,
  eb: {D.Position.is_eq(p, at) == b : Bool}, +et: {D.Asked.tag.if(b, t0, rest) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  f: {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}, +es: {ks == Names.put(Tag.is_goal(p, t0), Position.k(p), more) : Names()},
  ih: {rest == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match b:
    case False{}:
      wider(more, ks, at, t, ih(et, eq), j => h => sub(Tag.is_goal(p, t0), Position.k(p), more, ks, es, j, h))
    case True{}:
      +pe = position_eq(p, at, eb)
      +te : {D.tag(q, p) == t0 : Contract.Tag} = (%Equal.sym(D.Position, p, at, pe) : {D.tag(q, _) == t0 : Contract.Tag}; Equal.trans(Contract.Tag, D.tag(q, at), t, t0, eq, Equal.sym(Contract.Tag, t0, t, et)))
      %et : Asks<ks, at, _>
      %pe : Asks<ks, _, t0>
      here(p, t0, ks, more, (%te : {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, _)) == False{} : Bool}; f), es)

def tags_goal(+p: D.Position, +t0: Contract.Tag, +rest: List<&2, D.Asked>, +q: D.Question, +ks: Names(), +at: D.Position, -t: Contract.Tag,
  f: {Bool.and(V.Tag.is_hard(p, t0), V.Tag.is_hard(p, D.tag(q, p))) == False{} : Bool}, g: Goal<p, t0, V.Asked.ask(rest, q), ks>,
  et: {D.Asked.tag(Con{D.Asked{p, t0}, rest}, at, Contract.Ignore{}) == t : Contract.Tag}, eq: {D.tag(q, at) == t : Contract.Tag},
  ih: @more: Names() -> {V.Asked.ask(rest, q) == V.Ask.goals{more} : V.Ask} -> {D.Asked.tag(rest, at, Contract.Ignore{}) == t : Contract.Tag} -> {D.tag(q, at) == t : Contract.Tag} -> Asks<more, at, t>) -> Asks<ks, at, t>:
  match g:
    case Goal{+more, er, +es}:
      tag_step(D.Position.is_eq(p, at), p, t0, D.Asked.tag(rest, at, Contract.Ignore{}), q, ks, more, at, t, {==}, et, eq, f, es, ih(more, er))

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
      tags(asked, D.Question{asked, Contract.Ignore{}}, ks, at, D.tag(D.Question{asked, Contract.Ignore{}}, at), e, {==}, {==})
    case None{} Contract.Obey{}:
      not_goals(Asks<ks, at, D.tag(D.Question{asked, Contract.Obey{}}, at)>, V.Ask.open{V.Asked.other(asked), Contract.Obey{}}, ks, e, {==})
    case None{} Contract.Break{}:
      not_goals(Asks<ks, at, D.tag(D.Question{asked, Contract.Break{}}, at)>, V.Ask.open{V.Asked.other(asked), Contract.Break{}}, ks, e, {==})

# a question that asks for the defs ks asks nothing else
def question(q: D.Question, +names: Nm.Trie<Bool>, +ks: Names(), +at: D.Position, e: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}) -> Asks<ks, at, D.tag(q, at)>:
  match q:
    case D.Question{+asked, r}:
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

# where the proof of a name comes from: a part that has it, or a 1 of its own
type Home<-i: D.Instance, -w: List<&2, Bk.Term>, -j: Name()> is Type:
  Home{p: V.Part, has: {V.Part.has(p, j) == True{} : Bool}, ok: Sp.Part.Ok(i, w, p)}
  Home.one{s: Nm.Trie<Bool>, x: Sp.Stood<D.Instance.fill(i, w), j, s>}

def home_step(b: Bool, +p: V.Part, -rest: List<&2, V.Part>, -i: D.Instance, -w: List<&2, Bk.Term>, +j: Name(), eb: {V.Part.has(p, j) == b : Bool}, h: {Bool.or(b, V.Parts.has(rest, j)) == True{} : Bool}, ok: Sp.Part.Ok(i, w, p),
  ih: {V.Parts.has(rest, j) == True{} : Bool} -> Home<i, w, j>) -> Home<i, w, j>:
  match b:
    case True{}:
      Home{p, eb, ok}
    case False{}:
      ih(h)

def home(ps: List<&2, V.Part>, -i: D.Instance, -w: List<&2, Bk.Term>, +j: Name(), h: {V.Parts.has(ps, j) == True{} : Bool}, ev: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p))) -> Home<i, w, j>:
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

# a def of the core that stays is proven
def kept_if(b: Bool, +ds: List<&2, Bk.Def>, +i: Nat, +k: Name(), +n: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, +r: List<&2, Bk.Def>,
  +e: {Pa.drop(ds, i) == Con{Bk.Def{n, T, v, o}, r} : List<&2, Bk.Def>}, +eb: {Sd.Name.is_eq(n, k) == b : Bool},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get.if(b, Bk.Def{n, T, v, o}, Ev.Book.get(r, k))) == True{} : Bool}, +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>,
  go: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(r, k)) == True{} : Bool} -> D.Proven<ds, k>) -> D.Proven<ds, k>:
  match b:
    case True{}:
      +en : {n == k : Name()} = Np.name.eq(n, k, eb)
      +at = Pp.drop_get(ds, i, Bk.Def{n, T, v, o}, r, e)
      Hq.of_at(ds, i, k, n, T, v, o, at, en, La.good_of(ds, i, Hq.of_known(ds, i, Ok.stood_known(ds, i, k, Bk.Def{n, T, v, o}, s, en, at, x))))
    case False{}:
      go(m)

# the def of the name k is proven when the core that stays said 1 of it: at the index of its def, what the core said is known
def kept_pick(+ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>, +i: Nat, +k: Name(), +e: {Pa.drop(ds, i) == rest : List<&2, Bk.Def>},
  m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(rest, k)) == True{} : Bool}, +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>) -> D.Proven<ds, k>:
  match rest:
    case Nil{}:
      K.ff(D.Proven<ds, k>, m)
    case Con{Bk.Def{+n, +T, +v, +o}, +r}:
      kept_if(Sd.Name.is_eq(n, k), ds, i, k, n, T, v, o, r, e, {==}, m, s, x,
        a => kept_pick(ds, r, 1n+i, k, Pa.drop_next(ds, i, Bk.Def{n, T, v, o}, r, e), a, s, x))

def kept_proven(+ds: List<&2, Bk.Def>, +k: Name(), +s: Nm.Trie<Bool>, +x: Sp.Stood<ds, k, s>, m: {Maybe.is_some(&1, Bk.Def, Ev.Book.get(ds, k)) == True{} : Bool}) -> D.Proven<ds, k>:
  kept_pick(ds, ds, 0n, k, Pa.drop_zero(ds), m, s, x)

def part_proven(+i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), x: Home<i, w, j>, h: Named(D.Instance.fill(i, w), j)) -> D.Proven<D.Instance.fill(i, w), j>:
  match x:
    case Home.one{+s, y}:
      kept_proven(D.Instance.fill(i, w), j, s, y, h)
    case Home{V.Part{+ks, +s}, has, Sp.And{+em, g}}:
      +hk : Has(ks, j) = (%Ck.marks(ks, j) : {_ == True{} : Bool}; %em : {Y.Marks.has(j, _) == True{} : Bool}; has)
      Hq.piece_proven(D.Instance.fill(i, w), ks, j, hk, h, g)

# A 1 that stands
# ---------------

# a 1 that stands is one of a small book, or one of the core that stays, which is one of a small book too
def one_home(m: Maybe<&2, O.One>, +i: D.Instance, +w: List<&2, Bk.Term>, +j: Name(), h: {O.One.stands(m) == True{} : Bool}, x: Sp.One.Ok(D.Instance.fill(i, w), j, m)) -> Home<i, w, j>:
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

def known_step(b: Bool, +k: Name(), +rest: Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +j: Name(), +all: {Bool.and(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)), V.Known.all(rest, ps, os)) == True{} : Bool},
  eb: {Sd.Name.is_eq(k, j) == b : Bool}, h: {Bool.or(b, Th.Names.has(rest, j)) == True{} : Bool},
  ih: {V.Known.all(rest, ps, os) == True{} : Bool} -> Has(rest, j) -> {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == True{} : Bool}) -> {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(k, j, eb) : {Bool.or(V.Parts.has(ps, _), O.Ones.has(os, _)) == True{} : Bool}
      Np.and.l(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)), V.Known.all(rest, ps, os), all)
    case False{}:
      ih(Np.and.r(Bool.or(V.Parts.has(ps, k), O.Ones.has(os, k)), V.Known.all(rest, ps, os), all), h)

# each name of the question is in a part, or has a 1 that stands
def known_has(ks: Names(), +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +j: Name(), +all: {V.Known.all(ks, ps, os) == True{} : Bool}, h: Has(ks, j)) -> {Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == True{} : Bool}:
  match ks:
    case Nil{}:
      K.ff({Bool.or(V.Parts.has(ps, j), O.Ones.has(os, j)) == True{} : Bool}, h)
    case Con{+k, +rest}:
      known_step(Sd.Name.is_eq(k, j), k, rest, ps, os, j, all, {==}, h, a => b => known_has(rest, ps, os, j, a, b))

def home_one(b: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +j: Name(), eb: {V.Parts.has(ps, j) == b : Bool}, h: {Bool.or(b, O.Ones.has(os, j)) == True{} : Bool},
  okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), +oko: Sp.Ones.Ok(D.Instance.fill(i, w), os)) -> Home<i, w, j>:
  match b:
    case True{}:
      home(ps, i, w, j, eb, okp)
    case False{}:
      one_home(Nm.Trie.get(O.One, j, os), i, w, j, h, Ok.get_ok(os, D.Instance.fill(i, w), j, oko))

# The question in the world
# -------------------------

# the question asks for the defs of some names, and each one is in a part that the core accepts in the world
type Valid<-i: D.Instance, -q: D.Question, -w: List<&2, Bk.Term>> is Data:
  Valid{
    names: Nm.Trie<Bool>, en: {names == V.Names.of(Sl.Defs.names(Sl.Instance.book(i))) : Nm.Trie<Bool>}, ks: Names(), x: Sh.Shelf, sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, ps: List<&2, V.Part>,
    os: Nm.Trie<O.One>, fs: List<&2, V.Failed>,
    ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, has: {Bool.or(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x))) == True{} : Bool},
    okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f))}

# a name that the question asks for is in a good part, when the book has it
def home_if(b: Bool, +i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ks: Names(), +j: Name(), +hj: Has(ks, j),
  hb: {Th.Names.has(Sl.Defs.names(D.Instance.fill(i, w)), j) == True{} : Bool},
  okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), eb: {V.Known.all(ks, ps, os) == b : Bool},
  h: {Bool.or(b, V.Fails.clear(fs, ks, V.Names.part(ks, x))) == True{} : Bool}) -> Home<i, w, j>:
  match b:
    case True{}:
      home_one(V.Parts.has(ps, j), i, w, ps, os, j, {==}, known_has(ks, ps, os, j, eb, hj), okp, oko)
    case False{}:
      +cs = Pt.C(x, ks)
      Home{V.Part{cs, V.Marks.of(cs)}, (%Equal.sym(Bool, Y.Marks.has(j, V.Marks.of(cs)), Th.Names.has(cs, j), Ck.marks(cs, j)) : {_ == True{} : Bool}; Pt.asked(x, D.Instance.fill(i, w), sf, ks, j, hj, hb)), Sp.And{{==}, Fk.clear_piece(fs, i, w, x, sf, ks, okf, h)}}

def home_of(+i: D.Instance, +w: List<&2, Bk.Term>, +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +ks: Names(), +j: Name(), +hj: Has(ks, j), hb: Named(D.Instance.fill(i, w), j),
  okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)), h: {Bool.or(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x))) == True{} : Bool}) -> Home<i, w, j>:
  home_if(V.Known.all(ks, ps, os), i, w, x, sf, ps, os, fs, ks, j, hj, (%Kp.get_named(D.Instance.fill(i, w), j) : {_ == True{} : Bool}; hb), okp, oko, okf, {==}, h)

def Holds.some(m: Maybe<&1, D.Constraint>, w: List<&2, Bk.Term>) -> Type:
  match m:
    case Some{c}:
      D.Holds(c, w)
    case None{}:
      Unit

def holds_if(-w: List<&2, Bk.Term>, -i: D.Instance, -k: Name(), m: Maybe<Bk.Def>, -constraint: D.Constraint, h: {D.constraint_at.if(m, D.Constraint{i, D.Position{k, D.Claim.Proven{}}}) == Some{constraint} : Maybe<&1, D.Constraint>},
  pr: {Maybe.is_some(&1, Bk.Def, m) == True{} : Bool} -> D.Proven<D.Instance.fill(i, w), k>) -> D.Holds(constraint, w):
  match m:
    case None{}:
      K.ff(D.Holds(constraint, w), Equal.cong(Maybe<&1, D.Constraint>, Bool, x => Maybe.is_some(&1, D.Constraint, x), None{}, Some{constraint}, h))
    case Some{d}:
      %h : Holds.some(_, w)
      pr({==})

def proven_there(+i: D.Instance, +w: List<&2, Bk.Term>, +k: Name(), x: Named(D.Instance.fill(i, w), k) -> Home<i, w, k>, +n: Named(D.Instance.fill(i, w), k)) -> D.Proven<D.Instance.fill(i, w), k>:
  part_proven(i, w, k, x(n), n)

def holds(i: D.Instance, +w: List<&2, Bk.Term>, +k: Name(), -constraint: D.Constraint, x: Named(D.Instance.fill(i, w), k) -> Home<i, w, k>, h: {D.constraint_at(i, D.Position{k, D.Claim.Proven{}}) == Some{constraint} : Maybe<&1, D.Constraint>}) -> D.Holds(constraint, w):
  match i:
    case D.Instance{+ds, +open}:
      holds_if(w, D.Instance{ds, open}, k, Ev.Book.get(ds, k), constraint, h, n => proven_there(D.Instance{ds, open}, w, k, x, fill_named(ds, open, w, k, n)))

def agrees(+i: D.Instance, +w: List<&2, Bk.Term>, +ks: Names(), +x: Sh.Shelf, +sf: Sp.Shelf.For<x, D.Instance.fill(i, w)>, +ps: List<&2, V.Part>, +os: Nm.Trie<O.One>, +fs: List<&2, V.Failed>, +all: {Bool.or(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x))) == True{} : Bool},
  +okp: Sp.Every(V.Part, ps, p => Sp.Part.Ok(i, w, p)), +oko: Sp.Ones.Ok(D.Instance.fill(i, w), os), +okf: Sp.Every(V.Failed, fs, f => Sp.Failed.Ok(i, w, x, f)),
  +at: D.Position, -t: Contract.Tag, a: Asks<ks, at, t>, -constraint: D.Constraint, h: {D.constraint_at(i, at) == Some{constraint} : Maybe<&1, D.Constraint>}) -> Contract.Agrees(t, D.Holds(constraint, w)):
  match a:
    case Asks.none{e}:
      %e : Contract.Agrees(_, D.Holds(constraint, w))
      Unit{}
    case Asks.goal{+k, ep, et, hk}:
      %et : Contract.Agrees(_, D.Holds(constraint, w))
      holds(i, w, k, constraint, n => home_of(i, w, x, sf, ps, os, fs, ks, k, hk, n, okp, oko, okf, all),
        (%Equal.sym(D.Position, D.Position{k, D.Claim.Proven{}}, at, ep) : {D.constraint_at(i, _) == Some{constraint} : Maybe<&1, D.Constraint>}; h))

def valid_at(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, v: Valid<i, q, w>, +at: D.Position) -> Contract.Matches.At(D.domain(), i, q, w, at):
  match v:
    case Valid{+names, en, +ks, +x, +sf, +ps, +os, +fs, +ea, +all, +okp, +oko, +okf}:
      constraint => h => agrees(i, w, ks, x, sf, ps, os, fs, all, okp, oko, okf, at, D.tag(q, at), question(q, names, ks, at, ea), constraint, h)

def matches(+i: D.Instance, +q: D.Question, +w: List<&2, Bk.Term>, +v: Valid<i, q, w>, ats: List<&2, D.Position>) -> Contract.Every(&2, D.Position, at => Contract.Matches.At(D.domain(), i, q, w, at), ats):
  match ats:
    case Nil{}:
      Unit{}
    case Con{+at, more}:
      Tuple{valid_at(i, q, w, v, at), matches(i, q, w, v, more)}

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
  K.ff(G, Equal.cong(V.Say, Bool, y => Say.is_found(y), V.Say.unknown{hs}, V.Say.found{told}, e))

def say_step(b: Bool, -i: D.Instance, -q: D.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, +w: List<&2, Bk.Term>, -rest: V.Say, en: {List.length(&2, Bk.Term, w) == List.length(&2, List<&2, Word(8n)>, Sl.Instance.open(i)) : Nat}, e: {V.Say.if(b, room, w, u => rest) == V.Say.found{told} : V.Say},
  v: {b == True{} : Bool} -> Valid<i, q, w>, ih: {rest == V.Say.found{told} : V.Say} -> Found<i, q, room, told>) -> Found<i, q, room, told>:
  match b:
    case True{}:
      Found{w, v({==}), en, Equal.cong(V.Say, Maybe<&2, List<&2, Bk.Term>>, y => Say.told(y), V.Say.found{V.Told.of(room, w)}, V.Say.found{told}, e)}
    case False{}:
      ih(e)

def KnownNames(+names: Nm.Trie<Bool>, i: D.Instance) -> Data:
  {names == V.Names.of(Sl.Defs.names(Sl.Instance.book(i))) : Nm.Trie<Bool>}

def valid(t: V.Tried, -i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +ks: Names(), +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, ok: Sp.Tried.Ok(i, t), h: {V.Tried.has(t, ks) == True{} : Bool}) -> Valid<i, q, V.Tried.world(t)>:
  match t ok:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{_, sf, okp, oko, okf, _, _}:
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

def names_eq(a: Names(), b: Names(), +h: {V.Names.same(a, b) == True{} : Bool}) -> {a == b : Names()}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{k, b}:
      K.ff({Nil{} == Con{k, b} : Names()}, h)
    case Con{j, a} Nil{}:
      K.ff({Con{j, a} == Nil{} : Names()}, h)
    case Con{+j, +a} Con{+k, +b}:
      %Np.name.eq(j, k, K.and.l(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)) : {Con{j, a} == Con{_, b} : Names()}
      Equal.cong(Names(), Names(), x => Con{j, x}, a, b, names_eq(a, b, K.and.r(Sd.Name.is_eq(j, k), V.Names.same(a, b), h)))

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

def look_pick(b: Bool, -js: Names(), +ks: Names(), +x: Sh.Shelf, +fs: List<&2, V.Failed>, -clear: Bool, -hints: List<&2, Sl.Hint>, -new: Unit -> V.Glance, eb: {V.Names.same(js, ks) == b : Bool}, hk: {clear == V.Fails.clear(fs, js, V.Names.part(js, x)) : Bool}, eq: {b == True{} : Bool} -> {js == ks : Names()},
  hn: {Glance.clear(new(Unit{})) == V.Fails.clear(fs, ks, V.Names.part(ks, x)) : Bool}) -> {Glance.clear(V.Glance.pick(b, V.Glance{js, clear, hints}, new)) == V.Fails.clear(fs, ks, V.Names.part(ks, x)) : Bool}:
  match b:
    case True{}:
      %eq({==}) : {clear == V.Fails.clear(fs, _, V.Names.part(_, x)) : Bool}
      hk
    case False{}:
      hn

def look_or(m: Maybe<&2, V.Glance>, +i: D.Instance, +ks: Names(), +x: Sh.Shelf, +fs: List<&2, V.Failed>, -new: Unit -> V.Glance, ok: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, x, fs, g)), hn: {Glance.clear(new(Unit{})) == V.Fails.clear(fs, ks, V.Names.part(ks, x)) : Bool}) ->
  {Glance.clear(V.Glance.or(m, ks, new)) == V.Fails.clear(fs, ks, V.Names.part(ks, x)) : Bool}:
  match m ok:
    case None{} _:
      hn
    case Some{V.Glance{+js, +clear, +hints}} Sp.And{_, e}:
      look_pick(V.Names.same(js, ks), js, ks, x, fs, clear, hints, new, {==},
        Equal.trans(Bool, clear, Glance.clear(Kept(i, x, fs, js)), V.Fails.clear(fs, js, V.Names.part(js, x)), Equal.cong(V.Glance, Bool, g => Glance.clear(g), V.Glance{js, clear, hints}, Kept(i, x, fs, js), e), new_clear(V.Fails.clear(fs, js, V.Names.part(js, x)), js, u => V.Tried.hints(Bare(x, fs), Sl.Instance.open(i), Sp.Names.marked(i), V.Hints.bad(Sl.Instance.book(i), Sp.Names.marked(i)), js, V.Names.part(js, x)))),
        h => names_eq(js, ks, h), hn)

def look_clear(t: V.Tried, +i: D.Instance, +open: Names(), +names: Nm.Trie<Bool>, +bad: List<&2, Sl.Hint>, +ks: Names(), ok: Sp.Tried.Ok(i, t), h: {Glance.clear(V.Glance.get(t, open, names, bad, ks)) == True{} : Bool}) -> {V.Tried.has(t, ks) == True{} : Bool}:
  match t ok:
    case V.Tried{+w, +x, +ps, +os, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, og}:
      +t : V.Tried = V.Tried{w, x, ps, os, fs, runs, gs}
      or_r(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x)),
        (%look_or(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), i, ks, x, fs, u => V.Glance.of(t, open, names, bad, ks), Se.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), og),
           new_clear(V.Fails.clear(fs, ks, V.Names.part(ks, x)), ks, u => V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, x)))) : {_ == True{} : Bool}; h))

def goals_found(k: V.Glance, +t: V.Tried, -i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +j: D.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +ks: Names(), +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>,
  +ea: {V.Question.ask(q, names) == V.Ask.goals{ks} : V.Ask}, hc: {Glance.clear(k) == True{} : Bool} -> {V.Tried.has(t, ks) == True{} : Bool}, e: {V.Goals.say(k, j, names, whole, V.Tried.world(t), more, turns, room, ks) == V.Say.found{told} : V.Say}, +ok: Sp.Tried.Ok(i, t), ev: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match k:
    case V.Glance{_, +clear, +hints}:
      +hs = V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, names), V.Names.within(ks, Sl.Instance.open(j)))), j, V.Turns.hints(turns, ks, hints))
      say_step(clear, i, q, room, told, V.Tried.world(t), V.Tried.say(more, ks, room, u => V.Say.unknown{hs}), fits(t, i, ok), e,
        h => valid(t, i, q, names, en, ks, ea, ok, hc(h)), e2 => tried_found(more, i, q, names, en, ks, room, hs, told, ea, e2, ev))

def parts_say(t: V.Tried, +ks: Names(), h: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == True{} : Bool}) -> {V.Tried.has(t, ks) == True{} : Bool}:
  match t:
    case V.Tried{w, +x, +ps, +os, +fs, _, _}:
      or_l(V.Known.all(ks, ps, os), V.Fails.clear(fs, ks, V.Names.part(ks, x)), h)

def ask_found(a: V.Ask, +i: D.Instance, -q: D.Question, +names: Nm.Trie<Bool>, +en: KnownNames(names, i), +j: D.Instance, +bad: List<&2, Sl.Hint>, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, +ea: {V.Question.ask(q, names) == a : V.Ask},
  e: {V.Ask.say(a, j, names, bad, whole, t, more, turns, room) == V.Say.found{told} : V.Say}, +ok: Sp.Tried.Ok(i, t), ev: Sp.Every(V.Tried, more, t => Sp.Tried.Ok(i, t))) -> Found<i, q, room, told>:
  match a:
    case V.Ask.bad{m}:
      not_found(Found<i, q, room, told>, [V.Misnamed.hint(m, None{})], told, e)
    case V.Ask.open{at, tag}:
      not_found(Found<i, q, room, told>, [Sl.Hint.open{at, tag}], told, e)
    case V.Ask.goals{+ks}:
      say_step(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), i, q, room, told, V.Tried.world(t), V.Goals.say(V.Glance.get(t, Sl.Instance.open(j), names, bad, ks), j, names, whole, V.Tried.world(t), more, turns, room, ks), fits(t, i, ok), e,
        h => valid(t, i, q, names, en, ks, ea, ok, parts_say(t, ks, h)),
        e2 => goals_found(V.Glance.get(t, Sl.Instance.open(j), names, bad, ks), t, i, q, names, en, j, whole, more, turns, ks, room, told, ea, h => look_clear(t, i, Sl.Instance.open(j), names, bad, ks, ok, h), e2, ok, ev))

def found(c: V.Compiled, +i: D.Instance, +q: D.Question, +room: Bool, -told: Maybe<&2, List<&2, Bk.Term>>, e: {V.Say.of(c, q, room) == V.Say.found{told} : V.Say}, r: Sp.Represents(c, i)) -> Found<i, q, room, told>:
  match c r:
    case V.Compiled{+j, +names, +bad, +whole, _, +t, +more, +turns} Sp.Compiled.Of{ei, en, _, _, _, _, tt, ts, _}:
      ask_found(V.Question.ask(q, names), i, q, names, en, j, bad, whole, t, more, turns, room, told, {==}, e, tt, ts)

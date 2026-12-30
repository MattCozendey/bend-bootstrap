import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as S
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../turns.bend as T
import ./checks_go.bend as Go
import ./costs_want.bend as Wa
import ./costs_work.bend as Wo
import ./solver_core.bend as Co
import ./solver_every.bend as E
import ./solver_look.bend as Lo
import ./solver_say.bend as Sa
import ./ctx.bend as Ctx

# Where a fuel hint comes from
# ============================
#
# Only from a look at a question of which no run told anything. So it is there exactly then, and it has the price.

def Hints() -> Data:
  List<&2, Sl.Hint>

def Hint.other(h: Sl.Hint) -> Bool:
  match h:
    case Sl.Hint.fuel{_, _}:
      False{}
    case _:
      True{}

# no fuel hint
def Other(hs: Hints()) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, rest}:
      Bool.and(Hint.other(h), Other(rest))

def Fuel(+k: List<&2, Word(8n)>, +n: U32, hs: Hints()) -> Type:
  Sl.Lists(Sl.Hint, hs, Sl.Hint.fuel{k, n})

def two(+h: Sl.Hint, +rest: Hints(), ha: Ctx.Is(Hint.other(h)), hb: Ctx.Is(Other(rest))) -> Ctx.Is(Other(Con{h, rest})):
  K.and.i(Hint.other(h), Other(rest), ha, hb)

def other_no(hs: Hints(), -A: Type, +k: List<&2, Word(8n)>, +n: U32, +h: Ctx.Is(Other(hs)), l: Fuel(k, n, hs)) -> A:
  match hs l:
    case Nil{} l:
      Empty.absurd(A, l)
    case Con{+x, +rest} Inl{e}:
      K.ff(A, (%e : Ctx.Is(Hint.other(_)); K.and.l(Hint.other(x), Other(rest), h)))
    case Con{+x, +rest} Inr{l}:
      other_no(rest, A, k, n, K.and.r(Hint.other(x), Other(rest), h), l)

def app_other(a: Hints(), +b: Hints(), +ha: Ctx.Is(Other(a)), hb: Ctx.Is(Other(b))) -> Ctx.Is(Other(List.append(&2, Sl.Hint, a, b))):
  match a:
    case Nil{}:
      hb
    case Con{+h, +rest}:
      two(h, List.append(&2, Sl.Hint, rest, b), K.and.l(Hint.other(h), Other(rest), ha), app_other(rest, b, K.and.r(Hint.other(h), Other(rest), ha), hb))

# The hints of the core
# ---------------------

def said_other(b: Bool, -cs: List<&2, Sl.Choice>, -k: List<&2, Word(8n)>, -c: Word(8n)) -> Ctx.Is(Hint.other(V.Hint.said.if(b, cs, k, c))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def why_other(b: Bool, +cs: List<&2, Sl.Choice>, +k: List<&2, Word(8n)>, +c: Word(8n), +rest: Hints(), h: Ctx.Is(Other(rest))) -> Ctx.Is(Other(V.Why.put.hint(b, cs, k, c, rest))):
  match b:
    case True{}:
      two(V.Hint.said.if(Sl.Letter.refuses(Sd.Byte.to_u32(c)), cs, k, c), rest, said_other(Sl.Letter.refuses(Sd.Byte.to_u32(c)), cs, k, c), h)
    case False{}:
      h

def whys_other(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), h: Ctx.Is(Other(rest))) -> Ctx.Is(Other(V.Whys.hints(why, cs, s, rest))):
  match why:
    case Nil{}:
      h
    case Con{V.Why{_, +k, +b}, +more}:
      whys_other(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), why_other(Y.Marks.has(k, s), cs, k, b, rest, h))

def failed_if(ok: Bool, +cs: List<&2, Sl.Choice>, +why: List<&2, V.Why>, +c: V.Part) -> Ctx.Is(Other(V.Failed.hints.if(ok, cs, why, c))):
  match ok:
    case True{}:
      whys_other(why, cs, V.Part.s(c), Nil{}, {==})
    case False{}:
      {==}

def failed_other(f: V.Failed, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names()) -> Ctx.Is(Other(V.Failed.hints(f, ks, c, open))):
  match f:
    case V.Failed{V.Job{+asked, +p, +old, +step, +choices, +fit}, +why, _}:
      failed_if(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open)), choices, why, c)

def fails_other(fs: List<&2, V.Failed>, +ks: Ctx.Names(), +c: V.Part, +open: Ctx.Names()) -> Ctx.Is(Other(V.Fails.said(fs, ks, c, open))):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      app_other(V.Failed.hints(f, ks, c, open), V.Fails.said(rest, ks, c, open), failed_other(f, ks, c, open), fails_other(rest, ks, c, open))

def put_other(b: Bool, +h: Sl.Hint, +rest: Hints(), hh: Ctx.Is(Hint.other(h)), hr: Ctx.Is(Other(rest))) -> Ctx.Is(Other(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      two(h, rest, hh, hr)

def once_other(hs: Hints(), +seen: Nm.Trie<Bool>, +h: Ctx.Is(Other(hs))) -> Ctx.Is(Other(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +k = V.Hint.key(x)
      put_other(Y.Marks.has(k, seen), x, V.Hints.once(rest, Y.Marks.put(k, seen)), K.and.l(Hint.other(x), Other(rest), h), once_other(rest, Y.Marks.put(k, seen), K.and.r(Hint.other(x), Other(rest), h)))

def within_other(hs: Hints(), +s: Nm.Trie<Bool>, +h: Ctx.Is(Other(hs))) -> Ctx.Is(Other(V.Hints.within(hs, s))):
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      put_other(Bool.not(Y.Marks.has(V.Hint.name(x), s)), x, V.Hints.within(rest, s), K.and.l(Hint.other(x), Other(rest), h), within_other(rest, s, K.and.r(Hint.other(x), Other(rest), h)))

def misnamed_other(m: V.Misnamed, -by: Maybe<&2, List<&2, Word(8n)>>) -> Ctx.Is(Hint.other(V.Misnamed.hint(m, by))):
  match m:
    case V.Misnamed{True{}, _}:
      {==}
    case V.Misnamed{False{}, _}:
      {==}

def cons_other(m: Maybe<&2, V.Misnamed>, +by: List<&2, Word(8n)>, +rest: Hints(), h: Ctx.Is(Other(rest))) -> Ctx.Is(Other(V.Hint.cons(V.Hint.bad(m, by), rest))):
  match m:
    case None{}:
      h
    case Some{+m}:
      two(V.Misnamed.hint(m, Some{by}), rest, misnamed_other(m, Some{by}), h)

def bad_other(ds: List<&2, Bk.Def>, +names: Nm.Trie<Bool>) -> Ctx.Is(Other(V.Hints.bad(ds, names))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      cons_other(V.Term.bad(T, names, V.Term.bad(v, names, None{})), k, V.Hints.bad(rest, names), bad_other(rest, names))

def twice_other(m: Maybe<&2, V.Misnamed>, +hs: Hints(), h: Ctx.Is(Other(hs))) -> Ctx.Is(Other(V.Twice.put(m, hs))):
  match m:
    case None{}:
      h
    case Some{+m}:
      two(V.Misnamed.hint(m, None{}), hs, misnamed_other(m, None{}), h)

def names_other(+ks: Ctx.Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +fs: List<&2, V.Failed>, +c: V.Part, +open: Ctx.Names(), hb: Ctx.Is(Other(bad))) -> Ctx.Is(Other(V.Names.hints(ks, names, bad, fs, c, open))):
  +said = V.Fails.hints(fs, ks, c, open)
  +rest = V.Hints.within(bad, V.Part.s(c))
  twice_other(V.Names.twice(ks, names), List.append(&2, Sl.Hint, said, rest), app_other(said, rest, once_other(V.Fails.said(fs, ks, c, open), Nm.Trie.empty{}, fails_other(fs, ks, c, open)), within_other(bad, V.Part.s(c), hb)))

def limit_other(ds: List<&2, Bk.Def>, -open: Ctx.Names()) -> Ctx.Is(Other(V.Limit.hints(ds, open))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{_, _, _, _}, _}:
      {==}

# The hints of the search
# -----------------------

def ok_other(-i: S.Instance, h: Sl.Hint, o: Sp.Hint.Ok(i, h)) -> Ctx.Is(Hint.other(h)):
  match h:
    case Sl.Hint.fuel{_, _}:
      o
    case Sl.Hint.partial{_, _}:
      {==}
    case Sl.Hint.fix{_, _}:
      {==}
    case Sl.Hint.cut{_}:
      {==}
    case Sl.Hint.refused{_, _, _}:
      {==}
    case Sl.Hint.headed{_, _, _, _}:
      {==}
    case Sl.Hint.missing{_, _}:
      {==}
    case Sl.Hint.twice{_, _}:
      {==}
    case Sl.Hint.gave_up{_, _, _}:
      {==}
    case Sl.Hint.open{_, _}:
      {==}
    case Sl.Hint.guess{_, _, _}:
      {==}

def every_other(-i: S.Instance, hs: Hints(), o: Sp.Every(Sl.Hint, hs, h => Sp.Hint.Ok(i, h))) -> Ctx.Is(Other(hs)):
  match hs o:
    case Nil{} _:
      {==}
    case Con{+h, +rest} Sp.And{a, b}:
      two(h, rest, ok_other(i, h, a), every_other(i, rest, b))

def partial_other(-i: S.Instance, all: List<&2, Sl.Choice>, new: List<&2, Sh.New>) -> Ctx.Is(Hint.other(T.Partial.of(i, all, new))):
  match all new:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{_, _} Con{_, _}:
      {==}

def best_back(-i: S.Instance, -ks: Ctx.Names(), b: V.Best, -rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, o: Sp.Best.Ok(i, ks, b), l: Fuel(k, n, V.Best.put(b, rest))) -> Fuel(k, n, rest):
  match b o l:
    case V.Best{_, None{}} _ l:
      l
    case V.Best{_, Some{h}} Sp.Partial.Of{_, _, +all, +new, _, _, _, _, _, +eh, _, _} Inl{e}:
      K.ff(Fuel(k, n, rest), (%e : Ctx.Is(Hint.other(_)); %Equal.sym(Sl.Hint, h, T.Partial.of(i, all, new), eh) : Ctx.Is(Hint.other(_)); partial_other(i, all, new)))
    case V.Best{_, Some{h}} _ Inr{l}:
      l

def app_back(a: Hints(), -b: Hints(), +k: List<&2, Word(8n)>, +n: U32, +h: Ctx.Is(Other(a)), l: Fuel(k, n, List.append(&2, Sl.Hint, a, b))) -> Fuel(k, n, b):
  match a l:
    case Nil{} l:
      l
    case Con{+x, +rest} Inl{e}:
      K.ff(Fuel(k, n, b), (%e : Ctx.Is(Hint.other(_)); K.and.l(Hint.other(x), Other(rest), h)))
    case Con{+x, +rest} Inr{l}:
      app_back(rest, b, k, n, K.and.r(Hint.other(x), Other(rest), h), l)

def turns_if(b: Bool, -i: S.Instance, -ks: Ctx.Names(), +stay: V.Best, +split: V.Best, +hints: Hints(), +more: List<&2, V.Turn>, +js: Ctx.Names(), +rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, oa: Sp.Best.Ok(i, js, stay), ob: Sp.Best.Ok(i, js, split), oh: Ctx.Is(Other(hints)), go: Fuel(k, n, V.Turns.hints(more, ks, rest)) -> Fuel(k, n, rest),
  l: Fuel(k, n, V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest)))) -> Fuel(k, n, rest):
  match b:
    case True{}:
      app_back(hints, rest, k, n, oh, best_back(i, js, split, List.append(&2, Sl.Hint, hints, rest), k, n, ob, best_back(i, js, stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), k, n, oa, l)))
    case False{}:
      go(l)

# the search says nothing of fuel
def turns_back(ts: List<&2, V.Turn>, +i: S.Instance, +ks: Ctx.Names(), +rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, o: Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u)), l: Fuel(k, n, V.Turns.hints(ts, ks, rest))) -> Fuel(k, n, rest):
  match ts o:
    case Nil{} _:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more} Sp.And{Sp.And{_, Sp.And{oa, Sp.And{ob, oh}}}, om}:
      turns_if(V.Names.same(js, ks), i, ks, stay, split, hints, more, js, rest, k, n, oa, ob, every_other(i, hints, oh), y => turns_back(more, i, ks, rest, k, n, om, y), l)

def put_back(ok: Bool, -i: S.Instance, -rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, l: Fuel(k, n, V.Goals.put(ok, i, rest))) -> Fuel(k, n, rest):
  match ok l:
    case False{} l:
      l
    case True{} Inl{e}:
      K.ff(Fuel(k, n, rest), (%e : Ctx.Is(Hint.other(_)); {==}))
    case True{} Inr{l}:
      l

# and it leaves the hints of the core
def best_in(b: V.Best, -rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, rest)) -> Fuel(k, n, V.Best.put(b, rest)):
  match b:
    case V.Best{_, None{}}:
      l
    case V.Best{_, Some{h}}:
      Inr{l}

def app_in(a: Hints(), -b: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, b)) -> Fuel(k, n, List.append(&2, Sl.Hint, a, b)):
  match a:
    case Nil{}:
      l
    case Con{x, rest}:
      Inr{app_in(rest, b, k, n, l)}

def turns_in_if(b: Bool, +stay: V.Best, +split: V.Best, +hints: Hints(), +more: List<&2, V.Turn>, -ks: Ctx.Names(), +rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, go: Fuel(k, n, rest) -> Fuel(k, n, V.Turns.hints(more, ks, rest)), l: Fuel(k, n, rest)) ->
  Fuel(k, n, V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest))):
  match b:
    case True{}:
      best_in(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), k, n, best_in(split, List.append(&2, Sl.Hint, hints, rest), k, n, app_in(hints, rest, k, n, l)))
    case False{}:
      go(l)

def turns_in(ts: List<&2, V.Turn>, +ks: Ctx.Names(), +rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, rest)) -> Fuel(k, n, V.Turns.hints(ts, ks, rest)):
  match ts:
    case Nil{}:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      turns_in_if(V.Names.same(js, ks), stay, split, hints, more, ks, rest, k, n, y => turns_in(more, ks, rest, k, n, y), l)

def put_in(ok: Bool, -i: S.Instance, -rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, rest)) -> Fuel(k, n, V.Goals.put(ok, i, rest)):
  match ok:
    case False{}:
      l
    case True{}:
      Inr{l}

# The look
# --------

# no run told of the names, and the hint has the price
type Untold<-t: V.Tried, -ks: Ctx.Names(), -open: Ctx.Names(), -k: List<&2, Word(8n)>, -n: U32> is Data:
  Untold{et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}, e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}}

def fuel_back(told: Bool, hs: Hints(), +lim: Hints(), +f: Sl.Hint, +k: List<&2, Word(8n)>, +n: U32, +hh: Ctx.Is(Other(hs)), +hl: Ctx.Is(Other(lim)), l: Fuel(k, n, V.Fuel.if(told, hs, u => lim, u => f))) -> Sp.And<{told == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>:
  match told hs l:
    case True{} Con{+x, +rest} l:
      other_no(Con{x, rest}, Sp.And<{True{} == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hh, l)
    case True{} Nil{} l:
      other_no(lim, Sp.And<{True{} == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hl, l)
    case False{} +hs Inl{e}:
      Sp.And{{==}, e}
    case False{} +hs Inr{l}:
      other_no(hs, Sp.And<{False{} == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hh, l)

def look_of(-t: V.Tried, -ks: Ctx.Names(), -open: Ctx.Names(), -k: List<&2, Word(8n)>, -n: U32, x: Sp.And<{V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}, {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}>) -> Untold<t, ks, open, k, n>:
  match x:
    case Sp.And{a, b}:
      Untold{a, b}

def hints_back(t: V.Tried, +open: Ctx.Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, +hb: Ctx.Is(Other(bad)), l: Fuel(k, n, V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t))))) -> Untold<t, ks, open, k, n>:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +c = V.Names.part(ks, x)
      look_of(V.Tried{w, x, ps, os, fs, rs, g}, ks, open, k, n, fuel_back(V.Fails.told(fs, ks, c, open), V.Names.hints(ks, names, bad, fs, c, open), V.Limit.hints(V.Part.book(c, x), open), Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)))}, k, n, names_other(ks, names, bad, fs, c, open, hb), limit_other(V.Part.book(c, x), open), l))

def Seen(+i: S.Instance, +t: V.Tried, +ks: Ctx.Names()) -> V.Glance:
  V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

# the look is a new one, or it is kept, and then a run told of the names
type Saw<-g: V.Glance, -t: V.Tried, -i: S.Instance, -ks: Ctx.Names()> is Data:
  Saw.new{e: {g == Lo.Look(i, t, ks) : V.Glance}}
  Saw.told{h: Ctx.Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i))), e: {g == Lo.Look(i, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), ks) : V.Glance}}

def saw_if(b: Bool, +js: Ctx.Names(), +clear: Bool, +hints: Hints(), +t: V.Tried, +i: S.Instance, +ks: Ctx.Names(), +eb: {V.Names.same(js, ks) == b : Bool}, h: Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), V.Glance{js, clear, hints})) -> Saw<V.Glance.pick(b, V.Glance{js, clear, hints}, u => Lo.Look(i, t, ks)), t, i, ks>:
  match b h:
    case False{} _:
      Saw.new{{==}}
    case True{} Sp.And{+ht, +e}:
      +es = Go.names_eq(js, ks, eb)
      Saw.told{(%es : Ctx.Is(V.Fails.told(V.Tried.fails(t), _, V.Names.part(_, V.Tried.x(t)), Sl.Instance.open(i))); ht), (%es : {V.Glance{js, clear, hints} == Lo.Look(i, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), _) : V.Glance}; e)}

def saw_or(m: Maybe<&2, V.Glance>, +t: V.Tried, +i: S.Instance, +ks: Ctx.Names(), h: Sp.Maybe.Every(V.Glance, m, g => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g))) -> Saw<V.Glance.or(m, ks, u => Lo.Look(i, t, ks)), t, i, ks>:
  match m:
    case None{}:
      Saw.new{{==}}
    case Some{V.Glance{+js, +clear, +hints}}:
      saw_if(V.Names.same(js, ks), js, clear, hints, t, i, ks, {==}, h)

def saw(t: V.Tried, +i: S.Instance, +ks: Ctx.Names(), h: Sp.Tried.Ok(i, t)) -> Saw<Seen(i, t, ks), t, i, ks>:
  match t h:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, eg}:
      saw_or(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), V.Tried{world, x, ps, ones, fs, runs, gs}, i, ks, E.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), eg))

# What is said
# ------------

def Has(ts: List<&2, V.Tried>, +ks: Ctx.Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, more}:
      Bool.or(V.Tried.has(t, ks), Has(more, ks))

def more_if(b: Bool, +room: Bool, -w: List<&2, Bk.Term>, -has: Bool, +rest: V.Say, -hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, go: Fuel(k, n, Sa.Say.hints(rest)) -> Sigma<{has == False{} : Bool}, _ => Fuel(k, n, hs)>, l: Fuel(k, n, Sa.Say.hints(V.Say.if(b, room, w, u => rest)))) -> Sigma<{Bool.or(b, has) == False{} : Bool}, _ => Fuel(k, n, hs)>:
  match b:
    case True{}:
      Empty.absurd(Sigma<{True{} == False{} : Bool}, _ => Fuel(k, n, hs)>, l)
    case False{}:
      go(l)

def more_back(ts: List<&2, V.Tried>, +ks: Ctx.Names(), +room: Bool, +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, l: Fuel(k, n, Sa.Say.hints(V.Tried.say(ts, ks, room, v => V.Say.unknown{hs})))) -> Sigma<{Has(ts, ks) == False{} : Bool}, _ => Fuel(k, n, hs)>:
  match ts:
    case Nil{}:
      Tuple{{==}, l}
    case Con{+t, +more}:
      more_if(V.Tried.has(t, ks), room, V.Tried.world(t), Has(more, ks), V.Tried.say(more, ks, room, v => V.Say.unknown{hs}), hs, k, n, y => more_back(more, ks, room, hs, k, n, y), l)

def more_in_if(b: Bool, -room: Bool, -w: List<&2, Bk.Term>, -has: Bool, -rest: V.Say, -k: List<&2, Word(8n)>, -n: U32, h: {Bool.or(b, has) == False{} : Bool}, go: {has == False{} : Bool} -> Fuel(k, n, Sa.Say.hints(rest))) -> Fuel(k, n, Sa.Say.hints(V.Say.if(b, room, w, u => rest))):
  match b:
    case True{}:
      K.ft(Fuel(k, n, Nil{}), h)
    case False{}:
      go(h)

def more_in(ts: List<&2, V.Tried>, +ks: Ctx.Names(), +room: Bool, +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, h: {Has(ts, ks) == False{} : Bool}, l: Fuel(k, n, hs)) -> Fuel(k, n, Sa.Say.hints(V.Tried.say(ts, ks, room, v => V.Say.unknown{hs}))):
  match ts:
    case Nil{}:
      l
    case Con{+t, +more}:
      more_in_if(V.Tried.has(t, ks), room, V.Tried.world(t), Has(more, ks), V.Tried.say(more, ks, room, v => V.Say.unknown{hs}), k, n, h, y => more_in(more, ks, room, hs, k, n, y, l))

# the fuel hint has the price, and nothing is known of the question
type Cost<-t: V.Tried, -i: S.Instance, -ks: Ctx.Names(), -more: List<&2, V.Tried>, -k: List<&2, Word(8n)>, -n: U32> is Data:
  Cost{b: Wo.Blank(ks, Sl.Instance.open(i), t), e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, n} : Sl.Hint}, m: {Has(more, ks) == False{} : Bool}}

def cost_of(t: V.Tried, -i: S.Instance, -ks: Ctx.Names(), -more: List<&2, V.Tried>, -k: List<&2, Word(8n)>, -n: U32, ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, u: Untold<t, ks, Sl.Instance.open(i), k, n>, m: {Has(more, ks) == False{} : Bool}) ->
  Cost<t, i, ks, more, k, n>:
  match t u:
    case V.Tried{_, _, _, _, _, _, _} Untold{et, e}:
      Cost{Wa.Blank{ea, ec, et}, e, m}

def Goals(+i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), g: V.Glance) -> V.Say:
  V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks)

def Put(+i: S.Instance, +whole: Bool, +turns: List<&2, V.Turn>, +ks: Ctx.Names(), +hs: Hints()) -> Hints():
  V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i)))), i, V.Turns.hints(turns, ks, hs))

type Clear<-c: Bool, -more: List<&2, V.Tried>, -ks: Ctx.Names(), -k: List<&2, Word(8n)>, -n: U32, -hs: Hints()> is Type:
  Clear{ec: {c == False{} : Bool}, m: {Has(more, ks) == False{} : Bool}, l: Fuel(k, n, hs)}

def clear_of(+i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +ks: Ctx.Names(), +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), x: Sigma<{Has(more, ks) == False{} : Bool}, _ => Fuel(k, n, Put(i, whole, turns, ks, hs))>) -> Clear<False{}, more, ks, k, n, hs>:
  match x:
    case Tuple{m, l}:
      Clear{{==}, m, turns_back(turns, i, ks, hs, k, n, us, put_back(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i)))), i, V.Turns.hints(turns, ks, hs), k, n, l))}

def goals_back(c: Bool, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)),
  l: Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, V.Glance.if(c, ks, u => hs))))) -> Clear<c, more, ks, k, n, hs>:
  match c:
    case True{}:
      Empty.absurd(Clear<True{}, more, ks, k, n, hs>, l)
    case False{}:
      clear_of(i, whole, more, turns, ks, hs, k, n, us, more_back(more, ks, room, Put(i, whole, turns, ks, hs), k, n, l))

def new_back(+t: V.Tried, +i: S.Instance, +more: List<&2, V.Tried>, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool},
  x: Clear<V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), more, ks, k, n, V.Tried.hints(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, V.Names.part(ks, V.Tried.x(t)))>) -> Cost<t, i, ks, more, k, n>:
  match x:
    case Clear{ec, m, l}:
      cost_of(t, i, ks, more, k, n, ea, ec, hints_back(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, k, n, bad_other(Sl.Instance.book(i), Sp.Names.marked(i)), l), m)

def told_no(-A: Type, -t: V.Tried, -ks: Ctx.Names(), -open: Ctx.Names(), -k: List<&2, Word(8n)>, -n: U32, h: Ctx.Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open)), u: Untold<t, ks, open, k, n>) -> A:
  match u:
    case Untold{et, _}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open), False{}, Equal.sym(Bool, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open), True{}, h), et))

def told_back(-A: Type, +t: V.Tried, +i: S.Instance, -more: List<&2, V.Tried>, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, +h: Ctx.Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i))),
  x: Clear<V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), more, ks, k, n, V.Tried.hints(Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, V.Names.part(ks, V.Tried.x(t)))>) -> A:
  match x:
    case Clear{_, _, l}:
      told_no(A, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), ks, Sl.Instance.open(i), k, n, h, hints_back(Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, k, n, bad_other(Sl.Instance.book(i), Sp.Names.marked(i)), l))

def saw_back(-g: V.Glance, +t: V.Tried, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)),
  ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, w: Saw<g, t, i, ks>, l: Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, g)))) -> Cost<t, i, ks, more, k, n>:
  match w:
    case Saw.new{+e}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, V.Tried.x(t))
      new_back(t, i, more, ks, k, n, ea, goals_back(V.Fails.clear(V.Tried.fails(t), ks, c), i, whole, world, more, turns, room, ks, V.Tried.hints(t, open, Sp.Names.marked(i), Co.Bad(i), ks, c), k, n, us, (%e : Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, _))); l)))
    case Saw.told{h, +e}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, V.Tried.x(t))
      told_back(Cost<t, i, ks, more, k, n>, t, i, more, ks, k, n, h, goals_back(V.Fails.clear(V.Tried.fails(t), ks, c), i, whole, world, more, turns, room, ks, V.Tried.hints(Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), open, Sp.Names.marked(i), Co.Bad(i), ks, c), k, n, us, (%e : Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, _))); l)))

type Priced<-a: V.Ask, -t: V.Tried, -i: S.Instance, -more: List<&2, V.Tried>, -k: List<&2, Word(8n)>, -n: U32> is Data:
  Priced{ks: Ctx.Names(), ea: {a == V.Ask.goals{ks} : V.Ask}, c: Cost<t, i, ks, more, k, n>}

def Says(+a: V.Ask, +i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool) -> V.Say:
  V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, turns, room)

def one_back(-A: Type, +h: Sl.Hint, +k: List<&2, Word(8n)>, +n: U32, hh: Ctx.Is(Hint.other(h)), l: Fuel(k, n, [h])) -> A:
  other_no([h], A, k, n, two(h, Nil{}, hh, {==}), l)

def all_back(all: Bool, +t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, +ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == all : Bool}, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), tt: Sp.Tried.Ok(i, t),
  l: Fuel(k, n, Sa.Say.hints(V.Say.if(all, room, V.Tried.world(t), u => Goals(i, whole, V.Tried.world(t), more, turns, room, ks, Seen(i, t, ks)))))) -> Priced<V.Ask.goals{ks}, t, i, more, k, n>:
  match all:
    case True{}:
      Empty.absurd(Priced<V.Ask.goals{ks}, t, i, more, k, n>, l)
    case False{}:
      Priced{ks, {==}, saw_back(Seen(i, t, ks), t, i, whole, V.Tried.world(t), more, turns, room, ks, k, n, us, ea, saw(t, i, ks, tt), l)}

# a fuel hint is the price of the question
def says_back(a: V.Ask, +i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), tt: Sp.Tried.Ok(i, t),
  l: Fuel(k, n, Sa.Say.hints(Says(a, i, whole, t, more, turns, room)))) -> Priced<a, t, i, more, k, n>:
  match a:
    case V.Ask.bad{+m}:
      one_back(Priced<V.Ask.bad{m}, t, i, more, k, n>, V.Misnamed.hint(m, None{}), k, n, misnamed_other(m, None{}), l)
    case V.Ask.open{+at, +tag}:
      one_back(Priced<V.Ask.open{at, tag}, t, i, more, k, n>, Sl.Hint.open{at, tag}, k, n, {==}, l)
    case V.Ask.goals{+ks}:
      all_back(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), t, i, whole, more, turns, room, ks, k, n, {==}, us, tt, l)

# The price is said
# -----------------

def hints_in(t: V.Tried, +open: Ctx.Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool},
  e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}) -> Fuel(k, n, V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t)))):
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +c = V.Names.part(ks, x)
      %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), False{}, et) : Fuel(k, n, V.Fuel.if(_, V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)))}))
      Inl{e}

type Known3<-t: V.Tried, -ks: Ctx.Names(), -open: Ctx.Names()> is Data:
  Known3{ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}}

def blank_is(t: V.Tried, -ks: Ctx.Names(), -open: Ctx.Names(), b: Wo.Blank(ks, open, t)) -> Known3<t, ks, open>:
  match t b:
    case V.Tried{_, _, _, _, _, _, _} Wa.Blank{ea, ec, et}:
      Known3{ea, ec, et}

def saw_in(-g: V.Glance, +t: V.Tried, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32,
  +ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, +et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)) == False{} : Bool},
  +e0: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, n} : Sl.Hint}, +m: {Has(more, ks) == False{} : Bool}, w: Saw<g, t, i, ks>) -> Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, g))):
  match w:
    case Saw.told{h, _}:
      K.ft(Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, g))), Equal.trans(Bool, True{}, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), False{}, Equal.sym(Bool, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i)), True{}, h), et))
    case Saw.new{+e}:
      +open = Sl.Instance.open(i)
      +c = V.Names.part(ks, V.Tried.x(t))
      +hs = V.Tried.hints(t, open, Sp.Names.marked(i), Co.Bad(i), ks, c)
      %Equal.sym(V.Glance, g, Lo.Look(i, t, ks), e) : Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, _)))
      %Equal.sym(Bool, V.Fails.clear(V.Tried.fails(t), ks, c), False{}, ec) : Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, V.Glance.if(_, ks, u => hs))))
      more_in(more, ks, room, Put(i, whole, turns, ks, hs), k, n, m, put_in(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, open))), i, V.Turns.hints(turns, ks, hs), k, n,
        turns_in(turns, ks, hs, k, n, hints_in(t, open, Sp.Names.marked(i), Co.Bad(i), ks, k, n, et, e0))))

def cost_in(+t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Ctx.Names(), +k: List<&2, Word(8n)>, +n: U32, tt: Sp.Tried.Ok(i, t), +e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, n} : Sl.Hint},
  +m: {Has(more, ks) == False{} : Bool}, b: Known3<t, ks, Sl.Instance.open(i)>) -> Fuel(k, n, Sa.Say.hints(Says(V.Ask.goals{ks}, i, whole, t, more, turns, room))):
  match b:
    case Known3{+ea, +ec, +et}:
      %Equal.sym(Bool, V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), False{}, ea) : Fuel(k, n, Sa.Say.hints(V.Say.if(_, room, V.Tried.world(t), u => Goals(i, whole, V.Tried.world(t), more, turns, room, ks, Seen(i, t, ks)))))
      saw_in(Seen(i, t, ks), t, i, whole, V.Tried.world(t), more, turns, room, ks, k, n, ec, et, e, m, saw(t, i, ks, tt))

def says_in(-a: V.Ask, +t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +k: List<&2, Word(8n)>, +n: U32, tt: Sp.Tried.Ok(i, t), p: Priced<a, t, i, more, k, n>) -> Fuel(k, n, Sa.Say.hints(Says(a, i, whole, t, more, turns, room))):
  match p:
    case Priced{+ks, +ea, Cost{b, +e, +m}}:
      %Equal.sym(V.Ask, a, V.Ask.goals{ks}, ea) : Fuel(k, n, Sa.Say.hints(Says(_, i, whole, t, more, turns, room)))
      cost_in(t, i, whole, more, turns, room, ks, k, n, tt, e, m, blank_is(t, ks, Sl.Instance.open(i), b))

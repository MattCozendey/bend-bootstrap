import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as S
import ../ones.bend as On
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
import ../../../Shared/proofs/split.bend as By

# Where a fuel hint comes from
# ============================
#
# Only from a look at a question of which no run told anything. So it is there exactly then, and it has the price.

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Hints() -> Data:
  List<&2, Sl.Hint>

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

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

def two(+h: Sl.Hint, +rest: Hints(), ha: Is(Hint.other(h)), hb: Is(Other(rest))) -> Is(Other(Con{h, rest})):
  K.and.i(Hint.other(h), Other(rest), ha, hb)

def other_no(hs: Hints(), -A: Type, +k: List<&2, Word(8n)>, +n: U32, +h: Is(Other(hs)), l: Fuel(k, n, hs)) -> A:
  match hs l:
    case Nil{} l:
      Empty.absurd(A, l)
    case Con{+x, +rest} Inl{e}:
      K.ff(A, (%e : Is(Hint.other(_)); K.and.l(Hint.other(x), Other(rest), h)))
    case Con{+x, +rest} Inr{l}:
      other_no(rest, A, k, n, K.and.r(Hint.other(x), Other(rest), h), l)

def app_other(a: Hints(), +b: Hints(), +ha: Is(Other(a)), hb: Is(Other(b))) -> Is(Other(List.append(&2, Sl.Hint, a, b))):
  match a:
    case Nil{}:
      hb
    case Con{+h, +rest}:
      two(h, List.append(&2, Sl.Hint, rest, b), K.and.l(Hint.other(h), Other(rest), ha), app_other(rest, b, K.and.r(Hint.other(h), Other(rest), ha), hb))

def whys_other(why: List<&2, V.Why>, +cs: List<&2, Sl.Choice>, +s: Nm.Trie<Bool>, +rest: Hints(), +h: Is(Other(rest))) -> Is(Other(V.Whys.hints(why, cs, s, rest))):
  match why:
    case Nil{}:
      h
    case Con{V.Why{_, +k, +b}, +more}:
      whys_other(more, cs, s, V.Why.put.hint(Y.Marks.has(k, s), cs, k, b, rest), By.bool(Y.Marks.has(k, s), b3 => Is(Other(V.Why.put.hint(b3, cs, k, b, rest))), two(V.Hint.said.if(Sl.Letter.refuses(Sd.Byte.to_u32(b)), cs, k, b), rest, By.bool(Sl.Letter.refuses(Sd.Byte.to_u32(b)), b2 => Is(Hint.other(V.Hint.said.if(b2, cs, k, b))), {==}, {==}), h), h))

def fails_other(fs: List<&2, V.Failed>, +ks: Names(), +c: V.Part, +open: Names()) -> Is(Other(V.Fails.said(fs, ks, c, open))):
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      app_other(V.Failed.hints(f, ks, c, open), V.Fails.said(rest, ks, c, open), {\{V.Failed: \{V.Job: +asked => +p => +old => +step => +choices => +fit => +why => _ => By.bool(Bool.and(Bool.or(fit, Bool.not(V.Choices.any(choices))), V.Job.serves(V.Job{asked, p, old, step, choices, fit}, ks, c, open)), ok => Is(Other(V.Failed.hints.if(ok, choices, why, c))), whys_other(why, choices, V.Part.s(c), Nil{}, {==}), {==}); \{}}; \{}} : @f2: V.Failed -> Is(Other(V.Failed.hints(f2, ks, c, open)))}(f), fails_other(rest, ks, c, open))

def put_other(b: Bool, +h: Sl.Hint, +rest: Hints(), hh: Is(Hint.other(h)), hr: Is(Other(rest))) -> Is(Other(V.Hint.put(b, h, rest))):
  match b:
    case True{}:
      hr
    case False{}:
      two(h, rest, hh, hr)

def once_other(hs: Hints(), +seen: Nm.Trie<Bool>, +h: Is(Other(hs))) -> Is(Other(V.Hints.once(hs, seen))):
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +k = V.Hint.key(x)
      put_other(Y.Marks.has(k, seen), x, V.Hints.once(rest, Y.Marks.put(k, seen)), K.and.l(Hint.other(x), Other(rest), h), once_other(rest, Y.Marks.put(k, seen), K.and.r(Hint.other(x), Other(rest), h)))

def within_other(hs: Hints(), +s: Nm.Trie<Bool>, +h: Is(Other(hs))) -> Is(Other(V.Hints.within(hs, s))):
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      put_other(Bool.not(Y.Marks.has(V.Hint.name(x), s)), x, V.Hints.within(rest, s), K.and.l(Hint.other(x), Other(rest), h), within_other(rest, s, K.and.r(Hint.other(x), Other(rest), h)))

def misnamed_other(m: V.Misnamed, -by: Maybe<&2, List<&2, Word(8n)>>) -> Is(Hint.other(V.Misnamed.hint(m, by))):
  match m:
    case V.Misnamed{True{}, _}:
      {==}
    case V.Misnamed{False{}, _}:
      {==}

def bad_other(ds: List<&2, Bk.Def>, +names: Nm.Trie<Bool>) -> Is(Other(V.Hints.bad(ds, names))):
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, +T, +v, _}, +rest}:
      {\{None: bad_other(rest, names); \{Some: +m2 => two(V.Misnamed.hint(m2, Some{k}), V.Hints.bad(rest, names), misnamed_other(m2, Some{k}), bad_other(rest, names)); \{}}} : @m3: Maybe<&2, V.Misnamed> -> Is(Other(V.Hint.cons(V.Hint.bad(m3, k), V.Hints.bad(rest, names))))}(V.Term.bad(T, names, V.Term.bad(v, names, None{})))

def twice_other(m: Maybe<&2, V.Misnamed>, +hs: Hints(), h: Is(Other(hs))) -> Is(Other(V.Twice.put(m, hs))):
  match m:
    case None{}:
      h
    case Some{+m}:
      two(V.Misnamed.hint(m, None{}), hs, misnamed_other(m, None{}), h)

def every_other(-i: S.Instance, hs: Hints(), o: Sp.Every(Sl.Hint, hs, h => Sp.Hint.Ok(i, h))) -> Is(Other(hs)):
  match hs o:
    case Nil{} _:
      {==}
    case Con{+h, +rest} Sp.And{a, b}:
      two(h, rest, {\{Sl.Hint.fuel: _ => _ => o2 => o2; \{Sl.Hint.partial: _ => _ => o2 => {==}; \{Sl.Hint.fix: _ => _ => o2 => {==}; \{Sl.Hint.cut: _ => o2 => {==}; \{Sl.Hint.refused: _ => _ => _ => o2 => {==}; \{Sl.Hint.headed: _ => _ => _ => _ => o2 => {==}; \{Sl.Hint.missing: _ => _ => o2 => {==}; \{Sl.Hint.twice: _ => _ => o2 => {==}; \{Sl.Hint.gave_up: _ => _ => _ => o2 => {==}; \{Sl.Hint.open: _ => _ => o2 => {==}; \{Sl.Hint.guess: _ => _ => _ => o2 => {==}; \{}}}}}}}}}}}} : @h2: Sl.Hint -> @o2: Sp.Hint.Ok(i, h2) -> Is(Hint.other(h2))}(h, a), every_other(i, rest, b))

def best_back(-i: S.Instance, -ks: Names(), b: V.Best, -rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, o: Sp.Best.Ok(i, ks, b), l: Fuel(k, n, V.Best.put(b, rest))) -> Fuel(k, n, rest):
  match b o l:
    case V.Best{_, None{}} _ l:
      l
    case V.Best{_, Some{h}} Sp.Partial.Of{_, _, +all, +new, _, _, _, _, _, +eh, _, _} Inl{e}:
      K.ff(Fuel(k, n, rest), (%e : Is(Hint.other(_)); %Equal.sym(Sl.Hint, h, T.Partial.of(i, all, new), eh) : Is(Hint.other(_)); {\{Nil: \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{Con: _ => _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}} : @all2: List<&2, Sl.Choice> -> @new2: List<&2, Sh.New> -> Is(Hint.other(T.Partial.of(i, all2, new2)))}(all, new)))
    case V.Best{_, Some{_}} _ Inr{l}:
      l

def app_back(a: Hints(), -b: Hints(), +k: List<&2, Word(8n)>, +n: U32, +h: Is(Other(a)), l: Fuel(k, n, List.append(&2, Sl.Hint, a, b))) -> Fuel(k, n, b):
  match a l:
    case Nil{} l:
      l
    case Con{+x, +rest} Inl{e}:
      K.ff(Fuel(k, n, b), (%e : Is(Hint.other(_)); K.and.l(Hint.other(x), Other(rest), h)))
    case Con{+x, +rest} Inr{l}:
      app_back(rest, b, k, n, K.and.r(Hint.other(x), Other(rest), h), l)

# the search says nothing of fuel
def turns_back(ts: List<&2, V.Turn>, +i: S.Instance, +ks: Names(), +rest: Hints(), +k: List<&2, Word(8n)>, +n: U32, o: Sp.Every(V.Turn, ts, u => Sp.Turn.Ok(i, u)), l: Fuel(k, n, V.Turns.hints(ts, ks, rest))) -> Fuel(k, n, rest):
  match ts o:
    case Nil{} _:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more} Sp.And{Sp.And{_, Sp.And{oa, Sp.And{ob, oh}}}, om}:
      By.bool(V.Names.same(js, ks), b => @l2: Fuel(k, n, V.Turn.hints.if(b, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest))) -> Fuel(k, n, rest), l2 => app_back(hints, rest, k, n, every_other(i, hints, oh), best_back(i, js, split, List.append(&2, Sl.Hint, hints, rest), k, n, ob, best_back(i, js, stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), k, n, oa, l2))), l2 => turns_back(more, i, ks, rest, k, n, om, l2))(l)

# and it leaves the hints of the core
def best_in(b: V.Best, -rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, rest)) -> Fuel(k, n, V.Best.put(b, rest)):
  match b:
    case V.Best{_, None{}}:
      l
    case V.Best{_, Some{_}}:
      Inr{l}

def app_in(a: Hints(), -b: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, b)) -> Fuel(k, n, List.append(&2, Sl.Hint, a, b)):
  match a:
    case Nil{}:
      l
    case Con{_, rest}:
      Inr{app_in(rest, b, k, n, l)}

def turns_in(ts: List<&2, V.Turn>, +ks: Names(), +rest: Hints(), -k: List<&2, Word(8n)>, -n: U32, l: Fuel(k, n, rest)) -> Fuel(k, n, V.Turns.hints(ts, ks, rest)):
  match ts:
    case Nil{}:
      l
    case Con{V.Turn{+js, _, _, _, _, +hints, _, +stay, +split}, +more}:
      {\{True: best_in(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest)), k, n, best_in(split, List.append(&2, Sl.Hint, hints, rest), k, n, app_in(hints, rest, k, n, l))); \{False: turns_in(more, ks, rest, k, n, l); \{}}} : @b2: Bool -> Fuel(k, n, V.Turn.hints.if(b2, u => V.Best.put(stay, V.Best.put(split, List.append(&2, Sl.Hint, hints, rest))), v => V.Turns.hints(more, ks, rest)))}(V.Names.same(js, ks))

# The look
# --------

# no run told of the names, and the hint has the price
type Untold<-t: V.Tried, -ks: Names(), -open: Names(), -k: List<&2, Word(8n)>, -n: U32> is Data:
  Untold{et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}, e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}}

def fuel_back(told: Bool, hs: Hints(), +lim: Hints(), +f: Sl.Hint, +k: List<&2, Word(8n)>, +n: U32, +hh: Is(Other(hs)), +hl: Is(Other(lim)), l: Fuel(k, n, V.Fuel.if(told, hs, u => lim, u => f))) -> Sp.And<{told == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>:
  match told hs l:
    case True{} Con{+x, +rest} l:
      other_no(hs, Sp.And<{told == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hh, l)
    case True{} Nil{} l:
      other_no(lim, Sp.And<{told == False{} : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hl, l)
    case False{} +hs Inl{e}:
      Sp.And{{==}, e}
    case False{} +hs Inr{l}:
      other_no(hs, Sp.And<{told == told : Bool}, {f == Sl.Hint.fuel{k, n} : Sl.Hint}>, k, n, hh, l)

def hints_back(t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, +hb: Is(Other(bad)), l: Fuel(k, n, V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t))))) -> Untold<t, ks, open, k, n>:
  match t:
    case V.Tried{+w, +x, +ps, +os, +fs, +rs, +g}:
      +c = V.Names.part(ks, x)
      {\{Sp.And: a => b => Untold{a, b}; \{}} : @x2: Sp.And<{V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}, {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}> -> Untold<t, ks, open, k, n>}(fuel_back(V.Fails.told(fs, ks, c, open), V.Names.hints(ks, names, bad, fs, c, open), V.Limit.hints(V.Part.book(c, x), open), Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)))}, k, n, (+said = V.Fails.hints(fs, ks, c, open); +rest = V.Hints.within(bad, V.Part.s(c)); twice_other(V.Names.twice(ks, names), List.append(&2, Sl.Hint, said, rest), app_other(said, rest, once_other(V.Fails.said(fs, ks, c, open), Nm.Trie.empty{}, fails_other(fs, ks, c, open)), within_other(bad, V.Part.s(c), hb)))), {\{Nil: {==}; \{Con: \{Bk.Def: _ => _ => _ => _ => _ => {==}; \{}}; \{}}} : @ds2: List<&2, Bk.Def> -> Is(Other(V.Limit.hints(ds2, open)))}(V.Part.book(c, x)), l))

def Seen(+i: S.Instance, +t: V.Tried, +ks: Names()) -> V.Glance:
  V.Glance.get(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks)

# the look is a new one, or it is kept, and then a run told of the names
type Saw<-g: V.Glance, -t: V.Tried, -i: S.Instance, -ks: Names()> is Data:
  Saw.new{e: {g == Lo.Look(i, t, ks) : V.Glance}}
  Saw.told{h: Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i))), e: {g == Lo.Look(i, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), ks) : V.Glance}}

def saw(+t: V.Tried, +i: S.Instance, +ks: Names(), h: Sp.Tried.Ok(i, t)) -> Saw<Seen(i, t, ks), t, i, ks>:
  match t h:
    case V.Tried{+world, +x, +ps, +ones, +fs, +runs, +gs} Sp.Tried.Of{_, _, _, _, _, _, eg}:
      {\{None: h3 => Saw.new{{==}}; \{Some: \{V.Glance: +js => +clear => +hints => h3 => {\{False: +eb2 => _ => Saw.new{{==}}; \{True: +eb2 => \{Sp.And: +ht => +e => (+es = Go.names_eq(js, ks, eb2); Saw.told{(%es : Is(V.Fails.told(V.Tried.fails(t), _, V.Names.part(_, V.Tried.x(t)), Sl.Instance.open(i))); ht), (%es : {V.Glance{js, clear, hints} == Lo.Look(i, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), _) : V.Glance}; e)}); \{}}; \{}}} : @b2: Bool -> @+eb2: {V.Names.same(js, ks) == b2 : Bool} -> @h2: Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), V.Glance{js, clear, hints}) -> Saw<V.Glance.pick(b2, V.Glance{js, clear, hints}, u3 => Lo.Look(i, t, ks)), t, i, ks>}(V.Names.same(js, ks), {==}, h3); \{}}; \{}}} : @m2: Maybe<&2, V.Glance> -> @h3: Sp.Maybe.Every(V.Glance, m2, g2 => Sp.Glance.Ok(i, V.Tried.x(t), V.Tried.fails(t), g2)) -> Saw<V.Glance.or(m2, ks, u => Lo.Look(i, t, ks)), t, i, ks>}(Nm.Trie.get(V.Glance, V.Names.key(ks), gs), E.get(V.Glance, V.Names.key(ks), gs, g => Sp.Glance.Ok(i, x, fs, g), eg))

# What is said
# ------------

def Has(ts: List<&2, V.Tried>, +ks: Names()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, more}:
      Bool.or(V.Tried.has(t, ks), Has(more, ks))

def more_back(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, l: Fuel(k, n, Sa.Say.hints(V.Tried.say(ts, ks, room, v => V.Say.unknown{hs})))) -> Sigma<{Has(ts, ks) == False{} : Bool}, _ => Fuel(k, n, hs)>:
  match ts:
    case Nil{}:
      Tuple{{==}, l}
    case Con{+t, +more}:
      By.bool(V.Tried.has(t, ks), b => @l2: Fuel(k, n, Sa.Say.hints(V.Say.if(b, room, V.Tried.world(t), u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs})))) -> Sigma<{Bool.or(b, Has(more, ks)) == False{} : Bool}, _ => Fuel(k, n, hs)>, l2 => Empty.absurd(Sigma<{True{} == False{} : Bool}, _ => Fuel(k, n, hs)>, l2), l2 => more_back(more, ks, room, hs, k, n, l2))(l)

def more_in(ts: List<&2, V.Tried>, +ks: Names(), +room: Bool, +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, h: {Has(ts, ks) == False{} : Bool}, l: Fuel(k, n, hs)) -> Fuel(k, n, Sa.Say.hints(V.Tried.say(ts, ks, room, v => V.Say.unknown{hs}))):
  match ts:
    case Nil{}:
      l
    case Con{+t, +more}:
      By.bool(V.Tried.has(t, ks), b => @h2: {Bool.or(b, Has(more, ks)) == False{} : Bool} -> Fuel(k, n, Sa.Say.hints(V.Say.if(b, room, V.Tried.world(t), u => V.Tried.say(more, ks, room, v => V.Say.unknown{hs})))), h2 => K.ft(Fuel(k, n, Nil{}), h2), h2 => more_in(more, ks, room, hs, k, n, h2, l))(h)

# the fuel hint has the price, and nothing is known of the question
type Cost<-t: V.Tried, -i: S.Instance, -ks: Names(), -more: List<&2, V.Tried>, -k: List<&2, Word(8n)>, -n: U32> is Data:
  Cost{b: Wo.Blank(ks, Sl.Instance.open(i), t), e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, n} : Sl.Hint}, m: {Has(more, ks) == False{} : Bool}}

def cost_of(t: V.Tried, -i: S.Instance, -ks: Names(), -more: List<&2, V.Tried>, -k: List<&2, Word(8n)>, -n: U32, ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, u: Untold<t, ks, Sl.Instance.open(i), k, n>, m: {Has(more, ks) == False{} : Bool}) ->
  Cost<t, i, ks, more, k, n>:
  match t u:
    case V.Tried{_, _, _, _, _, _, _} Untold{et, e}:
      Cost{Wa.Blank{ea, ec, et}, e, m}

def Goals(+i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), g: V.Glance) -> V.Say:
  V.Goals.say(g, i, Sp.Names.marked(i), whole, world, more, turns, room, ks)

def Put(+i: S.Instance, +whole: Bool, +turns: List<&2, V.Turn>, +ks: Names(), +hs: Hints()) -> Hints():
  V.Goals.put(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i)))), i, V.Turns.hints(turns, ks, hs))

type Clear<-c: Bool, -more: List<&2, V.Tried>, -ks: Names(), -k: List<&2, Word(8n)>, -n: U32, -hs: Hints()> is Type:
  Clear{ec: {c == False{} : Bool}, m: {Has(more, ks) == False{} : Bool}, l: Fuel(k, n, hs)}

def goals_back(c: Bool, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +hs: Hints(), +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)),
  l: Fuel(k, n, Sa.Say.hints(Goals(i, whole, world, more, turns, room, ks, V.Glance.if(c, ks, u => hs))))) -> Clear<c, more, ks, k, n, hs>:
  match c:
    case True{}:
      Empty.absurd(Clear<c, more, ks, k, n, hs>, l)
    case False{}:
      {\{Tuple: m => l4 => Clear{{==}, m, turns_back(turns, i, ks, hs, k, n, us, {\{False: l2 => l2; \{True: \{Inl: e => K.ff(Fuel(k, n, V.Turns.hints(turns, ks, hs)), (%e : Is(Hint.other(_)); {==})); \{Inr: l2 => l2; \{}}}; \{}}} : @ok2: Bool -> @l3: Fuel(k, n, V.Goals.put(ok2, i, V.Turns.hints(turns, ks, hs))) -> Fuel(k, n, V.Turns.hints(turns, ks, hs))}(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, Sl.Instance.open(i)))), l4))}; \{}} : @x2: Sigma<{Has(more, ks) == False{} : Bool}, _2 => Fuel(k, n, Put(i, whole, turns, ks, hs))> -> Clear<False{}, more, ks, k, n, hs>}(more_back(more, ks, room, Put(i, whole, turns, ks, hs), k, n, l))

def new_back(+t: V.Tried, +i: S.Instance, +more: List<&2, V.Tried>, +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool},
  x: Clear<V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), more, ks, k, n, V.Tried.hints(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, V.Names.part(ks, V.Tried.x(t)))>) -> Cost<t, i, ks, more, k, n>:
  match x:
    case Clear{ec, m, l}:
      cost_of(t, i, ks, more, k, n, ea, ec, hints_back(t, Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, k, n, bad_other(Sl.Instance.book(i), Sp.Names.marked(i)), l), m)

def told_no(-A: Type, -t: V.Tried, -ks: Names(), -open: Names(), -k: List<&2, Word(8n)>, -n: U32, h: Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open)), u: Untold<t, ks, open, k, n>) -> A:
  match u:
    case Untold{et, _}:
      K.ft(A, Equal.trans(Bool, True{}, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open), False{}, Equal.sym(Bool, V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open), True{}, h), et))

def told_back(-A: Type, +t: V.Tried, +i: S.Instance, -more: List<&2, V.Tried>, +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, +h: Is(V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), Sl.Instance.open(i))),
  x: Clear<V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))), more, ks, k, n, V.Tried.hints(Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, V.Names.part(ks, V.Tried.x(t)))>) -> A:
  match x:
    case Clear{_, _, l}:
      told_no(A, Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), ks, Sl.Instance.open(i), k, n, h, hints_back(Lo.Bare(V.Tried.x(t), V.Tried.fails(t)), Sl.Instance.open(i), Sp.Names.marked(i), Co.Bad(i), ks, k, n, bad_other(Sl.Instance.book(i), Sp.Names.marked(i)), l))

def saw_back(-g: V.Glance, +t: V.Tried, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)),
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
  Priced{ks: Names(), ea: {a == V.Ask.goals{ks} : V.Ask}, c: Cost<t, i, ks, more, k, n>}

def Says(+a: V.Ask, +i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool) -> V.Say:
  V.Ask.say(a, i, Sp.Names.marked(i), Co.Bad(i), whole, t, more, turns, room)

def one_back(-A: Type, +h: Sl.Hint, +k: List<&2, Word(8n)>, +n: U32, hh: Is(Hint.other(h)), l: Fuel(k, n, [h])) -> A:
  other_no([h], A, k, n, two(h, Nil{}, hh, {==}), l)

# a fuel hint is the price of the question
def says_back(a: V.Ask, +i: S.Instance, +whole: Bool, +t: V.Tried, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +k: List<&2, Word(8n)>, +n: U32, us: Sp.Every(V.Turn, turns, u => Sp.Turn.Ok(i, u)), tt: Sp.Tried.Ok(i, t),
  l: Fuel(k, n, Sa.Say.hints(Says(a, i, whole, t, more, turns, room)))) -> Priced<a, t, i, more, k, n>:
  match a:
    case V.Ask.bad{+m}:
      one_back(Priced<a, t, i, more, k, n>, V.Misnamed.hint(m, None{}), k, n, misnamed_other(m, None{}), l)
    case V.Ask.open{+at, +tag}:
      one_back(Priced<a, t, i, more, k, n>, Sl.Hint.open{at, tag}, k, n, {==}, l)
    case V.Ask.goals{+ks}:
      By.bool.of(V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)), all => @l2: Fuel(k, n, Sa.Say.hints(V.Say.if(all, room, V.Tried.world(t), u => Goals(i, whole, V.Tried.world(t), more, turns, room, ks, Seen(i, t, ks))))) -> Priced<V.Ask.goals{ks}, t, i, more, k, n>, +ea => l2 => Empty.absurd(Priced<V.Ask.goals{ks}, t, i, more, k, n>, l2), +ea => l2 => Priced{ks, {==}, saw_back(Seen(i, t, ks), t, i, whole, V.Tried.world(t), more, turns, room, ks, k, n, us, ea, saw(t, i, ks, tt), l2)})(l)

# The price is said
# -----------------

def hints_in(t: V.Tried, +open: Names(), +names: Nm.Trie<Bool>, +bad: Hints(), +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool},
  e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, open, t))} == Sl.Hint.fuel{k, n} : Sl.Hint}) -> Fuel(k, n, V.Tried.hints(t, open, names, bad, ks, V.Names.part(ks, V.Tried.x(t)))):
  match t:
    case V.Tried{_, +x, +ps, +os, +fs, +rs, _}:
      +c = V.Names.part(ks, x)
      %Equal.sym(Bool, V.Fails.told(fs, ks, c, open), False{}, et) : Fuel(k, n, V.Fuel.if(_, V.Names.hints(ks, names, bad, fs, c, open), u => V.Limit.hints(V.Part.book(c, x), open), u => Sl.Hint.fuel{V.Name.first(ks), V.Left.units(V.Runs.least(rs, 0n, ks, c, open, Wo.Own(x, ps, os, ks)))}))
      Inl{e}

type Known3<-t: V.Tried, -ks: Names(), -open: Names()> is Data:
  Known3{ea: {V.Known.all(ks, V.Tried.parts(t), V.Tried.ones(t)) == False{} : Bool}, ec: {V.Fails.clear(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t))) == False{} : Bool}, et: {V.Fails.told(V.Tried.fails(t), ks, V.Names.part(ks, V.Tried.x(t)), open) == False{} : Bool}}

def blank_is(t: V.Tried, -ks: Names(), -open: Names(), b: Wo.Blank(ks, open, t)) -> Known3<t, ks, open>:
  match t b:
    case V.Tried{_, _, _, _, _, _, _} Wa.Blank{ea, ec, et}:
      Known3{ea, ec, et}

def saw_in(-g: V.Glance, +t: V.Tried, +i: S.Instance, +whole: Bool, +world: List<&2, Bk.Term>, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +k: List<&2, Word(8n)>, +n: U32,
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
      more_in(more, ks, room, Put(i, whole, turns, ks, hs), k, n, m, By.bool(Bool.and(whole, Bool.and(V.Names.are_once(ks, Sp.Names.marked(i)), V.Names.within(ks, open))), ok => Fuel(k, n, V.Goals.put(ok, i, V.Turns.hints(turns, ks, hs))), Inr{turns_in(turns, ks, hs, k, n, hints_in(t, open, Sp.Names.marked(i), Co.Bad(i), ks, k, n, et, e0))}, turns_in(turns, ks, hs, k, n, hints_in(t, open, Sp.Names.marked(i), Co.Bad(i), ks, k, n, et, e0))))

def cost_in(+t: V.Tried, +i: S.Instance, +whole: Bool, +more: List<&2, V.Tried>, +turns: List<&2, V.Turn>, +room: Bool, +ks: Names(), +k: List<&2, Word(8n)>, +n: U32, tt: Sp.Tried.Ok(i, t), +e: {Sl.Hint.fuel{V.Name.first(ks), V.Left.units(Wo.Price(ks, Sl.Instance.open(i), t))} == Sl.Hint.fuel{k, n} : Sl.Hint},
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

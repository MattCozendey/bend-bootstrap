import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Shared/proofs/kit.bend as K
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_last.bend as O
import ./solver_reads.bend as Re
import ../../../Shared/proofs/split.bend as By
import ./maker.bend as Mk
import ../../../Shared/proofs/bools.bend as Bo

# What a page tells of a question, as a fact of its answer
# ========================================================


# found, or an unknown with a hint that lasts
def Good(y: V.Say) -> Bool:
  match y:
    case V.Say.found{_}:
      True{}
    case V.Say.unknown{hs}:
      O.Last(hs)

def Say.hints(y: V.Say) -> List<&2, Sl.Hint>:
  match y:
    case V.Say.found{_}:
      Nil{}
    case V.Say.unknown{hs}:
      hs

def Told(n: Sl.News, y: V.Say) -> Type:
  match n:
    case Sl.News.verdict{v}:
      {Sp.Say.verdict(y) == v : Contract.Verdict}
    case Sl.News.hint{}:
      K.Yes(Good(y))
    case Sl.News.cost{k, units}:
      Sl.Lists(Sl.Hint, Say.hints(y), Sl.Hint.fuel{k, units})

type On<-p: V.Page, -at: Nat, -n: Sl.News> is Type:
  On{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, t: Told(n, y)}

def last_in(hs: List<&2, Sl.Hint>, -h: Sl.Hint, +hl: K.Yes(V.Hint.lasts(h)), l: Sl.Lists(Sl.Hint, hs, h)) -> K.Yes(O.Last(hs)):
  match hs l:
    case Nil{} l:
      K.absurd.of2(l)
    case Con{x, rest} Inl{e}:
      Bo.or.l(V.Hint.lasts(x), O.Last(rest), (%Equal.sym(Sl.Hint, x, h, e) : K.Yes(V.Hint.lasts(_)); hl))
    case Con{x, +rest} Inr{l}:
      Bo.or.r(V.Hint.lasts(x), O.Last(rest), last_in(rest, h, hl, l))

def Lasting(hs: List<&2, Sl.Hint>) -> Type:
  Sigma<Sl.Hint, h => Sigma<Sl.Hint.Lasts(h), _ => Sl.Lists(Sl.Hint, hs, h)>>

def lasting(hs: List<&2, Sl.Hint>, h: K.Yes(O.Last(hs))) -> Lasting(hs):
  match hs:
    case Nil{}:
      K.ff(Lasting(hs), h)
    case Con{+x, +rest}:
      By.bool.of(V.Hint.lasts(x), b => @h2: K.Yes(Bool.or(b, O.Last(rest))) -> Lasting(Con{x, rest}), e => h2 => Tuple{x, Tuple{{\{Sl.Hint.partial: _ => _ => x2 => Unit{}; \{Sl.Hint.fix: _ => _ => x2 => Unit{}; \{Sl.Hint.cut: _ => x2 => Unit{}; \{Sl.Hint.refused: _ => _ => _ => x2 => Unit{}; \{Sl.Hint.headed: _ => _ => _ => _ => x2 => Unit{}; \{Sl.Hint.missing: _ => _ => x2 => K.ff(Empty, x2); \{Sl.Hint.twice: _ => _ => x2 => K.ff(Empty, x2); \{Sl.Hint.gave_up: _ => _ => _ => x2 => K.ff(Empty, x2); \{Sl.Hint.fuel: _ => _ => x2 => K.ff(Empty, x2); \{Sl.Hint.open: _ => _ => x2 => K.ff(Empty, x2); \{Sl.Hint.guess: _ => _ => _ => x2 => K.ff(Empty, x2); \{}}}}}}}}}}}} : @h3: Sl.Hint -> @x2: K.Yes(V.Hint.lasts(h3)) -> Sl.Hint.Lasts(h3)}(x, e), Inl{{==}}}}, e => h2 => {\{Tuple: h4 => \{Tuple: a => b2 => Tuple{h4, Tuple{a, Inr{b2}}}; \{}}; \{}} : @l2: Lasting(rest) -> Lasting(Con{x, rest})}(lasting(rest, h2)))(h)

# The hints of a page
# -------------------

type Hinting<-p: V.Page, -at: Nat, -h: Sl.Hint> is Type:
  Hinting{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, l: Sl.Lists(Sl.Hint, Say.hints(y), h)}

def row_hint(~X: Type, ~ma: Mk.Maker<X>, p: V.Page, -at: Nat, -h: Sl.Hint, x: Sl.Hinted(Mk.solver(~X, ~ma), V.Page.rows, p, at, h)) -> Hinting<p, at, h>:
  match p x:
    case V.Page{+from, says} Tuple{+r, Tuple{l, g}}:
      {\{Re.Row.Of: j => +y => get => er => {\{V.Say.found: _ => e2 => \{Tuple: _ => l2 => Empty.absurd(Hinting<V.Page{from, says}, at, h>, l2); \{}}; \{V.Say.unknown: hints => e2 => \{Tuple: ea => l2 => (%ea : Hinting<V.Page{from, says}, _, h>; Hinting{V.Say.unknown{hints}, e2, l2}); \{}}; \{}}} : @y2: V.Say -> @e2: {V.Says.at(says, from, Nat.add(from, j)) == Some{y2} : Maybe<&2, V.Say>} -> @g2: Sl.Row.hint(V.Say.row(y2, Nat.add(from, j)), at, h) -> Hinting<V.Page{from, says}, at, h>}(y, Re.spot_at(from, says, j, y, get), (%Equal.sym(Sl.Row, V.Say.row(y, Nat.add(from, j)), r, er) : Sl.Row.hint(_, at, h); g)); \{}} : @o2: Re.Row.Of<says, from, r> -> Hinting<V.Page{from, says}, at, h>}(Re.row_of(says, from, r, l))

def hint_row(~X: Type, ~ma: Mk.Maker<X>, p: V.Page, +at: Nat, -h: Sl.Hint, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, l: Sl.Lists(Sl.Hint, Say.hints(y), h)) -> Sl.Hinted(Mk.solver(~X, ~ma), V.Page.rows, p, at, h):
  match p:
    case V.Page{+from, +says}:
      Tuple{V.Say.row(y, at), Tuple{Re.page_row(says, from, at, y, Re.spot(from, says, at, y, e)), {\{V.Say.found: _ => l2 => Tuple{{==}, l2}; \{V.Say.unknown: _ => l2 => Tuple{{==}, l2}; \{}}} : @y2: V.Say -> @l2: Sl.Lists(Sl.Hint, Say.hints(y2), h) -> Sl.Row.hint(V.Say.row(y2, at), at, h)}(y, l)}}

def News.On(~X: Type, ~ma: Mk.Maker<X>, p: V.Page, at: Nat, n: Sl.News) -> Type:
  Sl.Tells(Mk.solver(~X, ~ma), V.Page.rows, n, p, at)

def tells(~X: Type, ~ma: Mk.Maker<X>, n: Sl.News, +p: V.Page, +at: Nat, t: News.On(~X, ~ma, p, at, n)) -> On<p, at, n>:
  match n t:
    case Sl.News.verdict{v} t:
      match t:
        case Sp.Gives{y, e, ev}:
          On{y, e, ev}
    case Sl.News.hint{} Inl{Tuple{v, Tuple{s, g}}}:
      match g:
        case Sp.Gives{+y3, e2, ev3}:
          On{y3, e2, {\{V.Say.found: _ => ev2 => {==}; \{V.Say.unknown: hs => ev2 => Empty.absurd(K.Yes(O.Last(hs)), s(Equal.sym(Contract.Verdict, Contract.Verdict.Unknown{}, v, ev2))); \{}}} : @y2: V.Say -> @ev2: {Sp.Say.verdict(y2) == v : Contract.Verdict} -> K.Yes(Good(y2))}(y3, ev3)}
    case Sl.News.hint{} Inr{Tuple{+h, Tuple{hl, g}}}:
      {\{Hinting: +y4 => e3 => l => On{y4, e3, {\{V.Say.found: _ => l2 => {==}; \{V.Say.unknown: hs2 => l2 => last_in(hs2, h, {\{Sl.Hint.partial: _ => _ => x2 => {==}; \{Sl.Hint.fix: _ => _ => x2 => {==}; \{Sl.Hint.cut: _ => x2 => {==}; \{Sl.Hint.refused: _ => _ => _ => x2 => {==}; \{Sl.Hint.headed: _ => _ => _ => _ => x2 => {==}; \{Sl.Hint.missing: _ => _ => x2 => K.absurd.of2(x2); \{Sl.Hint.twice: _ => _ => x2 => K.absurd.of2(x2); \{Sl.Hint.gave_up: _ => _ => _ => x2 => K.absurd.of2(x2); \{Sl.Hint.fuel: _ => _ => x2 => K.absurd.of2(x2); \{Sl.Hint.open: _ => _ => x2 => K.absurd.of2(x2); \{Sl.Hint.guess: _ => _ => _ => x2 => K.absurd.of2(x2); \{}}}}}}}}}}}} : @h2: Sl.Hint -> @x2: Sl.Hint.Lasts(h2) -> K.Yes(V.Hint.lasts(h2))}(h, hl), l2); \{}}} : @y22: V.Say -> @l2: Sl.Lists(Sl.Hint, Say.hints(y22), h) -> K.Yes(Good(y22))}(y4, l)}; \{}} : @g2: Hinting<p, at, h> -> On<p, at, Sl.News.hint{}>}(row_hint(~X, ~ma, p, at, h, g))
    case Sl.News.cost{k, units} t:
      {\{Hinting: y5 => e4 => l3 => On{y5, e4, l3}; \{}} : @g3: Hinting<p, at, Sl.Hint.fuel{k, units}> -> On<p, at, Sl.News.cost{k, units}>}(row_hint(~X, ~ma, p, at, Sl.Hint.fuel{k, units}, t))

def Verdict.unlike(v: Contract.Verdict) -> Type:
  match v:
    case Contract.Verdict.Unknown{}:
      Unit
    case _:
      Empty

def is_sure() -> Sl.Sure(Contract.Verdict.Found{}):
  e => (%Equal.sym(Contract.Verdict, Contract.Verdict.Found{}, Contract.Verdict.Unknown{}, e) : Verdict.unlike(_); Unit{})

def tell_lasting(~X: Type, ~ma: Mk.Maker<X>, +p: V.Page, +at: Nat, +hs: List<&2, Sl.Hint>, e: {V.Page.at(p, at) == Some{V.Say.unknown{hs}} : Maybe<&2, V.Say>}, l: Lasting(hs)) -> News.On(~X, ~ma, p, at, Sl.News.hint{}):
  match l:
    case Tuple{+h, Tuple{hl, l}}:
      Inr{Tuple{h, Tuple{hl, hint_row(~X, ~ma, p, at, h, V.Say.unknown{hs}, e, l)}}}

def tell_good(~X: Type, ~ma: Mk.Maker<X>, y: V.Say, +p: V.Page, +at: Nat, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, g: K.Yes(Good(y))) -> News.On(~X, ~ma, p, at, Sl.News.hint{}):
  match y:
    case V.Say.found{+told}:
      Inl{Tuple{Contract.Verdict.Found{}, Tuple{is_sure(), Sp.Gives{y, e, {==}}}}}
    case V.Say.unknown{+hs}:
      tell_lasting(~X, ~ma, p, at, hs, e, lasting(hs, g))

def tell(~X: Type, ~ma: Mk.Maker<X>, n: Sl.News, +p: V.Page, +at: Nat, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, t: Told(n, y)) -> News.On(~X, ~ma, p, at, n):
  match n:
    case Sl.News.verdict{_}:
      Sp.Gives{y, e, t}
    case Sl.News.hint{}:
      tell_good(~X, ~ma, y, p, at, e, t)
    case Sl.News.cost{k, units}:
      hint_row(~X, ~ma, p, at, Sl.Hint.fuel{k, units}, y, e, t)

# An answer that is as good as another one
# ----------------------------------------

def Is.found(y: V.Say) -> Bool:
  match y:
    case V.Say.found{_}:
      True{}
    case V.Say.unknown{_}:
      False{}

# what y tells, y2 tells: a found, and a hint that lasts
type More<-y: V.Say, -y2: V.Say> is Type:
  More{f: K.Yes(Is.found(y)) -> K.Yes(Is.found(y2)), g: K.Yes(Good(y)) -> K.Yes(Good(y2))}

def more_then(-x: V.Say, -y: V.Say, -z: V.Say, a: More<x, y>, b: More<y, z>) -> More<x, z>:
  match a b:
    case More{f, g} More{f2, g2}:
      More{h => f2(f(h)), h => g2(g(h))}

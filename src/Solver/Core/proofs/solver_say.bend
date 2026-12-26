import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Book/impl.bend as Bk
import ../../spec.bend as D
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ./solver_last.bend as O
import ./solver_reads.bend as Re

# What a page tells of a question, as a fact of its answer
# ========================================================

def Is(b: Bool) -> Data:
  {b == True{} : Bool}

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
      Is(Good(y))
    case Sl.News.cost{k, units}:
      Sl.Lists(Sl.Hint, Say.hints(y), Sl.Hint.fuel{k, units})

type On<-p: V.Page, -at: Nat, -n: Sl.News> is Type:
  On{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, t: Told(n, y)}

# Hints that last
# ---------------

def lasts(h: Sl.Hint, x: Sl.Hint.Lasts(h)) -> Is(V.Hint.lasts(h)):
  match h:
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
      Empty.absurd(Is(False{}), x)
    case Sl.Hint.twice{_, _}:
      Empty.absurd(Is(False{}), x)
    case Sl.Hint.gave_up{_, _, _}:
      Empty.absurd(Is(False{}), x)
    case Sl.Hint.fuel{_, _}:
      Empty.absurd(Is(False{}), x)
    case Sl.Hint.open{_, _}:
      Empty.absurd(Is(False{}), x)
    case Sl.Hint.guess{_, _, _}:
      Empty.absurd(Is(False{}), x)

def lasts_back(h: Sl.Hint, x: Is(V.Hint.lasts(h))) -> Sl.Hint.Lasts(h):
  match h:
    case Sl.Hint.partial{_, _}:
      Unit{}
    case Sl.Hint.fix{_, _}:
      Unit{}
    case Sl.Hint.cut{_}:
      Unit{}
    case Sl.Hint.refused{_, _, _}:
      Unit{}
    case Sl.Hint.headed{_, _, _, _}:
      Unit{}
    case Sl.Hint.missing{_, _}:
      K.ff(Empty, x)
    case Sl.Hint.twice{_, _}:
      K.ff(Empty, x)
    case Sl.Hint.gave_up{_, _, _}:
      K.ff(Empty, x)
    case Sl.Hint.fuel{_, _}:
      K.ff(Empty, x)
    case Sl.Hint.open{_, _}:
      K.ff(Empty, x)
    case Sl.Hint.guess{_, _, _}:
      K.ff(Empty, x)

def last_in(hs: List<&2, Sl.Hint>, -h: Sl.Hint, +hl: Is(V.Hint.lasts(h)), l: Sl.Lists(Sl.Hint, hs, h)) -> Is(O.Last(hs)):
  match hs l:
    case Nil{} l:
      Empty.absurd(Is(False{}), l)
    case Con{x, rest} Inl{e}:
      O.or_left(V.Hint.lasts(x), O.Last(rest), (%Equal.sym(Sl.Hint, x, h, e) : Is(V.Hint.lasts(_)); hl))
    case Con{x, +rest} Inr{l}:
      O.or_right(V.Hint.lasts(x), O.Last(rest), last_in(rest, h, hl, l))

def Lasting(hs: List<&2, Sl.Hint>) -> Type:
  Sigma<Sl.Hint, h => Sigma<Sl.Hint.Lasts(h), _ => Sl.Lists(Sl.Hint, hs, h)>>

def lasting_next(-x: Sl.Hint, -rest: List<&2, Sl.Hint>, l: Lasting(rest)) -> Lasting(Con{x, rest}):
  match l:
    case Tuple{h, Tuple{a, b}}:
      Tuple{h, Tuple{a, Inr{b}}}

def lasting_step(b: Bool, +x: Sl.Hint, -rest: List<&2, Sl.Hint>, e: {V.Hint.lasts(x) == b : Bool}, h: Is(Bool.or(b, O.Last(rest))), go: Is(O.Last(rest)) -> Lasting(rest)) -> Lasting(Con{x, rest}):
  match b:
    case True{}:
      Tuple{x, Tuple{lasts_back(x, e), Inl{{==}}}}
    case False{}:
      lasting_next(x, rest, go(h))

def lasting(hs: List<&2, Sl.Hint>, h: Is(O.Last(hs))) -> Lasting(hs):
  match hs:
    case Nil{}:
      K.ff(Lasting(Nil{}), h)
    case Con{+x, +rest}:
      lasting_step(V.Hint.lasts(x), x, rest, {==}, h, g => lasting(rest, g))

# The hints of a page
# -------------------

type Hinting<-p: V.Page, -at: Nat, -h: Sl.Hint> is Type:
  Hinting{y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, l: Sl.Lists(Sl.Hint, Say.hints(y), h)}

def hint_back(-says: List<&2, V.Say>, -from: Nat, -j: Nat, y: V.Say, -at: Nat, -h: Sl.Hint, e: {V.Says.at(says, from, Nat.add(from, j)) == Some{y} : Maybe<&2, V.Say>}, g: Sl.Row.hint(V.Say.row(y, Nat.add(from, j)), at, h)) ->
  Hinting<V.Page{from, says}, at, h>:
  match y g:
    case V.Say.found{told} Tuple{ea, l}:
      Empty.absurd(Hinting<V.Page{from, says}, at, h>, l)
    case V.Say.unknown{+hints} Tuple{ea, l}:
      %ea : Hinting<V.Page{from, says}, _, h>
      Hinting{V.Say.unknown{hints}, e, l}

def hint_of(-says: List<&2, V.Say>, +from: Nat, -r: Sl.Row, -at: Nat, -h: Sl.Hint, o: Re.Row.Of<says, from, r>, g: Sl.Row.hint(r, at, h)) -> Hinting<V.Page{from, says}, at, h>:
  match o:
    case Re.Row.Of{j, +y, get, er}:
      hint_back(says, from, j, y, at, h, Re.spot_at(from, says, j, y, get), (%Equal.sym(Sl.Row, V.Say.row(y, Nat.add(from, j)), r, er) : Sl.Row.hint(_, at, h); g))

def row_hint(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Page, -at: Nat, -h: Sl.Hint, x: Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, p, at, h)) -> Hinting<p, at, h>:
  match p x:
    case V.Page{+from, says} Tuple{+r, Tuple{l, g}}:
      hint_of(says, from, r, at, h, Re.row_of(says, from, r, l), g)

def hint_says(y: V.Say, -at: Nat, -h: Sl.Hint, l: Sl.Lists(Sl.Hint, Say.hints(y), h)) -> Sl.Row.hint(V.Say.row(y, at), at, h):
  match y:
    case V.Say.found{_}:
      Tuple{{==}, l}
    case V.Say.unknown{_}:
      Tuple{{==}, l}

def hint_row(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Page, +at: Nat, -h: Sl.Hint, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, l: Sl.Lists(Sl.Hint, Say.hints(y), h)) -> Sl.Hinted(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, p, at, h):
  match p:
    case V.Page{+from, +says}:
      Tuple{V.Say.row(y, at), Tuple{Re.page_row(says, from, at, y, Re.spot(from, says, at, y, e)), hint_says(y, at, h, l)}}

# News
# ----

def sure_good(y: V.Say, -v: Contract.Verdict, ev: {Sp.Say.verdict(y) == v : Contract.Verdict}, s: Sl.Sure(v)) -> Is(Good(y)):
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{hs}:
      Empty.absurd(Is(O.Last(hs)), s(Equal.sym(Contract.Verdict, Contract.Verdict.Unknown{}, v, ev)))

def good_of(y: V.Say, -h: Sl.Hint, hl: Is(V.Hint.lasts(h)), l: Sl.Lists(Sl.Hint, Say.hints(y), h)) -> Is(Good(y)):
  match y:
    case V.Say.found{_}:
      {==}
    case V.Say.unknown{hs}:
      last_in(hs, h, hl, l)

def on_verdict(-p: V.Page, -at: Nat, -v: Contract.Verdict, g: Sp.Gives<p, at, v>) -> On<p, at, Sl.News.verdict{v}>:
  match g:
    case Sp.Gives{y, e, ev}:
      On{y, e, ev}

def on_sure(-p: V.Page, -at: Nat, -v: Contract.Verdict, s: Sl.Sure(v), g: Sp.Gives<p, at, v>) -> On<p, at, Sl.News.hint{}>:
  match g:
    case Sp.Gives{+y, e, ev}:
      On{y, e, sure_good(y, v, ev, s)}

def on_lasting(-p: V.Page, -at: Nat, h: Sl.Hint, hl: Sl.Hint.Lasts(h), g: Hinting<p, at, h>) -> On<p, at, Sl.News.hint{}>:
  match g:
    case Hinting{+y, e, l}:
      On{y, e, good_of(y, h, lasts(h, hl), l)}

def on_cost(-p: V.Page, -at: Nat, -k: List<&2, Word(8n)>, -units: U32, g: Hinting<p, at, Sl.Hint.fuel{k, units}>) -> On<p, at, Sl.News.cost{k, units}>:
  match g:
    case Hinting{y, e, l}:
      On{y, e, l}

def News.On(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, p: V.Page, at: Nat, n: Sl.News) -> Type:
  Sl.Tells(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, n, p, at)

def tells(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, n: Sl.News, +p: V.Page, +at: Nat, t: News.On(~X, ~make, ~edit, ~propose, ~steps, p, at, n)) -> On<p, at, n>:
  match n t:
    case Sl.News.verdict{v} t:
      on_verdict(p, at, v, t)
    case Sl.News.hint{} Inl{Tuple{v, Tuple{s, g}}}:
      on_sure(p, at, v, s, g)
    case Sl.News.hint{} Inr{Tuple{+h, Tuple{hl, g}}}:
      on_lasting(p, at, h, hl, row_hint(~X, ~make, ~edit, ~propose, ~steps, p, at, h, g))
    case Sl.News.cost{k, units} t:
      on_cost(p, at, k, units, row_hint(~X, ~make, ~edit, ~propose, ~steps, p, at, Sl.Hint.fuel{k, units}, t))

def Verdict.unlike(v: Contract.Verdict) -> Type:
  match v:
    case Contract.Verdict.Unknown{}:
      Unit
    case _:
      Empty

def is_sure() -> Sl.Sure(Contract.Verdict.Found{}):
  e => (%Equal.sym(Contract.Verdict, Contract.Verdict.Found{}, Contract.Verdict.Unknown{}, e) : Verdict.unlike(_); Unit{})

def tell_lasting(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, +p: V.Page, +at: Nat, +hs: List<&2, Sl.Hint>, e: {V.Page.at(p, at) == Some{V.Say.unknown{hs}} : Maybe<&2, V.Say>}, l: Lasting(hs)) -> News.On(~X, ~make, ~edit, ~propose, ~steps, p, at, Sl.News.hint{}):
  match l:
    case Tuple{+h, Tuple{hl, l}}:
      Inr{Tuple{h, Tuple{hl, hint_row(~X, ~make, ~edit, ~propose, ~steps, p, at, h, V.Say.unknown{hs}, e, l)}}}

def tell_good(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, y: V.Say, +p: V.Page, +at: Nat, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, g: Is(Good(y))) -> News.On(~X, ~make, ~edit, ~propose, ~steps, p, at, Sl.News.hint{}):
  match y:
    case V.Say.found{+told}:
      Inl{Tuple{Contract.Verdict.Found{}, Tuple{is_sure(), Sp.Gives{V.Say.found{told}, e, {==}}}}}
    case V.Say.unknown{+hs}:
      tell_lasting(~X, ~make, ~edit, ~propose, ~steps, p, at, hs, e, lasting(hs, g))

def tell(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32, n: Sl.News, +p: V.Page, +at: Nat, +y: V.Say, e: {V.Page.at(p, at) == Some{y} : Maybe<&2, V.Say>}, t: Told(n, y)) -> News.On(~X, ~make, ~edit, ~propose, ~steps, p, at, n):
  match n:
    case Sl.News.verdict{v}:
      Sp.Gives{y, e, t}
    case Sl.News.hint{}:
      tell_good(~X, ~make, ~edit, ~propose, ~steps, y, p, at, e, t)
    case Sl.News.cost{k, units}:
      hint_row(~X, ~make, ~edit, ~propose, ~steps, p, at, Sl.Hint.fuel{k, units}, y, e, t)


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
  More{f: Is(Is.found(y)) -> Is(Is.found(y2)), g: Is(Good(y)) -> Is(Good(y2))}

def more_then(-x: V.Say, -y: V.Say, -z: V.Say, a: More<x, y>, b: More<y, z>) -> More<x, z>:
  match a b:
    case More{f, g} More{f2, g2}:
      More{h => f2(f(h)), h => g2(g(h))}

import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P

# A walk over the terms of a body
# ===============================
#
# What the core's walk does, on the terms and the guards of the theory: a list of items, each under l binders,
# and an array that has the quantity that is left of the variable of each level. A walk that ends says that
# each variable has no more uses than that (allowed), and that each item is live (lives).

type Item is Data:
  It.tree{l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, t: Bk.Term}
  It.term{l: Nat, g: Lv.Guard, top: Bool, t: Bk.Term}

def Items() -> Data:
  List<&2, Item>

# Uses
# ----

# the uses in T, which is under l binders, of the variable of the level v. below: v < l
def Uses.if(below: Bool, T: Bk.Term, l: Nat, v: Nat) -> Nat:
  match below:
    case True{}:
      Lv.Term.uses(T, Nat.sub(l, 1n+v))
    case False{}:
      0n

def Uses(T: Bk.Term, +l: Nat, +v: Nat) -> Nat:
  Uses.if(Nat.is_lt(v, l), T, l, v)

def Item.uses(it: Item, +v: Nat) -> Nat:
  match it:
    case It.tree{l, _, _, t}:
      Uses(t, l, v)
    case It.term{l, _, _, t}:
      Uses(t, l, v)

def Cnt(its: Items, +v: Nat) -> Nat:
  match its:
    case Nil{}:
      0n
    case Con{it, rest}:
      Nat.add(Item.uses(it, v), Cnt(rest, v))

def Item.l(it: Item) -> Nat:
  match it:
    case It.tree{l, _, _, _}:
      l
    case It.term{l, _, _, _}:
      l

# no item is under more than l binders
def Its.le(its: Items, +l: Nat) -> Bool:
  match its:
    case Nil{}:
      True{}
    case Con{it, rest}:
      Bool.and(Nat.is_le(Item.l(it), l), Its.le(rest, l))

# the quantity of the number x allows n uses
def Al(x: U32, n: Nat) -> Bool:
  Lv.Quan.allows(Mg.Quan.up(U32.to_nat(x)), n)

# Parts of a term
# ---------------

# it is no variable, and binds none
def Plain(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Var{_}:
      False{}
    case Bk.Term.Let{_, _, _}:
      False{}
    case Bk.Term.Lam{_, _}:
      False{}
    case _:
      True{}

def Live.if(live: Bool, l: Nat, g: Lv.Guard, x: Bk.Term, rest: Items) -> Items:
  match live:
    case True{}:
      Con{It.term{l, g, True{}, x}, rest}
    case False{}:
      rest

# the live parts of T, and then the rest
def Parts(T: Bk.Term, +l: Nat, +g: Lv.Guard, rest: Items) -> Items:
  match T:
    case Bk.Term.Ann{x, _}:
      Con{It.term{l, g, True{}, x}, rest}
    case Bk.Term.App{q, f, x}:
      Con{It.term{l, g, False{}, f}, Live.if(Ev.Quan.live(q), l, g, x, rest)}
    case Bk.Term.Tup{q, a, b}:
      Live.if(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest})
    case Bk.Term.Prj{h}:
      Con{It.term{l, g, True{}, h}, rest}
    case Bk.Term.Mat{_, h, m}:
      Con{It.term{l, g, True{}, h}, Con{It.term{l, g, True{}, m}, rest}}
    case Bk.Term.Rwt{e, _, f}:
      Con{It.term{l, g, True{}, e}, Con{It.term{l, g, True{}, f}, rest}}
    case Bk.Term.Min{a, b}:
      Con{It.term{l, g, True{}, a}, Con{It.term{l, g, True{}, b}, rest}}
    case _:
      rest

# it may be a call
def Asks(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.App{_, _, _}:
      True{}
    case Bk.Term.Ref{_}:
      True{}
    case _:
      False{}

# a call of a whole term is one that may be there
def Calls(top: Bool, T: Bk.Term, g: Lv.Guard) -> Data:
  match top T:
    case True{} Bk.Term.App{q, f, x}:
      {Lv.Term.called(g, Bk.Term.App{q, f, x}) == True{} : Bool}
    case True{} Bk.Term.Ref{k}:
      {Lv.Term.called(g, Bk.Term.Ref{k}) == True{} : Bool}
    case _ _:
      Unit

# it is no node of a case tree
def Leafy(T: Bk.Term) -> Bool:
  match T:
    case Bk.Term.Lam{_, _}:
      False{}
    case Bk.Term.Prj{_}:
      False{}
    case Bk.Term.Mat{_, _, _}:
      False{}
    case Bk.Term.Efq{}:
      False{}
    case Bk.Term.App{_, f, Bk.Term.Var{_}}:
      Bool.not(Ev.Term.takes(Ev.Term.head(f)))
    case _:
      True{}

# Walks
# -----

# a use of the variable of the level v
type Spent<-us: Ar.Tree<U32>, -v: Nat, -us2: Ar.Tree<U32>> is Data:
  Spent.last{ex: {P.At(U32, us, U.U(v)) == 1 : U32}, e: {us2 == P.With(U32, us, U.U(v), 0) : Ar.Tree<U32>}}
  Spent.many{k: Nat, ex: {U32.to_nat(P.At(U32, us, U.U(v))) == 1n+1n+k : Nat}, e: {us2 == us : Ar.Tree<U32>}}

# one of the quantity q
type Taken<-q: Bk.Quan, -us: Ar.Tree<U32>, -v: Nat, -us2: Ar.Tree<U32>> is Data:
  Taken.dead{h: {Ev.Quan.live(q) == False{} : Bool}, e: {us2 == us : Ar.Tree<U32>}}
  Taken.live{h: {Ev.Quan.live(q) == True{} : Bool}, p: Spent<us, v, us2>}

# the array has 2^d places
type Trace<-d: Nat, -us: Ar.Tree<U32>, -its: Items> is Data:
  Tr.nil{e: {its == Nil{} : Items}}
  Tr.var{
    l: Nat, g: Lv.Guard, top: Bool, i: Nat, v: Nat, rest: Items, us2: Ar.Tree<U32>, e: {its == Con{It.term{l, g, top, Bk.Term.Var{i}}, rest} : Items},
    el: {l == 1n+Nat.add(v, i) : Nat}, hv: {Nat.is_lt(v, P.Pow(d)) == True{} : Bool}, p: Spent<us, v, us2>, t: Trace<d, us2, rest>}
  Tr.part{
    l: Nat, g: Lv.Guard, top: Bool, T: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, T}, rest} : Items}, hp: {Plain(T) == True{} : Bool},
    hc: Calls(top, T, g), t: Trace<d, us, Parts(T, l, g, rest)>}
  Tr.suc{
    l: Nat, g: Lv.Guard, top: Bool, n: Nat, s: Mg.Name, u: Mg.Name, X: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Mg.Sucs(1n+n, s, u, X)}, rest} : Items}, t: Trace<d, us, Con{It.term{l, g, True{}, X}, rest}>}
  Tr.lam{
    l: Nat, g: Lv.Guard, top: Bool, q: U32, f: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}>}
  Tr.let{
    l: Nat, g: Lv.Guard, top: Bool, q: U32, x: Bk.Term, f: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest} : Items},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest)}>}
  Tr.leaf{
    l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, T: Bk.Term, rest: Items, e: {its == Con{It.tree{l, g, ps, T}, rest} : Items},
    h: {Leafy(T) == True{} : Bool}, t: Trace<d, us, Con{It.term{l, g, True{}, T}, rest}>}
  Tr.efq{l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, rest: Items, e: {its == Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest} : Items}, t: Trace<d, us, rest>}
  Tr.tlam{
    l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, q: U32, f: Bk.Term, n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    en: {n == Lv.Guard.next(g, ps, Ev.Quan.live(Mg.Quan.up(U32.to_nat(q)))) : Lv.Next},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}>}
  Tr.tprj{
    l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, h: Bk.Term, n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest} : Items}, en: {n == Lv.Guard.next(g, ps, True{}) : Lv.Next},
    t: Trace<d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}>}
  Tr.tmat{
    l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, k: Mg.Name, h: Bk.Term, m: Bk.Term, n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest} : Items}, en: {n == Lv.Guard.next(g, ps, True{}) : Lv.Next},
    t: Trace<d, us, Con{It.tree{l, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}>}
  Tr.node{
    l: Nat, g: Lv.Guard, ps: List<&2, Maybe<&2, Lv.Piece>>, q: Bk.Quan, f: Bk.Term, i: Nat, v: Nat, rest: Items, us2: Ar.Tree<U32>,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.App{q, f, Bk.Term.Var{i}}}, rest} : Items}, h: {Ev.Term.takes(Ev.Term.head(f)) == True{} : Bool},
    el: {l == 1n+Nat.add(v, i) : Nat}, hv: {Nat.is_lt(v, P.Pow(d)) == True{} : Bool}, p: Taken<q, us, v, us2>,
    t: Trace<d, us2, Con{It.tree{l, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}, f}, rest}>}

# Uses of parts
# -------------

def Eq(a: Nat, b: Nat) -> Data:
  {a == b : Nat}

# the uses of x, when it is live
def Opt(live: Bool, c: Bool, x: Bk.Term, l: Nat, v: Nat) -> Nat:
  match live:
    case True{}:
      Uses.if(c, x, l, v)
    case False{}:
      0n

def live_uses(live: Bool, +l: Nat, +g: Lv.Guard, +x: Bk.Term, +rest: Items, +v: Nat) -> Eq(Cnt(Live.if(live, l, g, x, rest), v), Nat.add(Opt(live, Nat.is_lt(v, l), x, l, v), Cnt(rest, v))):
  match live:
    case True{}:
      {==}
    case False{}:
      {==}

def sym(-a: Nat, -b: Nat, e: Eq(a, b)) -> Eq(b, a):
  Equal.sym(Nat, a, b, e)

def app_uses(c: Bool, q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +l: Nat, +v: Nat, +r: Nat) -> Eq(Nat.add(Uses.if(c, f, l, v), Nat.add(Opt(Ev.Quan.live(q), c, x, l, v), r)), Nat.add(Uses.if(c, Bk.Term.App{q, f, x}, l, v), r)):
  match c q:
    case True{} Bk.Quan.Q0{}:
      +a = Lv.Term.uses(f, Nat.sub(l, 1n+v))
      sym(Nat.add(Nat.add(a, 0n), r), Nat.add(a, r), K.add.assoc(a, 0n, r))
    case True{} Bk.Quan.Q1{}:
      +a = Lv.Term.uses(f, Nat.sub(l, 1n+v))
      +b = Lv.Term.uses(x, Nat.sub(l, 1n+v))
      sym(Nat.add(Nat.add(a, b), r), Nat.add(a, Nat.add(b, r)), K.add.assoc(a, b, r))
    case True{} Bk.Quan.Q2{}:
      +a = Lv.Term.uses(f, Nat.sub(l, 1n+v))
      +b = Lv.Term.uses(x, Nat.sub(l, 1n+v))
      sym(Nat.add(Nat.add(a, b), r), Nat.add(a, Nat.add(b, r)), K.add.assoc(a, b, r))
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

def tup_uses(c: Bool, q: Bk.Quan, +a: Bk.Term, +b: Bk.Term, +l: Nat, +v: Nat, +r: Nat) -> Eq(Nat.add(Opt(Ev.Quan.live(q), c, a, l, v), Nat.add(Uses.if(c, b, l, v), r)), Nat.add(Uses.if(c, Bk.Term.Tup{q, a, b}, l, v), r)):
  match c q:
    case True{} Bk.Quan.Q0{}:
      {==}
    case True{} Bk.Quan.Q1{}:
      +x = Lv.Term.uses(a, Nat.sub(l, 1n+v))
      +y = Lv.Term.uses(b, Nat.sub(l, 1n+v))
      sym(Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), K.add.assoc(x, y, r))
    case True{} Bk.Quan.Q2{}:
      +x = Lv.Term.uses(a, Nat.sub(l, 1n+v))
      +y = Lv.Term.uses(b, Nat.sub(l, 1n+v))
      sym(Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), K.add.assoc(x, y, r))
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

# T has the uses of a and b
def two_uses(c: Bool, +T: Bk.Term, +a: Bk.Term, +b: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(Lv.Term.uses(T, Nat.sub(l, 1n+v)), Nat.add(Lv.Term.uses(a, Nat.sub(l, 1n+v)), Lv.Term.uses(b, Nat.sub(l, 1n+v))))) -> Eq(Nat.add(Uses.if(c, a, l, v), Nat.add(Uses.if(c, b, l, v), r)), Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      +x = Lv.Term.uses(a, Nat.sub(l, 1n+v))
      +y = Lv.Term.uses(b, Nat.sub(l, 1n+v))
      %sym(Lv.Term.uses(T, Nat.sub(l, 1n+v)), Nat.add(x, y), h) : Eq(Nat.add(x, Nat.add(y, r)), Nat.add(_, r))
      sym(Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), K.add.assoc(x, y, r))
    case False{}:
      {==}

def one_uses(c: Bool, -T: Bk.Term, -a: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(Lv.Term.uses(a, Nat.sub(l, 1n+v)), Lv.Term.uses(T, Nat.sub(l, 1n+v)))) -> Eq(Nat.add(Uses.if(c, a, l, v), r), Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      Equal.cong(Nat, Nat, x => Nat.add(x, r), Lv.Term.uses(a, Nat.sub(l, 1n+v)), Lv.Term.uses(T, Nat.sub(l, 1n+v)), h)
    case False{}:
      {==}

def none_uses(c: Bool, -T: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(0n, Lv.Term.uses(T, Nat.sub(l, 1n+v)))) -> Eq(r, Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      Equal.cong(Nat, Nat, x => Nat.add(x, r), 0n, Lv.Term.uses(T, Nat.sub(l, 1n+v)), h)
    case False{}:
      {==}

# the parts have the uses of the term
def parts_uses(T: Bk.Term, +l: Nat, +g: Lv.Guard, +rest: Items, +v: Nat, h: {Plain(T) == True{} : Bool}) -> Eq(Cnt(Parts(T, l, g, rest), v), Nat.add(Uses(T, l, v), Cnt(rest, v))):
  match T:
    case Bk.Term.Var{+i}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(Bk.Term.Var{i}, l, v), Cnt(rest, v))), h)
    case Bk.Term.Let{+q, +x, +f}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(Bk.Term.Let{q, x, f}, l, v), Cnt(rest, v))), h)
    case Bk.Term.Lam{+q, +f}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(Bk.Term.Lam{q, f}, l, v), Cnt(rest, v))), h)
    case Bk.Term.Ann{+x, +A}:
      one_uses(Nat.is_lt(v, l), Bk.Term.Ann{x, A}, x, l, v, Cnt(rest, v), {==})
    case Bk.Term.App{+q, +f, +x}:
      %sym(Cnt(Live.if(Ev.Quan.live(q), l, g, x, rest), v), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v, l), x, l, v), Cnt(rest, v)), live_uses(Ev.Quan.live(q), l, g, x, rest, v)) : Eq(Nat.add(Uses(f, l, v), _), Nat.add(Uses(Bk.Term.App{q, f, x}, l, v), Cnt(rest, v)))
      app_uses(Nat.is_lt(v, l), q, f, x, l, v, Cnt(rest, v))
    case Bk.Term.Tup{+q, +a, +b}:
      %sym(Cnt(Live.if(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}), v), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v, l), a, l, v), Nat.add(Uses(b, l, v), Cnt(rest, v))), live_uses(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}, v)) : Eq(_, Nat.add(Uses(Bk.Term.Tup{q, a, b}, l, v), Cnt(rest, v)))
      tup_uses(Nat.is_lt(v, l), q, a, b, l, v, Cnt(rest, v))
    case Bk.Term.Prj{+x}:
      one_uses(Nat.is_lt(v, l), Bk.Term.Prj{x}, x, l, v, Cnt(rest, v), {==})
    case Bk.Term.Mat{+k, +x, +m}:
      two_uses(Nat.is_lt(v, l), Bk.Term.Mat{k, x, m}, x, m, l, v, Cnt(rest, v), {==})
    case Bk.Term.Rwt{+e, +Q, +f}:
      two_uses(Nat.is_lt(v, l), Bk.Term.Rwt{e, Q, f}, e, f, l, v, Cnt(rest, v), {==})
    case Bk.Term.Min{+a, +b}:
      two_uses(Nat.is_lt(v, l), Bk.Term.Min{a, b}, a, b, l, v, Cnt(rest, v), {==})
    case Bk.Term.Ref{+k}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Ref{k}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Typ{+q}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Typ{q}, l, v, Cnt(rest, v), {==})
    case Bk.Term.All{+q, +A, +B}:
      none_uses(Nat.is_lt(v, l), Bk.Term.All{q, A, B}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Sig{+q, +A, +B}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Sig{q, A, B}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Enu{+ks}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Enu{ks}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Lab{+k}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Lab{k}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Efq{}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Efq{}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Eql{+a, +b, +A}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Eql{a, b, A}, l, v, Cnt(rest, v), {==})
    case Bk.Term.Rfl{}:
      none_uses(Nat.is_lt(v, l), Bk.Term.Rfl{}, l, v, Cnt(rest, v), {==})

# a run of successors has the uses of its end
def sucs_uses(n: Nat, +s: Mg.Name, +u: Mg.Name, +X: Bk.Term, +i: Nat) -> Eq(Lv.Term.uses(Mg.Sucs(n, s, u, X), i), Lv.Term.uses(X, i)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      +a = Lv.Term.uses(Mg.Sucs(p, s, u, X), i)
      %sym(Nat.add(a, 0n), a, K.add.zero(a)) : Eq(_, Lv.Term.uses(X, i))
      sucs_uses(p, s, u, X, i)

# Levels
# ------

def Tr(-b: Bool) -> Data:
  {b == True{} : Bool}

def Fa(-b: Bool) -> Data:
  {b == False{} : Bool}

# no item of a list under at most l binders uses the variable of the level v from l on
def none_if(-T: Bk.Term, -l: Nat, -v: Nat, -r: Nat, b: Bool, h: Fa(b), e: Eq(r, 0n)) -> Eq(Nat.add(Uses.if(b, T, l, v), r), 0n):
  match b:
    case True{}:
      K.ft(Eq(Nat.add(Uses.if(True{}, T, l, v), r), 0n), h)
    case False{}:
      e

# l2 <= l <= v
def lt_no(l2: Nat, l: Nat, v: Nat, h: Tr(Nat.is_le(l2, l)), g: Tr(Nat.is_le(l, v))) -> Fa(Nat.is_lt(v, l2)):
  match l2 l v:
    case 0n l 0n:
      {==}
    case 0n l 1n+_:
      {==}
    case 1n+a 0n v:
      K.ff(Fa(Nat.is_lt(v, 1n+a)), h)
    case 1n+a 1n+b 0n:
      K.ff(Fa(True{}), g)
    case 1n+a 1n+b 1n+c:
      lt_no(a, b, c, h, g)

def cnt_none(its: Items, +l: Nat, +v: Nat, +h: Tr(Its.le(its, l)), +g: Tr(Nat.is_le(l, v))) -> Eq(Cnt(its, v), 0n):
  match its:
    case Nil{}:
      {==}
    case Con{It.tree{+l2, +g2, +ps, +t}, +rest}:
      none_if(t, l2, v, Cnt(rest, v), Nat.is_lt(v, l2), lt_no(l2, l, v, K.and.l(Nat.is_le(l2, l), Its.le(rest, l), h), g), cnt_none(rest, l, v, K.and.r(Nat.is_le(l2, l), Its.le(rest, l), h), g))
    case Con{It.term{+l2, +g2, +top, +t}, +rest}:
      none_if(t, l2, v, Cnt(rest, v), Nat.is_lt(v, l2), lt_no(l2, l, v, K.and.l(Nat.is_le(l2, l), Its.le(rest, l), h), g), cnt_none(rest, l, v, K.and.r(Nat.is_le(l2, l), Its.le(rest, l), h), g))

# a level that is not l is below 1 + l when it is below l
def lt_up(v: Nat, l: Nat, h: Fa(Nat.is_eq(l, v))) -> {Nat.is_lt(v, 1n+l) == Nat.is_lt(v, l) : Bool}:
  match v l:
    case 0n 0n:
      K.ft({Nat.is_lt(0n, 1n) == Nat.is_lt(0n, 0n) : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+0n 0n:
      {==}
    case 1n+1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      lt_up(a, b, h)

def sub_up(v: Nat, l: Nat, h: Tr(Nat.is_lt(v, l))) -> Eq(Nat.sub(l, v), 1n+Nat.sub(l, 1n+v)):
  match v l:
    case 0n 0n:
      K.ff(Eq(0n, 1n), h)
    case 0n 1n++l:
      Equal.cong(Nat, Nat, x => 1n+x, l, Nat.sub(l, 0n), sym(Nat.sub(l, 0n), l, K.sub.zero(l)))
    case 1n+a 0n:
      K.lt.zero(Eq(Nat.sub(0n, 1n+a), 1n+Nat.sub(0n, 1n+1n+a)), 1n+a, h)
    case 1n+a 1n+b:
      sub_up(a, b, h)

# the uses in the body f of a binder at the level l of a variable around it
def Under(b: Bool, f: Bk.Term, l: Nat, v: Nat) -> Nat:
  match b:
    case True{}:
      Lv.Term.uses(f, 1n+Nat.sub(l, 1n+v))
    case False{}:
      0n

def under_go(b: Bool, +f: Bk.Term, +l: Nat, +v: Nat, h: {Nat.is_lt(v, l) == b : Bool}) -> Eq(Uses.if(b, f, 1n+l, v), Under(b, f, l, v)):
  match b:
    case True{}:
      Equal.cong(Nat, Nat, x => Lv.Term.uses(f, x), Nat.sub(l, v), 1n+Nat.sub(l, 1n+v), sub_up(v, l, h))
    case False{}:
      {==}

def under(+f: Bk.Term, +l: Nat, +v: Nat, h: Fa(Nat.is_eq(l, v))) -> Eq(Uses(f, 1n+l, v), Under(Nat.is_lt(v, l), f, l, v)):
  %Equal.sym(Bool, Nat.is_lt(v, 1n+l), Nat.is_lt(v, l), lt_up(v, l, h)) : Eq(Uses.if(_, f, 1n+l, v), Under(Nat.is_lt(v, l), f, l, v))
  under_go(Nat.is_lt(v, l), f, l, v, {==})

def sub_self(n: Nat) -> Eq(Nat.sub(n, n), 0n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub_self(p)

def lt_self(n: Nat) -> Tr(Nat.is_lt(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt_self(p)

# the uses of the variable that a binder at the level l has
def here(+f: Bk.Term, +l: Nat) -> Eq(Uses(f, 1n+l, l), Lv.Term.uses(f, 0n)):
  %Equal.sym(Bool, Nat.is_lt(l, 1n+l), True{}, lt_self(l)) : Eq(Uses.if(_, f, 1n+l, l), Lv.Term.uses(f, 0n))
  Equal.cong(Nat, Nat, x => Lv.Term.uses(f, x), Nat.sub(l, l), 0n, sub_self(l))

# What a use says
# ---------------

def At(+us: Ar.Tree<U32>, +v: Nat) -> U32:
  P.At(U32, us, U.U(v))

def al_zero(q: Bk.Quan) -> Tr(Lv.Quan.allows(q, 0n)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def less_le(i: Nat, b: Nat) -> Tr(Nat.is_le(Nat.sub(i, b), i)):
  match i b:
    case +i 0n:
      %sym(Nat.sub(i, 0n), i, K.sub.zero(i)) : Tr(Nat.is_le(_, i))
      K.le.refl(i)
    case 0n 1n+_:
      {==}
    case 1n++i 1n++b:
      K.le.succ(Nat.sub(i, b), i, less_le(i, b))

# i - (1 + b) is not i when b < i
def less_ne(i: Nat, b: Nat, g: Tr(Nat.is_lt(b, i))) -> Fa(Nat.is_eq(Nat.sub(i, 1n+b), i)):
  match i:
    case 0n:
      K.lt.zero(Fa(Nat.is_eq(Nat.sub(0n, 1n+b), 0n)), b, g)
    case 1n++i:
      +c = b
      K.lt.ne(Nat.sub(i, c), 1n+i, K.le.lt(Nat.sub(i, c), 1n+i, less_le(i, c)))

def more_ne(+a: Nat, +i: Nat) -> Fa(Nat.is_eq(1n+Nat.add(a, i), i)):
  Equal.trans(Bool, Nat.is_eq(1n+Nat.add(a, i), i), Nat.is_eq(i, 1n+Nat.add(a, i)), False{},
    Q.neq.sym(1n+Nat.add(a, i), i),
    K.lt.ne(i, 1n+Nat.add(a, i), K.le.lt(i, 1n+Nat.add(a, i),
      (%K.add.comm(i, a) : Tr(Nat.is_le(i, _)); K.le.add(i, a) : Tr(Nat.is_le(i, Nat.add(a, i)))))))

# a use of the variable of the index i under 1 + v + i binders is one of the level v alone
def var_ne(v: Nat, v2: Nat, +i: Nat, h: Fa(Nat.is_eq(v, v2)), g: Tr(Nat.is_lt(v2, 1n+Nat.add(v, i)))) -> Fa(Nat.is_eq(Nat.sub(Nat.add(v, i), v2), i)):
  match v v2:
    case 0n 0n:
      K.ft(Fa(Nat.is_eq(Nat.sub(i, 0n), i)), h)
    case 0n 1n++b:
      less_ne(i, b, g)
    case 1n++a 0n:
      more_ne(a, i)
    case 1n+a 1n+b:
      var_ne(a, b, i, h, g)

def var_no_go(b: Bool, +v: Nat, +v2: Nat, +i: Nat, h: Fa(Nat.is_eq(v, v2)), g: {Nat.is_lt(v2, 1n+Nat.add(v, i)) == b : Bool}) -> Eq(Uses.if(b, Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), 0n):
  match b:
    case True{}:
      Equal.cong(Bool, Nat, x => Lv.Term.uses.var(x), Nat.is_eq(Nat.sub(Nat.add(v, i), v2), i), False{}, var_ne(v, v2, i, h, g))
    case False{}:
      {==}

def var_no(+v: Nat, +v2: Nat, +i: Nat, h: Fa(Nat.is_eq(v, v2))) -> Eq(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), 0n):
  var_no_go(Nat.is_lt(v2, 1n+Nat.add(v, i)), v, v2, i, h, {==})

def var_yes(+v: Nat, +i: Nat) -> Eq(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v), 1n):
  %Equal.sym(Bool, Nat.is_lt(v, 1n+Nat.add(v, i)), True{}, K.le.lt(v, 1n+Nat.add(v, i), K.le.add(v, i))) : Eq(Uses.if(_, Bk.Term.Var{i}, 1n+Nat.add(v, i), v), 1n)
  %sym(Nat.sub(Nat.add(v, i), v), i, K.sub.add(v, i)) : Eq(Lv.Term.uses.var(Nat.is_eq(_, i)), 1n)
  Equal.cong(Bool, Nat, x => Lv.Term.uses.var(x), Nat.is_eq(i, i), True{}, K.eq.refl(i))

def al_last(n: Nat, h: Tr(Al(0, n))) -> Tr(Al(1, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.ff(Tr(Al(1, 1n+1n+p)), h)

def spent_same(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, +n: Nat, p: Spent<us, v, us2>, h: Tr(Al(At(us2, v), n))) -> Tr(Al(At(us, v), 1n+n)):
  match p:
    case Spent.last{ex, e2}:
      %Equal.sym(U32, P.At(U32, us, U.U(v)), 1, ex) : Tr(Al(_, 1n+n))
      al_last(n,
        (%P.with_same(U32, u, U.U(v), 0) : Tr(Al(_, n));
         %Equal.sym(Ar.Tree<U32>, u, us, e) : Tr(Al(At(P.With(U32, _, U.U(v), 0), v), n));
         %e2 : Tr(Al(At(_, v), n));
         h
         : Tr(Al(0, n))))
    case Spent.many{k, ex, e2}:
      %Equal.sym(Nat, U32.to_nat(P.At(U32, us, U.U(v))), 1n+1n+k, ex) : Tr(Lv.Quan.allows(Mg.Quan.up(_), 1n+n))
      {==}

def spent_other(+d: Nat, +hd: Tr(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d, u), +v: Nat, +v2: Nat, hv: Tr(Nat.is_lt(v, P.Pow(d))), hv2: Tr(Nat.is_lt(v2, P.Pow(d))), ne: Fa(Nat.is_eq(v, v2)), p: Spent<us, v, us2>) -> {At(us2, v2) == At(us, v2) : U32}:
  match p:
    case Spent.last{ex, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, P.With(U32, us, U.U(v), 0), e2) : {At(_, v2) == At(us, v2) : U32}
      %e : {At(P.With(U32, _, U.U(v), 0), v2) == At(_, v2) : U32}
      P.with_other(U32, d, u, v, v2, 0, fu, hd, hv, hv2, ne)
    case Spent.many{k, ex, e2}:
      Equal.cong(Ar.Tree<U32>, U32, x => At(x, v2), us2, us, e2)

# the array after a use has the same size
type Next<-d: Nat, -us2: Ar.Tree<U32>> is Data:
  Next{u: Ar.Tree<U32>, e: {u == us2 : Ar.Tree<U32>}, fu: P.Full(U32, d, u)}

def spent_next(+d: Nat, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, fu: P.Full(U32, d, u), +v: Nat, p: Spent<us, v, us2>) -> Next<d, us2>:
  match p:
    case Spent.last{ex, e2}:
      Next{P.With(U32, u, U.U(v), 0),
        (%Equal.sym(Ar.Tree<U32>, us2, P.With(U32, us, U.U(v), 0), e2) : {P.With(U32, u, U.U(v), 0) == _ : Ar.Tree<U32>};
         Equal.cong(Ar.Tree<U32>, Ar.Tree<U32>, x => P.With(U32, x, U.U(v), 0), u, us, e)),
        P.with_full(U32, d, u, U.U(v), 0, fu)}
    case Spent.many{k, ex, e2}:
      Next{u, Equal.trans(Ar.Tree<U32>, u, us, us2, e, Equal.sym(Ar.Tree<U32>, us2, us, e2)), fu}

def taken_next(+d: Nat, -q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, fu: P.Full(U32, d, u), +v: Nat, p: Taken<q, us, v, us2>) -> Next<d, us2>:
  match p:
    case Taken.dead{h, e2}:
      Next{u, Equal.trans(Ar.Tree<U32>, u, us, us2, e, Equal.sym(Ar.Tree<U32>, us2, us, e2)), fu}
    case Taken.live{h, p}:
      spent_next(d, us, us2, u, e, fu, v, p)

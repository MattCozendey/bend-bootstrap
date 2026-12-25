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
  It.tree{l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, t: Bk.Term}
  It.term{l: Nat, -g: Lv.Guard, top: Bool, t: Bk.Term}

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

def Live.if(live: Bool, l: Nat, -g: Lv.Guard, x: Bk.Term, rest: Items) -> Items:
  match live:
    case True{}:
      Con{It.term{l, g, True{}, x}, rest}
    case False{}:
      rest

# the live parts of T, and then the rest
def Parts(T: Bk.Term, +l: Nat, -g: Lv.Guard, rest: Items) -> Items:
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
def Calls(top: Bool, T: Bk.Term, -g: Lv.Guard) -> Data:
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
    l: Nat, -g: Lv.Guard, top: Bool, i: Nat, v: Nat, rest: Items, us2: Ar.Tree<U32>, e: {its == Con{It.term{l, g, top, Bk.Term.Var{i}}, rest} : Items},
    el: {l == 1n+Nat.add(v, i) : Nat}, hv: {Nat.is_lt(v, P.Pow(d)) == True{} : Bool}, p: Spent<us, v, us2>, t: Trace<d, us2, rest>}
  Tr.part{
    l: Nat, -g: Lv.Guard, top: Bool, T: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, T}, rest} : Items}, hp: {Plain(T) == True{} : Bool},
    hc: Calls(top, T, g), t: Trace<d, us, Parts(T, l, g, rest)>}
  Tr.suc{
    l: Nat, -g: Lv.Guard, top: Bool, n: Nat, -s: Mg.Name, -u: Mg.Name, X: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Mg.Sucs(1n+n, s, u, X)}, rest} : Items}, t: Trace<d, us, Con{It.term{l, g, True{}, X}, rest}>}
  Tr.lam{
    l: Nat, -g: Lv.Guard, top: Bool, q: U32, f: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}>}
  Tr.let{
    l: Nat, -g: Lv.Guard, top: Bool, q: U32, x: Bk.Term, f: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest} : Items},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest)}>}
  Tr.leaf{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, T: Bk.Term, rest: Items, e: {its == Con{It.tree{l, g, ps, T}, rest} : Items},
    h: {Leafy(T) == True{} : Bool}, t: Trace<d, us, Con{It.term{l, g, True{}, T}, rest}>}
  Tr.efq{l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, rest: Items, e: {its == Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest} : Items}, t: Trace<d, us, rest>}
  Tr.tlam{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, q: U32, f: Bk.Term, -n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    en: {n == Lv.Guard.next(g, ps, Ev.Quan.live(Mg.Quan.up(U32.to_nat(q)))) : Lv.Next},
    hl: {Nat.is_lt(l, P.Pow(d)) == True{} : Bool}, le: {Its.le(rest, l) == True{} : Bool},
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}>}
  Tr.tprj{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, h: Bk.Term, -n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest} : Items}, en: {n == Lv.Guard.next(g, ps, True{}) : Lv.Next},
    t: Trace<d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}>}
  Tr.tmat{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, -k: Mg.Name, h: Bk.Term, m: Bk.Term, -n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest} : Items}, en: {n == Lv.Guard.next(g, ps, True{}) : Lv.Next},
    t: Trace<d, us, Con{It.tree{l, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}>}
  Tr.node{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, q: Bk.Quan, f: Bk.Term, i: Nat, v: Nat, rest: Items, us2: Ar.Tree<U32>,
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

def live_uses(live: Bool, +l: Nat, -g: Lv.Guard, +x: Bk.Term, +rest: Items, +v: Nat) -> Eq(Cnt(Live.if(live, l, g, x, rest), v), Nat.add(Opt(live, Nat.is_lt(v, l), x, l, v), Cnt(rest, v))):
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
def two_uses(c: Bool, -T: Bk.Term, +a: Bk.Term, +b: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(Lv.Term.uses(T, Nat.sub(l, 1n+v)), Nat.add(Lv.Term.uses(a, Nat.sub(l, 1n+v)), Lv.Term.uses(b, Nat.sub(l, 1n+v))))) -> Eq(Nat.add(Uses.if(c, a, l, v), Nat.add(Uses.if(c, b, l, v), r)), Nat.add(Uses.if(c, T, l, v), r)):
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
def parts_uses(T: Bk.Term, +l: Nat, -g: Lv.Guard, +rest: Items, +v: Nat, h: {Plain(T) == True{} : Bool}) -> Eq(Cnt(Parts(T, l, g, rest), v), Nat.add(Uses(T, l, v), Cnt(rest, v))):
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
def sucs_uses(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +i: Nat) -> Eq(Lv.Term.uses(Mg.Sucs(n, s, u, X), i), Lv.Term.uses(X, i)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %sym(Lv.Term.uses(Mg.Sucs(p, s, u, X), i), Lv.Term.uses(X, i), sucs_uses(p, s, u, X, i)) : Eq(Nat.add(_, 0n), Lv.Term.uses(X, i))
      K.add.zero(Lv.Term.uses(X, i))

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

# the array after a use, from the one before: it has the same size
def spent_u(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, +v: Nat, p: Spent<us, v, us2>) -> Ar.Tree<U32>:
  match p:
    case Spent.last{ex, e2}:
      P.With(U32, u, U.U(v), 0)
    case Spent.many{k, ex, e2}:
      u

def spent_e(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, p: Spent<us, v, us2>) -> {spent_u(us, us2, u, v, p) == us2 : Ar.Tree<U32>}:
  match p:
    case Spent.last{ex, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, P.With(U32, us, U.U(v), 0), e2) : {P.With(U32, u, U.U(v), 0) == _ : Ar.Tree<U32>}
      Equal.cong(Ar.Tree<U32>, Ar.Tree<U32>, x => P.With(U32, x, U.U(v), 0), u, us, e)
    case Spent.many{k, ex, e2}:
      Equal.trans(Ar.Tree<U32>, u, us, us2, e, Equal.sym(Ar.Tree<U32>, us2, us, e2))

def spent_fu(+d: Nat, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, fu: P.Full(U32, d, u), +v: Nat, p: Spent<us, v, us2>) -> P.Full(U32, d, spent_u(us, us2, u, v, p)):
  match p:
    case Spent.last{ex, e2}:
      P.with_full(U32, d, u, U.U(v), 0, fu)
    case Spent.many{k, ex, e2}:
      fu

def taken_u(-q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, +v: Nat, p: Taken<q, us, v, us2>) -> Ar.Tree<U32>:
  match p:
    case Taken.dead{h, e2}:
      u
    case Taken.live{h, p}:
      spent_u(us, us2, u, v, p)

def taken_e(-q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, p: Taken<q, us, v, us2>) -> {taken_u(q, us, us2, u, v, p) == us2 : Ar.Tree<U32>}:
  match p:
    case Taken.dead{h, e2}:
      Equal.trans(Ar.Tree<U32>, u, us, us2, e, Equal.sym(Ar.Tree<U32>, us2, us, e2))
    case Taken.live{h, p}:
      spent_e(us, us2, u, e, v, p)

def taken_fu(+d: Nat, -q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, fu: P.Full(U32, d, u), +v: Nat, p: Taken<q, us, v, us2>) -> P.Full(U32, d, taken_u(q, us, us2, u, v, p)):
  match p:
    case Taken.dead{h, e2}:
      fu
    case Taken.live{h, p}:
      spent_fu(d, us, us2, u, fu, v, p)

def use_al(b: Bool, +d: Nat, +hd: Tr(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d, u), +v: Nat, +v2: Nat, +i: Nat, +n: Nat,
  hv: Tr(Nat.is_lt(v, P.Pow(d))), hv2: Tr(Nat.is_lt(v2, P.Pow(d))), eb: {Nat.is_eq(v, v2) == b : Bool}, p: Spent<us, v, us2>, h: Tr(Al(At(us2, v2), n))
) -> Tr(Al(At(us, v2), Nat.add(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), n))):
  match b:
    case True{}:
      +ev = K.eq.nat(v, v2, eb)
      %ev : Tr(Al(At(us, _), Nat.add(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), _), n)))
      %sym(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v), 1n, var_yes(v, i)) : Tr(Al(At(us, v), Nat.add(_, n)))
      spent_same(us, us2, u, e, v, n, p, (%sym(v, v2, ev) : Tr(Al(At(us2, _), n)); h : Tr(Al(At(us2, v), n))))
    case False{}:
      +ne = eb
      %sym(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), 0n, var_no(v, v2, i, ne)) : Tr(Al(At(us, v2), Nat.add(_, n)))
      %spent_other(d, hd, us, us2, u, e, fu, v, v2, hv, hv2, ne, p) : Tr(Al(_, n))
      h

def take_al(+d: Nat, +hd: Tr(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d, u), +v: Nat, +v2: Nat, +i: Nat, +n: Nat,
  hv: Tr(Nat.is_lt(v, P.Pow(d))), hv2: Tr(Nat.is_lt(v2, P.Pow(d))), -q: Bk.Quan, p: Taken<q, us, v, us2>, h: Tr(Al(At(us2, v2), n))
) -> Tr(Al(At(us, v2), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v2, 1n+Nat.add(v, i)), Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), n))):
  match p:
    case Taken.dead{hq, e2}:
      %Equal.sym(Bool, Ev.Quan.live(q), False{}, hq) : Tr(Al(At(us, v2), Nat.add(Opt(_, Nat.is_lt(v2, 1n+Nat.add(v, i)), Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), n)))
      %e2 : Tr(Al(At(_, v2), n))
      h
    case Taken.live{hq, p}:
      %Equal.sym(Bool, Ev.Quan.live(q), True{}, hq) : Tr(Al(At(us, v2), Nat.add(Opt(_, Nat.is_lt(v2, 1n+Nat.add(v, i)), Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), n)))
      use_al(Nat.is_eq(v, v2), d, hd, us, us2, u, e, fu, v, v2, i, n, hv, hv2, {==}, p, h)

# before a binder at the level l
def bind_al(b: Bool, +d: Nat, +hd: Tr(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, fu: P.Full(U32, d, u), +l: Nat, +q: U32, +f: Bk.Term, +rest: Items, +v: Nat,
  hl: Tr(Nat.is_lt(l, P.Pow(d))), hv: Tr(Nat.is_lt(v, P.Pow(d))), le: Tr(Its.le(rest, l)), eb: {Nat.is_eq(l, v) == b : Bool},
  h: Tr(Al(At(P.With(U32, us, U.U(l), q), v), Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))))
) -> Tr(Al(At(us, v), Nat.add(Under(Nat.is_lt(v, l), f, l, v), Cnt(rest, v)))):
  match b:
    case True{}:
      %K.eq.nat(l, v, eb) : Tr(Al(At(us, _), Nat.add(Under(Nat.is_lt(_, l), f, l, _), Cnt(rest, _))))
      %Equal.sym(Bool, Nat.is_lt(l, l), False{}, lt_no(l, l, l, K.le.refl(l), K.le.refl(l))) : Tr(Al(At(us, l), Nat.add(Under(_, f, l, l), Cnt(rest, l))))
      %sym(Cnt(rest, l), 0n, cnt_none(rest, l, l, le, K.le.refl(l))) : Tr(Al(At(us, l), _))
      %e : Tr(Al(At(_, l), 0n))
      al_zero(Mg.Quan.up(U32.to_nat(At(u, l))))
    case False{}:
      +ne = eb
      %under(f, l, v, ne) : Tr(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      (%e : Tr(Al(At(_, v), Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))));
       %P.with_other(U32, d, u, l, v, q, fu, hd, hl, hv, ne) : Tr(Al(_, Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))));
       %Equal.sym(Ar.Tree<U32>, u, us, e) : Tr(Al(At(P.With(U32, _, U.U(l), q), v), Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))));
       h
       : Tr(Al(At(us, v), Nat.add(Uses(f, 1n+l, v), Cnt(rest, v)))))

def lam_uses(b: Bool, -q: Bk.Quan, +f: Bk.Term, +l: Nat, +v: Nat) -> Eq(Under(b, f, l, v), Uses.if(b, Bk.Term.Lam{q, f}, l, v)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def let_uses(b: Bool, q: Bk.Quan, +x: Bk.Term, +f: Bk.Term, +l: Nat, +v: Nat, +r: Nat) -> Eq(Nat.add(Under(b, f, l, v), Nat.add(Opt(Ev.Quan.live(q), b, x, l, v), r)), Nat.add(Uses.if(b, Bk.Term.Let{q, x, f}, l, v), r)):
  match b q:
    case True{} Bk.Quan.Q0{}:
      {==}
    case True{} Bk.Quan.Q1{}:
      +a = Lv.Term.uses(f, 1n+Nat.sub(l, 1n+v))
      +b = Lv.Term.uses(x, Nat.sub(l, 1n+v))
      Equal.trans(Nat, Nat.add(a, Nat.add(b, r)), Nat.add(b, Nat.add(a, r)), Nat.add(Nat.add(b, a), r), K.add.swap(b, a, r), sym(Nat.add(Nat.add(b, a), r), Nat.add(b, Nat.add(a, r)), K.add.assoc(b, a, r)))
    case True{} Bk.Quan.Q2{}:
      +a = Lv.Term.uses(f, 1n+Nat.sub(l, 1n+v))
      +b = Lv.Term.uses(x, Nat.sub(l, 1n+v))
      Equal.trans(Nat, Nat.add(a, Nat.add(b, r)), Nat.add(b, Nat.add(a, r)), Nat.add(Nat.add(b, a), r), K.add.swap(b, a, r), sym(Nat.add(Nat.add(b, a), r), Nat.add(b, Nat.add(a, r)), K.add.assoc(b, a, r)))
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

def live_le(b: Bool, +l: Nat, -g: Lv.Guard, -x: Bk.Term, -rest: Items, h: Tr(Its.le(rest, l))) -> Tr(Its.le(Live.if(b, l, g, x, rest), l)):
  match b:
    case True{}:
      K.and.i(Nat.is_le(l, l), Its.le(rest, l), K.le.refl(l), h)
    case False{}:
      h

def with_eq(-us: Ar.Tree<U32>, -u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, -l: Nat, -q: U32) -> {P.With(U32, u, U.U(l), q) == P.With(U32, us, U.U(l), q) : Ar.Tree<U32>}:
  Equal.cong(Ar.Tree<U32>, Ar.Tree<U32>, x => P.With(U32, x, U.U(l), q), u, us, e)

def mat_uses(-k: Mg.Name, +h: Bk.Term, +m: Bk.Term, +l: Nat, +v: Nat, +r: Nat) -> Eq(Nat.add(Uses(h, l, v), Nat.add(Uses(m, l, v), r)), Nat.add(Uses(Bk.Term.Mat{k, h, m}, l, v), r)):
  two_uses(Nat.is_lt(v, l), Bk.Term.Mat{k, h, m}, h, m, l, v, r, {==})

# each variable has no more uses in the items than its quantity allows
def allowed(-d: Nat, -us: Ar.Tree<U32>, -its: Items, t: Trace<d, us, its>, +d1: Nat, +ed: {d1 == d : Nat}, +hd: Tr(N.fits(32n, P.Pow(d1))), +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d1, u), +v: Nat, +hv: Tr(Nat.is_lt(v, P.Pow(d1)))) -> Tr(Al(At(us, v), Cnt(its, v))):
  match t:
    case Tr.nil{e2}:
      %Equal.sym(Items, its, Nil{}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %e : Tr(Al(At(_, v), 0n))
      al_zero(Mg.Quan.up(U32.to_nat(At(u, v))))
    case Tr.var{+l, g, +top, +i, +w, +rest, +us2, e2, el, hw, +p, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Var{i}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %sym(l, 1n+Nat.add(w, i), el) : Tr(Al(At(us, v), Nat.add(Uses(Bk.Term.Var{i}, _, v), Cnt(rest, v))))
      use_al(Nat.is_eq(w, v), d1, hd, us, us2, u, e, fu, w, v, i, Cnt(rest, v), (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(w, P.Pow(_))); hw : Tr(Nat.is_lt(w, P.Pow(d1)))), hv, {==}, p, allowed(d, us2, rest, t, d1, ed, hd, spent_u(us, us2, u, w, p), spent_e(us, us2, u, e, w, p), spent_fu(d1, us, us2, u, fu, w, p), v, hv))
    case Tr.part{+l, g, +top, +T, +rest, e2, hp, hc, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, T}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %parts_uses(T, l, g, rest, v, hp) : Tr(Al(At(us, v), _))
      allowed(d, us, Parts(T, l, g, rest), t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.suc{+l, g, +top, +n, s, y, +X, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Mg.Sucs(1n+n, s, y, X)}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %one_uses(Nat.is_lt(v, l), Mg.Sucs(1n+n, s, y, X), X, l, v, Cnt(rest, v), sym(Lv.Term.uses(Mg.Sucs(1n+n, s, y, X), Nat.sub(l, 1n+v)), Lv.Term.uses(X, Nat.sub(l, 1n+v)), sucs_uses(1n+n, s, y, X, Nat.sub(l, 1n+v)))) : Tr(Al(At(us, v), _))
      allowed(d, us, Con{It.term{l, g, True{}, X}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.lam{+l, g, +top, +q, +f, +rest, e2, hl, le, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %lam_uses(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q)), f, l, v) : Tr(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, rest, v, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))), hv, le, {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.let{+l, g, +top, +q, +x, +f, +rest, e2, hl, le, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      +lq = Ev.Quan.live(Mg.Quan.up(U32.to_nat(q)))
      %let_uses(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q)), x, f, l, v, Cnt(rest, v)) : Tr(Al(At(us, v), _))
      %live_uses(lq, l, g, x, rest, v) : Tr(Al(At(us, v), Nat.add(Under(Nat.is_lt(v, l), f, l, v), _)))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, Live.if(lq, l, g, x, rest), v, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))), hv, live_le(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest, le), {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(lq, l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.leaf{+l, g, ps, +T, +rest, e2, h, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, T}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      allowed(d, us, Con{It.term{l, g, True{}, T}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.efq{+l, g, ps, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %none_uses(Nat.is_lt(v, l), Bk.Term.Efq{}, l, v, Cnt(rest, v), {==}) : Tr(Al(At(us, v), _))
      allowed(d, us, rest, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.tlam{+l, g, ps, +q, +f, n, +rest, e2, en, hl, le, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %lam_uses(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q)), f, l, v) : Tr(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, rest, v, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))), hv, le, {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.tprj{+l, g, ps, +h, n, +rest, e2, en, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %one_uses(Nat.is_lt(v, l), Bk.Term.Prj{h}, h, l, v, Cnt(rest, v), {==}) : Tr(Al(At(us, v), _))
      allowed(d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.tmat{+l, g, ps, k, +h, +m, n, +rest, e2, en, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %mat_uses(k, h, m, l, v, Cnt(rest, v)) : Tr(Al(At(us, v), _))
      allowed(d, us, Con{It.tree{l, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.node{+l, g, ps, +q, +f, +i, +w, +rest, +us2, e2, h, +el, hw, +p, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.App{q, f, Bk.Term.Var{i}}}, rest}, e2) : Tr(Al(At(us, v), Cnt(_, v)))
      %app_uses(Nat.is_lt(v, l), q, f, Bk.Term.Var{i}, l, v, Cnt(rest, v)) : Tr(Al(At(us, v), _))
      +o = Opt(Ev.Quan.live(q), Nat.is_lt(v, l), Bk.Term.Var{i}, l, v)
      %K.add.swap(Uses(f, l, v), o, Cnt(rest, v)) : Tr(Al(At(us, v), _))
      +n = Nat.add(Uses(f, l, v), Cnt(rest, v))
      (%sym(l, 1n+Nat.add(w, i), el) : Tr(Al(At(us, v), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v, _), Bk.Term.Var{i}, _, v), n)));
       take_al(d1, hd, us, us2, u, e, fu, w, v, i, n, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(w, P.Pow(_))); hw : Tr(Nat.is_lt(w, P.Pow(d1)))), hv, q, p, allowed(d, us2, Con{It.tree{l, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}, f}, rest}, t, d1, ed, hd, taken_u(q, us, us2, u, w, p), taken_e(q, us, us2, u, e, w, p), taken_fu(d1, q, us, us2, u, fu, w, p), v, hv))
       : Tr(Al(At(us, v), Nat.add(o, n))))

# Each item is live
# -----------------

def ItemLive(it: Item) -> Data:
  match it:
    case It.tree{l, g, ps, t}:
      Tr(Lv.Term.tree(t, g, ps))
    case It.term{l, g, top, t}:
      Tr(Lv.Term.live(t, g, top))

def AllLive(its: Items) -> Data:
  match its:
    case Nil{}:
      Unit
    case Con{it, rest}:
      Ar.Both<ItemLive(it), AllLive(rest)>

def fst(-A: Data, -B: Data, h: Ar.Both<A, B>) -> A:
  match h:
    case Ar.Both{a, b}:
      a

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{a, b}:
      b

def and2(-a: Bool, -b: Bool, h: Tr(a), g: Tr(b)) -> Tr(Bool.and(a, b)):
  %Equal.sym(Bool, a, True{}, h) : Tr(Bool.and(_, b))
  g

# the live parts of a pair
def two_live(-a: Bool, -b: Bool, -R: Data, +h: Ar.Both<Tr(a), Ar.Both<Tr(b), R>>) -> Ar.Both<Tr(Bool.and(a, b)), R>:
  Ar.Both{and2(a, b, fst(Tr(a), Ar.Both<Tr(b), R>, h), fst(Tr(b), R, snd(Tr(a), Ar.Both<Tr(b), R>, h))), snd(Tr(b), R, snd(Tr(a), Ar.Both<Tr(b), R>, h))}

# x is live, when live says that it is there
def Needed(-live: Bool, -x: Bk.Term, -g: Lv.Guard) -> Data:
  Tr(Lv.Bool.or_else(Bool.not(live), u => Lv.Term.live(x, g, True{})))

def needed(live: Bool, -l: Nat, -g: Lv.Guard, -x: Bk.Term, -rest: Items, h: AllLive(Live.if(live, l, g, x, rest))) -> Ar.Both<Needed(live, x, g), AllLive(rest)>:
  match live:
    case True{}:
      h
    case False{}:
      Ar.Both{{==}, h}

def app_calls(top: Bool, -q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -g: Lv.Guard, hc: Calls(top, Bk.Term.App{q, f, x}, g)) -> Tr(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(g, Bk.Term.App{q, f, x}))):
  match top:
    case True{}:
      hc
    case False{}:
      {==}

def ref_calls(top: Bool, -k: Mg.Name, -g: Lv.Guard, hc: Calls(top, Bk.Term.Ref{k}, g)) -> Tr(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(g, Bk.Term.Ref{k}))):
  match top:
    case True{}:
      hc
    case False{}:
      {==}

def app_leaf(b: Bool, -q: Bk.Quan, -f: Bk.Term, -i: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, h: Tr(Bool.not(b))) -> {Lv.Term.tree.app(b, u => Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i}}, g, True{})) == Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i}}, g, True{}) : Bool}:
  match b:
    case True{}:
      K.ff({Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}) == Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i}}, g, True{}) : Bool}, h)
    case False{}:
      {==}

def app_go(-C: Bool, -F: Bool, -N: Bool, -R: Data, -R2: Data, hc: Tr(C), +h: Ar.Both<Tr(F), R2>, +g: Ar.Both<Tr(N), R>) -> Ar.Both<Tr(Bool.and(Bool.and(C, F), N)), R>:
  Ar.Both{and2(Bool.and(C, F), N, and2(C, F, hc, fst(Tr(F), R2, h)), fst(Tr(N), R, g)), snd(Tr(N), R, g)}

def app_live(top: Bool, q: Bk.Quan, -f: Bk.Term, -x: Bk.Term, -l: Nat, -g: Lv.Guard, -rest: Items, hc: Calls(top, Bk.Term.App{q, f, x}, g), +h: AllLive(Parts(Bk.Term.App{q, f, x}, l, g, rest))) -> Ar.Both<Tr(Lv.Term.live(Bk.Term.App{q, f, x}, g, top)), AllLive(rest)>:
  app_go(Lv.Bool.or_else(Bool.not(top), u => Lv.Term.called(g, Bk.Term.App{q, f, x})), Lv.Term.live(f, g, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(x, g, True{})), AllLive(rest), AllLive(Live.if(Ev.Quan.live(q), l, g, x, rest)),
    app_calls(top, q, f, x, g, hc), h,
    needed(Ev.Quan.live(q), l, g, x, rest, snd(Tr(Lv.Term.live(f, g, False{})), AllLive(Live.if(Ev.Quan.live(q), l, g, x, rest)), h)))

# the live parts of a term make it live
def parts_live(T: Bk.Term, top: Bool, -l: Nat, -g: Lv.Guard, -rest: Items, hp: Tr(Plain(T)), hc: Calls(top, T, g), +h: AllLive(Parts(T, l, g, rest))) -> Ar.Both<Tr(Lv.Term.live(T, g, top)), AllLive(rest)>:
  match T:
    case Bk.Term.Var{+i}:
      Ar.Both{{==}, h}
    case Bk.Term.Let{+q, +x, +f}:
      K.ff(Ar.Both<Tr(Lv.Term.live(Bk.Term.Let{q, x, f}, g, top)), AllLive(rest)>, hp)
    case Bk.Term.Lam{+q, +f}:
      K.ff(Ar.Both<Tr(Lv.Term.live(Bk.Term.Lam{q, f}, g, top)), AllLive(rest)>, hp)
    case Bk.Term.App{+q, +f, +x}:
      app_live(top, q, f, x, l, g, rest, hc, h)
    case Bk.Term.Ref{+k}:
      Ar.Both{ref_calls(top, k, g, hc), h}
    case Bk.Term.Tup{+q, +a, +b}:
      two_live(Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u => Lv.Term.live(a, g, True{})), Lv.Term.live(b, g, True{}), AllLive(rest), needed(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}, h))
    case Bk.Term.Mat{+k, +x, +m}:
      two_live(Lv.Term.live(x, g, True{}), Lv.Term.live(m, g, True{}), AllLive(rest), h)
    case Bk.Term.Rwt{+e, +Q, +f}:
      two_live(Lv.Term.live(e, g, True{}), Lv.Term.live(f, g, True{}), AllLive(rest), h)
    case Bk.Term.Min{+a, +b}:
      two_live(Lv.Term.live(a, g, True{}), Lv.Term.live(b, g, True{}), AllLive(rest), h)
    case Bk.Term.Ann{+a, +b}:
      h
    case Bk.Term.Typ{+a}:
      Ar.Both{{==}, h}
    case Bk.Term.All{+a, +b, +d}:
      Ar.Both{{==}, h}
    case Bk.Term.Sig{+a, +b, +d}:
      Ar.Both{{==}, h}
    case Bk.Term.Prj{+a}:
      h
    case Bk.Term.Enu{+a}:
      Ar.Both{{==}, h}
    case Bk.Term.Lab{+a}:
      Ar.Both{{==}, h}
    case Bk.Term.Efq{}:
      Ar.Both{{==}, h}
    case Bk.Term.Eql{+a, +b, +d}:
      Ar.Both{{==}, h}
    case Bk.Term.Rfl{}:
      Ar.Both{{==}, h}

def sucs_live(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -g: Lv.Guard, h: Tr(Lv.Term.live(X, g, True{}))) -> Tr(Lv.Term.live(Mg.Sucs(n, s, u, X), g, True{})):
  match n:
    case 0n:
      h
    case 1n++p:
      and2(Lv.Term.live(Mg.Sucs(p, s, u, X), g, True{}), True{}, sucs_live(p, s, u, X, g, h), {==})

def leaf_live(T: Bk.Term, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, h: Tr(Leafy(T))) -> {Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}:
  match T:
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}}:
      app_leaf(Ev.Term.takes(Ev.Term.head(f)), q, f, i, g, ps, h)
    case Bk.Term.Lam{+q, +f}:
      K.ff({Lv.Term.tree(Bk.Term.Lam{q, f}, g, ps) == Lv.Term.live(Bk.Term.Lam{q, f}, g, True{}) : Bool}, h)
    case Bk.Term.Prj{+x}:
      K.ff({Lv.Term.tree(Bk.Term.Prj{x}, g, ps) == Lv.Term.live(Bk.Term.Prj{x}, g, True{}) : Bool}, h)
    case Bk.Term.Mat{+k, +x, +m}:
      K.ff({Lv.Term.tree(Bk.Term.Mat{k, x, m}, g, ps) == Lv.Term.live(Bk.Term.Mat{k, x, m}, g, True{}) : Bool}, h)
    case Bk.Term.App{+q, +f, Bk.Term.Ref{+a}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Ann{+a, +b}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Let{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Typ{+a}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Min{+a, +b}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.All{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Lam{+a, +b}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.App{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Sig{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Tup{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Prj{+a}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Enu{+a}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Lab{+a}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Mat{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Efq{}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Eql{+a, +b, +d}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.App{+q, +f, Bk.Term.Rwt{+a, +b, +d}}:
      {==}
    case Bk.Term.Efq{}:
      K.ff({Lv.Term.tree(Bk.Term.Efq{}, g, ps) == Lv.Term.live(Bk.Term.Efq{}, g, True{}) : Bool}, h)
    case Bk.Term.Var{+a}:
      {==}
    case Bk.Term.Ref{+a}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      {==}
    case Bk.Term.Let{+a, +b, +d}:
      {==}
    case Bk.Term.Typ{+a}:
      {==}
    case Bk.Term.Min{+a, +b}:
      {==}
    case Bk.Term.All{+a, +b, +d}:
      {==}
    case Bk.Term.Sig{+a, +b, +d}:
      {==}
    case Bk.Term.Tup{+a, +b, +d}:
      {==}
    case Bk.Term.Enu{+a}:
      {==}
    case Bk.Term.Lab{+a}:
      {==}
    case Bk.Term.Eql{+a, +b, +d}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +d}:
      {==}

# the uses of the variable of a binder are allowed
def binds(+d: Nat, -us: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +l: Nat, +q: U32, +f: Bk.Term, +rest: Items, le: Tr(Its.le(rest, l)),
  h: Tr(Al(At(P.With(U32, us, U.U(l), q), l), Nat.add(Uses(f, 1n+l, l), Cnt(rest, l))))
) -> Tr(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n))):
  %P.with_same(U32, u, U.U(l), q) : Tr(Al(_, Lv.Term.uses(f, 0n)))
  %Equal.sym(Ar.Tree<U32>, u, us, e) : Tr(Al(At(P.With(U32, _, U.U(l), q), l), Lv.Term.uses(f, 0n)))
  %K.add.zero(Lv.Term.uses(f, 0n)) : Tr(Al(At(P.With(U32, us, U.U(l), q), l), _))
  %here(f, l) : Tr(Al(At(P.With(U32, us, U.U(l), q), l), Nat.add(_, 0n)))
  %cnt_none(rest, l, l, le, K.le.refl(l)) : Tr(Al(At(P.With(U32, us, U.U(l), q), l), Nat.add(Uses(f, 1n+l, l), _)))
  h

def bind_live(-a: Bool, -b: Bool, -R: Data, ha: Tr(a), +h: Ar.Both<Tr(b), R>) -> Ar.Both<Tr(Bool.and(a, b)), R>:
  Ar.Both{and2(a, b, ha, fst(Tr(b), R, h)), snd(Tr(b), R, h)}

def let_go(-a: Bool, -b: Bool, -n: Bool, -R: Data, ha: Tr(a), hb: Tr(b), +h: Ar.Both<Tr(n), R>) -> Ar.Both<Tr(Bool.and(Bool.and(a, n), b)), R>:
  Ar.Both{and2(Bool.and(a, n), b, and2(a, n, ha, fst(Tr(n), R, h)), hb), snd(Tr(n), R, h)}

def let_live(-a: Bool, -b: Bool, ha: Tr(a), live: Bool, -l: Nat, -g: Lv.Guard, -x: Bk.Term, -rest: Items, +h: Ar.Both<Tr(b), AllLive(Live.if(live, l, g, x, rest))>) -> Ar.Both<Tr(Bool.and(Bool.and(a, Lv.Bool.or_else(Bool.not(live), u => Lv.Term.live(x, g, True{}))), b)), AllLive(rest)>:
  let_go(a, b, Lv.Bool.or_else(Bool.not(live), u => Lv.Term.live(x, g, True{})), AllLive(rest), ha, fst(Tr(b), AllLive(Live.if(live, l, g, x, rest)), h), needed(live, l, g, x, rest, snd(Tr(b), AllLive(Live.if(live, l, g, x, rest)), h)))

def lives(-d: Nat, -us: Ar.Tree<U32>, -its: Items, t: Trace<d, us, its>, +d1: Nat, +ed: {d1 == d : Nat}, +hd: Tr(N.fits(32n, P.Pow(d1))), +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d1, u)) -> AllLive(its):
  match t:
    case Tr.nil{e2}:
      %Equal.sym(Items, its, Nil{}, e2) : AllLive(_)
      Unit{}
    case Tr.var{+l, g, +top, +i, +w, +rest, +us2, e2, el, hw, +p, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Var{i}}, rest}, e2) : AllLive(_)
      Ar.Both{{==}, lives(d, us2, rest, t, d1, ed, hd, spent_u(us, us2, u, w, p), spent_e(us, us2, u, e, w, p), spent_fu(d1, us, us2, u, fu, w, p))}
    case Tr.part{+l, g, +top, +T, +rest, e2, hp, hc, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, T}, rest}, e2) : AllLive(_)
      parts_live(T, top, l, g, rest, hp, hc, lives(d, us, Parts(T, l, g, rest), t, d1, ed, hd, u, e, fu))
    case Tr.suc{+l, g, +top, +n, s, y, +X, +rest, e2, +t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Mg.Sucs(1n+n, s, y, X)}, rest}, e2) : AllLive(_)
      +h = lives(d, us, Con{It.term{l, g, True{}, X}, rest}, t, d1, ed, hd, u, e, fu)
      Ar.Both{sucs_live(1n+n, s, y, X, g, fst(Tr(Lv.Term.live(X, g, True{})), AllLive(rest), h)), snd(Tr(Lv.Term.live(X, g, True{})), AllLive(rest), h)}
    case Tr.lam{+l, g, +top, +q, +f, +rest, e2, hl, +le, +t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : AllLive(_)
      bind_live(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard.bind(g, None{}), True{}), AllLive(rest),
        binds(d1, us, u, e, l, q, f, rest, le, allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))))),
        lives(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu)))
    case Tr.let{+l, g, +top, +q, +x, +f, +rest, e2, hl, +le, +t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest}, e2) : AllLive(_)
      +h = lives(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu))
      let_live(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), Lv.Term.live(f, Lv.Guard.bind(g, None{}), True{}),
        binds(d1, us, u, e, l, q, f, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest), live_le(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest, le), allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))))),
        Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest, h)
    case Tr.leaf{+l, g, ps, +T, +rest, e2, h, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, T}, rest}, e2) : AllLive(_)
      %Equal.sym(Bool, Lv.Term.tree(T, g, ps), Lv.Term.live(T, g, True{}), leaf_live(T, g, ps, h)) : Ar.Both<Tr(_), AllLive(rest)>
      lives(d, us, Con{It.term{l, g, True{}, T}, rest}, t, d1, ed, hd, u, e, fu)
    case Tr.efq{+l, g, ps, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest}, e2) : AllLive(_)
      Ar.Both{{==}, lives(d, us, rest, t, d1, ed, hd, u, e, fu)}
    case Tr.tlam{+l, g, ps, +q, +f, n, +rest, e2, en, hl, +le, +t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<Tr(Bool.and(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard.bind(Lv.Next.guard(_), Lv.Next.tag(_)), Lv.Next.rest(_)))), AllLive(rest)>
      bind_live(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), Lv.Term.tree(f, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n)), AllLive(rest),
        binds(d1, us, u, e, l, q, f, rest, le, allowed(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : Tr(Nat.is_lt(l, P.Pow(_))); hl : Tr(Nat.is_lt(l, P.Pow(d1)))))),
        lives(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu)))
    case Tr.tprj{+l, g, ps, +h, n, +rest, e2, en, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<Tr(Lv.Term.tree(h, Lv.Next.guard(_), Con{Lv.Piece.field(Lv.Next.tag(_), False{}), Con{Lv.Piece.field(Lv.Next.tag(_), True{}), Lv.Next.rest(_)}})), AllLive(rest)>
      lives(d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}, t, d1, ed, hd, u, e, fu)
    case Tr.tmat{+l, g, ps, k, +h, +m, n, +rest, e2, en, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<Tr(Bool.and(Lv.Term.tree(h, Lv.Guard.hit(Lv.Next.guard(_), Lv.Next.tag(_), k), Lv.Next.rest(_)), Lv.Term.tree(m, Lv.Next.guard(_), Con{Lv.Next.tag(_), Lv.Next.rest(_)}))), AllLive(rest)>
      two_live(Lv.Term.tree(h, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n)), Lv.Term.tree(m, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}), AllLive(rest), lives(d, us, Con{It.tree{l, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}, t, d1, ed, hd, u, e, fu))
    case Tr.node{+l, g, ps, +q, +f, +i, +w, +rest, +us2, e2, h, +el, hw, +p, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.App{q, f, Bk.Term.Var{i}}}, rest}, e2) : AllLive(_)
      %Equal.sym(Bool, Ev.Term.takes(Ev.Term.head(f)), True{}, h) : Ar.Both<Tr(Lv.Term.tree.app(_, u => Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}), u => Lv.Term.live(Bk.Term.App{q, f, Bk.Term.Var{i}}, g, True{}))), AllLive(rest)>
      lives(d, us2, Con{It.tree{l, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}, f}, rest}, t, d1, ed, hd, taken_u(q, us, us2, u, w, p), taken_e(q, us, us2, u, e, w, p), taken_fu(d1, q, us, us2, u, fu, w, p))

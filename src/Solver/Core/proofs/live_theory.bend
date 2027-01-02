import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../../Compiler/Naive/proofs/terms.bend as Te
import ../../../Front/Gate/proofs/terms.bend as Te2

# A walk over the terms of a body
# ===============================
#
# What the core's walk does, on the terms and the guards of the theory: a list of items, each under l binders,
# and an array that has the quantity that is left of the variable of each level. A walk that ends says that
# each variable has no more uses than that (allowed), and that each item is live (lives).

def uses.of2(T: Bk.Term, l: Nat, v: Nat) -> Nat:
  Lv.Term.uses(T, Nat.sub(l, 1n+v))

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
      uses.of2(T, l, v)
    case False{}:
      0n

def Uses(T: Bk.Term, +l: Nat, +v: Nat) -> Nat:
  Uses.if(Nat.is_lt(v, l), T, l, v)

def Cnt(its: Items, +v: Nat) -> Nat:
  match its:
    case Nil{}:
      0n
    case Con{it, rest}:
      Nat.add({\{It.tree: l => _ => _ => t => Uses(t, l, v); \{It.term: l => _ => _ => t => Uses(t, l, v); \{}}} : @it2: Item -> Nat}(it), Cnt(rest, v))

# no item is under more than l binders
def Its.le(its: Items, +l: Nat) -> Bool:
  match its:
    case Nil{}:
      True{}
    case Con{it, rest}:
      Bool.and(Nat.is_le({\{It.tree: l2 => _ => _ => _ => l2; \{It.term: l2 => _ => _ => _ => l2; \{}}} : @it2: Item -> Nat}(it), l), Its.le(rest, l))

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
      Con{It.term{l, g, live, x}, rest}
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

# a call of a whole term is one that may be there
def Calls(top: Bool, T: Bk.Term, -g: Lv.Guard) -> Data:
  match top T:
    case True{} Bk.Term.App{_, _, _}:
      {Lv.Term.called(g, T) == top : Bool}
    case True{} Bk.Term.Ref{_}:
      {Lv.Term.called(g, T) == top : Bool}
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
      Bool.not(Te.takes.head(f))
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
  Taken.dead{h: K.No(Ev.Quan.live(q)), e: {us2 == us : Ar.Tree<U32>}}
  Taken.live{h: K.Yes(Ev.Quan.live(q)), p: Spent<us, v, us2>}

# the array has 2^d places
type Trace<-d: Nat, -us: Ar.Tree<U32>, -its: Items> is Data:
  Tr.nil{e: {its == Nil{} : Items}}
  Tr.var{
    l: Nat, -g: Lv.Guard, top: Bool, i: Nat, v: Nat, rest: Items, us2: Ar.Tree<U32>, e: {its == Con{It.term{l, g, top, Bk.Term.Var{i}}, rest} : Items},
    el: {l == 1n+Nat.add(v, i) : Nat}, hv: K.Yes(Nat.is_lt(v, P.Pow(d))), p: Spent<us, v, us2>, t: Trace<d, us2, rest>}
  Tr.part{
    l: Nat, -g: Lv.Guard, top: Bool, T: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, T}, rest} : Items}, hp: K.Yes(Plain(T)),
    hc: Calls(top, T, g), t: Trace<d, us, Parts(T, l, g, rest)>}
  Tr.suc{
    l: Nat, -g: Lv.Guard, top: Bool, n: Nat, -s: Mg.Name, -u: Mg.Name, X: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Mg.Sucs(1n+n, s, u, X)}, rest} : Items}, t: Trace<d, us, Con{It.term{l, g, True{}, X}, rest}>}
  Tr.lam{
    l: Nat, -g: Lv.Guard, top: Bool, q: U32, f: Bk.Term, rest: Items, e: {its == Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    hl: K.Yes(Nat.is_lt(l, P.Pow(d))), le: K.Yes(Its.le(rest, l)),
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}>}
  Tr.let{
    l: Nat, -g: Lv.Guard, top: Bool, q: U32, x: Bk.Term, f: Bk.Term, rest: Items,
    e: {its == Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest} : Items},
    hl: K.Yes(Nat.is_lt(l, P.Pow(d))), le: K.Yes(Its.le(rest, l)),
    t: Trace<d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(Ev.Quan.live(Mg.Quan.up(U32.to_nat(q))), l, g, x, rest)}>}
  Tr.leaf{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, T: Bk.Term, rest: Items, e: {its == Con{It.tree{l, g, ps, T}, rest} : Items},
    h: K.Yes(Leafy(T)), t: Trace<d, us, Con{It.term{l, g, True{}, T}, rest}>}
  Tr.efq{l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, rest: Items, e: {its == Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest} : Items}, t: Trace<d, us, rest>}
  Tr.tlam{
    l: Nat, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, q: U32, f: Bk.Term, -n: Lv.Next, rest: Items,
    e: {its == Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest} : Items},
    en: {n == Lv.Guard.next(g, ps, Ev.Quan.live(Mg.Quan.up(U32.to_nat(q)))) : Lv.Next},
    hl: K.Yes(Nat.is_lt(l, P.Pow(d))), le: K.Yes(Its.le(rest, l)),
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
    e: {its == Con{It.tree{l, g, ps, Bk.Term.App{q, f, Bk.Term.Var{i}}}, rest} : Items}, h: K.Yes(Ev.Term.takes(Ev.Term.head(f))),
    el: {l == 1n+Nat.add(v, i) : Nat}, hv: K.Yes(Nat.is_lt(v, P.Pow(d))), p: Taken<q, us, v, us2>,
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

def app_uses(c: Bool, q: Bk.Quan, +f: Bk.Term, +x: Bk.Term, +l: Nat, +v: Nat, +r: Nat) -> Eq(Nat.add(Uses.if(c, f, l, v), Nat.add(Opt(Ev.Quan.live(q), c, x, l, v), r)), Nat.add(Uses.if(c, Bk.Term.App{q, f, x}, l, v), r)):
  match c q:
    case True{} Bk.Quan.Q0{}:
      +a = uses.of2(f, l, v)
      Equal.sym(Nat, Nat.add(Nat.add(a, 0n), r), Nat.add(a, r), K.add.assoc(a, 0n, r))
    case True{} Bk.Quan.Q1{}:
      +a = uses.of2(f, l, v)
      +b = uses.of2(x, l, v)
      Equal.sym(Nat, Nat.add(Nat.add(a, b), r), Nat.add(a, Nat.add(b, r)), K.add.assoc(a, b, r))
    case True{} Bk.Quan.Q2{}:
      +a = uses.of2(f, l, v)
      +b = uses.of2(x, l, v)
      Equal.sym(Nat, Nat.add(Nat.add(a, b), r), Nat.add(a, Nat.add(b, r)), K.add.assoc(a, b, r))
    case False{} Bk.Quan.Q0{}:
      {==}
    case False{} Bk.Quan.Q1{}:
      {==}
    case False{} Bk.Quan.Q2{}:
      {==}

# T has the uses of a and b
def two_uses(c: Bool, -T: Bk.Term, +a: Bk.Term, +b: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(uses.of2(T, l, v), Nat.add(uses.of2(a, l, v), uses.of2(b, l, v)))) -> Eq(Nat.add(Uses.if(c, a, l, v), Nat.add(Uses.if(c, b, l, v), r)), Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      +x = uses.of2(a, l, v)
      +y = uses.of2(b, l, v)
      %Equal.sym(Nat, uses.of2(T, l, v), Nat.add(x, y), h) : Eq(Nat.add(x, Nat.add(y, r)), Nat.add(_, r))
      Equal.sym(Nat, Nat.add(Nat.add(x, y), r), Nat.add(x, Nat.add(y, r)), K.add.assoc(x, y, r))
    case False{}:
      {==}

def one_uses(c: Bool, -T: Bk.Term, -a: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(uses.of2(a, l, v), uses.of2(T, l, v))) -> Eq(Nat.add(Uses.if(c, a, l, v), r), Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      %h : {Nat.add(uses.of2(a, l, v), r) == Nat.add(_, r) : Nat}
      {==}
    case False{}:
      {==}

def none_uses(c: Bool, -T: Bk.Term, +l: Nat, +v: Nat, +r: Nat, h: Eq(0n, uses.of2(T, l, v))) -> Eq(r, Nat.add(Uses.if(c, T, l, v), r)):
  match c:
    case True{}:
      %h : {Nat.add(0n, r) == Nat.add(_, r) : Nat}
      {==}
    case False{}:
      {==}

# the parts have the uses of the term
def parts_uses(T: Bk.Term, +l: Nat, -g: Lv.Guard, +rest: Items, +v: Nat, h: K.Yes(Plain(T))) -> Eq(Cnt(Parts(T, l, g, rest), v), Nat.add(Uses(T, l, v), Cnt(rest, v))):
  match T:
    case Bk.Term.Var{_}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(T, l, v), Cnt(rest, v))), h)
    case Bk.Term.Let{_, _, _}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(T, l, v), Cnt(rest, v))), h)
    case Bk.Term.Lam{_, _}:
      K.ff(Eq(Cnt(rest, v), Nat.add(Uses(T, l, v), Cnt(rest, v))), h)
    case Bk.Term.Ann{+x, +A}:
      one_uses(Nat.is_lt(v, l), T, x, l, v, Cnt(rest, v), {==})
    case Bk.Term.App{+q, +f, +x}:
      %Equal.sym(Nat, Cnt(Live.if(Ev.Quan.live(q), l, g, x, rest), v), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v, l), x, l, v), Cnt(rest, v)), live_uses(Ev.Quan.live(q), l, g, x, rest, v)) : Eq(Nat.add(Uses(f, l, v), _), Nat.add(Uses(T, l, v), Cnt(rest, v)))
      app_uses(Nat.is_lt(v, l), q, f, x, l, v, Cnt(rest, v))
    case Bk.Term.Tup{+q, +a, +b}:
      %Equal.sym(Nat, Cnt(Live.if(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}), v), Nat.add(Opt(Ev.Quan.live(q), Nat.is_lt(v, l), a, l, v), Nat.add(Uses(b, l, v), Cnt(rest, v))), live_uses(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}, v)) : Eq(_, Nat.add(Uses(T, l, v), Cnt(rest, v)))
      {\{True: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: (+x2 = uses.of2(a, l, v); +y = uses.of2(b, l, v); Equal.sym(Nat, Nat.add(Nat.add(x2, y), Cnt(rest, v)), Nat.add(x2, Nat.add(y, Cnt(rest, v))), K.add.assoc(x2, y, Cnt(rest, v)))); \{Bk.Quan.Q2: (+x2 = uses.of2(a, l, v); +y = uses.of2(b, l, v); Equal.sym(Nat, Nat.add(Nat.add(x2, y), Cnt(rest, v)), Nat.add(x2, Nat.add(y, Cnt(rest, v))), K.add.assoc(x2, y, Cnt(rest, v)))); \{}}}}; \{False: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{}}} : @c2: Bool -> @q2: Bk.Quan -> Eq(Nat.add(Opt(Ev.Quan.live(q2), c2, a, l, v), Nat.add(Uses.if(c2, b, l, v), Cnt(rest, v))), Nat.add(Uses.if(c2, Bk.Term.Tup{q2, a, b}, l, v), Cnt(rest, v)))}(Nat.is_lt(v, l), q)
    case Bk.Term.Prj{+x}:
      one_uses(Nat.is_lt(v, l), T, x, l, v, Cnt(rest, v), {==})
    case Bk.Term.Mat{+k, +x, +m}:
      two_uses(Nat.is_lt(v, l), T, x, m, l, v, Cnt(rest, v), {==})
    case Bk.Term.Rwt{+e, +Q, +f}:
      two_uses(Nat.is_lt(v, l), T, e, f, l, v, Cnt(rest, v), {==})
    case Bk.Term.Min{+a, +b}:
      two_uses(Nat.is_lt(v, l), T, a, b, l, v, Cnt(rest, v), {==})
    case Bk.Term.Ref{+k}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Typ{+q}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.All{+q, +A, +B}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Sig{+q, +A, +B}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Enu{+ks}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Lab{+k}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Efq{}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Eql{+a, +b, +A}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})
    case Bk.Term.Rfl{}:
      none_uses(Nat.is_lt(v, l), T, l, v, Cnt(rest, v), {==})

# a run of successors has the uses of its end
def sucs_uses(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +i: Nat) -> Eq(Lv.Term.uses(Mg.Sucs(n, s, u, X), i), Lv.Term.uses(X, i)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Lv.Term.uses(Mg.Sucs(p, s, u, X), i), Lv.Term.uses(X, i), sucs_uses(p, s, u, X, i)) : Eq(Nat.add(_, 0n), Lv.Term.uses(X, i))
      K.add.zero(Lv.Term.uses(X, i))

# Levels
# ------



# no item of a list under at most l binders uses the variable of the level v from l on
def none_if(-T: Bk.Term, -l: Nat, -v: Nat, -r: Nat, b: Bool, h: K.No(b), e: Eq(r, 0n)) -> Eq(Nat.add(Uses.if(b, T, l, v), r), 0n):
  match b:
    case True{}:
      K.ft(Eq(Nat.add(Uses.if(b, T, l, v), r), 0n), h)
    case False{}:
      e

# l2 <= l <= v
def lt_no(l2: Nat, l: Nat, v: Nat, h: K.Yes(Nat.is_le(l2, l)), g: K.Yes(Nat.is_le(l, v))) -> K.No(Nat.is_lt(v, l2)):
  match l2 l v:
    case 0n l 0n:
      {==}
    case 0n l 1n+_:
      {==}
    case 1n+a 0n v:
      K.ff(K.No(Nat.is_lt(v, 1n+a)), h)
    case 1n+a 1n+b 0n:
      K.ff(K.No(True{}), g)
    case 1n+a 1n+b 1n+c:
      lt_no(a, b, c, h, g)

def cnt_none(its: Items, +l: Nat, +v: Nat, +h: K.Yes(Its.le(its, l)), +g: K.Yes(Nat.is_le(l, v))) -> Eq(Cnt(its, v), 0n):
  match its:
    case Nil{}:
      {==}
    case Con{It.tree{+l2, _, _, +t}, +rest}:
      none_if(t, l2, v, Cnt(rest, v), Nat.is_lt(v, l2), lt_no(l2, l, v, K.and.l(Nat.is_le(l2, l), Its.le(rest, l), h), g), cnt_none(rest, l, v, K.and.r(Nat.is_le(l2, l), Its.le(rest, l), h), g))
    case Con{It.term{+l2, _, _, +t}, +rest}:
      none_if(t, l2, v, Cnt(rest, v), Nat.is_lt(v, l2), lt_no(l2, l, v, K.and.l(Nat.is_le(l2, l), Its.le(rest, l), h), g), cnt_none(rest, l, v, K.and.r(Nat.is_le(l2, l), Its.le(rest, l), h), g))

# a level that is not l is below 1 + l when it is below l
def lt_up(v: Nat, l: Nat, h: K.No(Nat.is_eq(l, v))) -> {Nat.is_lt(v, 1n+l) == Nat.is_lt(v, l) : Bool}:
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

def sub_up(v: Nat, l: Nat, h: K.Yes(Nat.is_lt(v, l))) -> Eq(Nat.sub(l, v), 1n+Nat.sub(l, 1n+v)):
  match v l:
    case 0n 0n:
      K.ff(Eq(0n, 1n), h)
    case 0n 1n++l:
      %Equal.sym(Nat, Nat.sub(l, 0n), l, K.sub.zero(l)) : {1n+l == 1n+_ : Nat}
      {==}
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

# What a use says
# ---------------

def At(+us: Ar.Tree<U32>, +v: Nat) -> U32:
  P.At(U32, us, U.U(v))

def al_zero(q: Bk.Quan) -> K.Yes(Lv.Quan.allows(q, 0n)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

# a use of the variable of the index i under 1 + v + i binders is one of the level v alone
def var_ne(v: Nat, v2: Nat, +i: Nat, h: K.No(Nat.is_eq(v, v2)), g: K.Yes(Nat.is_lt(v2, 1n+Nat.add(v, i)))) -> K.No(Nat.is_eq(Nat.sub(Nat.add(v, i), v2), i)):
  match v v2:
    case 0n 0n:
      K.ft(K.No(Nat.is_eq(Nat.sub(i, 0n), i)), h)
    case 0n 1n++b:
      match i:
        case 0n:
          K.lt.zero(K.No(Nat.is_eq(Nat.sub(0n, 1n+b), 0n)), b, g)
        case 1n++i2:
          +c = b
          K.lt.ne(Nat.sub(i2, c), 1n+i2, K.le.lt(Nat.sub(i2, c), 1n+i2, A1.sub.le(i2, c)))
    case 1n++a 0n:
      %K.lt.ne(i, 1n+Nat.add(a, i), K.le.lt(i, 1n+Nat.add(a, i), (%K.add.comm(i, a) : K.Yes(Nat.is_le(i, _)); K.le.add(i, a) : K.Yes(Nat.is_le(i, Nat.add(a, i)))))) : {Nat.is_eq(1n+Nat.add(a, i), i) == _ : Bool}
      Q.neq.sym(1n+Nat.add(a, i), i)
    case 1n+a 1n+b:
      var_ne(a, b, i, h, g)

def spent_same(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, +n: Nat, p: Spent<us, v, us2>, h: K.Yes(Al(At(us2, v), n))) -> K.Yes(Al(At(us, v), 1n+n)):
  match p:
    case Spent.last{ex, e2}:
      %Equal.sym(U32, P.At(U32, us, U.U(v)), 1, ex) : K.Yes(Al(_, 1n+n))
      By.nat(n, n2 => @h2: K.Yes(Al(0, n2)) -> K.Yes(Al(1, 1n+n2)), h2 => {==}, p2 => h2 => K.ff(K.Yes(Al(1, 1n+1n+p2)), h2))((%P.with_same(U32, u, U.U(v), 0) : K.Yes(Al(_, n)); %Equal.sym(Ar.Tree<U32>, u, us, e) : K.Yes(Al(At(P.With(U32, _, U.U(v), 0), v), n)); %e2 : K.Yes(Al(At(_, v), n)); h : K.Yes(Al(0, n))))
    case Spent.many{k, ex, _}:
      %Equal.sym(Nat, U32.to_nat(P.At(U32, us, U.U(v))), 1n+1n+k, ex) : K.Yes(Lv.Quan.allows(Mg.Quan.up(_), 1n+n))
      {==}

def spent_other(+d: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d, u), +v: Nat, +v2: Nat, hv: K.Yes(Nat.is_lt(v, P.Pow(d))), hv2: K.Yes(Nat.is_lt(v2, P.Pow(d))), ne: K.No(Nat.is_eq(v, v2)), p: Spent<us, v, us2>) -> {At(us2, v2) == At(us, v2) : U32}:
  match p:
    case Spent.last{_, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, P.With(U32, us, U.U(v), 0), e2) : {At(_, v2) == At(us, v2) : U32}
      %e : {At(P.With(U32, _, U.U(v), 0), v2) == At(_, v2) : U32}
      P.with_other(U32, d, u, v, v2, 0, fu, hd, hv, hv2, ne)
    case Spent.many{_, _, e2}:
      %e2 : {At(us2, v2) == At(_, v2) : U32}
      {==}

# the array after a use, from the one before: it has the same size
def spent_u(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, +v: Nat, p: Spent<us, v, us2>) -> Ar.Tree<U32>:
  match p:
    case Spent.last{_, _}:
      P.With(U32, u, U.U(v), 0)
    case Spent.many{_, _, _}:
      u

def spent_e(-us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, p: Spent<us, v, us2>) -> {spent_u(us, us2, u, v, p) == us2 : Ar.Tree<U32>}:
  match p:
    case Spent.last{_, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, P.With(U32, us, U.U(v), 0), e2) : {P.With(U32, u, U.U(v), 0) == _ : Ar.Tree<U32>}
      Equal.cong(Ar.Tree<U32>, Ar.Tree<U32>, x => P.With(U32, x, U.U(v), 0), u, us, e)
    case Spent.many{_, _, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, us, e2) : {u == _ : Ar.Tree<U32>}
      e

def spent_fu(+d: Nat, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, fu: P.Full(U32, d, u), +v: Nat, p: Spent<us, v, us2>) -> P.Full(U32, d, spent_u(us, us2, u, v, p)):
  match p:
    case Spent.last{_, _}:
      P.with_full(U32, d, u, U.U(v), 0, fu)
    case Spent.many{_, _, _}:
      fu

def taken_u(-q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, +v: Nat, p: Taken<q, us, v, us2>) -> Ar.Tree<U32>:
  match p:
    case Taken.dead{_, _}:
      u
    case Taken.live{_, p}:
      spent_u(us, us2, u, v, p)

def taken_e(-q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +v: Nat, p: Taken<q, us, v, us2>) -> {taken_u(q, us, us2, u, v, p) == us2 : Ar.Tree<U32>}:
  match p:
    case Taken.dead{_, e2}:
      %Equal.sym(Ar.Tree<U32>, us2, us, e2) : {u == _ : Ar.Tree<U32>}
      e
    case Taken.live{_, p}:
      spent_e(us, us2, u, e, v, p)

def taken_fu(+d: Nat, -q: Bk.Quan, -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, fu: P.Full(U32, d, u), +v: Nat, p: Taken<q, us, v, us2>) -> P.Full(U32, d, taken_u(q, us, us2, u, v, p)):
  match p:
    case Taken.dead{_, _}:
      fu
    case Taken.live{_, p}:
      spent_fu(d, us, us2, u, fu, v, p)

def use_al(b: Bool, +d: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, -us2: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d, u), +v: Nat, +v2: Nat, +i: Nat, +n: Nat,
  hv: K.Yes(Nat.is_lt(v, P.Pow(d))), hv2: K.Yes(Nat.is_lt(v2, P.Pow(d))), eb: {Nat.is_eq(v, v2) == b : Bool}, p: Spent<us, v, us2>, h: K.Yes(Al(At(us2, v2), n))
) -> K.Yes(Al(At(us, v2), Nat.add(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), n))):
  match b:
    case True{}:
      +ev = K.eq.nat(v, v2, eb)
      %ev : K.Yes(Al(At(us, _), Nat.add(Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), _), n)))
      %Equal.sym(Nat, Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v), 1n, (%Equal.sym(Bool, Nat.is_lt(v, 1n+Nat.add(v, i)), True{}, K.le.lt(v, 1n+Nat.add(v, i), K.le.add(v, i))) : Eq(Uses.if(_, Bk.Term.Var{i}, 1n+Nat.add(v, i), v), 1n); %Equal.sym(Nat, Nat.sub(Nat.add(v, i), v), i, K.sub.add(v, i)) : Eq(Lv.Term.uses.var(Nat.is_eq(_, i)), 1n); Equal.cong(Bool, Nat, x => Lv.Term.uses.var(x), Nat.is_eq(i, i), True{}, K.eq.refl(i)))) : K.Yes(Al(At(us, v), Nat.add(_, n)))
      spent_same(us, us2, u, e, v, n, p, (%Equal.sym(Nat, v, v2, ev) : K.Yes(Al(At(us2, _), n)); h : K.Yes(Al(At(us2, v), n))))
    case False{}:
      +ne = eb
      %Equal.sym(Nat, Uses(Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), 0n, By.bool.of(Nat.is_lt(v2, 1n+Nat.add(v, i)), b => Eq(Uses.if(b, Bk.Term.Var{i}, 1n+Nat.add(v, i), v2), 0n), g => Equal.cong(Bool, Nat, x => Lv.Term.uses.var(x), Nat.is_eq(Nat.sub(Nat.add(v, i), v2), i), False{}, var_ne(v, v2, i, ne, g)), g => {==})) : K.Yes(Al(At(us, v2), Nat.add(_, n)))
      %spent_other(d, hd, us, us2, u, e, fu, v, v2, hv, hv2, ne, p) : K.Yes(Al(_, n))
      h

# before a binder at the level l
def bind_al(b: Bool, +d: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -us: Ar.Tree<U32>, +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, fu: P.Full(U32, d, u), +l: Nat, +q: U32, +f: Bk.Term, +rest: Items, +v: Nat,
  hl: K.Yes(Nat.is_lt(l, P.Pow(d))), hv: K.Yes(Nat.is_lt(v, P.Pow(d))), le: K.Yes(Its.le(rest, l)), eb: {Nat.is_eq(l, v) == b : Bool},
  h: K.Yes(Al(At(P.With(U32, us, U.U(l), q), v), Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))))
) -> K.Yes(Al(At(us, v), Nat.add(Under(Nat.is_lt(v, l), f, l, v), Cnt(rest, v)))):
  match b:
    case True{}:
      %K.eq.nat(l, v, eb) : K.Yes(Al(At(us, _), Nat.add(Under(Nat.is_lt(_, l), f, l, _), Cnt(rest, _))))
      %Equal.sym(Bool, Nat.is_lt(l, l), False{}, lt_no(l, l, l, K.le.refl(l), K.le.refl(l))) : K.Yes(Al(At(us, l), Nat.add(Under(_, f, l, l), Cnt(rest, l))))
      %Equal.sym(Nat, Cnt(rest, l), 0n, cnt_none(rest, l, l, le, K.le.refl(l))) : K.Yes(Al(At(us, l), _))
      %e : K.Yes(Al(At(_, l), 0n))
      al_zero(Mg.Quan.up(U32.to_nat(At(u, l))))
    case False{}:
      -t1 = Nat.add(Uses(f, 1n+l, v), Cnt(rest, v))
      +ne = eb
      %{(%Equal.sym(Bool, Nat.is_lt(v, 1n+l), Nat.is_lt(v, l), lt_up(v, l, ne)) : Eq(Uses.if(_, f, 1n+l, v), Under(Nat.is_lt(v, l), f, l, v)); By.bool.of(Nat.is_lt(v, l), b2 => Eq(Uses.if(b2, f, 1n+l, v), Under(b2, f, l, v)), h2 => (%sub_up(v, l, h2) : {Lv.Term.uses(f, Nat.sub(l, v)) == Lv.Term.uses(f, _) : Nat}; {==}), h2 => {==})) : Eq(Uses(f, 1n+l, v), Under(Nat.is_lt(v, l), f, l, v))} : K.Yes(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      (%e : K.Yes(Al(At(_, v), t1));
       %P.with_other(U32, d, u, l, v, q, fu, hd, hl, hv, ne) : K.Yes(Al(_, t1));
       %Equal.sym(Ar.Tree<U32>, u, us, e) : K.Yes(Al(At(P.With(U32, _, U.U(l), q), v), t1));
       h
       : K.Yes(Al(At(us, v), t1)))

def lam_uses(b: Bool, -q: Bk.Quan, +f: Bk.Term, +l: Nat, +v: Nat) -> Eq(Under(b, f, l, v), Uses.if(b, Bk.Term.Lam{q, f}, l, v)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def live_le(b: Bool, +l: Nat, -g: Lv.Guard, -x: Bk.Term, -rest: Items, h: K.Yes(Its.le(rest, l))) -> K.Yes(Its.le(Live.if(b, l, g, x, rest), l)):
  match b:
    case True{}:
      K.and.i(Nat.is_le(l, l), Its.le(rest, l), K.le.refl(l), h)
    case False{}:
      h

def with_eq(-us: Ar.Tree<U32>, -u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, -l: Nat, -q: U32) -> {P.With(U32, u, U.U(l), q) == P.With(U32, us, U.U(l), q) : Ar.Tree<U32>}:
  Equal.cong(Ar.Tree<U32>, Ar.Tree<U32>, x => P.With(U32, x, U.U(l), q), u, us, e)

# each variable has no more uses in the items than its quantity allows
def allowed(-d: Nat, -us: Ar.Tree<U32>, -its: Items, t: Trace<d, us, its>, +d1: Nat, +ed: {d1 == d : Nat}, +hd: K.Yes(N.fits(32n, P.Pow(d1))), +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d1, u), +v: Nat, +hv: K.Yes(Nat.is_lt(v, P.Pow(d1)))) -> K.Yes(Al(At(us, v), Cnt(its, v))):
  match t:
    case Tr.nil{e2}:
      %Equal.sym(Items, its, Nil{}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %e : K.Yes(Al(At(_, v), 0n))
      al_zero(Mg.Quan.up(U32.to_nat(At(u, v))))
    case Tr.var{+l, g, +top, +i, +w, +rest, +us2, e2, el, hw, +p, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Var{i}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %Equal.sym(Nat, l, 1n+Nat.add(w, i), el) : K.Yes(Al(At(us, v), Nat.add(Uses(Bk.Term.Var{i}, _, v), Cnt(rest, v))))
      use_al(Nat.is_eq(w, v), d1, hd, us, us2, u, e, fu, w, v, i, Cnt(rest, v), (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(w, P.Pow(_))); hw : K.Yes(Nat.is_lt(w, P.Pow(d1)))), hv, {==}, p, allowed(d, us2, rest, t, d1, ed, hd, spent_u(us, us2, u, w, p), spent_e(us, us2, u, e, w, p), spent_fu(d1, us, us2, u, fu, w, p), v, hv))
    case Tr.part{+l, g, +top, +T, +rest, e2, hp, _, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, T}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %parts_uses(T, l, g, rest, v, hp) : K.Yes(Al(At(us, v), _))
      allowed(d, us, Parts(T, l, g, rest), t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.suc{+l, g, +top, +n, s, y, +X, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Mg.Sucs(1n+n, s, y, X)}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %one_uses(Nat.is_lt(v, l), Mg.Sucs(1n+n, s, y, X), X, l, v, Cnt(rest, v), Equal.sym(Nat, Lv.Term.uses(Mg.Sucs(1n+n, s, y, X), Nat.sub(l, 1n+v)), uses.of2(X, l, v), sucs_uses(1n+n, s, y, X, Nat.sub(l, 1n+v)))) : K.Yes(Al(At(us, v), _))
      allowed(d, us, Con{It.term{l, g, True{}, X}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.lam{+l, g, +top, +q, +f, +rest, e2, hl, le, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %lam_uses(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q)), f, l, v) : K.Yes(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, rest, v, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))), hv, le, {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.let{+l, g, +top, +q, +x, +f, +rest, e2, hl, le, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      +lq = Mg.live.up(q)
      %{\{True: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: (+a = Lv.Term.uses(f, 1n+Nat.sub(l, 1n+v)); +b2 = uses.of2(x, l, v); (%Equal.sym(Nat, Nat.add(Nat.add(b2, a), Cnt(rest, v)), Nat.add(b2, Nat.add(a, Cnt(rest, v))), K.add.assoc(b2, a, Cnt(rest, v))) : {Nat.add(a, Nat.add(b2, Cnt(rest, v))) == _ : Nat}; K.add.swap(b2, a, Cnt(rest, v)))); \{Bk.Quan.Q2: (+a = Lv.Term.uses(f, 1n+Nat.sub(l, 1n+v)); +b2 = uses.of2(x, l, v); (%Equal.sym(Nat, Nat.add(Nat.add(b2, a), Cnt(rest, v)), Nat.add(b2, Nat.add(a, Cnt(rest, v))), K.add.assoc(b2, a, Cnt(rest, v))) : {Nat.add(a, Nat.add(b2, Cnt(rest, v))) == _ : Nat}; K.add.swap(b2, a, Cnt(rest, v)))); \{}}}}; \{False: \{Bk.Quan.Q0: {==}; \{Bk.Quan.Q1: {==}; \{Bk.Quan.Q2: {==}; \{}}}}; \{}}} : @b3: Bool -> @q2: Bk.Quan -> Eq(Nat.add(Under(b3, f, l, v), Nat.add(Opt(Ev.Quan.live(q2), b3, x, l, v), Cnt(rest, v))), Nat.add(Uses.if(b3, Bk.Term.Let{q2, x, f}, l, v), Cnt(rest, v)))}(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q))) : K.Yes(Al(At(us, v), _))
      %live_uses(lq, l, g, x, rest, v) : K.Yes(Al(At(us, v), Nat.add(Under(Nat.is_lt(v, l), f, l, v), _)))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, Live.if(lq, l, g, x, rest), v, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))), hv, live_le(Mg.live.up(q), l, g, x, rest, le), {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, Lv.Guard.bind(g, None{}), True{}, f}, Live.if(lq, l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.leaf{+l, g, ps, +T, +rest, e2, _, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, T}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      allowed(d, us, Con{It.term{l, g, True{}, T}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.efq{+l, g, ps, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %none_uses(Nat.is_lt(v, l), Bk.Term.Efq{}, l, v, Cnt(rest, v), {==}) : K.Yes(Al(At(us, v), _))
      allowed(d, us, rest, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.tlam{+l, g, ps, +q, +f, n, +rest, e2, _, hl, le, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %lam_uses(Nat.is_lt(v, l), Mg.Quan.up(U32.to_nat(q)), f, l, v) : K.Yes(Al(At(us, v), Nat.add(_, Cnt(rest, v))))
      bind_al(Nat.is_eq(l, v), d1, hd, us, u, e, fu, l, q, f, rest, v, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))), hv, le, {==},
        allowed(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n)), Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), v, hv))
    case Tr.tprj{+l, g, ps, +h, n, +rest, e2, _, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %one_uses(Nat.is_lt(v, l), Bk.Term.Prj{h}, h, l, v, Cnt(rest, v), {==}) : K.Yes(Al(At(us, v), _))
      allowed(d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.tmat{+l, g, ps, k, +h, +m, n, +rest, e2, _, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %two_uses(Nat.is_lt(v, l), Bk.Term.Mat{k, h, m}, h, m, l, v, Cnt(rest, v), {==}) : K.Yes(Al(At(us, v), _))
      allowed(d, us, Con{It.tree{l, Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k), Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}, t, d1, ed, hd, u, e, fu, v, hv)
    case Tr.node{+l, g, ps, +q, +f, +i, +w, +rest, +us2, e2, _, +el, hw, +p, t}:
      -t4: Item = It.tree{l, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}, f}
      +t3: Bk.Term = Bk.Term.Var{i}
      +t2 = Ev.Quan.live(q)
      -t1 = Nat.is_lt(v, 1n+Nat.add(w, i))
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Te.App.Var(q, f, i)}, rest}, e2) : K.Yes(Al(At(us, v), Cnt(_, v)))
      %app_uses(Nat.is_lt(v, l), q, f, t3, l, v, Cnt(rest, v)) : K.Yes(Al(At(us, v), _))
      +o = Opt(t2, Nat.is_lt(v, l), t3, l, v)
      %K.add.swap(Uses(f, l, v), o, Cnt(rest, v)) : K.Yes(Al(At(us, v), _))
      +n = Nat.add(Uses(f, l, v), Cnt(rest, v))
      (%Equal.sym(Nat, l, 1n+Nat.add(w, i), el) : K.Yes(Al(At(us, v), Nat.add(Opt(t2, Nat.is_lt(v, _), t3, _, v), n)));
       {\{Taken.dead: hq => e22 => (%Equal.sym(Bool, t2, False{}, hq) : K.Yes(Al(At(us, v), Nat.add(Opt(_, t1, t3, 1n+Nat.add(w, i), v), n))); %e22 : K.Yes(Al(At(_, v), n)); allowed(d, us2, Con{t4, rest}, t, d1, ed, hd, taken_u(q, us, us2, u, w, p), taken_e(q, us, us2, u, e, w, p), taken_fu(d1, q, us, us2, u, fu, w, p), v, hv)); \{Taken.live: hq => p2 => (%Equal.sym(Bool, t2, True{}, hq) : K.Yes(Al(At(us, v), Nat.add(Opt(_, t1, t3, 1n+Nat.add(w, i), v), n))); use_al(Nat.is_eq(w, v), d1, hd, us, us2, u, e, fu, w, v, i, n, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(w, P.Pow(_))); hw : K.Yes(Nat.is_lt(w, P.Pow(d1)))), hv, {==}, p2, allowed(d, us2, Con{t4, rest}, t, d1, ed, hd, taken_u(q, us, us2, u, w, p), taken_e(q, us, us2, u, e, w, p), taken_fu(d1, q, us, us2, u, fu, w, p), v, hv))); \{}}} : @p3: Taken<q, us, w, us2> -> K.Yes(Al(At(us, v), Nat.add(Opt(t2, t1, t3, 1n+Nat.add(w, i), v), n)))}(p)
       : K.Yes(Al(At(us, v), Nat.add(o, n))))

# Each item is live
# -----------------

def ItemLive(it: Item) -> Data:
  match it:
    case It.tree{_, g, ps, t}:
      K.Yes(Lv.Term.tree(t, g, ps))
    case It.term{_, g, top, t}:
      K.Yes(Lv.Term.live(t, g, top))

def AllLive(its: Items) -> Data:
  match its:
    case Nil{}:
      Unit
    case Con{it, rest}:
      Ar.Both<ItemLive(it), AllLive(rest)>

def fst(-A: Data, -B: Data, h: Ar.Both<A, B>) -> A:
  match h:
    case Ar.Both{a, _}:
      a

def snd(-A: Data, -B: Data, h: Ar.Both<A, B>) -> B:
  match h:
    case Ar.Both{_, b}:
      b

# the live parts of a pair
def two_live(-a: Bool, -b: Bool, -R: Data, +h: Ar.Both<K.Yes(a), Ar.Both<K.Yes(b), R>>) -> Ar.Both<K.Yes(Bool.and(a, b)), R>:
  Ar.Both{K.and.i(a, b, fst(K.Yes(a), Ar.Both<K.Yes(b), R>, h), fst(K.Yes(b), R, snd(K.Yes(a), Ar.Both<K.Yes(b), R>, h))), snd(K.Yes(b), R, snd(K.Yes(a), Ar.Both<K.Yes(b), R>, h))}

# x is live, when live says that it is there
def Needed(-live: Bool, -x: Bk.Term, -g: Lv.Guard) -> Data:
  K.Yes(Lv.Bool.or_else(Bool.not(live), u => Lv.Term.live(x, g, True{})))

def needed(live: Bool, -l: Nat, -g: Lv.Guard, -x: Bk.Term, -rest: Items, h: AllLive(Live.if(live, l, g, x, rest))) -> Ar.Both<Needed(live, x, g), AllLive(rest)>:
  match live:
    case True{}:
      h
    case False{}:
      Ar.Both{{==}, h}

def app_go(-C: Bool, -F: Bool, -N: Bool, -R: Data, -R2: Data, hc: K.Yes(C), +h: Ar.Both<K.Yes(F), R2>, +g: Ar.Both<K.Yes(N), R>) -> Ar.Both<K.Yes(Bool.and(Bool.and(C, F), N)), R>:
  Ar.Both{K.and.i(Bool.and(C, F), N, K.and.i(C, F, hc, fst(K.Yes(F), R2, h)), fst(K.Yes(N), R, g)), snd(K.Yes(N), R, g)}

# the live parts of a term make it live
def parts_live(T: Bk.Term, top: Bool, -l: Nat, -g: Lv.Guard, -rest: Items, hp: K.Yes(Plain(T)), hc: Calls(top, T, g), +h: AllLive(Parts(T, l, g, rest))) -> Ar.Both<K.Yes(Lv.Term.live(T, g, top)), AllLive(rest)>:
  match T:
    case Bk.Term.Var{_}:
      Ar.Both{{==}, h}
    case Bk.Term.Let{_, _, _}:
      K.ff(Ar.Both<K.Yes(Lv.Term.live(T, g, top)), AllLive(rest)>, hp)
    case Bk.Term.Lam{_, _}:
      K.ff(Ar.Both<K.Yes(Lv.Term.live(T, g, top)), AllLive(rest)>, hp)
    case Bk.Term.App{+q, +f, +x}:
      -t1 = AllLive(Live.if(Ev.Quan.live(q), l, g, x, rest))
      app_go(Lv.Bool.or_else(Bool.not(top), u3 => Lv.Term.called(g, Bk.Term.App{q, f, x})), Lv.Term.live(f, g, False{}), Lv.Bool.or_else(Bool.not(Ev.Quan.live(q)), u3 => Lv.Term.live(x, g, True{})), AllLive(rest), t1, By.bool(top, top22 => @hc22: Calls(top22, Bk.Term.App{q, f, x}, g) -> K.Yes(Lv.Bool.or_else(Bool.not(top22), u22 => Lv.Term.called(g, Bk.Term.App{q, f, x}))), hc22 => hc22, hc22 => {==})(hc), h, needed(Ev.Quan.live(q), l, g, x, rest, snd(K.Yes(Lv.Term.live(f, g, False{})), t1, h)))
    case Bk.Term.Ref{+k}:
      Ar.Both{By.bool(top, top2 => @hc2: Calls(top2, Bk.Term.Ref{k}, g) -> K.Yes(Lv.Bool.or_else(Bool.not(top2), u2 => Lv.Term.called(g, Bk.Term.Ref{k}))), hc2 => hc2, hc2 => {==})(hc), h}
    case Bk.Term.Tup{+q, +a, +b}:
      two_live(Te2.or_else.live(q, a, g), Lv.Term.live(b, g, True{}), AllLive(rest), needed(Ev.Quan.live(q), l, g, a, Con{It.term{l, g, True{}, b}, rest}, h))
    case Bk.Term.Mat{_, +x, +m}:
      two_live(Lv.Term.live(x, g, True{}), Lv.Term.live(m, g, True{}), AllLive(rest), h)
    case Bk.Term.Rwt{+e, +Q, +f}:
      two_live(Lv.Term.live(e, g, True{}), Lv.Term.live(f, g, True{}), AllLive(rest), h)
    case Bk.Term.Min{+a, +b}:
      two_live(Lv.Term.live(a, g, True{}), Lv.Term.live(b, g, True{}), AllLive(rest), h)
    case Bk.Term.Ann{_, _}:
      h
    case Bk.Term.Typ{_}:
      Ar.Both{{==}, h}
    case Bk.Term.All{_, _, _}:
      Ar.Both{{==}, h}
    case Bk.Term.Sig{_, _, _}:
      Ar.Both{{==}, h}
    case Bk.Term.Prj{_}:
      h
    case Bk.Term.Enu{_}:
      Ar.Both{{==}, h}
    case Bk.Term.Lab{_}:
      Ar.Both{{==}, h}
    case Bk.Term.Efq{}:
      Ar.Both{{==}, h}
    case Bk.Term.Eql{_, _, _}:
      Ar.Both{{==}, h}
    case Bk.Term.Rfl{}:
      Ar.Both{{==}, h}

def sucs_live(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -g: Lv.Guard, h: K.Yes(Lv.Term.live(X, g, True{}))) -> K.Yes(Lv.Term.live(Mg.Sucs(n, s, u, X), g, True{})):
  match n:
    case 0n:
      h
    case 1n++p:
      K.and.i(Lv.Term.live(Mg.Sucs(p, s, u, X), g, True{}), True{}, sucs_live(p, s, u, X, g, h), {==})

def leaf_live(T: Bk.Term, -g: Lv.Guard, -ps: List<&2, Maybe<&2, Lv.Piece>>, h: K.Yes(Leafy(T))) -> {Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}:
  match T:
    case Bk.Term.App{+q, +f, Bk.Term.Var{+i}}:
      -t2 = Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps})
      -t1 = Lv.Term.live(Te.App.Var(q, f, i), g, True{})
      By.bool(Te.takes.head(f), b => @h2: K.Yes(Bool.not(b)) -> {Lv.Term.tree.app(b, u => t2, u => t1) == t1 : Bool}, h2 => K.ff({t2 == t1 : Bool}, h2), h2 => {==})(h)
    case Bk.Term.Lam{_, _}:
      K.ff({Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}, h)
    case Bk.Term.Prj{_}:
      K.ff({Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}, h)
    case Bk.Term.Mat{_, _, _}:
      K.ff({Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}, h)
    case Bk.Term.App{_, _, Bk.Term.Ref{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Ann{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Let{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Typ{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Min{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.All{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lam{_, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.App{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Sig{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Tup{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Prj{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Enu{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Lab{_}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Mat{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Efq{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Eql{_, _, _}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rfl{}}:
      {==}
    case Bk.Term.App{_, _, Bk.Term.Rwt{_, _, _}}:
      {==}
    case Bk.Term.Efq{}:
      K.ff({Lv.Term.tree(T, g, ps) == Lv.Term.live(T, g, True{}) : Bool}, h)
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, _, _}:
      {==}

# the uses of the variable of a binder are allowed
def binds(+d: Nat, -us: Ar.Tree<U32>, +u: Ar.Tree<U32>, e: {u == us : Ar.Tree<U32>}, +l: Nat, +q: U32, +f: Bk.Term, +rest: Items, le: K.Yes(Its.le(rest, l)),
  h: K.Yes(Al(At(P.With(U32, us, U.U(l), q), l), Nat.add(Uses(f, 1n+l, l), Cnt(rest, l))))
) -> K.Yes(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n))):
  -t1 = At(P.With(U32, us, U.U(l), q), l)
  %P.with_same(U32, u, U.U(l), q) : K.Yes(Al(_, Lv.Term.uses(f, 0n)))
  %Equal.sym(Ar.Tree<U32>, u, us, e) : K.Yes(Al(At(P.With(U32, _, U.U(l), q), l), Lv.Term.uses(f, 0n)))
  %K.add.zero(Lv.Term.uses(f, 0n)) : K.Yes(Al(t1, _))
  %{(%Equal.sym(Bool, Nat.is_lt(l, 1n+l), True{}, A1.lt.next(l)) : Eq(Uses.if(_, f, 1n+l, l), Lv.Term.uses(f, 0n)); Equal.cong(Nat, Nat, x => Lv.Term.uses(f, x), Nat.sub(l, l), 0n, A1.sub.same(l))) : Eq(Uses(f, 1n+l, l), Lv.Term.uses(f, 0n))} : K.Yes(Al(t1, Nat.add(_, 0n)))
  %cnt_none(rest, l, l, le, K.le.refl(l)) : K.Yes(Al(t1, Nat.add(Uses(f, 1n+l, l), _)))
  h

def bind_live(-a: Bool, -b: Bool, -R: Data, ha: K.Yes(a), +h: Ar.Both<K.Yes(b), R>) -> Ar.Both<K.Yes(Bool.and(a, b)), R>:
  Ar.Both{K.and.i(a, b, ha, fst(K.Yes(b), R, h)), snd(K.Yes(b), R, h)}

def let_go(-a: Bool, -b: Bool, -n: Bool, -R: Data, ha: K.Yes(a), hb: K.Yes(b), +h: Ar.Both<K.Yes(n), R>) -> Ar.Both<K.Yes(Bool.and(Bool.and(a, n), b)), R>:
  Ar.Both{K.and.i(Bool.and(a, n), b, K.and.i(a, n, ha, fst(K.Yes(n), R, h)), hb), snd(K.Yes(n), R, h)}

def lives(-d: Nat, -us: Ar.Tree<U32>, -its: Items, t: Trace<d, us, its>, +d1: Nat, +ed: {d1 == d : Nat}, +hd: K.Yes(N.fits(32n, P.Pow(d1))), +u: Ar.Tree<U32>, +e: {u == us : Ar.Tree<U32>}, +fu: P.Full(U32, d1, u)) -> AllLive(its):
  match t:
    case Tr.nil{e2}:
      %Equal.sym(Items, its, Nil{}, e2) : AllLive(_)
      Unit{}
    case Tr.var{+l, g, +top, +i, +w, +rest, +us2, e2, _, _, +p, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Var{i}}, rest}, e2) : AllLive(_)
      Ar.Both{{==}, lives(d, us2, rest, t, d1, ed, hd, spent_u(us, us2, u, w, p), spent_e(us, us2, u, e, w, p), spent_fu(d1, us, us2, u, fu, w, p))}
    case Tr.part{+l, g, +top, +T, +rest, e2, hp, hc, t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, T}, rest}, e2) : AllLive(_)
      parts_live(T, top, l, g, rest, hp, hc, lives(d, us, Parts(T, l, g, rest), t, d1, ed, hd, u, e, fu))
    case Tr.suc{+l, g, +top, +n, s, y, +X, +rest, e2, +t}:
      %Equal.sym(Items, its, Con{It.term{l, g, top, Mg.Sucs(1n+n, s, y, X)}, rest}, e2) : AllLive(_)
      +h = lives(d, us, Con{It.term{l, g, True{}, X}, rest}, t, d1, ed, hd, u, e, fu)
      Ar.Both{sucs_live(1n+n, s, y, X, g, fst(K.Yes(Lv.Term.live(X, g, True{})), AllLive(rest), h)), snd(K.Yes(Lv.Term.live(X, g, True{})), AllLive(rest), h)}
    case Tr.lam{+l, g, +top, +q, +f, +rest, e2, hl, +le, +t}:
      -t1 = Lv.Guard.bind(g, None{})
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : AllLive(_)
      bind_live(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), Lv.Term.live(f, t1, True{}), AllLive(rest),
        binds(d1, us, u, e, l, q, f, rest, le, allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, t1, True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))))),
        lives(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, t1, True{}, f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu)))
    case Tr.let{+l, g, +top, +q, +x, +f, +rest, e2, hl, +le, +t}:
      -t4 = AllLive(Live.if(Mg.live.up(q), l, g, x, rest))
      -t3 = Lv.Guard.bind(g, None{})
      -t2 = Lv.Term.live(f, t3, True{})
      %Equal.sym(Items, its, Con{It.term{l, g, top, Bk.Term.Let{Mg.Quan.up(U32.to_nat(q)), x, f}}, rest}, e2) : AllLive(_)
      +h = lives(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, t3, True{}, f}, Live.if(Mg.live.up(q), l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu))
      let_go(Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n)), t2, Lv.Bool.or_else(Bool.not(Mg.live.up(q)), u2 => Lv.Term.live(x, g, True{})), AllLive(rest), binds(d1, us, u, e, l, q, f, Live.if(Mg.live.up(q), l, g, x, rest), live_le(Mg.live.up(q), l, g, x, rest, le), allowed(d, P.With(U32, us, U.U(l), q), Con{It.term{1n+l, t3, True{}, f}, Live.if(Mg.live.up(q), l, g, x, rest)}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))))), fst(K.Yes(t2), t4, h), needed(Mg.live.up(q), l, g, x, rest, snd(K.Yes(t2), t4, h)))
    case Tr.leaf{+l, g, ps, +T, +rest, e2, h, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, T}, rest}, e2) : AllLive(_)
      %Equal.sym(Bool, Lv.Term.tree(T, g, ps), Lv.Term.live(T, g, True{}), leaf_live(T, g, ps, h)) : Ar.Both<K.Yes(_), AllLive(rest)>
      lives(d, us, Con{It.term{l, g, True{}, T}, rest}, t, d1, ed, hd, u, e, fu)
    case Tr.efq{+l, g, ps, +rest, e2, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Efq{}}, rest}, e2) : AllLive(_)
      Ar.Both{{==}, lives(d, us, rest, t, d1, ed, hd, u, e, fu)}
    case Tr.tlam{+l, g, ps, +q, +f, n, +rest, e2, en, hl, +le, +t}:
      -t6 = Lv.Quan.allows(Mg.Quan.up(U32.to_nat(q)), Lv.Term.uses(f, 0n))
      -t5 = Lv.Guard.bind(Lv.Next.guard(n), Lv.Next.tag(n))
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Lam{Mg.Quan.up(U32.to_nat(q)), f}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<K.Yes(Bool.and(t6, Lv.Term.tree(f, Lv.Guard.bind(Lv.Next.guard(_), Lv.Next.tag(_)), Lv.Next.rest(_)))), AllLive(rest)>
      bind_live(t6, Lv.Term.tree(f, t5, Lv.Next.rest(n)), AllLive(rest),
        binds(d1, us, u, e, l, q, f, rest, le, allowed(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, t5, Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu), l, (%Equal.sym(Nat, d1, d, ed) : K.Yes(Nat.is_lt(l, P.Pow(_))); hl : K.Yes(Nat.is_lt(l, P.Pow(d1)))))),
        lives(d, P.With(U32, us, U.U(l), q), Con{It.tree{1n+l, t5, Lv.Next.rest(n), f}, rest}, t, d1, ed, hd, P.With(U32, u, U.U(l), q), with_eq(us, u, e, l, q), P.with_full(U32, d1, u, U.U(l), q, fu)))
    case Tr.tprj{+l, g, ps, +h, n, +rest, e2, en, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Prj{h}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<K.Yes(Lv.Term.tree(h, Lv.Next.guard(_), Con{Lv.Piece.field(Lv.Next.tag(_), False{}), Con{Lv.Piece.field(Lv.Next.tag(_), True{}), Lv.Next.rest(_)}})), AllLive(rest)>
      lives(d, us, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Piece.field(Lv.Next.tag(n), False{}), Con{Lv.Piece.field(Lv.Next.tag(n), True{}), Lv.Next.rest(n)}}, h}, rest}, t, d1, ed, hd, u, e, fu)
    case Tr.tmat{+l, g, ps, k, +h, +m, n, +rest, e2, en, t}:
      -t7 = Lv.Guard.hit(Lv.Next.guard(n), Lv.Next.tag(n), k)
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Bk.Term.Mat{k, h, m}}, rest}, e2) : AllLive(_)
      %en : Ar.Both<K.Yes(Bool.and(Lv.Term.tree(h, Lv.Guard.hit(Lv.Next.guard(_), Lv.Next.tag(_), k), Lv.Next.rest(_)), Lv.Term.tree(m, Lv.Next.guard(_), Con{Lv.Next.tag(_), Lv.Next.rest(_)}))), AllLive(rest)>
      two_live(Lv.Term.tree(h, t7, Lv.Next.rest(n)), Lv.Term.tree(m, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}), AllLive(rest), lives(d, us, Con{It.tree{l, t7, Lv.Next.rest(n), h}, Con{It.tree{l, Lv.Next.guard(n), Con{Lv.Next.tag(n), Lv.Next.rest(n)}, m}, rest}}, t, d1, ed, hd, u, e, fu))
    case Tr.node{+l, g, ps, +q, +f, +i, +w, +rest, +us2, e2, h, _, _, +p, t}:
      %Equal.sym(Items, its, Con{It.tree{l, g, ps, Te.App.Var(q, f, i)}, rest}, e2) : AllLive(_)
      %Equal.sym(Bool, Te.takes.head(f), True{}, h) : Ar.Both<K.Yes(Lv.Term.tree.app(_, u => Lv.Term.tree(f, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}), u => Lv.Term.live(Te.App.Var(q, f, i), g, True{}))), AllLive(rest)>
      lives(d, us2, Con{It.tree{l, g, Con{Lv.Tags.at(Lv.Guard.tags(g), i), ps}, f}, rest}, t, d1, ed, hd, taken_u(q, us, us2, u, w, p), taken_e(q, us, us2, u, e, w, p), taken_fu(d1, q, us, us2, u, fu, w, p))

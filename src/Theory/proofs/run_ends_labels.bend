import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Compiler/shared/wasm/kit.bend as K
import ../impl.bend as Th
import ../live.bend as Lv
import ./subst.bend as S
import ./meta_subst.bend as MSu
import ./run_live_alive.bend as A
import ./run_live_subst.bend as Sb
import ./run_ends_size.bend as Z
import ./run_ends_order.bend as O

# The labels of a term
# ====================
#
# Lean: labels, bud, gsl, bud_once. A term's labels are those of its live calls, and a zero label
# for each live node that a step may take away. A step puts a term in for a variable: the labels
# after it are those of the body, with its calls no larger, and those of the term, at most once.

# Labels
# ------

def Label.zero() -> List<&2, Nat>:
  Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Con{0n, Nil{}}}}}}}}}}}}}}}}}}

# m, when a part of the quantity q is live
def Quan.part(q: Bk.Quan, m: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match q:
    case Bk.Quan.Q0{}:
      Nil{}
    case _:
      m

def Ref.labels(m: Maybe<&2, Nat>, ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match m:
    case None{}:
      Nil{}
    case Some{i}:
      Con{Z.Label.of(i, ys), Nil{}}

# the labels of t, applied to more arguments of the sizes ys
def Term.labels(t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Ref{+k}:
      Ref.labels(Lv.Book.index(ds, k), ys)
    case Bk.Term.App{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Con{Z.Arg.size(ds, z0, z2), ys}), Quan.part(z0, Term.labels(z2, ds, Nil{})))
    case Bk.Term.Ann{+z0, +z1}:
      Con{Label.zero(), Term.labels(z0, ds, Nil{})}
    case Bk.Term.Let{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))}
    case Bk.Term.Min{+z0, +z1}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z1, ds, Nil{}))}
    case Bk.Term.Lam{+z0, +z1}:
      Con{Label.zero(), Term.labels(z1, ds, Nil{})}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))
    case Bk.Term.Prj{+z0}:
      Con{Label.zero(), Term.labels(z0, ds, Nil{})}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Nil{}), Term.labels(z2, ds, Nil{}))}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z2, ds, Nil{}))}
    case _:
      Nil{}

def Args.labels(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Ev.Arg{+q, +x}, rest}:
      List.append(&2, List<&2, Nat>, Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds))

# the labels of the calls of t itself, once e is put in under d binders
def Term.own(t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Ref{+k}:
      Ref.labels(Lv.Book.index(ds, k), ys)
    case Bk.Term.App{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), ys}), Quan.part(z0, Term.own(z2, ds, e, d, Nil{})))
    case Bk.Term.Ann{+z0, +z1}:
      Con{Label.zero(), Term.own(z0, ds, e, d, Nil{})}
    case Bk.Term.Let{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, 1n+d, Nil{}))}
    case Bk.Term.Min{+z0, +z1}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z1, ds, e, d, Nil{}))}
    case Bk.Term.Lam{+z0, +z1}:
      Con{Label.zero(), Term.own(z1, ds, e, 1n+d, Nil{})}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, d, Nil{}))
    case Bk.Term.Prj{+z0}:
      Con{Label.zero(), Term.own(z0, ds, e, d, Nil{})}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{}))}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{}))}
    case _:
      Nil{}

# the labels of the entry of the variable v, under d binders
def Var.bud(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>) -> List<&2, List<&2, Nat>>:
  match d v:
    case 0n i:
      Term.labels(Ev.Env.sub(e, i), ds, Nil{})
    case 1n+_ 0n:
      Nil{}
    case 1n+p 1n+w:
      Var.bud(p, w, ds, e)

# the labels that the live variables of t get from e, once for each use
def Term.bud(t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Var{v}:
      Var.bud(d, v, ds, e)
    case Bk.Term.App{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Term.bud(z1, ds, e, d), Quan.part(z0, Term.bud(z2, ds, e, d)))
    case Bk.Term.Ann{+z0, +z1}:
      Term.bud(z0, ds, e, d)
    case Bk.Term.Let{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Quan.part(z0, Term.bud(z1, ds, e, d)), Term.bud(z2, ds, e, 1n+d))
    case Bk.Term.Min{+z0, +z1}:
      List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z1, ds, e, d))
    case Bk.Term.Lam{+z0, +z1}:
      Term.bud(z1, ds, e, 1n+d)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Quan.part(z0, Term.bud(z1, ds, e, d)), Term.bud(z2, ds, e, d))
    case Bk.Term.Prj{+z0}:
      Term.bud(z0, ds, e, d)
    case Bk.Term.Mat{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Term.bud(z1, ds, e, d), Term.bud(z2, ds, e, d))
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z2, ds, e, d))
    case _:
      Nil{}

# Order
# -----

def le.cons(+x: List<&2, Nat>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: O.Le(a, b)) -> O.Le(Con{x, a}, Con{x, b}):
  %Equal.sym(Cmp, O.Labels.cmp(O.Labels.ins(x, O.Labels.sort(a)), O.Labels.ins(x, O.Labels.sort(b))), O.Labels.cmp(O.Labels.sort(a), O.Labels.sort(b)), O.ins.cmp(x, O.Labels.sort(a), O.Labels.sort(b))) : {Cmp.is_le(_) == True{} : Bool}
  h

# one label more is more
def lt.cons(+x: List<&2, Nat>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: O.Le(a, b)) -> O.Lt(a, Con{x, b}):
  O.lt.le(a, List.append(&2, List<&2, Nat>, b, Con{x, Nil{}}), Con{x, b}, O.le.lt(a, List.append(&2, List<&2, Nat>, a, Nil{}), List.append(&2, List<&2, Nat>, b, Con{x, Nil{}}), O.le.more(a, Nil{}), O.lt.app(a, b, Nil{}, Con{x, Nil{}}, h, {==})), O.le.comm(b, Con{x, Nil{}}))

def mix.eq(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +d: List<&2, List<&2, Nat>>) -> {O.Labels.sort(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, c, d))) == O.Labels.sort(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d))) : List<&2, List<&2, Nat>>}:
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.sort(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, c, d))), O.Labels.adds(List.append(&2, List<&2, Nat>, a, b), O.Labels.sort(List.append(&2, List<&2, Nat>, c, d))), O.sort.app(List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, c, d))) : {_ == O.Labels.sort(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d))) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.sort(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d))), O.Labels.adds(List.append(&2, List<&2, Nat>, a, c), O.Labels.sort(List.append(&2, List<&2, Nat>, b, d))), O.sort.app(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d))) : {O.Labels.adds(List.append(&2, List<&2, Nat>, a, b), O.Labels.sort(List.append(&2, List<&2, Nat>, c, d))) == _ : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.sort(List.append(&2, List<&2, Nat>, c, d)), O.Labels.adds(c, O.Labels.sort(d)), O.sort.app(c, d)) : {O.Labels.adds(List.append(&2, List<&2, Nat>, a, b), _) == O.Labels.adds(List.append(&2, List<&2, Nat>, a, c), O.Labels.sort(List.append(&2, List<&2, Nat>, b, d))) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.sort(List.append(&2, List<&2, Nat>, b, d)), O.Labels.adds(b, O.Labels.sort(d)), O.sort.app(b, d)) : {O.Labels.adds(List.append(&2, List<&2, Nat>, a, b), O.Labels.adds(c, O.Labels.sort(d))) == O.Labels.adds(List.append(&2, List<&2, Nat>, a, c), _) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.adds(List.append(&2, List<&2, Nat>, a, b), O.Labels.adds(c, O.Labels.sort(d))), O.Labels.adds(a, O.Labels.adds(b, O.Labels.adds(c, O.Labels.sort(d)))), O.adds.app(a, b, O.Labels.adds(c, O.Labels.sort(d)))) : {_ == O.Labels.adds(List.append(&2, List<&2, Nat>, a, c), O.Labels.adds(b, O.Labels.sort(d))) : List<&2, List<&2, Nat>>}
  %Equal.sym(List<&2, List<&2, Nat>>, O.Labels.adds(List.append(&2, List<&2, Nat>, a, c), O.Labels.adds(b, O.Labels.sort(d))), O.Labels.adds(a, O.Labels.adds(c, O.Labels.adds(b, O.Labels.sort(d)))), O.adds.app(a, c, O.Labels.adds(b, O.Labels.sort(d)))) : {O.Labels.adds(a, O.Labels.adds(b, O.Labels.adds(c, O.Labels.sort(d)))) == _ : List<&2, List<&2, Nat>>}
  %O.adds.swap(b, c, O.Labels.sort(d)) : {O.Labels.adds(a, O.Labels.adds(b, O.Labels.adds(c, O.Labels.sort(d)))) == O.Labels.adds(a, _) : List<&2, List<&2, Nat>>}
  {==}

# two parts, each below its own labels and those put in
def le.mix(+x: List<&2, List<&2, Nat>>, +y: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +d: List<&2, List<&2, Nat>>, h: O.Le(x, List.append(&2, List<&2, Nat>, a, b)), g: O.Le(y, List.append(&2, List<&2, Nat>, c, d))) -> O.Le(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d))):
  O.le.trans(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, c, d)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d)), O.le.app(x, List.append(&2, List<&2, Nat>, a, b), y, List.append(&2, List<&2, Nat>, c, d), h, g), O.le.same(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), List.append(&2, List<&2, Nat>, c, d)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, b, d)), mix.eq(a, b, c, d)))

def part.le(q: Bk.Quan, +x: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, h: O.Le(x, a)) -> O.Le(Quan.part(q, x), Quan.part(q, a)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def part.mix(q: Bk.Quan, +x: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: O.Le(x, List.append(&2, List<&2, Nat>, a, b))) -> O.Le(Quan.part(q, x), List.append(&2, List<&2, Nat>, Quan.part(q, a), Quan.part(q, b))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def le.assoc(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))):
  O.le.same(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), (%Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), K.app.assoc(List<&2, Nat>, a, b, c)) : {O.Labels.sort(_) == O.Labels.sort(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))) : List<&2, List<&2, Nat>>}; {==}))

def le.assoc.back(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c)):
  O.le.same(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), (%Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), K.app.assoc(List<&2, Nat>, a, b, c)) : {O.Labels.sort(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))) == O.Labels.sort(_) : List<&2, List<&2, Nat>>}; {==}))

# Sizes
# -----

# a is b, or b is not yet a value
def Size.le(-a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Data:
  match b:
    case None{}:
      Unit
    case Some{n}:
      {a == Some{n} : Maybe<&2, Nat>}

# each size of as is no larger than that of bs, which may end first
def Sizes.le(as: List<&2, Maybe<&2, Nat>>, bs: List<&2, Maybe<&2, Nat>>) -> Data:
  match as bs:
    case _ Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty
    case Con{a, as} Con{b, bs}:
      K.P2(Size.le(a, b), Sizes.le(as, bs))

def size.refl(a: Maybe<&2, Nat>) -> Size.le(a, a):
  match a:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def sizes.refl(as: List<&2, Maybe<&2, Nat>>) -> Sizes.le(as, as):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +as}:
      (size.refl(a), sizes.refl(as))

def nil.sizes(as: List<&2, Maybe<&2, Nat>>) -> Sizes.le(as, Nil{}):
  match as:
    case Nil{}:
      Unit{}
    case Con{_, _}:
      Unit{}

def sizes.more(as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>) -> Sizes.le(List.append(&2, Maybe<&2, Nat>, as, bs), as):
  match as:
    case Nil{}:
      nil.sizes(bs)
    case Con{+a, +as}:
      (size.refl(a), sizes.more(as, bs))

def then.is_le(o: Cmp, -r: Cmp, h: {o == EQ{} : Cmp}, g: {Cmp.is_le(r) == True{} : Bool}) -> {Cmp.is_le(Z.Label.then(o, r)) == True{} : Bool}:
  %Equal.sym(Cmp, o, EQ{}, h) : {Cmp.is_le(Z.Label.then(_, r)) == True{} : Bool}
  g

# the numbers of smaller sizes are no larger
def pad.le(n: Nat, as: List<&2, Maybe<&2, Nat>>, bs: List<&2, Maybe<&2, Nat>>, h: Sizes.le(as, bs)) -> {Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(n, as), Z.Sizes.pad(n, bs))) == True{} : Bool}:
  match n as bs h:
    case 0n _ _ _:
      {==}
    case 1n+m Nil{} Nil{} _:
      pad.le(m, Nil{}, Nil{}, Unit{})
    case 1n+m Con{None{}, as} Nil{} _:
      pad.le(m, as, Nil{}, nil.sizes(as))
    case 1n+m Con{Some{_}, as} Nil{} _:
      {==}
    case 1n+m Nil{} Con{_, _} e:
      Empty.absurd({Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(1n+m, Nil{}), Z.Sizes.pad(1n+m, bs))) == True{} : Bool}, e)
    case 1n+m Con{None{}, as} Con{None{}, bs} Tuple{_, r}:
      pad.le(m, as, bs, r)
    case 1n+m Con{Some{_}, as} Con{None{}, bs} _:
      {==}
    case 1n+m Con{+a, +as} Con{Some{+s}, +bs} Tuple{e, r}:
      %Equal.sym(Maybe<&2, Nat>, a, Some{s}, e) : {Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(1n+m, Con{_, as}), Z.Sizes.pad(1n+m, Con{Some{s}, bs}))) == True{} : Bool}
      then.is_le(Nat.cmp(s, s), Z.Label.cmp(Z.Sizes.pad(m, as), Z.Sizes.pad(m, bs)), K.cmp.refl(s), pad.le(m, as, bs, r))

def one.le(o: Cmp, h: {Cmp.is_le(o) == True{} : Bool}) -> {Cmp.is_le(Z.Label.then(o, EQ{})) == True{} : Bool}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      h

def ref.le(m: Maybe<&2, Nat>, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, h: Sizes.le(as, bs)) -> O.Le(Ref.labels(m, as), Ref.labels(m, bs)):
  match m:
    case None{}:
      {==}
    case Some{+i}:
      one.le(Z.Label.cmp(Z.Label.of(i, as), Z.Label.of(i, bs)), then.is_le(Nat.cmp(1n+i, 1n+i), Z.Label.cmp(Z.Sizes.pad(8n, as), Z.Sizes.pad(8n, bs)), K.cmp.refl(i), pad.le(8n, as, bs, h)))

# Spines
# ------

# smaller sizes of the pending arguments give no larger labels
def labels.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, +h: Sizes.le(as, bs)) -> O.Le(Term.labels(t, ds, as), Term.labels(t, ds, bs)):
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      ref.le(Lv.Book.index(ds, z0), as, bs, h)
    case Bk.Term.Ann{+z0, +z1}:
      O.le.refl(Con{Label.zero(), Term.labels(z0, ds, Nil{})})
    case Bk.Term.Let{+z0, +z1, +z2}:
      O.le.refl(Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))})
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      O.le.refl(Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z1, ds, Nil{}))})
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      O.le.refl(Con{Label.zero(), Term.labels(z1, ds, Nil{})})
    case Bk.Term.App{+z0, +z1, +z2}:
      O.le.right(Term.labels(z1, ds, Con{Z.Arg.size(ds, z0, z2), as}), Term.labels(z1, ds, Con{Z.Arg.size(ds, z0, z2), bs}), Quan.part(z0, Term.labels(z2, ds, Nil{})), labels.le(z1, ds, Con{Z.Arg.size(ds, z0, z2), as}, Con{Z.Arg.size(ds, z0, z2), bs}, (size.refl(Z.Arg.size(ds, z0, z2)), h)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      O.le.refl(List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{})))
    case Bk.Term.Prj{+z0}:
      O.le.refl(Con{Label.zero(), Term.labels(z0, ds, Nil{})})
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      O.le.refl(Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Nil{}), Term.labels(z2, ds, Nil{}))})
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      O.le.refl(Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z2, ds, Nil{}))})

# the labels of t on the arguments xs
def spine.le(xs: List<&2, Ev.Arg>, +t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> O.Le(Term.labels(Ev.Term.spine(xs, t), ds, ys), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), ys)), Args.labels(xs, ds))):
  match xs:
    case Nil{}:
      O.le.more(Term.labels(t, ds, ys), Nil{})
    case Con{Ev.Arg{+q, +x}, +rest}:
      O.le.trans(Term.labels(Ev.Term.spine(rest, Bk.Term.App{q, t, x}), ds, ys), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), Quan.part(q, Term.labels(x, ds, Nil{}))), Args.labels(rest, ds)), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), List.append(&2, List<&2, Nat>, Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds))), spine.le(rest, Bk.Term.App{q, t, x}, ds, ys), le.assoc(Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds)))

def Head.labels(h: Bk.Term, +ds: List<&2, Bk.Def>, ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match h:
    case Bk.Term.Ref{+k}:
      Ref.labels(Lv.Book.index(ds, k), ys)
    case _:
      Nil{}

# a spine has the label of its head and the labels of its arguments
def head.le(+t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, Head.labels(Ev.Term.head(t), ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, xs)), ys)), Args.labels(Ev.Term.args(t, xs), ds)), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), ys)), Args.labels(xs, ds))):
  match t:
    case Bk.Term.Var{+z0}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Ref{+z0}:
      O.le.refl(List.append(&2, List<&2, Nat>, Ref.labels(Lv.Book.index(ds, z0), List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), ys)), Args.labels(xs, ds)))
    case Bk.Term.Ann{+z0, +z1}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), Term.labels(z0, ds, Nil{})})
    case Bk.Term.Let{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))})
    case Bk.Term.Typ{+z0}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Min{+z0, +z1}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z1, ds, Nil{}))})
    case Bk.Term.All{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Lam{+z0, +z1}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), Term.labels(z1, ds, Nil{})})
    case Bk.Term.App{+z0, +z1, +z2}:
      O.le.trans(List.append(&2, List<&2, Nat>, Head.labels(Ev.Term.head(z1), ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(z1, Con{Ev.Arg{z0, z2}, xs})), ys)), Args.labels(Ev.Term.args(z1, Con{Ev.Arg{z0, z2}, xs}), ds)), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, z0, z2), Z.Args.sizes(ds, xs)}, ys)), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z2, ds, Nil{})), Args.labels(xs, ds))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.labels(z1, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, z0, z2), Z.Args.sizes(ds, xs)}, ys)), Quan.part(z0, Term.labels(z2, ds, Nil{}))), Args.labels(xs, ds)), head.le(z1, Con{Ev.Arg{z0, z2}, xs}, ds, ys), le.assoc.back(Term.labels(z1, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, z0, z2), Z.Args.sizes(ds, xs)}, ys)), Quan.part(z0, Term.labels(z2, ds, Nil{})), Args.labels(xs, ds)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Tup{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{})))
    case Bk.Term.Prj{+z0}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), Term.labels(z0, ds, Nil{})})
    case Bk.Term.Enu{+z0}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Lab{+z0}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Mat{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Nil{}), Term.labels(z2, ds, Nil{}))})
    case Bk.Term.Efq{}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Eql{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Rfl{}:
      O.le.more.left(Args.labels(xs, ds), Nil{})
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      O.le.more.left(Args.labels(xs, ds), Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z2, ds, Nil{}))})

# A term put in
# -------------

# the labels of an entry, on any arguments
def entry.le(e: List<&2, Bk.Term>, i: Nat, +ds: List<&2, Bk.Def>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), ds, ys), Term.labels(Ev.Env.sub(e, i), ds, Nil{})):
  match e i:
    case Nil{} +j:
      {==}
    case Con{+x, +rest} 0n:
      %MSu.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Sb.Env.closed(rest), c)) : O.Le(Term.labels(_, ds, ys), Term.labels(x, ds, Nil{}))
      labels.le(x, ds, ys, Nil{}, nil.sizes(ys))
    case Con{+x, +rest} 1n+j:
      entry.le(rest, j, ds, d, ys, K.and.r(Th.Term.is_closed(x, 0n), Sb.Env.closed(rest), c))

def bud.past(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, r: {Nat.is_lt(v, d) == False{} : Bool}) -> {Var.bud(d, v, ds, e) == Term.labels(Ev.Env.sub(e, Nat.sub(v, d)), ds, Nil{}) : List<&2, List<&2, Nat>>}:
  match d v:
    case 0n +j:
      %Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Term.labels(Ev.Env.sub(e, j), ds, Nil{}) == Term.labels(Ev.Env.sub(e, _), ds, Nil{}) : List<&2, List<&2, Nat>>}
      {==}
    case 1n+p 0n:
      K.ft({Var.bud(1n+p, 0n, ds, e) == Term.labels(Ev.Env.sub(e, Nat.sub(0n, 1n+p)), ds, Nil{}) : List<&2, List<&2, Nat>>}, r)
    case 1n+p 1n+j:
      bud.past(p, j, ds, e, r)

def var.le(b: Bool, +v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, eb: {Nat.is_lt(v, d) == b : Bool}, c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.lift.at(b, v, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(v, d)), d, 0n)), ds, ys), Var.bud(d, v, ds, e)):
  match b:
    case True{}:
      O.le.nil(Var.bud(d, v, ds, e))
    case False{}:
      %Equal.sym(List<&2, List<&2, Nat>>, Var.bud(d, v, ds, e), Term.labels(Ev.Env.sub(e, Nat.sub(v, d)), ds, Nil{}), bud.past(d, v, ds, e, eb)) : O.Le(Term.labels(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(v, d)), d, 0n), ds, ys), _)
      entry.le(e, Nat.sub(v, d), ds, d, ys, c)

# the labels of t with e put in: its own, and those of the entries
def subst.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, +c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.subst(t, e, d), ds, ys), List.append(&2, List<&2, Nat>, Term.own(t, ds, e, d, ys), Term.bud(t, ds, e, d))):
  match t:
    case Bk.Term.Var{+z0}:
      %MSu.lift_eq(e, d, z0) : O.Le(Term.labels(_, ds, ys), Var.bud(d, z0, ds, e))
      var.le(Nat.is_lt(z0, d), z0, ds, e, d, ys, {==}, c)
    case Bk.Term.Ref{+z0}:
      O.le.more(Ref.labels(Lv.Book.index(ds, z0), ys), Nil{})
    case Bk.Term.Ann{+z0, +z1}:
      le.cons(Label.zero(), Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.bud(z0, ds, e, d)), subst.le(z0, ds, e, d, Nil{}, c))
    case Bk.Term.Let{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{})), Term.labels(Ev.Term.subst(z2, e, 1n+d), ds, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, 1n+d, Nil{})), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.bud(z1, ds, e, d)), Term.bud(z2, ds, e, 1n+d))), le.mix(Quan.part(z0, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{})), Term.labels(Ev.Term.subst(z2, e, 1n+d), ds, Nil{}), Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Quan.part(z0, Term.bud(z1, ds, e, d)), Term.own(z2, ds, e, 1n+d, Nil{}), Term.bud(z2, ds, e, 1n+d), part.mix(z0, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{}), Term.own(z1, ds, e, d, Nil{}), Term.bud(z1, ds, e, d), subst.le(z1, ds, e, d, Nil{}, c)), subst.le(z2, ds, e, 1n+d, Nil{}, c)))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z1, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z1, ds, e, d))), le.mix(Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{}), Term.own(z0, ds, e, d, Nil{}), Term.bud(z0, ds, e, d), Term.own(z1, ds, e, d, Nil{}), Term.bud(z1, ds, e, d), subst.le(z0, ds, e, d, Nil{}, c), subst.le(z1, ds, e, d, Nil{}, c)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      le.cons(Label.zero(), Term.labels(Ev.Term.subst(z1, e, 1n+d), ds, Nil{}), List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, 1n+d, Nil{}), Term.bud(z1, ds, e, 1n+d)), subst.le(z1, ds, e, 1n+d, Nil{}, c))
    case Bk.Term.App{+z0, +z1, +z2}:
      le.mix(Term.labels(Ev.Term.subst(z1, e, d), ds, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), ys}), Quan.part(z0, Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{})), Term.own(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), ys}), Term.bud(z1, ds, e, d), Quan.part(z0, Term.own(z2, ds, e, d, Nil{})), Quan.part(z0, Term.bud(z2, ds, e, d)), subst.le(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), ys}, c), part.mix(z0, Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{}), Term.own(z2, ds, e, d, Nil{}), Term.bud(z2, ds, e, d), subst.le(z2, ds, e, d, Nil{}, c)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      le.mix(Quan.part(z0, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{})), Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{}), Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Quan.part(z0, Term.bud(z1, ds, e, d)), Term.own(z2, ds, e, d, Nil{}), Term.bud(z2, ds, e, d), part.mix(z0, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{}), Term.own(z1, ds, e, d, Nil{}), Term.bud(z1, ds, e, d), subst.le(z1, ds, e, d, Nil{}, c)), subst.le(z2, ds, e, d, Nil{}, c))
    case Bk.Term.Prj{+z0}:
      le.cons(Label.zero(), Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.bud(z0, ds, e, d)), subst.le(z0, ds, e, d, Nil{}, c))
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.bud(z1, ds, e, d), Term.bud(z2, ds, e, d))), le.mix(Term.labels(Ev.Term.subst(z1, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{}), Term.own(z1, ds, e, d, Nil{}), Term.bud(z1, ds, e, d), Term.own(z2, ds, e, d, Nil{}), Term.bud(z2, ds, e, d), subst.le(z1, ds, e, d, Nil{}, c), subst.le(z2, ds, e, d, Nil{}, c)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{})), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z2, ds, e, d))), le.mix(Term.labels(Ev.Term.subst(z0, e, d), ds, Nil{}), Term.labels(Ev.Term.subst(z2, e, d), ds, Nil{}), Term.own(z0, ds, e, d, Nil{}), Term.bud(z0, ds, e, d), Term.own(z2, ds, e, d, Nil{}), Term.bud(z2, ds, e, d), subst.le(z0, ds, e, d, Nil{}, c), subst.le(z2, ds, e, d, Nil{}, c)))

def size.subst.if(b: Bool, +ds: List<&2, Bk.Def>, +x: Bk.Term, -y: Bk.Term, eb: {Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)) == b : Bool}, f: @z: {Th.Term.is_closed(x, 0n) == True{} : Bool} -> {y == x : Bk.Term}) -> Size.le(Z.Size.if(Bool.and(Ev.Eval.vals(ds, y, False{}), Th.Term.is_closed(y, 0n)), Z.Term.size(y)), Z.Size.if(b, Z.Term.size(x))):
  match b:
    case False{}:
      Unit{}
    case True{}:
      +h = {eb : {Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      %Equal.sym(Bk.Term, y, x, f(K.and.r(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n), h))) : {Z.Size.if(Bool.and(Ev.Eval.vals(ds, _, False{}), Th.Term.is_closed(_, 0n)), Z.Term.size(_)) == Some{Z.Term.size(x)} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), True{}, h) : {Z.Size.if(_, Z.Term.size(x)) == Some{Z.Term.size(x)} : Maybe<&2, Nat>}
      {==}

# an argument that is a closed value stays as it is
def size.subst(q: Bk.Quan, +ds: List<&2, Bk.Def>, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> Size.le(Z.Arg.size(ds, q, Ev.Term.subst(x, e, d)), Z.Arg.size(ds, q, x)):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      size.subst.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), ds, x, Ev.Term.subst(x, e, d), {==}, z => Equal.sym(Bk.Term, x, Ev.Term.subst(x, e, d), MSu.closed_any(x, e, d, z)))
    case Bk.Quan.Q2{}:
      size.subst.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), ds, x, Ev.Term.subst(x, e, d), {==}, z => Equal.sym(Bk.Term, x, Ev.Term.subst(x, e, d), MSu.closed_any(x, e, d, z)))

# the own labels are no larger than before
def own.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, +h: Sizes.le(as, bs)) -> O.Le(Term.own(t, ds, e, d, as), Term.labels(t, ds, bs)):
  match t:
    case Bk.Term.Var{+z0}:
      {==}
    case Bk.Term.Ref{+z0}:
      ref.le(Lv.Book.index(ds, z0), as, bs, h)
    case Bk.Term.Ann{+z0, +z1}:
      le.cons(Label.zero(), Term.own(z0, ds, e, d, Nil{}), Term.labels(z0, ds, Nil{}), own.le(z0, ds, e, d, Nil{}, Nil{}, Unit{}))
    case Bk.Term.Let{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, 1n+d, Nil{})), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{})), O.le.app(Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.own(z2, ds, e, 1n+d, Nil{}), Term.labels(z2, ds, Nil{}), part.le(z0, Term.own(z1, ds, e, d, Nil{}), Term.labels(z1, ds, Nil{}), own.le(z1, ds, e, d, Nil{}, Nil{}, Unit{})), own.le(z2, ds, e, 1n+d, Nil{}, Nil{}, Unit{})))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z1, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z1, ds, Nil{})), O.le.app(Term.own(z0, ds, e, d, Nil{}), Term.labels(z0, ds, Nil{}), Term.own(z1, ds, e, d, Nil{}), Term.labels(z1, ds, Nil{}), own.le(z0, ds, e, d, Nil{}, Nil{}, Unit{}), own.le(z1, ds, e, d, Nil{}, Nil{}, Unit{})))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      le.cons(Label.zero(), Term.own(z1, ds, e, 1n+d, Nil{}), Term.labels(z1, ds, Nil{}), own.le(z1, ds, e, 1n+d, Nil{}, Nil{}, Unit{}))
    case Bk.Term.App{+z0, +z1, +z2}:
      O.le.app(Term.own(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), as}), Term.labels(z1, ds, Con{Z.Arg.size(ds, z0, z2), bs}), Quan.part(z0, Term.own(z2, ds, e, d, Nil{})), Quan.part(z0, Term.labels(z2, ds, Nil{})), own.le(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), as}, Con{Z.Arg.size(ds, z0, z2), bs}, (size.subst(z0, ds, z2, e, d), h)), part.le(z0, Term.own(z2, ds, e, d, Nil{}), Term.labels(z2, ds, Nil{}), own.le(z2, ds, e, d, Nil{}, Nil{}, Unit{})))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      O.le.app(Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.own(z2, ds, e, d, Nil{}), Term.labels(z2, ds, Nil{}), part.le(z0, Term.own(z1, ds, e, d, Nil{}), Term.labels(z1, ds, Nil{}), own.le(z1, ds, e, d, Nil{}, Nil{}, Unit{})), own.le(z2, ds, e, d, Nil{}, Nil{}, Unit{}))
    case Bk.Term.Prj{+z0}:
      le.cons(Label.zero(), Term.own(z0, ds, e, d, Nil{}), Term.labels(z0, ds, Nil{}), own.le(z0, ds, e, d, Nil{}, Nil{}, Unit{}))
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Nil{}), Term.labels(z2, ds, Nil{})), O.le.app(Term.own(z1, ds, e, d, Nil{}), Term.labels(z1, ds, Nil{}), Term.own(z2, ds, e, d, Nil{}), Term.labels(z2, ds, Nil{}), own.le(z1, ds, e, d, Nil{}, Nil{}, Unit{}), own.le(z2, ds, e, d, Nil{}, Nil{}, Unit{})))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{})), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z2, ds, Nil{})), O.le.app(Term.own(z0, ds, e, d, Nil{}), Term.labels(z0, ds, Nil{}), Term.own(z2, ds, e, d, Nil{}), Term.labels(z2, ds, Nil{}), own.le(z0, ds, e, d, Nil{}, Nil{}, Unit{}), own.le(z2, ds, e, d, Nil{}, Nil{}, Unit{})))

# At most once
# ------------

# m, when there are uses
def Uses.once(n: Nat, m: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match n:
    case 0n:
      Nil{}
    case 1n+_:
      m

# two uses or more need that m is no label
def Affine(n: Nat, -m: List<&2, List<&2, Nat>>) -> Data:
  match n:
    case 1n+(1n+_):
      {m == Nil{} : List<&2, List<&2, Nat>>}
    case _:
      Unit

def affine.l(a: Nat, b: Nat, -m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> Affine(a, m):
  match a:
    case 0n:
      Unit{}
    case 1n+0n:
      Unit{}
    case 1n+(1n+_):
      h

def affine.r(a: Nat, b: Nat, -m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> Affine(b, m):
  match a b:
    case _ 0n:
      Unit{}
    case _ 1n+0n:
      Unit{}
    case 0n 1n+(1n+_):
      h
    case 1n+0n 1n+(1n+_):
      h
    case 1n+(1n+_) 1n+(1n+_):
      h

def app.nil.le(+m: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, m, Nil{}), m):
  %Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, m, Nil{}), m, K.app.nil(List<&2, Nat>, m)) : O.Le(_, m)
  O.le.refl(m)

def once.nil(-m: List<&2, List<&2, Nat>>, h: {m == Nil{} : List<&2, List<&2, Nat>>}) -> O.Le(List.append(&2, List<&2, Nat>, m, m), m):
  %Equal.sym(List<&2, List<&2, Nat>>, m, Nil{}, h) : O.Le(List.append(&2, List<&2, Nat>, _, _), _)
  {==}

def once.add(a: Nat, b: Nat, +m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> O.Le(List.append(&2, List<&2, Nat>, Uses.once(a, m), Uses.once(b, m)), Uses.once(Nat.add(a, b), m)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      O.le.refl(m)
    case 1n+0n 0n:
      app.nil.le(m)
    case 1n+(1n+_) 0n:
      app.nil.le(m)
    case 1n+0n 1n+_:
      once.nil(m, h)
    case 1n+(1n+_) 1n+_:
      once.nil(m, h)

def once.mix(+x: List<&2, List<&2, Nat>>, +y: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +n: Nat, +k: Nat, +m: List<&2, List<&2, Nat>>, w: Affine(Nat.add(n, k), m), h: O.Le(x, List.append(&2, List<&2, Nat>, a, Uses.once(n, m))), g: O.Le(y, List.append(&2, List<&2, Nat>, c, Uses.once(k, m)))) -> O.Le(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), Uses.once(Nat.add(n, k), m))):
  O.le.trans(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, Uses.once(n, m), Uses.once(k, m))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), Uses.once(Nat.add(n, k), m)), le.mix(x, y, a, Uses.once(n, m), c, Uses.once(k, m), h, g), O.le.left(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, Uses.once(n, m), Uses.once(k, m)), Uses.once(Nat.add(n, k), m), once.add(n, k, m, w)))

def once.part(q: Bk.Quan, +x: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +n: Nat, +m: List<&2, List<&2, Nat>>, h: @z: {Lv.Nat.when(Ev.Quan.live(q), u => n) == n : Nat} -> O.Le(x, List.append(&2, List<&2, Nat>, a, Uses.once(n, m)))) -> O.Le(Quan.part(q, x), List.append(&2, List<&2, Nat>, Quan.part(q, a), Uses.once(Lv.Nat.when(Ev.Quan.live(q), u => n), m))):
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h({==})
    case Bk.Quan.Q2{}:
      h({==})

def once.var(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +x: Bk.Term) -> O.Le(Var.bud(d, v, ds, Con{x, e}), List.append(&2, List<&2, Nat>, Var.bud(1n+d, v, ds, e), Uses.once(Lv.Term.uses.var(Nat.is_eq(d, v)), Term.labels(x, ds, Nil{})))):
  match d v:
    case 0n 0n:
      O.le.refl(Term.labels(x, ds, Nil{}))
    case 0n 1n+(+w):
      O.le.more(Term.labels(Ev.Env.sub(e, w), ds, Nil{}), Nil{})
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+w):
      once.var(p, w, ds, e, x)

# the variable at d: its labels come at most once
def bud.once(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +x: Bk.Term, +d: Nat, +w: Affine(Lv.Term.uses(t, d), Term.labels(x, ds, Nil{}))) -> O.Le(Term.bud(t, ds, Con{x, e}, d), List.append(&2, List<&2, Nat>, Term.bud(t, ds, e, 1n+d), Uses.once(Lv.Term.uses(t, d), Term.labels(x, ds, Nil{})))):
  match t:
    case Bk.Term.Var{+z0}:
      once.var(d, z0, ds, e, x)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      bud.once(z0, ds, e, x, d, w)
    case Bk.Term.Let{+z0, +z1, +z2}:
      once.mix(Quan.part(z0, Term.bud(z1, ds, Con{x, e}, d)), Term.bud(z2, ds, Con{x, e}, 1n+d), Quan.part(z0, Term.bud(z1, ds, e, 1n+d)), Term.bud(z2, ds, e, 1n+(1n+d)), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, 1n+d), Term.labels(x, ds, Nil{}), w, once.part(z0, Term.bud(z1, ds, Con{x, e}, d), Term.bud(z1, ds, e, 1n+d), Lv.Term.uses(z1, d), Term.labels(x, ds, Nil{}), z => bud.once(z1, ds, e, x, d, (%z : Affine(_, Term.labels(x, ds, Nil{})); affine.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, 1n+d), Term.labels(x, ds, Nil{}), w)))), bud.once(z2, ds, e, x, 1n+d, affine.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, 1n+d), Term.labels(x, ds, Nil{}), w)))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      once.mix(Term.bud(z0, ds, Con{x, e}, d), Term.bud(z1, ds, Con{x, e}, d), Term.bud(z0, ds, e, 1n+d), Term.bud(z1, ds, e, 1n+d), Lv.Term.uses(z0, d), Lv.Term.uses(z1, d), Term.labels(x, ds, Nil{}), w, bud.once(z0, ds, e, x, d, affine.l(Lv.Term.uses(z0, d), Lv.Term.uses(z1, d), Term.labels(x, ds, Nil{}), w)), bud.once(z1, ds, e, x, d, affine.r(Lv.Term.uses(z0, d), Lv.Term.uses(z1, d), Term.labels(x, ds, Nil{}), w)))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      bud.once(z1, ds, e, x, 1n+d, w)
    case Bk.Term.App{+z0, +z1, +z2}:
      once.mix(Term.bud(z1, ds, Con{x, e}, d), Quan.part(z0, Term.bud(z2, ds, Con{x, e}, d)), Term.bud(z1, ds, e, 1n+d), Quan.part(z0, Term.bud(z2, ds, e, 1n+d)), Lv.Term.uses(z1, d), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d)), Term.labels(x, ds, Nil{}), w, bud.once(z1, ds, e, x, d, affine.l(Lv.Term.uses(z1, d), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d)), Term.labels(x, ds, Nil{}), w)), once.part(z0, Term.bud(z2, ds, Con{x, e}, d), Term.bud(z2, ds, e, 1n+d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), z => bud.once(z2, ds, e, x, d, (%z : Affine(_, Term.labels(x, ds, Nil{})); affine.r(Lv.Term.uses(z1, d), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d)), Term.labels(x, ds, Nil{}), w)))))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      once.mix(Quan.part(z0, Term.bud(z1, ds, Con{x, e}, d)), Term.bud(z2, ds, Con{x, e}, d), Quan.part(z0, Term.bud(z1, ds, e, 1n+d)), Term.bud(z2, ds, e, 1n+d), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w, once.part(z0, Term.bud(z1, ds, Con{x, e}, d), Term.bud(z1, ds, e, 1n+d), Lv.Term.uses(z1, d), Term.labels(x, ds, Nil{}), z => bud.once(z1, ds, e, x, d, (%z : Affine(_, Term.labels(x, ds, Nil{})); affine.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)))), bud.once(z2, ds, e, x, d, affine.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d)), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)))
    case Bk.Term.Prj{+z0}:
      bud.once(z0, ds, e, x, d, w)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      once.mix(Term.bud(z1, ds, Con{x, e}, d), Term.bud(z2, ds, Con{x, e}, d), Term.bud(z1, ds, e, 1n+d), Term.bud(z2, ds, e, 1n+d), Lv.Term.uses(z1, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w, bud.once(z1, ds, e, x, d, affine.l(Lv.Term.uses(z1, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)), bud.once(z2, ds, e, x, d, affine.r(Lv.Term.uses(z1, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      once.mix(Term.bud(z0, ds, Con{x, e}, d), Term.bud(z2, ds, Con{x, e}, d), Term.bud(z0, ds, e, 1n+d), Term.bud(z2, ds, e, 1n+d), Lv.Term.uses(z0, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w, bud.once(z0, ds, e, x, d, affine.l(Lv.Term.uses(z0, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)), bud.once(z2, ds, e, x, d, affine.r(Lv.Term.uses(z0, d), Lv.Term.uses(z2, d), Term.labels(x, ds, Nil{}), w)))

# with nothing put in, there are no labels
def var.none(d: Nat, v: Nat, +ds: List<&2, Bk.Def>) -> {Var.bud(d, v, ds, Nil{}) == Nil{} : List<&2, List<&2, Nat>>}:
  match d v:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+w:
      var.none(p, w, ds)

def none.app(-a: List<&2, List<&2, Nat>>, -b: List<&2, List<&2, Nat>>, h: {a == Nil{} : List<&2, List<&2, Nat>>}, g: {b == Nil{} : List<&2, List<&2, Nat>>}) -> {List.append(&2, List<&2, Nat>, a, b) == Nil{} : List<&2, List<&2, Nat>>}:
  %Equal.sym(List<&2, List<&2, Nat>>, a, Nil{}, h) : {List.append(&2, List<&2, Nat>, _, b) == Nil{} : List<&2, List<&2, Nat>>}
  g

def none.part(q: Bk.Quan, -a: List<&2, List<&2, Nat>>, h: {a == Nil{} : List<&2, List<&2, Nat>>}) -> {Quan.part(q, a) == Nil{} : List<&2, List<&2, Nat>>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      h
    case Bk.Quan.Q2{}:
      h

def bud.none(+t: Bk.Term, +ds: List<&2, Bk.Def>, +d: Nat) -> {Term.bud(t, ds, Nil{}, d) == Nil{} : List<&2, List<&2, Nat>>}:
  match t:
    case Bk.Term.Var{+z0}:
      var.none(d, z0, ds)
    case Bk.Term.Ref{+z0}:
      {==}
    case Bk.Term.Ann{+z0, +z1}:
      bud.none(z0, ds, d)
    case Bk.Term.Let{+z0, +z1, +z2}:
      none.app(Quan.part(z0, Term.bud(z1, ds, Nil{}, d)), Term.bud(z2, ds, Nil{}, 1n+d), none.part(z0, Term.bud(z1, ds, Nil{}, d), bud.none(z1, ds, d)), bud.none(z2, ds, 1n+d))
    case Bk.Term.Typ{+z0}:
      {==}
    case Bk.Term.Min{+z0, +z1}:
      none.app(Term.bud(z0, ds, Nil{}, d), Term.bud(z1, ds, Nil{}, d), bud.none(z0, ds, d), bud.none(z1, ds, d))
    case Bk.Term.All{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Lam{+z0, +z1}:
      bud.none(z1, ds, 1n+d)
    case Bk.Term.App{+z0, +z1, +z2}:
      none.app(Term.bud(z1, ds, Nil{}, d), Quan.part(z0, Term.bud(z2, ds, Nil{}, d)), bud.none(z1, ds, d), none.part(z0, Term.bud(z2, ds, Nil{}, d), bud.none(z2, ds, d)))
    case Bk.Term.Sig{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Tup{+z0, +z1, +z2}:
      none.app(Quan.part(z0, Term.bud(z1, ds, Nil{}, d)), Term.bud(z2, ds, Nil{}, d), none.part(z0, Term.bud(z1, ds, Nil{}, d), bud.none(z1, ds, d)), bud.none(z2, ds, d))
    case Bk.Term.Prj{+z0}:
      bud.none(z0, ds, d)
    case Bk.Term.Enu{+z0}:
      {==}
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      none.app(Term.bud(z1, ds, Nil{}, d), Term.bud(z2, ds, Nil{}, d), bud.none(z1, ds, d), bud.none(z2, ds, d))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+z0, +z1, +z2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      none.app(Term.bud(z0, ds, Nil{}, d), Term.bud(z2, ds, Nil{}, d), bud.none(z0, ds, d), bud.none(z2, ds, d))

def data.part(q: Bk.Quan, -a: List<&2, List<&2, Nat>>, -b: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}, f: @y: {b == True{} : Bool} -> {a == Nil{} : List<&2, List<&2, Nat>>}) -> {Quan.part(q, a) == Nil{} : List<&2, List<&2, Nat>>}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      f(h)
    case Bk.Quan.Q2{}:
      f(h)

# Data has no labels
def data.none(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>, +h: {Ev.Term.is_data(t) == True{} : Bool}) -> {Term.labels(t, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}:
  match t:
    case Bk.Term.Var{+z0}:
      K.ff({Term.labels(Bk.Term.Var{z0}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Ref{+z0}:
      K.ff({Term.labels(Bk.Term.Ref{z0}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Ann{+z0, +z1}:
      K.ff({Term.labels(Bk.Term.Ann{z0, z1}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Let{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.Let{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Typ{+z0}:
      K.ff({Term.labels(Bk.Term.Typ{z0}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Min{+z0, +z1}:
      K.ff({Term.labels(Bk.Term.Min{z0, z1}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.All{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.All{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Lam{+z0, +z1}:
      K.ff({Term.labels(Bk.Term.Lam{z0, z1}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.App{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.App{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Sig{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.Sig{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Tup{+z0, +z1, +z2}:
      none.app(Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}), data.part(z0, Term.labels(z1, ds, Nil{}), Ev.Term.is_data(z1), K.and.l(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2), h), y => data.none(z1, ds, Nil{}, y)), data.none(z2, ds, Nil{}, K.and.r(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2), h)))
    case Bk.Term.Prj{+z0}:
      K.ff({Term.labels(Bk.Term.Prj{z0}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Enu{+z0}:
      K.ff({Term.labels(Bk.Term.Enu{z0}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Lab{+z0}:
      {==}
    case Bk.Term.Mat{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.Mat{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Efq{}:
      K.ff({Term.labels(Bk.Term.Efq{}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Eql{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.Eql{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+z0, +z1, +z2}:
      K.ff({Term.labels(Bk.Term.Rwt{z0, z1, z2}, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}, h)

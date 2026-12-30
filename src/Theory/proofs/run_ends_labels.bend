import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as Ev
import ../../Shared/proofs/kit.bend as K
import ../../Book/proofs/view_term.bend as Vt
import ../impl.bend as Th
import ../live.bend as Lv
import ./meta_subst.bend as MSu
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
    case Bk.Quan.Q0{}: Nil{}
    case _: m

def Ref.labels(m: Maybe<&2, Nat>, ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match m:
    case None{}: Nil{}
    case Some{i}: Con{Z.Label.of(i, ys), Nil{}}

# the labels of t, applied to more arguments of the sizes ys
def Term.labels(t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Ref{+k}: Ref.labels(Lv.Book.index(ds, k), ys)
    case Bk.Term.App{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Con{Z.Arg.size(ds, z0, z2), ys}), Quan.part(z0, Term.labels(z2, ds, Nil{})))
    case Bk.Term.Ann{+z0, +z1}: Con{Label.zero(), Term.labels(z0, ds, Nil{})}
    case Bk.Term.Let{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))}
    case Bk.Term.Min{+z0, +z1}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z1, ds, Nil{}))}
    case Bk.Term.Lam{+z0, +z1}: Con{Label.zero(), Term.labels(z1, ds, Nil{})}
    case Bk.Term.Tup{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))
    case Bk.Term.Prj{+z0}: Con{Label.zero(), Term.labels(z0, ds, Nil{})}
    case Bk.Term.Mat{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z1, ds, Nil{}), Term.labels(z2, ds, Nil{}))}
    case Bk.Term.Rwt{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(z0, ds, Nil{}), Term.labels(z2, ds, Nil{}))}
    case _: Nil{}

def Args.labels(xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>) -> List<&2, List<&2, Nat>>:
  match xs:
    case Nil{}: Nil{}
    case Con{Ev.Arg{+q, +x}, rest}: List.append(&2, List<&2, Nat>, Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds))

# the labels of the calls of t itself, once e is put in under d binders
def Term.own(t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Ref{+k}: Ref.labels(Lv.Book.index(ds, k), ys)
    case Bk.Term.App{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Con{Z.Arg.size(ds, z0, Ev.Term.subst(z2, e, d)), ys}), Quan.part(z0, Term.own(z2, ds, e, d, Nil{})))
    case Bk.Term.Ann{+z0, +z1}: Con{Label.zero(), Term.own(z0, ds, e, d, Nil{})}
    case Bk.Term.Let{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, 1n+d, Nil{}))}
    case Bk.Term.Min{+z0, +z1}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z1, ds, e, d, Nil{}))}
    case Bk.Term.Lam{+z0, +z1}: Con{Label.zero(), Term.own(z1, ds, e, 1n+d, Nil{})}
    case Bk.Term.Tup{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, ds, e, d, Nil{})), Term.own(z2, ds, e, d, Nil{}))
    case Bk.Term.Prj{+z0}: Con{Label.zero(), Term.own(z0, ds, e, d, Nil{})}
    case Bk.Term.Mat{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z1, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{}))}
    case Bk.Term.Rwt{+z0, +z1, +z2}: Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(z0, ds, e, d, Nil{}), Term.own(z2, ds, e, d, Nil{}))}
    case _: Nil{}

# the labels of the entry of the variable v, under d binders
def Var.bud(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>) -> List<&2, List<&2, Nat>>:
  match d v:
    case 0n i: Term.labels(Ev.Env.sub(e, i), ds, Nil{})
    case 1n+_ 0n: Nil{}
    case 1n+p 1n+w: Var.bud(p, w, ds, e)

# the labels that the live variables of t get from e, once for each use
def Term.bud(t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat) -> List<&2, List<&2, Nat>>:
  match t:
    case Bk.Term.Var{v}: Var.bud(d, v, ds, e)
    case Bk.Term.App{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Term.bud(z1, ds, e, d), Quan.part(z0, Term.bud(z2, ds, e, d)))
    case Bk.Term.Ann{+z0, +z1}: Term.bud(z0, ds, e, d)
    case Bk.Term.Let{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Quan.part(z0, Term.bud(z1, ds, e, d)), Term.bud(z2, ds, e, 1n+d))
    case Bk.Term.Min{+z0, +z1}: List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z1, ds, e, d))
    case Bk.Term.Lam{+z0, +z1}: Term.bud(z1, ds, e, 1n+d)
    case Bk.Term.Tup{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Quan.part(z0, Term.bud(z1, ds, e, d)), Term.bud(z2, ds, e, d))
    case Bk.Term.Prj{+z0}: Term.bud(z0, ds, e, d)
    case Bk.Term.Mat{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Term.bud(z1, ds, e, d), Term.bud(z2, ds, e, d))
    case Bk.Term.Rwt{+z0, +z1, +z2}: List.append(&2, List<&2, Nat>, Term.bud(z0, ds, e, d), Term.bud(z2, ds, e, d))
    case _: Nil{}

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
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def part.mix(q: Bk.Quan, +x: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, h: O.Le(x, List.append(&2, List<&2, Nat>, a, b))) -> O.Le(Quan.part(q, x), List.append(&2, List<&2, Nat>, Quan.part(q, a), Quan.part(q, b))):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def le.assoc(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))):
  O.le.same(List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), (%Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), K.app.assoc(List<&2, Nat>, a, b, c)) : {O.Labels.sort(_) == O.Labels.sort(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))) : List<&2, List<&2, Nat>>}; {==}))

def le.assoc.back(+a: List<&2, List<&2, Nat>>, +b: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c)):
  O.le.same(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), (%Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, b), c), List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c)), K.app.assoc(List<&2, Nat>, a, b, c)) : {O.Labels.sort(List.append(&2, List<&2, Nat>, a, List.append(&2, List<&2, Nat>, b, c))) == O.Labels.sort(_) : List<&2, List<&2, Nat>>}; {==}))

# Sizes
# -----

# a is b, or b is not yet a value
def Size.le(-a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Data:
  match b:
    case None{}: Unit
    case Some{n}: {a == Some{n} : Maybe<&2, Nat>}

# each size of as is no larger than that of bs, which may end first
def Sizes.le(as: List<&2, Maybe<&2, Nat>>, bs: List<&2, Maybe<&2, Nat>>) -> Data:
  match as bs:
    case _ Nil{}: Unit
    case Nil{} Con{_, _}: Empty
    case Con{a, as} Con{b, bs}: K.P2(Size.le(a, b), Sizes.le(as, bs))

def size.refl(a: Maybe<&2, Nat>) -> Size.le(a, a):
  match a:
    case None{}: Unit{}
    case Some{_}: {==}

def sizes.refl(as: List<&2, Maybe<&2, Nat>>) -> Sizes.le(as, as):
  match as:
    case Nil{}: Unit{}
    case Con{+a, +as}: (size.refl(a), sizes.refl(as))

def nil.sizes(as: List<&2, Maybe<&2, Nat>>) -> Sizes.le(as, Nil{}):
  match as:
    case Nil{}: Unit{}
    case Con{_, _}: Unit{}

def then.is_le(o: Cmp, -r: Cmp, h: {o == EQ{} : Cmp}, g: {Cmp.is_le(r) == True{} : Bool}) -> {Cmp.is_le(Z.Label.then(o, r)) == True{} : Bool}:
  %Equal.sym(Cmp, o, EQ{}, h) : {Cmp.is_le(Z.Label.then(_, r)) == True{} : Bool}
  g

# the numbers of smaller sizes are no larger
def pad.le(n: Nat, as: List<&2, Maybe<&2, Nat>>, bs: List<&2, Maybe<&2, Nat>>, h: Sizes.le(as, bs)) -> {Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(n, as), Z.Sizes.pad(n, bs))) == True{} : Bool}:
  match n as bs h:
    case 0n _ _ _: {==}
    case 1n+m Nil{} Nil{} _: pad.le(m, Nil{}, Nil{}, Unit{})
    case 1n+m Con{None{}, as} Nil{} _: pad.le(m, as, Nil{}, nil.sizes(as))
    case 1n+m Con{Some{_}, as} Nil{} _: {==}
    case 1n+m Nil{} Con{_, _} e: Empty.absurd({Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(1n+m, Nil{}), Z.Sizes.pad(1n+m, bs))) == True{} : Bool}, e)
    case 1n+m Con{None{}, as} Con{None{}, bs} Tuple{_, r}: pad.le(m, as, bs, r)
    case 1n+m Con{Some{_}, as} Con{None{}, bs} _: {==}
    case 1n+m Con{+a, +as} Con{Some{+s}, +bs} Tuple{e, r}: (%Equal.sym(Maybe<&2, Nat>, a, Some{s}, e) : {Cmp.is_le(Z.Label.cmp(Z.Sizes.pad(1n+m, Con{_, as}), Z.Sizes.pad(1n+m, Con{Some{s}, bs}))) == True{} : Bool}; then.is_le(Nat.cmp(s, s), Z.Label.cmp(Z.Sizes.pad(m, as), Z.Sizes.pad(m, bs)), K.cmp.refl(s), pad.le(m, as, bs, r)))

def one.le(o: Cmp, h: {Cmp.is_le(o) == True{} : Bool}) -> {Cmp.is_le(Z.Label.then(o, EQ{})) == True{} : Bool}:
  match o:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: h

def ref.le(m: Maybe<&2, Nat>, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, h: Sizes.le(as, bs)) -> O.Le(Ref.labels(m, as), Ref.labels(m, bs)):
  match m:
    case None{}: {==}
    case Some{+i}: one.le(Z.Label.cmp(Z.Label.of(i, as), Z.Label.of(i, bs)), then.is_le(Nat.cmp(1n+i, 1n+i), Z.Label.cmp(Z.Sizes.pad(8n, as), Z.Sizes.pad(8n, bs)), K.cmp.refl(i), pad.le(8n, as, bs, h)))

# Spines
# ------

def labels.le.view(u: Bk.Term) -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  ds0 => ys =>
    Term.labels(u, ds0, ys)

def labels.le.Goal(term: Bk.Term, r: List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>) -> Type:
  @+ds0: List<&2, Bk.Def> -> @+as0: List<&2, Maybe<&2, Nat>> -> @+bs0: List<&2, Maybe<&2, Nat>> -> @+h0: Sizes.le(as0, bs0) -> O.Le(r(ds0, as0), r(ds0, bs0))

def labels.le.app(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: labels.le.Goal(z1, labels.le.view(z1)), ih2: labels.le.Goal(z2, labels.le.view(z2))) -> labels.le.Goal(Bk.Term.App{z0, z1, z2}, labels.le.view(Bk.Term.App{z0, z1, z2})):
  +ds0 => +as0 => +bs0 => +h0 =>
    O.le.right(Term.labels(z1, ds0, Con{Z.Arg.size(ds0, z0, z2), as0}), Term.labels(z1, ds0, Con{Z.Arg.size(ds0, z0, z2), bs0}), Quan.part(z0, Term.labels(z2, ds0, Nil{})), ih1(ds0, Con{Z.Arg.size(ds0, z0, z2), as0}, Con{Z.Arg.size(ds0, z0, z2), bs0}, (size.refl(Z.Arg.size(ds0, z0, z2)), h0)))

def labels.le.base(u: Bk.Term) -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  ds0 => _ => Term.labels(u, ds0, Nil{})

def labels.le.other(+u: Bk.Term) -> labels.le.Goal(u, labels.le.base(u)):
  +ds0 => _ => _ => _ => O.le.refl(Term.labels(u, ds0, Nil{}))

def labels.le.ref(+z0: List<&2, Word(8n)>) ->
  labels.le.Goal(Bk.Term.Ref{z0}, labels.le.view(Bk.Term.Ref{z0})):
  +ds0 => +as0 => +bs0 => +h0 => ref.le(Lv.Book.index(ds0, z0), as0, bs0, h0)

def labels.le.tup(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: labels.le.Goal(z1, labels.le.view(z1)), ih2: labels.le.Goal(z2, labels.le.view(z2))) ->
  labels.le.Goal(Bk.Term.Tup{z0, z1, z2}, labels.le.view(Bk.Term.Tup{z0, z1, z2})):
  +ds0 => _ => _ => _ => O.le.refl(Term.labels(Bk.Term.Tup{z0, z1, z2}, ds0, Nil{}))

# smaller sizes of the pending arguments give no larger labels
def labels.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, +h: Sizes.le(as, bs)) -> O.Le(Term.labels(t, ds, as), Term.labels(t, ds, bs)):
  Vt.term.vals_ind(~(List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>), ~labels.le.view,
    ~labels.le.base, ~labels.le.Goal,
    ~labels.le.other, ~{==},
    ~labels.le.ref, ~labels.le.app, ~labels.le.tup, t)(ds, as, bs, h)

# the labels of t on the arguments xs
def spine.le(xs: List<&2, Ev.Arg>, +t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> O.Le(Term.labels(Ev.Term.spine(xs, t), ds, ys), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), ys)), Args.labels(xs, ds))):
  match xs:
    case Nil{}: O.le.more(Term.labels(t, ds, ys), Nil{})
    case Con{Ev.Arg{+q, +x}, +rest}: O.le.trans(Term.labels(Ev.Term.spine(rest, Bk.Term.App{q, t, x}), ds, ys), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), Quan.part(q, Term.labels(x, ds, Nil{}))), Args.labels(rest, ds)), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), List.append(&2, List<&2, Nat>, Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds))), spine.le(rest, Bk.Term.App{q, t, x}, ds, ys), le.assoc(Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds, q, x), Z.Args.sizes(ds, rest)}, ys)), Quan.part(q, Term.labels(x, ds, Nil{})), Args.labels(rest, ds)))

def Head.labels(h: Bk.Term, +ds: List<&2, Bk.Def>, ys: List<&2, Maybe<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match h:
    case Bk.Term.Ref{+k}: Ref.labels(Lv.Book.index(ds, k), ys)
    case _: Nil{}

def head.le.view(u: Bk.Term) -> List<&2, Ev.Arg> -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  xs0 => ds0 => ys0 =>
    +u = u
    +xs0 = xs0
    +ds0 = ds0
    List.append(&2, List<&2, Nat>, Head.labels(Ev.Term.head(u), ds0, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds0, Ev.Term.args(u, xs0)), ys0)), Args.labels(Ev.Term.args(u, xs0), ds0))

def head.le.Goal(u: Bk.Term, r: List<&2, Ev.Arg> -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>) -> Type:
  @+xs0: List<&2, Ev.Arg> -> @+ds0: List<&2, Bk.Def> -> @+ys0: List<&2, Maybe<&2, Nat>> -> O.Le(r(xs0, ds0, ys0), List.append(&2, List<&2, Nat>, Term.labels(u, ds0, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds0, xs0), ys0)), Args.labels(xs0, ds0)))

def head.le.app(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: head.le.Goal(z1, head.le.view(z1)), ih2: head.le.Goal(z2, head.le.view(z2))) -> head.le.Goal(Bk.Term.App{z0, z1, z2}, head.le.view(Bk.Term.App{z0, z1, z2})):
  +xs0 => +ds0 => +ys0 =>
    O.le.trans(List.append(&2, List<&2, Nat>, Head.labels(Ev.Term.head(z1), ds0, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds0, Ev.Term.args(z1, Con{Ev.Arg{z0, z2}, xs0})), ys0)), Args.labels(Ev.Term.args(z1, Con{Ev.Arg{z0, z2}, xs0}), ds0)), List.append(&2, List<&2, Nat>, Term.labels(z1, ds0, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds0, z0, z2), Z.Args.sizes(ds0, xs0)}, ys0)), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z2, ds0, Nil{})), Args.labels(xs0, ds0))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, Term.labels(z1, ds0, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds0, z0, z2), Z.Args.sizes(ds0, xs0)}, ys0)), Quan.part(z0, Term.labels(z2, ds0, Nil{}))), Args.labels(xs0, ds0)), ih1(Con{Ev.Arg{z0, z2}, xs0}, ds0, ys0), le.assoc.back(Term.labels(z1, ds0, List.append(&2, Maybe<&2, Nat>, Con{Z.Arg.size(ds0, z0, z2), Z.Args.sizes(ds0, xs0)}, ys0)), Quan.part(z0, Term.labels(z2, ds0, Nil{})), Args.labels(xs0, ds0)))

def head.le.base(u: Bk.Term) -> List<&2, Ev.Arg> -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  xs0 => ds0 => _ => Args.labels(xs0, ds0)

def head.le.other(+u: Bk.Term) -> head.le.Goal(u, head.le.base(u)):
  +xs0 => +ds0 => +ys0 => O.le.more.left(Args.labels(xs0, ds0), Term.labels(u, ds0, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds0, xs0), ys0)))

def head.le.ref(+z0: List<&2, Word(8n)>) ->
  head.le.Goal(Bk.Term.Ref{z0}, head.le.view(Bk.Term.Ref{z0})):
  +xs0 => +ds0 => +ys0 => O.le.refl(List.append(&2, List<&2, Nat>, Ref.labels(Lv.Book.index(ds0, z0), List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds0, xs0), ys0)), Args.labels(xs0, ds0)))

def head.le.tup(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: head.le.Goal(z1, head.le.view(z1)), ih2: head.le.Goal(z2, head.le.view(z2))) ->
  head.le.Goal(Bk.Term.Tup{z0, z1, z2}, head.le.view(Bk.Term.Tup{z0, z1, z2})):
  +xs0 => +ds0 => _ => O.le.more.left(Args.labels(xs0, ds0), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds0, Nil{})), Term.labels(z2, ds0, Nil{})))

# a spine has the label of its head and the labels of its arguments
def head.le(+t: Bk.Term, +xs: List<&2, Ev.Arg>, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, Head.labels(Ev.Term.head(t), ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, Ev.Term.args(t, xs)), ys)), Args.labels(Ev.Term.args(t, xs), ds)), List.append(&2, List<&2, Nat>, Term.labels(t, ds, List.append(&2, Maybe<&2, Nat>, Z.Args.sizes(ds, xs), ys)), Args.labels(xs, ds))):
  Vt.term.vals_ind(~(List<&2, Ev.Arg> -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>), ~head.le.view,
    ~head.le.base, ~head.le.Goal,
    ~head.le.other, ~{==},
    ~head.le.ref, ~head.le.app, ~head.le.tup, t)(xs, ds, ys)

# A term put in
# -------------

# the labels of an entry, on any arguments
def entry.le(e: List<&2, Bk.Term>, i: Nat, +ds: List<&2, Bk.Def>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.shift(Ev.Env.sub(e, i), d, 0n), ds, ys), Term.labels(Ev.Env.sub(e, i), ds, Nil{})):
  match e i:
    case Nil{} +j: {==}
    case Con{+x, +rest} 0n: (%MSu.closed_shift(x, 0n, d, 0n, K.and.l(Th.Term.is_closed(x, 0n), Sb.Env.closed(rest), c)) : O.Le(Term.labels(_, ds, ys), Term.labels(x, ds, Nil{})); labels.le(x, ds, ys, Nil{}, nil.sizes(ys)))
    case Con{+x, +rest} 1n+j: entry.le(rest, j, ds, d, ys, K.and.r(Th.Term.is_closed(x, 0n), Sb.Env.closed(rest), c))

def bud.past(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, r: {Nat.is_lt(v, d) == False{} : Bool}) -> {Var.bud(d, v, ds, e) == Term.labels(Ev.Env.sub(e, Nat.sub(v, d)), ds, Nil{}) : List<&2, List<&2, Nat>>}:
  match d v:
    case 0n +j: (%Equal.sym(Nat, Nat.sub(j, 0n), j, K.sub.zero(j)) : {Term.labels(Ev.Env.sub(e, j), ds, Nil{}) == Term.labels(Ev.Env.sub(e, _), ds, Nil{}) : List<&2, List<&2, Nat>>}; {==})
    case 1n+p 0n: K.ft({Var.bud(1n+p, 0n, ds, e) == Term.labels(Ev.Env.sub(e, Nat.sub(0n, 1n+p)), ds, Nil{}) : List<&2, List<&2, Nat>>}, r)
    case 1n+p 1n+j: bud.past(p, j, ds, e, r)

def var.le(b: Bool, +v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, eb: {Nat.is_lt(v, d) == b : Bool}, c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.lift.at(b, v, Ev.Term.shift(Ev.Env.sub(e, Nat.sub(v, d)), d, 0n)), ds, ys), Var.bud(d, v, ds, e)):
  match b:
    case True{}: O.le.nil(Var.bud(d, v, ds, e))
    case False{}: (%Equal.sym(List<&2, List<&2, Nat>>, Var.bud(d, v, ds, e), Term.labels(Ev.Env.sub(e, Nat.sub(v, d)), ds, Nil{}), bud.past(d, v, ds, e, eb)) : O.Le(Term.labels(Ev.Term.shift(Ev.Env.sub(e, Nat.sub(v, d)), d, 0n), ds, ys), _); entry.le(e, Nat.sub(v, d), ds, d, ys, c))

def lb.ds(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>)) -> List<&2, Bk.Def>: K.p2.fst(List<&2, Bk.Def>, List<&2, Bk.Term>, p)
def lb.e(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>)) -> List<&2, Bk.Term>: K.p2.snd(List<&2, Bk.Def>, List<&2, Bk.Term>, p)
def lb.d(+q: K.P2(Nat, List<&2, Maybe<&2, Nat>>)) -> Nat: K.p2.fst(Nat, List<&2, Maybe<&2, Nat>>, q)
def lb.ys(+q: K.P2(Nat, List<&2, Maybe<&2, Nat>>)) -> List<&2, Maybe<&2, Nat>>: K.p2.snd(Nat, List<&2, Maybe<&2, Nat>>, q)
def lb.l(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, +s: Bk.Term) -> List<&2, List<&2, Nat>>: Term.labels(Ev.Term.subst(s, lb.e(p), d), lb.ds(p), ys)
def lb.o(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, +s: Bk.Term) -> List<&2, List<&2, Nat>>: Term.own(s, lb.ds(p), lb.e(p), d, ys)
def lb.b(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +d: Nat, +s: Bk.Term) -> List<&2, List<&2, Nat>>: Term.bud(s, lb.ds(p), lb.e(p), d)
def lb.a(+x: List<&2, List<&2, Nat>>, +y: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>: List.append(&2, List<&2, Nat>, x, y)
def subst.le.Goal(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), s: Bk.Term) -> Type:
  @+c0: {Sb.Env.closed(lb.e(p)) == True{} : Bool} -> O.Le(lb.l(p, lb.d(q), lb.ys(q), s), lb.a(lb.o(p, lb.d(q), lb.ys(q), s), lb.b(p, lb.d(q), s)))

def subst.le.One(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), x: Bk.Term) -> Type:
  @+c0: {Sb.Env.closed(lb.e(p)) == True{} : Bool} -> O.Le(Con{Label.zero(), lb.l(p, lb.d(q), Nil{}, x)}, Con{Label.zero(), lb.a(lb.o(p, lb.d(q), Nil{}, x), lb.b(p, lb.d(q), x))})

def subst.le.Both(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), x: Bk.Term, y: Bk.Term) -> Type:
  @+c0: {Sb.Env.closed(lb.e(p)) == True{} : Bool} -> O.Le(Con{Label.zero(), lb.a(lb.l(p, lb.d(q), Nil{}, x), lb.l(p, lb.d(q), Nil{}, y))}, Con{Label.zero(), lb.a(lb.a(lb.o(p, lb.d(q), Nil{}, x), lb.o(p, lb.d(q), Nil{}, y)), lb.a(lb.b(p, lb.d(q), x), lb.b(p, lb.d(q), y)))})

def subst.le.one(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +x: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, x)) -> subst.le.One(p, q, x):
  +c0 =>
    le.cons(Label.zero(), lb.l(p, lb.d(q), Nil{}, x), lb.a(lb.o(p, lb.d(q), Nil{}, x), lb.b(p, lb.d(q), x)), iha((lb.d(q), Nil{}), c0))

def subst.le.both(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +x: Bk.Term, +y: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, x),
  ihb: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, y)) -> subst.le.Both(p, q, x, y):
  +c0 =>
    le.cons(Label.zero(), lb.a(lb.l(p, lb.d(q), Nil{}, x), lb.l(p, lb.d(q), Nil{}, y)), lb.a(lb.a(lb.o(p, lb.d(q), Nil{}, x), lb.o(p, lb.d(q), Nil{}, y)), lb.a(lb.b(p, lb.d(q), x), lb.b(p, lb.d(q), y))), le.mix(lb.l(p, lb.d(q), Nil{}, x), lb.l(p, lb.d(q), Nil{}, y), lb.o(p, lb.d(q), Nil{}, x), lb.b(p, lb.d(q), x), lb.o(p, lb.d(q), Nil{}, y), lb.b(p, lb.d(q), y), iha((lb.d(q), Nil{}), c0), ihb((lb.d(q), Nil{}), c0)))

def subst.le.let(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +z0: Bk.Quan, +z1: Bk.Term,
  +z2: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z2)) -> subst.le.Goal(p, q, Bk.Term.Let{z0, z1, z2}):
  +c0 =>
    le.cons(Label.zero(), lb.a(Quan.part(z0, lb.l(p, lb.d(q), Nil{}, z1)), lb.l(p, 1n+lb.d(q), Nil{}, z2)), lb.a(lb.a(Quan.part(z0, lb.o(p, lb.d(q), Nil{}, z1)), lb.o(p, 1n+lb.d(q), Nil{}, z2)), lb.a(Quan.part(z0, lb.b(p, lb.d(q), z1)), lb.b(p, 1n+lb.d(q), z2))), le.mix(Quan.part(z0, lb.l(p, lb.d(q), Nil{}, z1)), lb.l(p, 1n+lb.d(q), Nil{}, z2), Quan.part(z0, lb.o(p, lb.d(q), Nil{}, z1)), Quan.part(z0, lb.b(p, lb.d(q), z1)), lb.o(p, 1n+lb.d(q), Nil{}, z2), lb.b(p, 1n+lb.d(q), z2), part.mix(z0, lb.l(p, lb.d(q), Nil{}, z1), lb.o(p, lb.d(q), Nil{}, z1), lb.b(p, lb.d(q), z1), iha((lb.d(q), Nil{}), c0)), ihb((1n+lb.d(q), Nil{}), c0)))

def subst.le.lam(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +q0: Bk.Quan, +z1: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z1)) -> subst.le.Goal(p, q, Bk.Term.Lam{q0, z1}):
  +c0 =>
    le.cons(Label.zero(), lb.l(p, 1n+lb.d(q), Nil{}, z1), lb.a(lb.o(p, 1n+lb.d(q), Nil{}, z1), lb.b(p, 1n+lb.d(q), z1)), iha((1n+lb.d(q), Nil{}), c0))

def subst.le.app(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +z0: Bk.Quan, +z1: Bk.Term,
  +z2: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z2)) -> subst.le.Goal(p, q, Bk.Term.App{z0, z1, z2}):
  +c0 =>
    le.mix(lb.l(p, lb.d(q), Con{Z.Arg.size(lb.ds(p), z0, Ev.Term.subst(z2, lb.e(p), lb.d(q))), lb.ys(q)}, z1), Quan.part(z0, lb.l(p, lb.d(q), Nil{}, z2)), lb.o(p, lb.d(q), Con{Z.Arg.size(lb.ds(p), z0, Ev.Term.subst(z2, lb.e(p), lb.d(q))), lb.ys(q)}, z1), lb.b(p, lb.d(q), z1), Quan.part(z0, lb.o(p, lb.d(q), Nil{}, z2)), Quan.part(z0, lb.b(p, lb.d(q), z2)), iha((lb.d(q), Con{Z.Arg.size(lb.ds(p), z0, Ev.Term.subst(z2, lb.e(p), lb.d(q))), lb.ys(q)}), c0), part.mix(z0, lb.l(p, lb.d(q), Nil{}, z2), lb.o(p, lb.d(q), Nil{}, z2), lb.b(p, lb.d(q), z2), ihb((lb.d(q), Nil{}), c0)))

def subst.le.tup(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +z0: Bk.Quan, +z1: Bk.Term,
  +z2: Bk.Term,
  iha: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, List<&2, Maybe<&2, Nat>>) -> subst.le.Goal(p, env, z2)) -> subst.le.Goal(p, q, Bk.Term.Tup{z0, z1, z2}):
  +c0 =>
    le.mix(Quan.part(z0, lb.l(p, lb.d(q), Nil{}, z1)), lb.l(p, lb.d(q), Nil{}, z2), Quan.part(z0, lb.o(p, lb.d(q), Nil{}, z1)), Quan.part(z0, lb.b(p, lb.d(q), z1)), lb.o(p, lb.d(q), Nil{}, z2), lb.b(p, lb.d(q), z2), part.mix(z0, lb.l(p, lb.d(q), Nil{}, z1), lb.o(p, lb.d(q), Nil{}, z1), lb.b(p, lb.d(q), z1), iha((lb.d(q), Nil{}), c0)), ihb((lb.d(q), Nil{}), c0))

def subst.le.Empty(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), env: K.P2(Nat, List<&2, Maybe<&2, Nat>>)) -> Type:
  @+c0: {Sb.Env.closed(lb.e(p)) == True{} : Bool} -> O.Le(Nil{}, Nil{})

def subst.le.base(+ctx: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +env: K.P2(Nat, List<&2, Maybe<&2, Nat>>)) -> subst.le.Empty(ctx, env):
  _ => {==}

def subst.le.ref(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +z0: List<&2, Word(8n)>) -> subst.le.Goal(p, q, Bk.Term.Ref{z0}):
  _ => O.le.more(Ref.labels(Lv.Book.index(lb.ds(p), z0), lb.ys(q)), Nil{})

def subst.le.var(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, List<&2, Maybe<&2, Nat>>), +z0: Nat) -> subst.le.Goal(p, q, Bk.Term.Var{z0}):
  +c0 =>
    %MSu.lift_eq(lb.e(p), lb.d(q), z0) : O.Le(Term.labels(_, lb.ds(p), lb.ys(q)), Var.bud(lb.d(q), z0, lb.ds(p), lb.e(p)))
    var.le(Nat.is_lt(z0, lb.d(q)), z0, lb.ds(p), lb.e(p), lb.d(q), lb.ys(q), {==}, c0)

# the labels of t with e put in: its own, and those of the entries
def subst.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +ys: List<&2, Maybe<&2, Nat>>, +c: {Sb.Env.closed(e) == True{} : Bool}) -> O.Le(Term.labels(Ev.Term.subst(t, e, d), ds, ys), List.append(&2, List<&2, Nat>, Term.own(t, ds, e, d, ys), Term.bud(t, ds, e, d))):
  Vt.term.live_ind(~K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), ~K.P2(Nat, List<&2, Maybe<&2, Nat>>),
    ~subst.le.Goal, ~subst.le.Empty, ~subst.le.One, ~subst.le.Both,
    ~subst.le.base,
    ~subst.le.var,
    ~subst.le.ref,
    ~subst.le.one, ~subst.le.both, ~subst.le.let, ~subst.le.lam, ~subst.le.app, ~subst.le.tup,
    t, (ds, e), (d, ys), {==}, c)

def size.subst.if(b: Bool, +ds: List<&2, Bk.Def>, +x: Bk.Term, -y: Bk.Term, eb: {Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)) == b : Bool}, f: @z: {Th.Term.is_closed(x, 0n) == True{} : Bool} -> {y == x : Bk.Term}) -> Size.le(Z.Size.if(Bool.and(Ev.Eval.vals(ds, y, False{}), Th.Term.is_closed(y, 0n)), Z.Term.size(y)), Z.Size.if(b, Z.Term.size(x))):
  match b:
    case False{}: Unit{}
    case True{}:
      +h = {eb : {Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)) == True{} : Bool}}
      %Equal.sym(Bk.Term, y, x, f(K.and.r(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n), h))) : {Z.Size.if(Bool.and(Ev.Eval.vals(ds, _, False{}), Th.Term.is_closed(_, 0n)), Z.Term.size(_)) == Some{Z.Term.size(x)} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), True{}, h) : {Z.Size.if(_, Z.Term.size(x)) == Some{Z.Term.size(x)} : Maybe<&2, Nat>}
      {==}

# an argument that is a closed value stays as it is
def size.subst(q: Bk.Quan, +ds: List<&2, Bk.Def>, +x: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat) -> Size.le(Z.Arg.size(ds, q, Ev.Term.subst(x, e, d)), Z.Arg.size(ds, q, x)):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: size.subst.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), ds, x, Ev.Term.subst(x, e, d), {==}, z => Equal.sym(Bk.Term, x, Ev.Term.subst(x, e, d), MSu.closed_any(x, e, d, z)))
    case Bk.Quan.Q2{}: size.subst.if(Bool.and(Ev.Eval.vals(ds, x, False{}), Th.Term.is_closed(x, 0n)), ds, x, Ev.Term.subst(x, e, d), {==}, z => Equal.sym(Bk.Term, x, Ev.Term.subst(x, e, d), MSu.closed_any(x, e, d, z)))

def ow.d(+q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>))) -> Nat: K.p2.fst(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>), q)
def ow.a(+q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>))) -> List<&2, Maybe<&2, Nat>>: K.p2.fst(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>, K.p2.snd(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>), q))
def ow.b(+q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>))) -> List<&2, Maybe<&2, Nat>>: K.p2.snd(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>, K.p2.snd(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>), q))
def own.le.Goal(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  s: Bk.Term) -> Type:
  @+h0: Sizes.le(ow.a(q), ow.b(q)) -> O.Le(Term.own(s, lb.ds(p), lb.e(p), ow.d(q), ow.a(q)), Term.labels(s, lb.ds(p), ow.b(q)))

def own.le.One(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  x: Bk.Term) -> Type:
  @+h0: Sizes.le(ow.a(q), ow.b(q)) -> O.Le(Con{Label.zero(), Term.own(x, lb.ds(p), lb.e(p), ow.d(q), Nil{})}, Con{Label.zero(), Term.labels(x, lb.ds(p), Nil{})})

def own.le.Both(p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  x: Bk.Term, y: Bk.Term) -> Type:
  @+h0: Sizes.le(ow.a(q), ow.b(q)) -> O.Le(Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.own(x, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.own(y, lb.ds(p), lb.e(p), ow.d(q), Nil{}))}, Con{Label.zero(), List.append(&2, List<&2, Nat>, Term.labels(x, lb.ds(p), Nil{}), Term.labels(y, lb.ds(p), Nil{}))})

def own.le.one(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +x: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, x)) -> own.le.One(p, q, x):
  _ =>
    le.cons(Label.zero(), Term.own(x, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(x, lb.ds(p), Nil{}), iha((ow.d(q), (Nil{}, Nil{})), Unit{}))

def own.le.both(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +x: Bk.Term, +y: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, x),
  ihb: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, y)) -> own.le.Both(p, q, x, y):
  _ =>
    le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Term.own(x, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.own(y, lb.ds(p), lb.e(p), ow.d(q), Nil{})), List.append(&2, List<&2, Nat>, Term.labels(x, lb.ds(p), Nil{}), Term.labels(y, lb.ds(p), Nil{})), O.le.app(Term.own(x, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(x, lb.ds(p), Nil{}), Term.own(y, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(y, lb.ds(p), Nil{}), iha((ow.d(q), (Nil{}, Nil{})), Unit{}), ihb((ow.d(q), (Nil{}, Nil{})), Unit{})))

def own.le.let(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z2)) -> own.le.Goal(p, q, Bk.Term.Let{z0, z1, z2}):
  _ =>
    le.cons(Label.zero(), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Nil{})), Term.own(z2, lb.ds(p), lb.e(p), 1n+ow.d(q), Nil{})), List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, lb.ds(p), Nil{})), Term.labels(z2, lb.ds(p), Nil{})), O.le.app(Quan.part(z0, Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Nil{})), Quan.part(z0, Term.labels(z1, lb.ds(p), Nil{})), Term.own(z2, lb.ds(p), lb.e(p), 1n+ow.d(q), Nil{}), Term.labels(z2, lb.ds(p), Nil{}), part.le(z0, Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(z1, lb.ds(p), Nil{}), iha((ow.d(q), (Nil{}, Nil{})), Unit{})), ihb((1n+ow.d(q), (Nil{}, Nil{})), Unit{})))

def own.le.lam(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +q0: Bk.Quan, +z1: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z1)) -> own.le.Goal(p, q, Bk.Term.Lam{q0, z1}):
  _ =>
    le.cons(Label.zero(), Term.own(z1, lb.ds(p), lb.e(p), 1n+ow.d(q), Nil{}), Term.labels(z1, lb.ds(p), Nil{}), iha((1n+ow.d(q), (Nil{}, Nil{})), Unit{}))

def own.le.app(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z2)) -> own.le.Goal(p, q, Bk.Term.App{z0, z1, z2}):
  +h0 =>
    O.le.app(Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Con{Z.Arg.size(lb.ds(p), z0, Ev.Term.subst(z2, lb.e(p), ow.d(q))), ow.a(q)}), Term.labels(z1, lb.ds(p), Con{Z.Arg.size(lb.ds(p), z0, z2), ow.b(q)}), Quan.part(z0, Term.own(z2, lb.ds(p), lb.e(p), ow.d(q), Nil{})), Quan.part(z0, Term.labels(z2, lb.ds(p), Nil{})), iha((ow.d(q), (Con{Z.Arg.size(lb.ds(p), z0, Ev.Term.subst(z2, lb.e(p), ow.d(q))), ow.a(q)}, Con{Z.Arg.size(lb.ds(p), z0, z2), ow.b(q)})), (size.subst(z0, lb.ds(p), z2, lb.e(p), ow.d(q)), h0)), part.le(z0, Term.own(z2, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(z2, lb.ds(p), Nil{}), ihb((ow.d(q), (Nil{}, Nil{})), Unit{})))

def own.le.tup(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
  +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z1),
  ihb: @+env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)) -> own.le.Goal(p, env, z2)) -> own.le.Goal(p, q, Bk.Term.Tup{z0, z1, z2}):
  _ =>
    O.le.app(Quan.part(z0, Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Nil{})), Quan.part(z0, Term.labels(z1, lb.ds(p), Nil{})), Term.own(z2, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(z2, lb.ds(p), Nil{}), part.le(z0, Term.own(z1, lb.ds(p), lb.e(p), ow.d(q), Nil{}), Term.labels(z1, lb.ds(p), Nil{}), iha((ow.d(q), (Nil{}, Nil{})), Unit{})), ihb((ow.d(q), (Nil{}, Nil{})), Unit{}))

def own.le.Empty(ctx: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>))) -> Type:
  @+h0: Sizes.le(ow.a(q), ow.b(q)) -> O.Le(Nil{}, Nil{})

def own.le.base(+ctx: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>))) -> own.le.Empty(ctx, env):
  _ => {==}

def own.le.ref(+p: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +q: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)), +z0: List<&2, Word(8n)>) -> own.le.Goal(p, q, Bk.Term.Ref{z0}):
  +h0 => ref.le(Lv.Book.index(lb.ds(p), z0), ow.a(q), ow.b(q), h0)

def own.le.var(+ctx: K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), +env: K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)), +key: Nat) -> own.le.Goal(ctx, env, Bk.Term.Var{key}):
  _ => {==}

# the own labels are no larger than before
def own.le(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +d: Nat, +as: List<&2, Maybe<&2, Nat>>, +bs: List<&2, Maybe<&2, Nat>>, +h: Sizes.le(as, bs)) -> O.Le(Term.own(t, ds, e, d, as), Term.labels(t, ds, bs)):
  Vt.term.live_ind(~K.P2(List<&2, Bk.Def>, List<&2, Bk.Term>), ~K.P2(Nat, K.P2(List<&2, Maybe<&2, Nat>>, List<&2, Maybe<&2, Nat>>)),
    ~own.le.Goal, ~own.le.Empty, ~own.le.One, ~own.le.Both,
    ~own.le.base,
    ~own.le.var,
    ~own.le.ref,
    ~own.le.one, ~own.le.both, ~own.le.let, ~own.le.lam, ~own.le.app, ~own.le.tup,
    t, (ds, e), (d, (as, bs)), {==}, h)

# At most once
# ------------

# m, when there are uses
def Uses.once(n: Nat, m: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match n:
    case 0n: Nil{}
    case 1n+_: m

# two uses or more need that m is no label
def Affine(n: Nat, -m: List<&2, List<&2, Nat>>) -> Data:
  match n:
    case 1n+(1n+_): {m == Nil{} : List<&2, List<&2, Nat>>}
    case _: Unit

def affine.l(a: Nat, b: Nat, -m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> Affine(a, m):
  match a:
    case 0n: Unit{}
    case 1n+0n: Unit{}
    case 1n+(1n+_): h

def affine.r(a: Nat, b: Nat, -m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> Affine(b, m):
  match a b:
    case _ 0n: Unit{}
    case _ 1n+0n: Unit{}
    case 0n 1n+(1n+_): h
    case 1n+0n 1n+(1n+_): h
    case 1n+(1n+_) 1n+(1n+_): h

def app.nil.le(+m: List<&2, List<&2, Nat>>) -> O.Le(List.append(&2, List<&2, Nat>, m, Nil{}), m):
  %Equal.sym(List<&2, List<&2, Nat>>, List.append(&2, List<&2, Nat>, m, Nil{}), m, K.app.nil(List<&2, Nat>, m)) : O.Le(_, m)
  O.le.refl(m)

def once.nil(-m: List<&2, List<&2, Nat>>, h: {m == Nil{} : List<&2, List<&2, Nat>>}) -> O.Le(List.append(&2, List<&2, Nat>, m, m), m):
  %Equal.sym(List<&2, List<&2, Nat>>, m, Nil{}, h) : O.Le(List.append(&2, List<&2, Nat>, _, _), _)
  {==}

def once.add(a: Nat, b: Nat, +m: List<&2, List<&2, Nat>>, h: Affine(Nat.add(a, b), m)) -> O.Le(List.append(&2, List<&2, Nat>, Uses.once(a, m), Uses.once(b, m)), Uses.once(Nat.add(a, b), m)):
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: O.le.refl(m)
    case 1n+0n 0n: app.nil.le(m)
    case 1n+(1n+_) 0n: app.nil.le(m)
    case 1n+0n 1n+_: once.nil(m, h)
    case 1n+(1n+_) 1n+_: once.nil(m, h)

def once.mix(+x: List<&2, List<&2, Nat>>, +y: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +c: List<&2, List<&2, Nat>>, +n: Nat, +k: Nat, +m: List<&2, List<&2, Nat>>, w: Affine(Nat.add(n, k), m), h: O.Le(x, List.append(&2, List<&2, Nat>, a, Uses.once(n, m))), g: O.Le(y, List.append(&2, List<&2, Nat>, c, Uses.once(k, m)))) -> O.Le(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), Uses.once(Nat.add(n, k), m))):
  O.le.trans(List.append(&2, List<&2, Nat>, x, y), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, Uses.once(n, m), Uses.once(k, m))), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, a, c), Uses.once(Nat.add(n, k), m)), le.mix(x, y, a, Uses.once(n, m), c, Uses.once(k, m), h, g), O.le.left(List.append(&2, List<&2, Nat>, a, c), List.append(&2, List<&2, Nat>, Uses.once(n, m), Uses.once(k, m)), Uses.once(Nat.add(n, k), m), once.add(n, k, m, w)))

def once.part(q: Bk.Quan, +x: List<&2, List<&2, Nat>>, +a: List<&2, List<&2, Nat>>, +n: Nat, +m: List<&2, List<&2, Nat>>, h: @z: {Lv.Nat.when(Ev.Quan.live(q), u => n) == n : Nat} -> O.Le(x, List.append(&2, List<&2, Nat>, a, Uses.once(n, m)))) -> O.Le(Quan.part(q, x), List.append(&2, List<&2, Nat>, Quan.part(q, a), Uses.once(Lv.Nat.when(Ev.Quan.live(q), u => n), m))):
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h({==})
    case Bk.Quan.Q2{}: h({==})

def once.var(d: Nat, v: Nat, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +x: Bk.Term) -> O.Le(Var.bud(d, v, ds, Con{x, e}), List.append(&2, List<&2, Nat>, Var.bud(1n+d, v, ds, e), Uses.once(Lv.Term.uses.var(Nat.is_eq(d, v)), Term.labels(x, ds, Nil{})))):
  match d v:
    case 0n 0n: O.le.refl(Term.labels(x, ds, Nil{}))
    case 0n 1n+(+w): O.le.more(Term.labels(Ev.Env.sub(e, w), ds, Nil{}), Nil{})
    case 1n+_ 0n: {==}
    case 1n+(+p) 1n+(+w): once.var(p, w, ds, e, x)

def bo.ds(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term))) -> List<&2, Bk.Def>: K.p2.fst(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term), p)
def bo.e(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term))) -> List<&2, Bk.Term>: K.p2.fst(List<&2, Bk.Term>, Bk.Term, K.p2.snd(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term), p))
def bo.x(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term))) -> Bk.Term: K.p2.snd(List<&2, Bk.Term>, Bk.Term, K.p2.snd(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term), p))
def bo.b1(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d: Nat, +s: Bk.Term) -> List<&2, List<&2, Nat>>: Term.bud(s, bo.ds(p), Con{bo.x(p), bo.e(p)}, d)
def bo.b0(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d: Nat, +s: Bk.Term) -> List<&2, List<&2, Nat>>: Term.bud(s, bo.ds(p), bo.e(p), 1n+d)
def bo.m(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term))) -> List<&2, List<&2, Nat>>: Term.labels(bo.x(p), bo.ds(p), Nil{})
def bud.once.Goal(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), d0: Nat, s: Bk.Term) -> Type:
  @+w0: Affine(Lv.Term.uses(s, d0), bo.m(p)) -> O.Le(bo.b1(p, d0, s), List.append(&2, List<&2, Nat>, bo.b0(p, d0, s), Uses.once(Lv.Term.uses(s, d0), bo.m(p))))

def bud.once.Both(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), d0: Nat, a: Bk.Term, b: Bk.Term) -> Type:
  @+w0: Affine(Nat.add(Lv.Term.uses(a, d0), Lv.Term.uses(b, d0)), bo.m(p)) -> O.Le(List.append(&2, List<&2, Nat>, bo.b1(p, d0, a), bo.b1(p, d0, b)), List.append(&2, List<&2, Nat>, List.append(&2, List<&2, Nat>, bo.b0(p, d0, a), bo.b0(p, d0, b)), Uses.once(Nat.add(Lv.Term.uses(a, d0), Lv.Term.uses(b, d0)), bo.m(p))))

def bud.once.one(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +x: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, x)) -> bud.once.Goal(p, d0, x):
  iha(d0)

def bud.once.both(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +a: Bk.Term, +b: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, a), ihb: @+env: Nat -> bud.once.Goal(p, env, b)) -> bud.once.Both(p, d0, a, b):
  +w0 =>
    once.mix(bo.b1(p, d0, a), bo.b1(p, d0, b), bo.b0(p, d0, a), bo.b0(p, d0, b), Lv.Term.uses(a, d0), Lv.Term.uses(b, d0), bo.m(p), w0, iha(d0, affine.l(Lv.Term.uses(a, d0), Lv.Term.uses(b, d0), bo.m(p), w0)), ihb(d0, affine.r(Lv.Term.uses(a, d0), Lv.Term.uses(b, d0), bo.m(p), w0)))

def bud.once.let(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, z1), ihb: @+env: Nat -> bud.once.Goal(p, env, z2)) -> bud.once.Goal(p, d0, Bk.Term.Let{z0, z1, z2}):
  +w0 =>
    once.mix(Quan.part(z0, bo.b1(p, d0, z1)), bo.b1(p, 1n+d0, z2), Quan.part(z0, bo.b0(p, d0, z1)), bo.b0(p, 1n+d0, z2), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, 1n+d0), bo.m(p), w0, once.part(z0, bo.b1(p, d0, z1), bo.b0(p, d0, z1), Lv.Term.uses(z1, d0), bo.m(p), z => iha(d0, (%z : Affine(_, bo.m(p))
    affine.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, 1n+d0), bo.m(p), w0)))), ihb(1n+d0, affine.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, 1n+d0), bo.m(p), w0)))

def bud.once.lam(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +q0: Bk.Quan, +x: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, x)) -> bud.once.Goal(p, d0, Bk.Term.Lam{q0, x}):
  +w0 =>
    iha(1n+d0, w0)

def bud.once.app(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, z1), ihb: @+env: Nat -> bud.once.Goal(p, env, z2)) -> bud.once.Goal(p, d0, Bk.Term.App{z0, z1, z2}):
  +w0 =>
    once.mix(bo.b1(p, d0, z1), Quan.part(z0, bo.b1(p, d0, z2)), bo.b0(p, d0, z1), Quan.part(z0, bo.b0(p, d0, z2)), Lv.Term.uses(z1, d0), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d0)), bo.m(p), w0, iha(d0, affine.l(Lv.Term.uses(z1, d0), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d0)), bo.m(p), w0)), once.part(z0, bo.b1(p, d0, z2), bo.b0(p, d0, z2), Lv.Term.uses(z2, d0), bo.m(p), z => ihb(d0, (%z : Affine(_, bo.m(p))
    affine.r(Lv.Term.uses(z1, d0), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z2, d0)), bo.m(p), w0)))))

def bud.once.tup(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.once.Goal(p, env, z1), ihb: @+env: Nat -> bud.once.Goal(p, env, z2)) -> bud.once.Goal(p, d0, Bk.Term.Tup{z0, z1, z2}):
  +w0 =>
    once.mix(Quan.part(z0, bo.b1(p, d0, z1)), bo.b1(p, d0, z2), Quan.part(z0, bo.b0(p, d0, z1)), bo.b0(p, d0, z2), Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, d0), bo.m(p), w0, once.part(z0, bo.b1(p, d0, z1), bo.b0(p, d0, z1), Lv.Term.uses(z1, d0), bo.m(p), z => iha(d0, (%z : Affine(_, bo.m(p))
    affine.l(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, d0), bo.m(p), w0)))), ihb(d0, affine.r(Lv.Nat.when(Ev.Quan.live(z0), u => Lv.Term.uses(z1, d0)), Lv.Term.uses(z2, d0), bo.m(p), w0)))

def bud.once.Empty(p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), env: Nat) -> Type:
  @+w0: Affine(0n, bo.m(p)) -> O.Le(Nil{}, Nil{})

def bud.once.base(+ctx: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +env: Nat) -> bud.once.Empty(ctx, env):
  _ => {==}

def bud.once.ref(+ctx: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +env: Nat, +key: List<&2, Word(8n)>) -> bud.once.Goal(ctx, env, Bk.Term.Ref{key}):
  _ => {==}

def bud.once.var(+p: K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), +d0: Nat, +z0: Nat) -> bud.once.Goal(p, d0, Bk.Term.Var{z0}):
  _ => once.var(d0, z0, bo.ds(p), bo.e(p), bo.x(p))

# the variable at d: its labels come at most once
def bud.once(+t: Bk.Term, +ds: List<&2, Bk.Def>, +e: List<&2, Bk.Term>, +x: Bk.Term, +d: Nat, +w: Affine(Lv.Term.uses(t, d), Term.labels(x, ds, Nil{}))) -> O.Le(Term.bud(t, ds, Con{x, e}, d), List.append(&2, List<&2, Nat>, Term.bud(t, ds, e, 1n+d), Uses.once(Lv.Term.uses(t, d), Term.labels(x, ds, Nil{})))):
  Vt.term.live_ind(~K.P2(List<&2, Bk.Def>, K.P2(List<&2, Bk.Term>, Bk.Term)), ~Nat,
    ~bud.once.Goal, ~bud.once.Empty, ~bud.once.Goal, ~bud.once.Both,
    ~bud.once.base,
    ~bud.once.var,
    ~bud.once.ref,
    ~bud.once.one, ~bud.once.both, ~bud.once.let, ~bud.once.lam, ~bud.once.app, ~bud.once.tup,
    t, (ds, (e, x)), d, {==}, w)

# with nothing put in, there are no labels
def var.none(d: Nat, v: Nat, +ds: List<&2, Bk.Def>) -> {Var.bud(d, v, ds, Nil{}) == Nil{} : List<&2, List<&2, Nat>>}:
  match d v:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n+p 1n+w: var.none(p, w, ds)

def none.app(-a: List<&2, List<&2, Nat>>, -b: List<&2, List<&2, Nat>>, h: {a == Nil{} : List<&2, List<&2, Nat>>}, g: {b == Nil{} : List<&2, List<&2, Nat>>}) -> {List.append(&2, List<&2, Nat>, a, b) == Nil{} : List<&2, List<&2, Nat>>}:
  %Equal.sym(List<&2, List<&2, Nat>>, a, Nil{}, h) : {List.append(&2, List<&2, Nat>, _, b) == Nil{} : List<&2, List<&2, Nat>>}
  g

def none.part(q: Bk.Quan, -a: List<&2, List<&2, Nat>>, h: {a == Nil{} : List<&2, List<&2, Nat>>}) -> {Quan.part(q, a) == Nil{} : List<&2, List<&2, Nat>>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: h
    case Bk.Quan.Q2{}: h

def bud.none.Goal(ds0: List<&2, Bk.Def>, d0: Nat, s: Bk.Term) -> Type:
  {Term.bud(s, ds0, Nil{}, d0) == Nil{} : List<&2, List<&2, Nat>>}

def bud.none.Both(ds0: List<&2, Bk.Def>, d0: Nat, a: Bk.Term, b: Bk.Term) -> Type:
  {List.append(&2, List<&2, Nat>, Term.bud(a, ds0, Nil{}, d0), Term.bud(b, ds0, Nil{}, d0)) == Nil{} : List<&2, List<&2, Nat>>}

def bud.none.one(+ds0: List<&2, Bk.Def>, +d0: Nat, +x: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, x)) -> bud.none.Goal(ds0, d0, x):
  iha(d0)

def bud.none.both(+ds0: List<&2, Bk.Def>, +d0: Nat, +a: Bk.Term, +b: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, a), ihb: @+env: Nat -> bud.none.Goal(ds0, env, b)) -> bud.none.Both(ds0, d0, a, b):
  none.app(Term.bud(a, ds0, Nil{}, d0), Term.bud(b, ds0, Nil{}, d0), iha(d0), ihb(d0))

def bud.none.let(+ds0: List<&2, Bk.Def>, +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, z1), ihb: @+env: Nat -> bud.none.Goal(ds0, env, z2)) -> bud.none.Goal(ds0, d0, Bk.Term.Let{z0, z1, z2}):
  none.app(Quan.part(z0, Term.bud(z1, ds0, Nil{}, d0)), Term.bud(z2, ds0, Nil{}, 1n+d0), none.part(z0, Term.bud(z1, ds0, Nil{}, d0), iha(d0)), ihb(1n+d0))

def bud.none.lam(+ds0: List<&2, Bk.Def>, +d0: Nat, +q0: Bk.Quan, +x: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, x)) -> bud.none.Goal(ds0, d0, Bk.Term.Lam{q0, x}):
  iha(1n+d0)

def bud.none.app(+ds0: List<&2, Bk.Def>, +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, z1), ihb: @+env: Nat -> bud.none.Goal(ds0, env, z2)) -> bud.none.Goal(ds0, d0, Bk.Term.App{z0, z1, z2}):
  none.app(Term.bud(z1, ds0, Nil{}, d0), Quan.part(z0, Term.bud(z2, ds0, Nil{}, d0)), iha(d0), none.part(z0, Term.bud(z2, ds0, Nil{}, d0), ihb(d0)))

def bud.none.tup(+ds0: List<&2, Bk.Def>, +d0: Nat, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  iha: @+env: Nat -> bud.none.Goal(ds0, env, z1), ihb: @+env: Nat -> bud.none.Goal(ds0, env, z2)) -> bud.none.Goal(ds0, d0, Bk.Term.Tup{z0, z1, z2}):
  none.app(Quan.part(z0, Term.bud(z1, ds0, Nil{}, d0)), Term.bud(z2, ds0, Nil{}, d0), none.part(z0, Term.bud(z1, ds0, Nil{}, d0), iha(d0)), ihb(d0))

def bud.none.Empty(ctx: List<&2, Bk.Def>, env: Nat) -> Type:
  {Nil{} == Nil{} : List<&2, List<&2, Nat>>}

def bud.none.base(+ctx: List<&2, Bk.Def>, +env: Nat) -> bud.none.Empty(ctx, env):
  {==}

def bud.none.ref(+ctx: List<&2, Bk.Def>, +env: Nat, +key: List<&2, Word(8n)>) -> bud.none.Goal(ctx, env, Bk.Term.Ref{key}):
  {==}

def bud.none.var(+ds0: List<&2, Bk.Def>, +d0: Nat, +z0: Nat) -> bud.none.Goal(ds0, d0, Bk.Term.Var{z0}):
  var.none(d0, z0, ds0)

def bud.none(+t: Bk.Term, +ds: List<&2, Bk.Def>, +d: Nat) -> {Term.bud(t, ds, Nil{}, d) == Nil{} : List<&2, List<&2, Nat>>}:
  Vt.term.live_ind(~List<&2, Bk.Def>, ~Nat,
    ~bud.none.Goal, ~bud.none.Empty, ~bud.none.Goal, ~bud.none.Both,
    ~bud.none.base,
    ~bud.none.var,
    ~bud.none.ref,
    ~bud.none.one, ~bud.none.both, ~bud.none.let, ~bud.none.lam, ~bud.none.app, ~bud.none.tup,
    t, ds, d, {==})

def data.part(q: Bk.Quan, -a: List<&2, List<&2, Nat>>, -b: Bool, h: {Bool.or(Bool.not(Ev.Quan.live(q)), b) == True{} : Bool}, f: @y: {b == True{} : Bool} -> {a == Nil{} : List<&2, List<&2, Nat>>}) -> {Quan.part(q, a) == Nil{} : List<&2, List<&2, Nat>>}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: f(h)
    case Bk.Quan.Q2{}: f(h)

def data.if(b: Bool, xs: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match b:
    case True{}: xs
    case False{}: Nil{}

def data.none.tup(b: Bool, +z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term, +ds: List<&2, Bk.Def>, +eb: {Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2)) == b : Bool}, ih1: {data.if(Ev.Term.is_data(z1), Term.labels(z1, ds, Nil{})) == Nil{} : List<&2, List<&2, Nat>>}, ih2: {data.if(Ev.Term.is_data(z2), Term.labels(z2, ds, Nil{})) == Nil{} : List<&2, List<&2, Nat>>}) -> {data.if(b, List.append(&2, List<&2, Nat>, Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}))) == Nil{} : List<&2, List<&2, Nat>>}:
  match b:
    case False{}: {==}
    case True{}: none.app(Quan.part(z0, Term.labels(z1, ds, Nil{})), Term.labels(z2, ds, Nil{}), data.part(z0, Term.labels(z1, ds, Nil{}), Ev.Term.is_data(z1), K.and.l(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2), eb), y => (%y : {data.if(_, Term.labels(z1, ds, Nil{})) == Nil{} : List<&2, List<&2, Nat>>}; ih1)), (%K.and.r(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2), eb) : {data.if(_, Term.labels(z2, ds, Nil{})) == Nil{} : List<&2, List<&2, Nat>>}; ih2))

def data.none.go.view(u: Bk.Term) -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  ds0 => ys0 =>
    +u = u
    data.if(Ev.Term.is_data(u), Term.labels(u, ds0, ys0))

def data.none.go.Goal(term: Bk.Term, r: List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>) -> Type:
  @+ds0: List<&2, Bk.Def> -> @+ys0: List<&2, Maybe<&2, Nat>> -> {r(ds0, ys0) == Nil{} : List<&2, List<&2, Nat>>}

def data.none.go.tup(+z0: Bk.Quan, +z1: Bk.Term, +z2: Bk.Term,
  ih1: data.none.go.Goal(z1, data.none.go.view(z1)), ih2: data.none.go.Goal(z2, data.none.go.view(z2))) -> data.none.go.Goal(Bk.Term.Tup{z0, z1, z2}, data.none.go.view(Bk.Term.Tup{z0, z1, z2})):
  +ds0 => _ =>
    data.none.tup(Bool.and(Bool.or(Bool.not(Ev.Quan.live(z0)), Ev.Term.is_data(z1)), Ev.Term.is_data(z2)), z0, z1, z2, ds0, {==}, ih1(ds0, Nil{}), ih2(ds0, Nil{}))

def data.none.go.base(u: Bk.Term) -> List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>:
  _ => _ => Nil{}

def data.none.go.other(+u: Bk.Term) -> data.none.go.Goal(u, data.none.go.base(u)):
  _ => _ => {==}

def data.none.go(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>) -> {data.if(Ev.Term.is_data(t), Term.labels(t, ds, ys)) == Nil{} : List<&2, List<&2, Nat>>}:
  Vt.term.tup_ind(~(List<&2, Bk.Def> -> List<&2, Maybe<&2, Nat>> -> List<&2, List<&2, Nat>>), ~data.none.go.view,
    ~data.none.go.base, ~data.none.go.Goal,
    ~data.none.go.other, ~{==},
    ~data.none.go.tup, t)(ds, ys)

# Data has no labels
def data.none(+t: Bk.Term, +ds: List<&2, Bk.Def>, +ys: List<&2, Maybe<&2, Nat>>, +h: {Ev.Term.is_data(t) == True{} : Bool}) -> {Term.labels(t, ds, ys) == Nil{} : List<&2, List<&2, Nat>>}:
  %h : {data.if(_, Term.labels(t, ds, ys)) == Nil{} : List<&2, List<&2, Nat>>}
  data.none.go(t, ds, ys)

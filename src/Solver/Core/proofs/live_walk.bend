import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_called.bend as Cl
import ./live_ref.bend as Rf
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nu

# The walk of the live check
# ==========================

# What is to be walked
# --------------------

# a todo of the core with its term. leaf: it came from the case tree as a leaf, which Leafy tells of
type En is Data:
  En.tree{l: U32, g: L.Guard, ps: List<&2, L.Tag>, t: U32, T: Bk.Term}
  En.term{l: U32, g: L.Guard, k: Nat, top: Bool, leaf: Bool, t: U32, T: Bk.Term}

def Ens() -> Data:
  List<&2, En>

def td(es: Ens) -> L.Todo:
  match es:
    case Nil{}:
      L.Todo.nil{}
    case Con{En.tree{l, g, ps, t, T}, rest}:
      L.Todo.tree{l, g, ps, t, td(rest)}
    case Con{En.term{l, g, k, top, leaf, t, T}, rest}:
      L.Todo.term{l, g, top, t, td(rest)}

def its(-N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, es: Ens) -> Lt.Items:
  match es:
    case Nil{}:
      Nil{}
    case Con{En.tree{l, g, ps, t, T}, rest}:
      Con{Lt.It.tree{U32.to_nat(l), R.gd(N, ds, i, g, 0n), R.tgs(ps), T}, its(N, ds, i, rest)}
    case Con{En.term{l, g, k, top, leaf, t, T}, rest}:
      Con{Lt.It.term{U32.to_nat(l), R.gd(N, ds, i, g, k), top, T}, its(N, ds, i, rest)}

def En.l(en: En) -> U32:
  match en:
    case En.tree{l, g, ps, t, T}:
      l
    case En.term{l, g, k, top, leaf, t, T}:
      l

# no level is over l
def Es.le(es: Ens, +l: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{en, rest}:
      Bool.and(Nat.is_le(U32.to_nat(En.l(en)), l), Es.le(rest, l))

def Gn(g: L.Guard) -> U32:
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      n

def Glen(g: L.Guard) -> Nat:
  List.length(&2, Bool, L.Guard.cols(g))

# the guard g under k binders is good at the level l, with p turns left, of the most top
type GuardOk<-N: Mg.Names, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -k: Nat, -l: U32> is Data:
  GuardOk{hu: R.Under(g, k, l), ho: R.HitsOk(N, R.Ghits(g)), hn: {U32.to_nat(Gn(g)) == Glen(g) : Nat}, hm: R.Tr(Nat.is_le(Nat.add(Glen(g), p), most)), hl: R.Tr(Nat.is_le(U32.to_nat(l), P.Pow(d)))}

type TermOk<-T: Bk.Term, -l: Nat> is Data:
  TermOk{lo: R.Tr(Nat.is_le(Mg.Term.loose(T), l)), be: R.Tr(Mg.Term.below(T, 0n))}

# a leaf of the case tree whose kind does not tell that it is one
def Leaf.ok(leaf: Bool, -top: Bool, -t: U32) -> Data:
  match leaf:
    case True{}:
      Ar.Both<Bo.True(top), R.Tr(Bool.or(S.Ref.is(t, S.K.APP()), S.Ref.is(t, S.K.FLT())))>
    case False{}:
      Unit

def EnOk(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, en: En) -> Data:
  match en:
    case En.tree{l, g, ps, t, T}:
      Ar.Both<St.Is(c, w, t, T), Ar.Both<TermOk<T, U32.to_nat(l)>, GuardOk<St.Ctx.N(c), d, most, p, g, 0n, l>>>
    case En.term{l, g, k, top, leaf, t, T}:
      Ar.Both<St.Is(c, w, t, T), Ar.Both<TermOk<T, U32.to_nat(l)>, Ar.Both<GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, Leaf.ok(leaf, top, t)>>>

def EsOk(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, es: Ens) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+en, +rest}:
      Ar.Both<EnOk(c, d, most, w, p, en), Ar.Both<R.Tr(Es.le(rest, U32.to_nat(En.l(en)))), EsOk(c, d, most, w, p, rest)>>

# the leaf at the front is one
def Front(es: Ens) -> Data:
  match es:
    case Con{En.term{l, g, k, top, True{}, t, T}, rest}:
      R.Tr(Lt.Leafy(T))
    case _:
      Unit

# a walk of es that ends
def Trail(-c: St.Ctx, -d: Nat, -i: Nat, -us: Lf.Leaf<U32>, -es: Ens) -> Data:
  Ar.Both<Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, es)>, Front(es)>

# Fewer turns, more rows
# ----------------------

def less(+a: Nat, +p: Nat, +most: Nat, h: R.Tr(Nat.is_le(Nat.add(a, 1n+p), most))) -> R.Tr(Nat.is_le(Nat.add(a, p), most)):
  K.le.trans(Nat.add(a, p), Nat.add(a, 1n+p), most, K.le.mono(a, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), h)

def guard_less(-N: Mg.Names, -d: Nat, +most: Nat, +p: Nat, +g: L.Guard, -k: Nat, -l: U32, x: GuardOk<N, d, most, 1n+p, g, k, l>) -> GuardOk<N, d, most, p, g, k, l>:
  match x:
    case GuardOk{hu, ho, hn, hm, hl}:
      GuardOk{hu, ho, hn, less(Glen(g), p, most, hm), hl}

def en_on(-c: St.Ctx, -d: Nat, +most: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, +p: Nat, en: En, h: EnOk(c, d, most, w, 1n+p, en)) -> EnOk(c, d, most, w2, p, en):
  match en h:
    case En.tree{l, +g, ps, t, T} Ar.Both{pt, Ar.Both{x, y}}:
      Ar.Both{Sl.is_later(c, w, m, w2, m2, la, t, T, pt), Ar.Both{x, guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, y)}}
    case En.term{l, +g, k, top, leaf, t, T} Ar.Both{pt, Ar.Both{x, Ar.Both{y, z}}}:
      Ar.Both{Sl.is_later(c, w, m, w2, m2, la, t, T, pt), Ar.Both{x, Ar.Both{guard_less(St.Ctx.N(c), d, most, p, g, k, l, y), z}}}

# the rest of the todo after one turn
def es_on(-c: St.Ctx, -d: Nat, +most: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +p: Nat, es: Ens, h: EsOk(c, d, most, w, 1n+p, es)) -> EsOk(c, d, most, w2, p, es):
  match es h:
    case Nil{} h:
      Unit{}
    case Con{+en, +rest} Ar.Both{x, Ar.Both{y, z}}:
      Ar.Both{en_on(c, d, most, w, m, w2, m2, la, p, en, x), Ar.Both{y, es_on(c, d, most, w, m, w2, m2, la, p, rest, z)}}

def its_le(-N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, es: Ens, -l: Nat) -> R.Bl(Es.le(es, l), Lt.Its.le(its(N, ds, i, es), l)):
  match es:
    case Nil{}:
      {==}
    case Con{En.tree{+l2, g, ps, t, T}, +rest}:
      %its_le(N, ds, i, rest, l) : R.Bl(Bool.and(Nat.is_le(U32.to_nat(l2), l), Es.le(rest, l)), Bool.and(Nat.is_le(U32.to_nat(l2), l), _))
      {==}
    case Con{En.term{+l2, g, k, top, leaf, t, T}, +rest}:
      %its_le(N, ds, i, rest, l) : R.Bl(Bool.and(Nat.is_le(U32.to_nat(l2), l), Es.le(rest, l)), Bool.and(Nat.is_le(U32.to_nat(l2), l), _))
      {==}

def le_up(es: Ens, +l: Nat, h: R.Tr(Es.le(es, l))) -> R.Tr(Es.le(es, 1n+l)):
  match es:
    case Nil{}:
      {==}
    case Con{+en, +rest}:
      +h = h
      K.and.i(Nat.is_le(U32.to_nat(En.l(en)), 1n+l), Es.le(rest, 1n+l), K.le.succ(U32.to_nat(En.l(en)), l, K.and.l(Nat.is_le(U32.to_nat(En.l(en)), l), Es.le(rest, l), h)),
        le_up(rest, l, K.and.r(Nat.is_le(U32.to_nat(En.l(en)), l), Es.le(rest, l), h)))

# Turns
# -----

# one turn of the walk of es
type Step<-c: St.Ctx, -d: Nat, -most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -p: Nat, -r: L.Walk, -us: Lf.Leaf<U32>, -es: Ens> is Type:
  Turn.go{
    -w2: Mg.Rows, m2: St.M, us2: Lf.Leaf<U32>, es2: Ens, e: {r == L.Walk{0n, St.st(m2), Ar.arr(U32, us2), td(es2)} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    fu: P.Full(U32, d, us2), g2: EsOk(c, d, most, w2, p, es2), k: Trail(c, d, i, us2, es2) -> St.May<m2, Trail(c, d, i, us, es)>}
  Turn.end{-w2: Mg.Rows, m2: St.M, e: {r == L.Walk{1n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, q: Trail(c, d, i, us, es)}
  Turn.no{-w2: Mg.Rows, m2: St.M, e: {r == L.Walk{2n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>}

type Run<-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Data:
  Run{
    -w2: Mg.Rows, m2: St.M, us2: Lf.Leaf<U32>, b: Bool, e: {r == L.Lived{St.st(m2), Ar.arr(U32, us2), b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, fu: P.Full(U32, d, us2), q: St.If<b, St.May<m2, Q>>}

def run_halt(-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, us: Lf.Leaf<U32>, fu: P.Full(U32, d, us), -Q: Data, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Run<c, d, w, m, L.Lived{s, Ar.arr(U32, us), False{}}, Q>:
  match z:
    case Sl.Halted{m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : Run<c, d, w, m, L.Lived{_, Ar.arr(U32, us), False{}}, Q>
      Run{w, m2, us, False{}, {==}, ok, la, fu, St.If.no{{==}}}

def may_bind(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -A: Data, -B: Data, k: A -> St.May<m, B>, x: St.May<m2, A>) -> St.May<m2, B>:
  match x:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{a}:
      Sl.may_later(w, m, w2, m2, B, la, k(a))

def if_bind(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, -A: Data, -B: Data, k: A -> St.May<m, B>, b: Bool, x: St.If<b, St.May<m2, A>>) -> St.If<b, St.May<m2, B>>:
  match x:
    case St.If.no{e}:
      St.If.no{e}
    case St.If.yes{x}:
      St.If.yes{may_bind(w, m, w2, m2, la, A, B, k, x)}

def run_up(-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -r: L.Lived, -A: Data, -B: Data, k: A -> St.May<m2, B>, z: Run<c, d, w2, m2, r, A>) -> Run<c, d, w, m, r, B>:
  match z:
    case Run{w3, +m3, us3, +b, e, ok, +la2, fu, q}:
      Run{w3, m3, us3, b, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), fu, if_bind(w2, m2, w3, m3, la2, A, B, k, b, q)}

def run_end(p: Nat, way: Bool, -c: St.Ctx, -d: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, us: Lf.Leaf<U32>, fu: P.Full(U32, d, us), +self: U32, -Q: Data, q: St.If<way, St.May<m, Q>>) ->
  Run<c, d, w, m, L.Walk.go(p, L.Walk{Bool.pick(Nat, way, 1n, 2n), St.st(m), Ar.arr(U32, us), L.Todo.nil{}}, self), Q>:
  match p way:
    case 0n way:
      run_halt(c, d, w, m, us, fu, Q, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p True{}:
      Run{w, m, us, True{}, {==}, ok, Sl.later_refl(w, m), fu, q}
    case 1n+p False{}:
      Run{w, m, us, False{}, {==}, ok, Sl.later_refl(w, m), fu, q}

# Sizes
# -----

def most_l(a: Nat, b: Nat, l: Nat, h: R.Tr(Nat.is_le(Mg.Most(a, b), l))) -> R.Tr(Nat.is_le(a, l)):
  match a b l:
    case 0n b l:
      K.le.of_zero(l)
    case 1n+a 0n l:
      h
    case 1n+a 1n+b 0n:
      K.zero.succ(R.Tr(Nat.is_le(1n+a, 0n)), Mg.Most(a, b), Equal.sym(Nat, 1n+Mg.Most(a, b), 0n, K.le.zero(1n+Mg.Most(a, b), h)))
    case 1n+a 1n+b 1n+l:
      most_l(a, b, l, h)

def most_r(a: Nat, b: Nat, l: Nat, h: R.Tr(Nat.is_le(Mg.Most(a, b), l))) -> R.Tr(Nat.is_le(b, l)):
  match a b l:
    case 0n b l:
      h
    case 1n+a 0n l:
      K.le.of_zero(l)
    case 1n+a 1n+b 0n:
      K.zero.succ(R.Tr(Nat.is_le(1n+b, 0n)), Mg.Most(a, b), Equal.sym(Nat, 1n+Mg.Most(a, b), 0n, K.le.zero(1n+Mg.Most(a, b), h)))
    case 1n+a 1n+b 1n+l:
      most_r(a, b, l, h)

def under(a: Nat, +l: Nat, h: R.Tr(Nat.is_le(Nat.sub(a, 1n), l))) -> R.Tr(Nat.is_le(a, 1n+l)):
  match a:
    case 0n:
      {==}
    case 1n+a:
      (%K.sub.zero(a) : R.Tr(Nat.is_le(_, l)); h)

# parts of a term that is good at l
def two_go(+A: Bk.Term, +B: Bk.Term, +l: Nat, +lo: R.Tr(Nat.is_le(Mg.Most(Mg.Term.loose(A), Mg.Term.loose(B)), l)), +be: R.Tr(Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)))) -> Ar.Both<TermOk<A, l>, TermOk<B, l>>:
  Ar.Both{
    TermOk{most_l(Mg.Term.loose(A), Mg.Term.loose(B), l, lo), K.and.l(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), be)},
    TermOk{most_r(Mg.Term.loose(A), Mg.Term.loose(B), l, lo), K.and.r(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), be)}}

def bind_two(+A: Bk.Term, +B: Bk.Term, +l: Nat, +lo: R.Tr(Nat.is_le(Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n)), l)), +be: R.Tr(Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)))) -> Ar.Both<TermOk<A, l>, TermOk<B, 1n+l>>:
  +b = Nat.sub(Mg.Term.loose(B), 1n)
  Ar.Both{
    TermOk{most_l(Mg.Term.loose(A), b, l, lo), K.and.l(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), be)},
    TermOk{under(Mg.Term.loose(B), l, most_r(Mg.Term.loose(A), b, l, lo)), K.and.r(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), be)}}

def of_two(+A: Bk.Term, +B: Bk.Term, -T: Bk.Term, +l: Nat, el: {Mg.Term.loose(T) == Mg.Most(Mg.Term.loose(A), Mg.Term.loose(B)) : Nat}, eb: {Mg.Term.below(T, 0n) == Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)) : Bool}, x: TermOk<T, l>) -> Ar.Both<TermOk<A, l>, TermOk<B, l>>:
  match x:
    case TermOk{lo, be}:
      two_go(A, B, l, (%el : R.Tr(Nat.is_le(_, l)); lo), (%eb : R.Tr(_); be))

# a new variable is around B
def of_bind(+A: Bk.Term, +B: Bk.Term, -T: Bk.Term, +l: Nat, el: {Mg.Term.loose(T) == Mg.Most(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n)) : Nat}, eb: {Mg.Term.below(T, 0n) == Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)) : Bool}, x: TermOk<T, l>) -> Ar.Both<TermOk<A, l>, TermOk<B, 1n+l>>:
  match x:
    case TermOk{lo, be}:
      bind_two(A, B, l, (%el : R.Tr(Nat.is_le(_, l)); lo), (%eb : R.Tr(_); be))

def of_lam(+q: Bk.Quan, +B: Bk.Term, +l: Nat, x: TermOk<Bk.Term.Lam{q, B}, l>) -> TermOk<B, 1n+l>:
  match x:
    case TermOk{lo, be}:
      TermOk{under(Mg.Term.loose(B), l, lo), be}

def of_same(-A: Bk.Term, -T: Bk.Term, -l: Nat, el: {Mg.Term.loose(T) == Mg.Term.loose(A) : Nat}, eb: {Mg.Term.below(T, 0n) == Mg.Term.below(A, 0n) : Bool}, x: TermOk<T, l>) -> TermOk<A, l>:
  match x:
    case TermOk{lo, be}:
      TermOk{(%el : R.Tr(Nat.is_le(_, l)); lo), (%eb : R.Tr(_); be)}

def of_three(+A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +l: Nat, x: TermOk<Bk.Term.Rwt{A, B, C}, l>) -> Ar.Both<TermOk<A, l>, TermOk<C, l>>:
  match x:
    case TermOk{+lo, +be}:
      +a = Mg.Term.loose(A)
      +b = Nat.sub(Mg.Term.loose(B), 2n)
      Ar.Both{
        TermOk{most_l(a, b, l, most_l(Mg.Most(a, b), Mg.Term.loose(C), l, lo)), K.and.l(Mg.Term.below(A, 0n), Bool.and(Mg.Term.below(B, 0n), Mg.Term.below(C, 0n)), be)},
        TermOk{most_r(Mg.Most(a, b), Mg.Term.loose(C), l, lo), K.and.r(Mg.Term.below(B, 0n), Mg.Term.below(C, 0n), K.and.r(Mg.Term.below(A, 0n), Bool.and(Mg.Term.below(B, 0n), Mg.Term.below(C, 0n)), be))}}

def of_suc(-s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +l: Nat, x: TermOk<Mg.Suc(s, u, X), l>) -> TermOk<X, l>:
  match x:
    case TermOk{lo, be}:
      TermOk{most_l(Mg.Term.loose(X), 0n, l, lo), (%K.and.t(Mg.Term.below(X, 0n)) : R.Tr(_); be)}

def of_sucs(n: Nat, +s: Mg.Name, +u: Mg.Name, +X: Bk.Term, +l: Nat, x: TermOk<Mg.Sucs(n, s, u, X), l>) -> TermOk<X, l>:
  match n:
    case 0n:
      x
    case 1n++p:
      of_sucs(p, s, u, X, l, of_suc(s, u, Mg.Sucs(p, s, u, X), l, x))

def term_is(-T: Bk.Term, -T2: Bk.Term, -l: Nat, e: {T == T2 : Bk.Term}, x: TermOk<T, l>) -> TermOk<T2, l>:
  %e : TermOk<_, l>
  x

# Uses
# ----

def one_is(+x: U32, e: {U32.to_nat(x) == 1n : Nat}) -> {x == 1 : U32}:
  Equal.sym(U32, 1, x, Equal.trans(U32, 1, U.U(U32.to_nat(x)), x, (%Equal.sym(Nat, U32.to_nat(x), 1n, e) : {1 == U.U(_) : U32}; {==}), R.u_to(x)))

def use_go(x: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Lf.Leaf<U32>, +fu: P.Full(U32, d, us), +v: Nat, +ex: {U32.to_nat(P.At(U32, us, U.U(v))) == x : Nat}, +es2: Ens, g2: EsOk(c, d, most, w, p, es2), -es: Ens,
  k: @us2: Lf.Leaf<U32> -> @s: Lt.Spent<us, v, us2> -> @t: Trail(c, d, i, us2, es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Use.go(x, St.st(m), Ar.arr(U32, us), U.U(v), td(es2)), us, es>:
  match x:
    case 0n:
      Turn.no{w, m, {==}, ok, Sl.later_refl(w, m)}
    case 1n+0n:
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, us), U.U(v), 0), Ar.arr(U32, P.With(U32, us, U.U(v), 0)), P.set_is(U32, us, U.U(v), 0)) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), _, td(es2)), us, es>
      Turn.go{w, m, P.With(U32, us, U.U(v), 0), es2, {==}, ok, Sl.later_refl(w, m), P.with_full(U32, d, us, U.U(v), 0, fu), g2,
        k(P.With(U32, us, U.U(v), 0), Lt.Spent.last{one_is(P.At(U32, us, U.U(v)), ex), {==}})}
    case 1n+1n+x:
      Turn.go{w, m, us, es2, {==}, ok, Sl.later_refl(w, m), fu, g2, k(us, Lt.Spent.many{x, ex, {==}})}

# a use of the variable of the level v
def use_of(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Lf.Leaf<U32>, +fu: P.Full(U32, d, us), +v: Nat, +es2: Ens, g2: EsOk(c, d, most, w, p, es2), -es: Ens,
  k: @us2: Lf.Leaf<U32> -> @s: Lt.Spent<us, v, us2> -> @t: Trail(c, d, i, us2, es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), U.U(v), td(es2)), us, es>:
  %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, us), U.U(v)), (Ar.arr(U32, us), P.At(U32, us, U.U(v))), P.get_is(U32, us, U.U(v))) : Step<c, d, most, i, w, m, p, L.Use.got(_, St.st(m), U.U(v), td(es2)), us, es>
  use_go(U32.to_nat(P.At(U32, us, U.U(v))), c, d, most, i, w, m, ok, p, us, fu, v, {==}, es2, g2, es, k)

# New variables
# -------------

def lt_uses(+d: Nat, +hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), +l: U32, h: R.Tr(U32.is_lt(l, U.U(P.Pow(d))))) -> R.Tr(Nat.is_lt(U32.to_nat(l), P.Pow(d))):
  %U321.to.from(P.Pow(d), hd) : R.Tr(Nat.is_lt(U32.to_nat(l), _))
  %R.lt_u(l, U.U(P.Pow(d))) : R.Tr(_)
  h

def inc_level(+d: Nat, +hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), +l: U32, +h: R.Tr(U32.is_lt(l, U.U(P.Pow(d))))) -> {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}:
  Cl.inc_to(l, N.fits.le(Nu.n32(), 1n+U32.to_nat(l), P.Pow(d), K.lt.le(U32.to_nat(l), P.Pow(d), lt_uses(d, hd, l, h)), hd))

def bind_no(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -p: Nat, -us: Lf.Leaf<U32>, -es: Ens, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Step<c, d, most, i, w, m, p, L.Walk.no(s, Ar.arr(U32, us)), us, es>:
  match z:
    case Sl.Halted{m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : Step<c, d, most, i, w, m, p, L.Walk.no(_, Ar.arr(U32, us)), us, es>
      Turn.no{w, m2, {==}, ok, la}

def bind_go(b: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Lf.Leaf<U32>, +fu: P.Full(U32, d, us), +l: U32, +eb: {U32.is_lt(l, U.U(P.Pow(d))) == b : Bool}, +q: U32, +es2: Ens, -es: Ens,
  g2: R.Tr(U32.is_lt(l, U.U(P.Pow(d)))) -> EsOk(c, d, most, w, p, es2),
  k: @h: R.Tr(U32.is_lt(l, U.U(P.Pow(d)))) -> @t: Trail(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), q), es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Walk.bind.if(b, St.st(m), Ar.arr(U32, us), l, q, td(es2)), us, es>:
  match b:
    case False{}:
      bind_no(c, d, most, i, w, m, p, us, es, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case True{}:
      +v = U32.to_nat(l)
      %R.u_to(l) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Array.set(U32, Ar.arr(U32, us), _, q), td(es2)), us, es>
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, us), U.U(v), q), Ar.arr(U32, P.With(U32, us, U.U(v), q)), P.set_is(U32, us, U.U(v), q)) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), _, td(es2)), us, es>
      Turn.go{w, m, P.With(U32, us, U.U(v), q), es2, {==}, ok, Sl.later_refl(w, m), P.with_full(U32, d, us, U.U(v), q, fu), g2(eb), k(eb)}

def bind(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Lf.Leaf<U32>, +fu: P.Full(U32, d, us), +l: U32, +q: U32, +es2: Ens, -es: Ens,
  g2: R.Tr(U32.is_lt(l, U.U(P.Pow(d)))) -> EsOk(c, d, most, w, p, es2),
  k: @h: R.Tr(U32.is_lt(l, U.U(P.Pow(d)))) -> @t: Trail(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), q), es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Walk.bind(St.st(m), Ar.arr(U32, us), l, q, td(es2)), us, es>:
  %Equal.sym(Array<U32> & U32, Array.size(U32, Ar.arr(U32, us)), (Ar.arr(U32, us), P.Size(U32, us)), P.size_go(U32, us)) : Step<c, d, most, i, w, m, p, L.Walk.bind.sized(_, St.st(m), l, q, td(es2)), us, es>
  %Equal.sym(U32, P.Size(U32, us), U.U(P.Pow(d)), P.full_size(U32, d, us, fu)) : Step<c, d, most, i, w, m, p, L.Walk.bind.if(U32.is_lt(l, _), St.st(m), Ar.arr(U32, us), l, q, td(es2)), us, es>
  bind_go(U32.is_lt(l, U.U(P.Pow(d))), c, d, most, i, w, m, ok, p, us, fu, l, {==}, q, es2, es, g2, k)

# Adding to a todo
# ----------------

# es with a level of l at most, all good
def Rest(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, l: Nat, es: Ens) -> Data:
  Ar.Both<R.Tr(Es.le(es, l)), EsOk(c, d, most, w, p, es)>

def add(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -k: Nat, -top: Bool, -t: U32, -T: Bk.Term, -es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  Rest(c, d, most, w, p, U32.to_nat(l), Con{En.term{l, g, k, top, False{}, t, T}, es}):
  Ar.Both{
    Lt.and2(Nat.is_le(U32.to_nat(l), U32.to_nat(l)), Es.le(es, U32.to_nat(l)), K.le.refl(U32.to_nat(l)), R.fst(R.Tr(Es.le(es, U32.to_nat(l))), EsOk(c, d, most, w, p, es), r)),
    Ar.Both{Ar.Both{pt, Ar.Both{x, Ar.Both{y, Unit{}}}}, r}}

def Ifs(b: Bool, en: En, es: Ens) -> Ens:
  match b:
    case True{}:
      Con{en, es}
    case False{}:
      es

def add_if(b: Bool, -c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  Rest(c, d, most, w, p, U32.to_nat(l), Ifs(b, En.term{l, g, k, True{}, False{}, t, T}, es)):
  match b:
    case True{}:
      add(c, d, most, w, p, l, g, k, True{}, t, T, es, pt, x, y, r)
    case False{}:
      r

def td_if(b: Bool, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens) -> {td(Ifs(b, En.term{l, g, k, True{}, False{}, t, T}, es)) == L.Todo.if(b, l, g, t, td(es)) : L.Todo}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def its_if(b: Bool, -N: Mg.Names, -ds: Ctx.Defs(), -i: Nat, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens) ->
  {its(N, ds, i, Ifs(b, En.term{l, g, k, True{}, False{}, t, T}, es)) == Lt.Live.if(b, U32.to_nat(l), R.gd(N, ds, i, g, k), T, its(N, ds, i, es)) : Lt.Items}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the live bit of a row's quantity
def live_of(+q: U32) -> R.Bl(S.Quan.live(S.Quan.of(q)), Ev.Quan.live(Mg.Quan.of(q))):
  Cl.live_nat(S.Quan.of(q))

# the same guard under one more binder
def bound(+depth: U32, +k: Nat, -l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, h: {U32.to_nat(l) == Nat.add(U32.to_nat(depth), k) : Nat}) -> {U32.to_nat(U32.inc(l)) == Nat.add(U32.to_nat(depth), 1n+k) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), Nat.add(U32.to_nat(depth), 1n+k), e,
    (%Equal.sym(Nat, U32.to_nat(l), Nat.add(U32.to_nat(depth), k), h) : {1n+_ == Nat.add(U32.to_nat(depth), 1n+k) : Nat}; Equal.sym(Nat, Nat.add(U32.to_nat(depth), 1n+k), 1n+Nat.add(U32.to_nat(depth), k), K.add.succ(U32.to_nat(depth), k))))

def guard_bind(-c: St.Ctx, +d: Nat, +hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), -most: Nat, -p: Nat, +g: L.Guard, +k: Nat, +l: U32, +h: R.Tr(U32.is_lt(l, U.U(P.Pow(d)))), y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>) -> GuardOk<St.Ctx.N(c), d, most, p, g, 1n+k, U32.inc(l)>:
  match y:
    case GuardOk{hu, ho, hn, hm, hl}:
      GuardOk{bound(R.Gdepth(g), k, l, inc_level(d, hd, l, h), hu), ho, hn, hm,
        (%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), inc_level(d, hd, l, h)) : R.Tr(Nat.is_le(_, P.Pow(d))); K.lt.le(U32.to_nat(l), P.Pow(d), lt_uses(d, hd, l, h)))}

def le_inc(es: Ens, +l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, h: R.Tr(Es.le(es, U32.to_nat(l)))) -> R.Tr(Es.le(es, U32.to_nat(U32.inc(l)))):
  %Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), e) : R.Tr(Es.le(es, _))
  le_up(es, U32.to_nat(l), h)

# the body of a binder at the front
def add_bind(-c: St.Ctx, +d: Nat, +hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, +g: L.Guard, +k: Nat, -t: U32, -T: Bk.Term, +es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, 1n+U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es), +h: R.Tr(U32.is_lt(l, U.U(P.Pow(d))))) ->
  EsOk(c, d, most, w, p, Con{En.term{U32.inc(l), g, 1n+k, True{}, False{}, t, T}, es}):
  +e = inc_level(d, hd, l, h)
  Ar.Both{
    Ar.Both{pt, Ar.Both{(%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), e) : TermOk<T, _>; x), Ar.Both{guard_bind(c, d, hd, most, p, g, k, l, h, y), Unit{}}}},
    Ar.Both{le_inc(es, l, e, R.fst(R.Tr(Es.le(es, U32.to_nat(l))), EsOk(c, d, most, w, p, es), r)), R.snd(R.Tr(Es.le(es, U32.to_nat(l))), EsOk(c, d, most, w, p, es), r)}}

# its items, as the kernel's binder gives them
def bind_its(-c: St.Ctx, -d: Nat, -i: Nat, -us: Lf.Leaf<U32>, -l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, +g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens,
  x: Trail(c, d, i, us, Con{En.term{U32.inc(l), g, 1n+k, True{}, False{}, t, T}, es})) ->
  Lt.Trace<d, us, Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), None{}), True{}, T}, its(St.Ctx.N(c), St.Ctx.ds(c), i, es)}>:
  match x:
    case Ar.Both{x, y}:
      %Equal.sym(Lv.Guard, Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), None{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 1n+k), R.gd_bind(St.Ctx.N(c), St.Ctx.ds(c), i, g, k)) :
        Lt.Trace<d, us, Con{Lt.It.term{1n+U32.to_nat(l), _, True{}, T}, its(St.Ctx.N(c), St.Ctx.ds(c), i, es)}>
      %e : Lt.Trace<d, us, Con{Lt.It.term{_, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 1n+k), True{}, T}, its(St.Ctx.N(c), St.Ctx.ds(c), i, es)}>
      x

# Terms
# -----

# L.Term.way of a number of the kind kd
def Tway(+kd: U32) -> Nat:
  Bool.pick(Nat, U32.is_eq(kd, S.K.VAR()), 0n, Bool.pick(Nat, L.Kind.has_live(kd), 1n, 2n))

def calls_if(top: Bool, -T: Bk.Term, -G: Lv.Guard, h: Lt.Calls(True{}, T, G)) -> Lt.Calls(top, T, G):
  match top:
    case True{}:
      h
    case False{}:
      Unit{}

def LeafK(+kd: U32) -> Bool:
  Bool.or(U32.is_eq(kd, S.K.APP()), U32.is_eq(kd, S.K.FLT()))

# no other kind is at a leaf that is not known to be one
def front_no(leaf: Bool, -l: U32, -g: L.Guard, -k: Nat, -top: Bool, -t: U32, -T: Bk.Term, -rest: Ens, e: R.Fa(LeafK(S.Ref.kind(t))), x: Leaf.ok(leaf, top, t)) -> Front(Con{En.term{l, g, k, top, leaf, t, T}, rest}):
  match leaf x:
    case False{} x:
      Unit{}
    case True{} Ar.Both{et, h}:
      K.ff(Front(Con{En.term{l, g, k, top, True{}, t, T}, rest}), (%e : Bo.True(_); h))

type WkH is Data:
  WkH{d: Nat, most: Nat, p: Nat, l: U32, g: L.Guard, kk: Nat, top: Bool, leaf: Bool, t: U32, rest: Ens}

type WkE<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -us: Lf.Leaf<U32>, -d: Nat, -most: Nat, -p: Nat, -l: U32, -g: L.Guard, -kk: Nat, -rest: Ens> is Data:
  WkE{hd: R.Tr(N.fits(32n, P.Pow(d))), ok: St.Ok<c, w, m>, fu: P.Full(U32, d, us), gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, gr: Rest(c, d, most, w, p, U32.to_nat(l), rest)}

def WkEnv(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -us: Lf.Leaf<U32>, u: WkH) -> Data:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      WkE<c, w, m, us, d, most, p, l, g, kk, rest>

def WkGo(-c: St.Ctx, -i: Nat, -w: Mg.Rows, -m: St.M, -us: Lf.Leaf<U32>, u: WkH, -T: Bk.Term) -> Type:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>

def WkStep(-c: St.Ctx, -i: Nat, -w: Mg.Rows, -m: St.M, -us: Lf.Leaf<U32>, u: WkH, -r: L.Walk, -T: Bk.Term) -> Type:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      Step<c, d, most, i, w, m, p, r, us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>

def WkH_d(u: WkH) -> Nat:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      d

def WkH_most(u: WkH) -> Nat:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      most

def WkH_p(u: WkH) -> Nat:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      p

def WkH_l(u: WkH) -> U32:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      l

def WkH_g(u: WkH) -> L.Guard:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      g

def WkH_kk(u: WkH) -> Nat:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      kk

def WkH_top(u: WkH) -> Bool:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      top

def WkT(u: WkH) -> U32:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      t

def WkRest(u: WkH) -> Ens:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      rest

def WkL(u: WkH) -> Nat:
  U32.to_nat(WkH_l(u))

def WkLeaf(u: WkH) -> Data:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      Leaf.ok(leaf, top, t)

def WkGd(+c: St.Ctx, i: Nat, +u: WkH) -> Lv.Guard:
  R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, WkH_g(u), WkH_kk(u))

def WkIts(-c: St.Ctx, -i: Nat, u: WkH) -> Lt.Items:
  its(St.Ctx.N(c), St.Ctx.ds(c), i, WkRest(u))

def WkFront(u: WkH, T: Bk.Term) -> Data:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      Front(Con{En.term{l, g, kk, top, leaf, t, T}, rest})

def WkCalls(-c: St.Ctx, -i: Nat, u: WkH, T: Bk.Term) -> Data:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      Lt.Calls(top, T, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk))

def WkRow(+m: St.M, +us: Lf.Leaf<U32>, +u: WkH, k: Nat, mm: U32, a: U32, b: U32, e: U32) -> L.Walk:
  L.Term.row(k, S.View{St.st(m), mm, a, b, e}, Ar.arr(U32, us), WkH_l(u), WkH_g(u), td(WkRest(u)))

def WkOne(+u: WkH, top2: Bool, a: U32, X: Bk.Term) -> En:
  En.term{WkH_l(u), WkH_g(u), WkH_kk(u), top2, False{}, a, X}

def mkH(d: Nat, most: Nat, p: Nat, l: U32, g: L.Guard, kk: Nat, top: Bool, leaf: Bool, t: U32, rest: Ens) -> WkH:
  WkH{d, most, p, l, g, kk, top, leaf, t, rest}

def mkE(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -us: Lf.Leaf<U32>, -d: Nat, -most: Nat, -p: Nat, -l: U32, -g: L.Guard, -kk: Nat, -rest: Ens, hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), ok: St.Ok<c, w, m>, fu: P.Full(U32, d, us), gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, gr: Rest(c, d, most, w, p, U32.to_nat(l), rest)) -> WkE<c, w, m, us, d, most, p, l, g, kk, rest>:
  WkE{hd, ok, fu, gg, gr}

def t_id(T: Bk.Term) -> Bk.Term:
  T

def e_con(en: En, rest: Ens) -> Ens:
  Con{en, rest}

def on_way(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, u: WkH, +k: Nat, +w0: Nat, -T: Bk.Term, -T2: Bk.Term, eq: {T == T2 : Bk.Term}, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ew: {Tway(U.U(k)) == w0 : Nat}, x: WkStep(c, i, w, m, us, u, L.Term.go(w0, St.st(m), Ar.arr(U32, us), WkH_l(u), WkH_g(u), WkT(u), td(WkRest(u))), T2)) -> WkGo(c, i, w, m, us, u, T):
  match u:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest}:
      %Equal.sym(Bk.Term, T, T2, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      %Equal.sym(Nat, Tway(U.U(k)), w0, ew) : Step<c, d, most, i, w, m, p, L.Term.go(_, St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      x

def on_row(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, u: WkH, env: WkEnv(c, w, m, us, u), +k: Nat, +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, -T2: Bk.Term, eq: {T == T2 : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ekn: {U32.to_nat(U.U(k)) == k : Nat}, ew: {Tway(U.U(k)) == 1n : Nat}, x: WkStep(c, i, w, m, us, u, WkRow(m, us, u, k, mm, a, b, e), T2)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      %Equal.sym(Bk.Term, T, T2, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      %Equal.sym(Nat, Tway(U.U(k)), 1n, ew) : Step<c, d, most, i, w, m, p, L.Term.go(_, St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      %Equal.sym(Nat, U32.to_nat(U.U(k)), k, ekn) : Step<c, d, most, i, w, m, p, L.Term.row(_, S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(k, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>
      x

def part_may(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, u: WkH, env: WkEnv(c, w, m, us, u), +T: Bk.Term, +es2: Ens, -r: L.Walk, er: {r == L.Walk.on(St.st(m), Ar.arr(U32, us), td(es2)) : L.Walk}, g2: EsOk(c, WkH_d(u), WkH_most(u), w, WkH_p(u), es2), hp: R.Tr(Lt.Plain(T)), ep: {Lt.Parts(T, WkL(u), WkGd(c, i, u), WkIts(c, i, u)) == its(St.Ctx.N(c), St.Ctx.ds(c), i, es2) : Lt.Items}, hq: St.May<m, Ar.Both<WkCalls(c, i, u, T), WkFront(u, T)>>) -> WkStep(c, i, w, m, us, u, r, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      %Equal.sym(L.Walk, r, L.Walk.on(St.st(m), Ar.arr(U32, us), td(es2)), er) : Step<c, d, most, i, w, m, p, _, us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>
      Turn.go{w, m, us, es2, {==}, ok, Sl.later_refl(w, m), fu, g2,
        x => Cp.may_map(m, Ar.Both<Lt.Calls(top, T, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, T}, rest})>, Trail(c, d, i, us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}),
          +h => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, T, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, hp, R.fst(Lt.Calls(top, T, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, T}, rest}), h), (%Equal.sym(Lt.Items, Lt.Parts(T, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), its(St.Ctx.N(c), St.Ctx.ds(c), i, es2), ep) : Lt.Trace<d, us, _>; R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, es2)>, Front(es2), x))}, R.snd(Lt.Calls(top, T, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, T}, rest}), h)}, hq)}

def wk_front_no(u: WkH, -T: Bk.Term, +k: Nat, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ef: R.Fa(LeafK(U.U(k))), lok: WkLeaf(u)) -> WkFront(u, T):
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      front_no(leaf, l, g, kk, top, t, T, rest, (%ek : R.Fa(LeafK(_)); ef), lok)

def wk_yes_cf(-c: St.Ctx, -i: Nat, -m: St.M, u: WkH, -T: Bk.Term, +k: Nat, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ef: R.Fa(LeafK(U.U(k))), ec: Lt.Calls(True{}, T, WkGd(c, i, u)), lok: WkLeaf(u)) -> St.May<m, Ar.Both<WkCalls(c, i, u, T), WkFront(u, T)>>:
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      St.May.yes{Ar.Both{calls_if(top, T, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), ec), front_no(leaf, l, g, kk, top, t, T, rest, (%ek : R.Fa(LeafK(_)); ef), lok)}}

def term_noop(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +k: Nat, -T: Bk.Term, +T2: Bk.Term, eq: {T == T2 : Bk.Term}, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ew: {Tway(U.U(k)) == 2n : Nat}, ef: R.Fa(LeafK(U.U(k))), hp: R.Tr(Lt.Plain(T2)), ep: {Lt.Parts(T2, WkL(u), WkGd(c, i, u), WkIts(c, i, u)) == WkIts(c, i, u) : Lt.Items}, ec: Lt.Calls(True{}, T2, WkGd(c, i, u)), lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      on_way(c, i, w, m, us, u0, k, 2n, T, T2, eq, ek, ew,
        part_may(c, i, w, m, us, u0, e0, T2, rest, L.Walk.on(St.st(m), Ar.arr(U32, us), td(rest)), {==}, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr), hp, ep, wk_yes_cf(c, i, m, u0, T2, k, ek, ef, ec, lok)))

def term_one(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +k: Nat, +mm: U32, +a: U32, +b: U32, +e: U32, +a1: U32, -T: Bk.Term, +T2: Bk.Term, +X: Bk.Term, eq: {T == T2 : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a1, X), +gx: TermOk<X, WkL(u)>, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ekn: {U32.to_nat(U.U(k)) == k : Nat}, ew: {Tway(U.U(k)) == 1n : Nat}, er: {WkRow(m, us, u, k, mm, a, b, e) == L.Walk.on(St.st(m), Ar.arr(U32, us), td(Con{WkOne(u, True{}, a1, X), WkRest(u)})) : L.Walk}, ef: R.Fa(LeafK(U.U(k))), hp: R.Tr(Lt.Plain(T2)), ep: {Lt.Parts(T2, WkL(u), WkGd(c, i, u), WkIts(c, i, u)) == its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{WkOne(u, True{}, a1, X), WkRest(u)}) : Lt.Items}, ec: Lt.Calls(True{}, T2, WkGd(c, i, u)), lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +es2 = e_con(En.term{l, g, kk, True{}, False{}, a1, X}, rest)
      on_row(c, i, w, m, us, u0, e0, k, mm, a, b, e, T, T2, eq, r, ek, ekn, ew,
        part_may(c, i, w, m, us, u0, e0, T2, es2, WkRow(m, us, u0, k, mm, a, b, e), er, R.snd(R.Tr(Es.le(es2, U32.to_nat(l))), EsOk(c, d, most, w, p, es2), add(c, d, most, w, p, l, g, kk, True{}, a1, X, rest, px, gx, gg, gr)), hp, ep, wk_yes_cf(c, i, m, u0, T2, k, ek, ef, ec, lok)))

def term_two(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +k: Nat, +mm: U32, +a: U32, +b: U32, +e: U32, +a1: U32, +a2: U32, -T: Bk.Term, +T2: Bk.Term, +X: Bk.Term, +Y: Bk.Term, eq: {T == T2 : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a1, X), +py: St.Is(c, w, a2, Y), +gxy: Ar.Both<TermOk<X, WkL(u)>, TermOk<Y, WkL(u)>>, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ekn: {U32.to_nat(U.U(k)) == k : Nat}, ew: {Tway(U.U(k)) == 1n : Nat}, er: {WkRow(m, us, u, k, mm, a, b, e) == L.Walk.on(St.st(m), Ar.arr(U32, us), td(Con{WkOne(u, True{}, a1, X), Con{WkOne(u, True{}, a2, Y), WkRest(u)}})) : L.Walk}, ef: R.Fa(LeafK(U.U(k))), hp: R.Tr(Lt.Plain(T2)), ep: {Lt.Parts(T2, WkL(u), WkGd(c, i, u), WkIts(c, i, u)) == its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{WkOne(u, True{}, a1, X), Con{WkOne(u, True{}, a2, Y), WkRest(u)}}) : Lt.Items}, ec: Lt.Calls(True{}, T2, WkGd(c, i, u)), lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +es1 = e_con(En.term{l, g, kk, True{}, False{}, a2, Y}, rest)
      +es2 = e_con(En.term{l, g, kk, True{}, False{}, a1, X}, es1)
      +r1 = add(c, d, most, w, p, l, g, kk, True{}, a2, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, gr)
      +r2 = add(c, d, most, w, p, l, g, kk, True{}, a1, X, es1, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, r1)
      on_row(c, i, w, m, us, u0, e0, k, mm, a, b, e, T, T2, eq, r, ek, ekn, ew,
        part_may(c, i, w, m, us, u0, e0, T2, es2, WkRow(m, us, u0, k, mm, a, b, e), er, R.snd(R.Tr(Es.le(es2, U32.to_nat(l))), EsOk(c, d, most, w, p, es2), r2), hp, ep, wk_yes_cf(c, i, m, u0, T2, k, ek, ef, ec, lok)))

def term_13(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +eq: {T == Bk.Term.Tup{Mg.Quan.of(mm), X, Y} : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(13n) == S.Ref.kind(WkT(u)) : U32}, +gt: TermOk<T, WkL(u)>, lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +T2 = t_id(Bk.Term.Tup{Mg.Quan.of(mm), X, Y})
      +gxy = of_two(X, Y, T2, U32.to_nat(l), {==}, {==}, term_is(T, T2, U32.to_nat(l), eq, gt))
      +lv = S.Quan.live(S.Quan.of(mm))
      +es1 = e_con(En.term{l, g, kk, True{}, False{}, b, Y}, rest)
      +es2 = Ifs(lv, En.term{l, g, kk, True{}, False{}, a, X}, es1)
      +r2 = add_if(lv, c, d, most, w, p, l, g, kk, a, X, es1, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, add(c, d, most, w, p, l, g, kk, True{}, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, gr))
      +er = Equal.sym(L.Walk, L.Walk.on(St.st(m), Ar.arr(U32, us), td(es2)), WkRow(m, us, u0, 13n, mm, a, b, e), Equal.cong(L.Todo, L.Walk, z => L.Walk.on(St.st(m), Ar.arr(U32, us), z), td(es2), L.Todo.if(lv, l, g, a, td(es1)), td_if(lv, l, g, kk, a, X, es1)))
      +ep = Equal.sym(Lt.Items, its(St.Ctx.N(c), St.Ctx.ds(c), i, es2), Lt.Parts(T2, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), Equal.trans(Lt.Items, its(St.Ctx.N(c), St.Ctx.ds(c), i, es2), Lt.Live.if(lv, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, es1)), Lt.Parts(T2, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), its_if(lv, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, es1), Equal.cong(Bool, Lt.Items, z => Lt.Live.if(z, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, es1)), lv, Ev.Quan.live(Mg.Quan.of(mm)), live_of(mm))))
      on_row(c, i, w, m, us, u0, e0, 13n, mm, a, b, e, T, T2, eq, r, ek, {==}, {==},
        part_may(c, i, w, m, us, u0, e0, T2, es2, WkRow(m, us, u0, 13n, mm, a, b, e), er, R.snd(R.Tr(Es.le(es2, U32.to_nat(l))), EsOk(c, d, most, w, p, es2), r2), {==}, ep, wk_yes_cf(c, i, m, u0, T2, 13n, ek, {==}, Unit{}, lok)))

def term_app(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +k: Nat, +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +eq: {T == Bk.Term.App{Mg.Quan.of(mm), X, Y} : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, ekn: {U32.to_nat(U.U(k)) == k : Nat}, ew: {Tway(U.U(k)) == 1n : Nat}, er0: {WkRow(m, us, u, k, mm, a, b, e) == L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{WkH_l(u), WkH_g(u), False{}, a, L.Todo.if(S.Quan.live(S.Quan.of(mm)), WkH_l(u), WkH_g(u), b, td(WkRest(u)))}) : L.Walk}, +gt: TermOk<T, WkL(u)>, hq: St.May<m, Ar.Both<WkCalls(c, i, u, Bk.Term.App{Mg.Quan.of(mm), X, Y}), WkFront(u, Bk.Term.App{Mg.Quan.of(mm), X, Y})>>) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +T2 = t_id(Bk.Term.App{Mg.Quan.of(mm), X, Y})
      +gxy = of_two(X, Y, T2, U32.to_nat(l), {==}, {==}, term_is(T, T2, U32.to_nat(l), eq, gt))
      +lv = S.Quan.live(S.Quan.of(mm))
      +es1 = Ifs(lv, En.term{l, g, kk, True{}, False{}, b, Y}, rest)
      +es2 = e_con(En.term{l, g, kk, False{}, False{}, a, X}, es1)
      +r2 = add(c, d, most, w, p, l, g, kk, False{}, a, X, es1, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, add_if(lv, c, d, most, w, p, l, g, kk, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, gxy), gg, gr))
      +er = Equal.trans(L.Walk, WkRow(m, us, u0, k, mm, a, b, e), L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, L.Todo.if(lv, l, g, b, td(rest))}), L.Walk.on(St.st(m), Ar.arr(U32, us), td(es2)), er0, Equal.sym(L.Walk, L.Walk.on(St.st(m), Ar.arr(U32, us), td(es2)), L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, L.Todo.if(lv, l, g, b, td(rest))}), Equal.cong(L.Todo, L.Walk, z => L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, z}), td(es1), L.Todo.if(lv, l, g, b, td(rest)), td_if(lv, l, g, kk, b, Y, rest))))
      +ep = Equal.sym(Lt.Items, its(St.Ctx.N(c), St.Ctx.ds(c), i, es2), Lt.Parts(T2, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), Equal.cong(Lt.Items, Lt.Items, z => Con{Lt.It.term{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), False{}, X}, z}, its(St.Ctx.N(c), St.Ctx.ds(c), i, es1), Lt.Live.if(Ev.Quan.live(Mg.Quan.of(mm)), U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), Equal.trans(Lt.Items, its(St.Ctx.N(c), St.Ctx.ds(c), i, es1), Lt.Live.if(lv, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), Lt.Live.if(Ev.Quan.live(Mg.Quan.of(mm)), U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), its_if(lv, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, b, Y, rest), Equal.cong(Bool, Lt.Items, z => Lt.Live.if(z, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)), lv, Ev.Quan.live(Mg.Quan.of(mm)), live_of(mm)))))
      on_row(c, i, w, m, us, u0, e0, k, mm, a, b, e, T, T2, eq, r, ek, ekn, ew,
        part_may(c, i, w, m, us, u0, e0, T2, es2, WkRow(m, us, u0, k, mm, a, b, e), er, R.snd(R.Tr(Es.le(es2, U32.to_nat(l))), EsOk(c, d, most, w, p, es2), r2), {==}, ep, hq))

def term_3(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), -T: Bk.Term, +nm: Mg.Name, eq: {T == Bk.Term.Ref{nm} : Bk.Term}, +ek: {U.U(3n) == S.Ref.kind(WkT(u)) : U32}, hq: St.May<m, Ar.Both<WkCalls(c, i, u, Bk.Term.Ref{nm}), WkFront(u, Bk.Term.Ref{nm})>>) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      on_way(c, i, w, m, us, u0, 3n, 2n, T, Bk.Term.Ref{nm}, eq, ek, {==},
        part_may(c, i, w, m, us, u0, e0, Bk.Term.Ref{nm}, rest, L.Walk.on(St.st(m), Ar.arr(U32, us), td(rest)), {==}, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr), {==}, {==}, hq))

def term_9(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, +X: Bk.Term, +eq: {T == Bk.Term.Lam{Mg.Quan.of(mm), X} : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a, X), +ek: {U.U(9n) == S.Ref.kind(WkT(u)) : U32}, +gt: TermOk<T, WkL(u)>, lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +T2 = t_id(Bk.Term.Lam{Mg.Quan.of(mm), X})
      +hf = wk_front_no(u0, T2, 9n, ek, {==}, lok)
      on_row(c, i, w, m, us, u0, e0, 9n, mm, a, b, e, T, T2, eq, r, ek, {==}, {==},
        bind(c, d, most, i, w, m, ok, p, us, fu, l, S.Quan.of(mm), Con{En.term{U32.inc(l), g, 1n+kk, True{}, False{}, a, X}, rest}, Con{En.term{l, g, kk, top, leaf, t, T2}, rest},
          h => add_bind(c, d, hd, most, w, p, l, g, kk, a, X, rest, px, of_lam(Mg.Quan.of(mm), X, U32.to_nat(l), term_is(T, T2, U32.to_nat(l), eq, gt)), gg, gr, h),
          +h => x => St.May.yes{Ar.Both{Lt.Tr.lam{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, S.Quan.of(mm), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, lt_uses(d, hd, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : R.Tr(_); R.fst(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr)), bind_its(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), l, inc_level(d, hd, l, h), g, kk, a, X, rest, x)}, hf}}))

def term_6(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, +X: Bk.Term, +Y: Bk.Term, +eq: {T == Bk.Term.Let{Mg.Quan.of(mm), X, Y} : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(6n) == S.Ref.kind(WkT(u)) : U32}, +gt: TermOk<T, WkL(u)>, lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +T2 = t_id(Bk.Term.Let{Mg.Quan.of(mm), X, Y})
      +hf = wk_front_no(u0, T2, 6n, ek, {==}, lok)
      +gxy = of_bind(X, Y, T2, U32.to_nat(l), {==}, {==}, term_is(T, T2, U32.to_nat(l), eq, gt))
      +lv = S.Quan.live(S.Quan.of(mm))
      +es1 = Ifs(lv, En.term{l, g, kk, True{}, False{}, a, X}, rest)
      +es2 = e_con(En.term{U32.inc(l), g, 1n+kk, True{}, False{}, b, Y}, es1)
      on_row(c, i, w, m, us, u0, e0, 6n, mm, a, b, e, T, T2, eq, r, ek, {==}, {==},
        (%td_if(lv, l, g, kk, a, X, rest) : Step<c, d, most, i, w, m, p, L.Walk.bind(St.st(m), Ar.arr(U32, us), l, S.Quan.of(mm), L.Todo.term{U32.inc(l), g, True{}, b, _}), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>;
        bind(c, d, most, i, w, m, ok, p, us, fu, l, S.Quan.of(mm), es2, Con{En.term{l, g, kk, top, leaf, t, T2}, rest},
          h => add_bind(c, d, hd, most, w, p, l, g, kk, b, Y, es1, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, gxy), gg, add_if(lv, c, d, most, w, p, l, g, kk, a, X, rest, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, gxy), gg, gr), h),
          +h => x => St.May.yes{Ar.Both{Lt.Tr.let{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, S.Quan.of(mm), X, Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, lt_uses(d, hd, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : R.Tr(_); R.fst(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr)),
            (%live_of(mm) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), None{}), True{}, Y}, Lt.Live.if(_, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest))}>;
            (%its_if(lv, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, rest) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), None{}), True{}, Y}, _}>; bind_its(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), l, inc_level(d, hd, l, h), g, kk, b, Y, es1, x)))}, hf}})))

def term_14(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, +X: Bk.Term, +n: Nat, +sn: Mg.Name, +un: Mg.Name, +eq: {T == Mg.Sucs(1n+n, sn, un, X) : Bk.Term}, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +px: St.Is(c, w, b, X), +ek: {U.U(14n) == S.Ref.kind(WkT(u)) : U32}, +gt: TermOk<T, WkL(u)>, lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +e0 = mkE(c, w, m, us, d, most, p, l, g, kk, rest, hd, ok, fu, gg, gr)
      +T2 = Mg.Sucs(1n+n, sn, un, X)
      +es2 = e_con(En.term{l, g, kk, True{}, False{}, b, X}, rest)
      +hf = wk_front_no(u0, T2, 14n, ek, {==}, lok)
      on_row(c, i, w, m, us, u0, e0, 14n, mm, a, b, e, T, T2, eq, r, ek, {==}, {==},
        Turn.go{w, m, us, es2, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(es2, U32.to_nat(l))), EsOk(c, d, most, w, p, es2), add(c, d, most, w, p, l, g, kk, True{}, b, X, rest, px, of_sucs(1n+n, sn, un, X, U32.to_nat(l), term_is(T, T2, U32.to_nat(l), eq, gt)), gg, gr)),
          x => St.May.yes{Ar.Both{Lt.Tr.suc{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, n, sn, un, X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, es2)>, Front(es2), x)}, hf}}})

def level_at(+l: U32, +x: U32, +h: R.Tr(Nat.is_le(1n+U32.to_nat(x), U32.to_nat(l)))) -> {U32.sub(l, U32.inc(x)) == U.U(Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))) : U32}:
  +n = U32.to_nat(l)
  %R.u_to(l) : {U32.sub(_, U32.inc(x)) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
  %R.u_to(U32.inc(x)) : {U32.sub(U.U(n), _) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
  %Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), Cl.inc_to(x, N.fits.le(Nu.n32(), 1n+U32.to_nat(x), n, h, Dou.fits.u32(l)))) : {U32.sub(U.U(n), U.U(_)) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
  U.sub(n, 1n+U32.to_nat(x), h)

def level_is(+n: Nat, +i: Nat, h: R.Tr(Nat.is_le(1n+i, n))) -> {n == 1n+Nat.add(Nat.sub(n, 1n+i), i) : Nat}:
  %K.add.comm(i, Nat.sub(n, 1n+i)) : {n == 1n+_ : Nat}
  Equal.sym(Nat, 1n+Nat.add(i, Nat.sub(n, 1n+i)), n, K.le.sub(1n+i, n, h))

def level_lt(+n: Nat, +i: Nat, +most: Nat, +h: R.Tr(Nat.is_le(1n+i, n)), g: R.Tr(Nat.is_le(n, most))) -> R.Tr(Nat.is_lt(Nat.sub(n, 1n+i), most)):
  +v = Nat.sub(n, 1n+i)
  K.le.lt(v, most, K.le.trans(1n+v, 1n+Nat.add(v, i), most, K.le.add(v, i), (%level_is(n, i, h) : R.Tr(Nat.is_le(_, most)); g)))

def guard_l(-N: Mg.Names, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -k: Nat, -l: U32, x: GuardOk<N, d, most, p, g, k, l>) -> R.Tr(Nat.is_le(U32.to_nat(l), P.Pow(d))):
  match x:
    case GuardOk{hu, ho, hn, hm, hl}:
      hl

def term_lo(-T: Bk.Term, -l: Nat, x: TermOk<T, l>) -> R.Tr(Nat.is_le(Mg.Term.loose(T), l)):
  match x:
    case TermOk{lo, be}:
      lo

def term_23(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), -T: Bk.Term, +eq: {T == Bk.Term.Var{U32.to_nat(S.Ref.at(WkT(u)))} : Bk.Term}, +ek: {U.U(Nu.n23()) == S.Ref.kind(WkT(u)) : U32}, +gt: TermOk<T, WkL(u)>, lok: WkLeaf(u)) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      +u0 = mkH(d, most, p, l, g, kk, top, leaf, t, rest)
      +x = S.Ref.at(t)
      +T2 = t_id(Bk.Term.Var{U32.to_nat(x)})
      +lo = term_lo(T2, U32.to_nat(l), term_is(T, T2, U32.to_nat(l), eq, gt))
      +v = Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))
      +hf = wk_front_no(u0, T2, Nu.n23(), ek, {==}, lok)
      on_way(c, i, w, m, us, u0, Nu.n23(), 0n, T, T2, eq, ek, {==},
        (%Equal.sym(U32, U32.sub(l, U32.inc(x)), U.U(v), level_at(l, x, lo)) : Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), _, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T2}, rest}>;
        use_of(c, d, most, i, w, m, ok, p, us, fu, v, rest, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr), Con{En.term{l, g, kk, top, leaf, t, T2}, rest},
          us2 => s => y => St.May.yes{Ar.Both{Lt.Tr.var{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, U32.to_nat(x), v, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), us2, {==}, level_is(U32.to_nat(l), U32.to_nat(x), lo),
            level_lt(U32.to_nat(l), U32.to_nat(x), P.Pow(d), lo, guard_l(St.Ctx.N(c), d, most, p, g, kk, l, gg)), s, R.fst(Lt.Trace<d, us2, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), y)}, hf}})))

# Any term
# --------

def Asked(b: Bool, -G: Lv.Guard, -T: Bk.Term, -tk: Bool) -> Data:
  match b:
    case True{}:
      Rf.Seen(G, T, tk)
    case False{}:
      Unit

def MayK(+kd: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(kd, 1), 2), U32.is_eq(kd, S.K.REF()))

def leafy_app(-q: Bk.Quan, -X: Bk.Term, Y: Bk.Term, h: R.Fa(Ev.Term.takes(Ev.Term.head(X)))) -> R.Tr(Lt.Leafy(Bk.Term.App{q, X, Y})):
  match Y:
    case Bk.Term.Var{a0}:
      (%Equal.sym(Bool, Ev.Term.takes(Ev.Term.head(X)), False{}, h) : R.Tr(Bool.not(_)); {==})
    case Bk.Term.Ref{a0}:
      {==}
    case Bk.Term.Ann{a0, a1}:
      {==}
    case Bk.Term.Let{a0, a1, a2}:
      {==}
    case Bk.Term.Typ{a0}:
      {==}
    case Bk.Term.Min{a0, a1}:
      {==}
    case Bk.Term.All{a0, a1, a2}:
      {==}
    case Bk.Term.Lam{a0, a1}:
      {==}
    case Bk.Term.App{a0, a1, a2}:
      {==}
    case Bk.Term.Sig{a0, a1, a2}:
      {==}
    case Bk.Term.Tup{a0, a1, a2}:
      {==}
    case Bk.Term.Prj{a0}:
      {==}
    case Bk.Term.Enu{a0}:
      {==}
    case Bk.Term.Lab{a0}:
      {==}
    case Bk.Term.Mat{a0, a1, a2}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{a0, a1, a2}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{a0, a1, a2}:
      {==}

def seen_calls(top: Bool, -G: Lv.Guard, -T: Bk.Term, -tk: Bool, x: Asked(Bool.and(top, True{}), G, T, tk), f: Rf.Seen(G, T, tk) -> Lt.Calls(True{}, T, G)) -> Lt.Calls(top, T, G):
  match top:
    case True{}:
      f(x)
    case False{}:
      Unit{}

def seen_front(top: Bool, leaf: Bool, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -rest: Ens, -G: Lv.Guard, -q: Bk.Quan, -X: Bk.Term, +Y: Bk.Term, x: Asked(Bool.and(top, True{}), G, Bk.Term.App{q, X, Y}, False{}), lok: Leaf.ok(leaf, top, t)) -> Front(Con{En.term{l, g, k, top, leaf, t, Bk.Term.App{q, X, Y}}, rest}):
  match top leaf lok:
    case top False{} lok:
      Unit{}
    case False{} True{} Ar.Both{e, h}:
      K.ff(R.Tr(Lt.Leafy(Bk.Term.App{q, X, Y})), e)
    case True{} True{} lok:
      leafy_app(q, X, Y, R.snd(R.Tr(Lv.Term.called(G, Bk.Term.App{q, X, Y})), Bo.False(Ev.Term.takes(Ev.Term.head(Bk.Term.App{q, X, Y}))), x))

def name_known(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, -x: U32) -> {Mg.Names.get(St.Ctx.N(c), x) == Mg.Names.get(R.Known(c, no), x) : Mg.Name}:
  %R.known_is(c, no) : {Mg.Names.get(_, x) == Mg.Names.get(R.Known(c, no), x) : Mg.Name}
  {==}

def pred_is(n: Nat, z: R.Fa(Nat.is_eq(n, 0n))) -> {n == 1n+K.pred(n) : Nat}:
  match n:
    case 0n:
      K.ft({0n == 1n+K.pred(0n) : Nat}, z)
    case 1n+p:
      {==}

def sucs_known(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, +n: Nat, -X: Bk.Term, z: R.Fa(Nat.is_eq(n, 0n))) ->
  {Mg.Sucs(n, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X) == Mg.Sucs(1n+K.pred(n), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X) : Bk.Term}:
  %R.known_is(c, no) : {Mg.Sucs(n, Mg.Names.get(_, 5), Mg.Names.get(_, 4), X) == Mg.Sucs(1n+K.pred(n), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X) : Bk.Term}
  Equal.cong(Nat, Bk.Term, a => Mg.Sucs(a, Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), n, 1n+K.pred(n), pred_is(n, z))

def app_calls(-G: Lv.Guard, -q: Bk.Quan, -X: Bk.Term, -Y: Bk.Term, -tk: Bool, x: Rf.Seen(G, Bk.Term.App{q, X, Y}, tk)) -> Lt.Calls(True{}, Bk.Term.App{q, X, Y}, G):
  R.fst(R.Tr(Lv.Term.called(G, Bk.Term.App{q, X, Y})), {Ev.Term.takes(Ev.Term.head(Bk.Term.App{q, X, Y})) == tk : Bool}, x)

def ref_calls(-G: Lv.Guard, -k: Mg.Name, -tk: Bool, x: Rf.Seen(G, Bk.Term.Ref{k}, tk)) -> Lt.Calls(True{}, Bk.Term.Ref{k}, G):
  R.fst(R.Tr(Lv.Term.called(G, Bk.Term.Ref{k})), {Ev.Term.takes(Ev.Term.head(Bk.Term.Ref{k})) == tk : Bool}, x)

def term_be(-T: Bk.Term, -l: Nat, x: TermOk<T, l>) -> R.Tr(Mg.Term.below(T, 0n)):
  match x:
    case TermOk{lo, be}:
      be

def ask_is(-m: St.M, -top: Bool, -t: U32, -G: Lv.Guard, -T: Bk.Term, -T2: Bk.Term, -k: Nat, +ek: {U.U(k) == S.Ref.kind(t) : U32}, eq: {T == T2 : Bk.Term}, x: St.May<m, Asked(Bool.and(top, L.Ref.may_call(t)), G, T, Rf.Tk(t))>) -> St.May<m, Asked(Bool.and(top, MayK(U.U(k))), G, T2, Rf.Head.takes(U.U(k)))>:
  %eq : St.May<m, Asked(Bool.and(top, MayK(U.U(k))), G, _, Rf.Head.takes(U.U(k)))>
  %Equal.sym(U32, U.U(k), S.Ref.kind(t), ek) : St.May<m, Asked(Bool.and(top, MayK(_)), G, T, Rf.Head.takes(_))>
  x

def eq_known(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, -x: U32, -T: Bk.Term, f: Mg.Name -> Bk.Term, eq: {T == f(Mg.Names.get(St.Ctx.N(c), x)) : Bk.Term}) -> {T == f(Mg.Names.get(R.Known(c, no), x)) : Bk.Term}:
  Equal.trans(Bk.Term, T, f(Mg.Names.get(St.Ctx.N(c), x)), f(Mg.Names.get(R.Known(c, no), x)), eq, Equal.cong(Mg.Name, Bk.Term, f, Mg.Names.get(St.Ctx.N(c), x), Mg.Names.get(R.Known(c, no), x), name_known(c, no, x)))

def ask_both(-c: St.Ctx, -i: Nat, -m: St.M, u: WkH, -T: Bk.Term, -T2: Bk.Term, +k: Nat, +tk: Bool, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, em: Bo.True(MayK(U.U(k))), et: {Rf.Head.takes(U.U(k)) == tk : Bool}, eq: {T == T2 : Bk.Term}, hq: St.May<m, Asked(Bool.and(WkH_top(u), L.Ref.may_call(WkT(u))), WkGd(c, i, u), T, Rf.Tk(WkT(u)))>, fc: Rf.Seen(WkGd(c, i, u), T2, tk) -> Lt.Calls(True{}, T2, WkGd(c, i, u)), ff: Asked(Bool.and(WkH_top(u), True{}), WkGd(c, i, u), T2, tk) -> WkFront(u, T2)) -> St.May<m, Ar.Both<WkCalls(c, i, u, T2), WkFront(u, T2)>>:
  match u:
    case WkH{d, most, p, l, g, kk, +top, leaf, +t, rest}:
      Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T2, tk), Ar.Both<Lt.Calls(top, T2, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, T2}, rest})>,
        +h => Ar.Both{seen_calls(top, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T2, tk, h, fc), ff(h)},
        (%em : St.May<m, Asked(Bool.and(top, _), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T2, tk)>; %et : St.May<m, Asked(Bool.and(top, MayK(U.U(k))), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T2, _)>; ask_is(m, top, t, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, T2, k, ek, eq, hq)))

def wk_seen_front(-c: St.Ctx, -i: Nat, u: WkH, -q: Bk.Quan, -X: Bk.Term, +Y: Bk.Term, x: Asked(Bool.and(WkH_top(u), True{}), WkGd(c, i, u), Bk.Term.App{q, X, Y}, False{}), lok: WkLeaf(u)) -> WkFront(u, Bk.Term.App{q, X, Y}):
  match u:
    case WkH{d, most, p, l, g, kk, top, leaf, t, rest}:
      seen_front(top, leaf, l, g, kk, t, rest, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), q, X, Y, x, lok)

def term_4(-c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, u: WkH, env: WkEnv(c, w, m, us, u), +mm: U32, +a: U32, +b: U32, +e: U32, -T: Bk.Term, r: Mg.Rowed<w, WkT(u), mm, a, b, e, T>, +ek: {U.U(4n) == S.Ref.kind(WkT(u)) : U32}) -> WkGo(c, i, w, m, us, u, T):
  match u env:
    case WkH{+d, +most, +p, +l, +g, +kk, +top, +leaf, +t, +rest} WkE{+hd, +ok, +fu, +gg, +gr}:
      on_row(c, i, w, m, us, WkH{d, most, p, l, g, kk, top, leaf, t, rest}, WkE{hd, ok, fu, gg, gr}, 4n, mm, a, b, e, T, T, {==}, r, ek, {==}, {==},
        bind_no(c, d, most, i, w, m, p, us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok)))

def term_at_go(k: Nat, -c: St.Ctx, -i: Nat, -w: Mg.Rows, +m: St.M, +us: Lf.Leaf<U32>, +u: WkH, +env: WkEnv(c, w, m, us, u), +no: St.NamesOk<St.Ctx.N(c)>, +T: Bk.Term, +ek: {U.U(k) == S.Ref.kind(WkT(u)) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, WkT(u), Mg.Form(k), k, T), +gt: TermOk<T, WkL(u)>, +lok: WkLeaf(u),
  hq: St.May<m, Asked(Bool.and(WkH_top(u), L.Ref.may_call(WkT(u))), WkGd(c, i, u), T, Rf.Tk(WkT(u)))>
) -> WkGo(c, i, w, m, us, u, T):
  match k v:
    case 0n v:
      Empty.absurd(WkGo(c, i, w, m, us, u, T), v)
    case 1n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      +T2 = t_id(Bk.Term.App{Mg.Quan.of(mm), X, Y})
      term_app(c, i, w, m, us, u, env, 1n, mm, a, b, e, T, X, Y, eq, r, px, py, ek, {==}, {==}, {==}, gt,
        ask_both(c, i, m, u, T, T2, 1n, False{}, ek, {==}, {==}, eq, hq, z => app_calls(WkGd(c, i, u), Mg.Quan.of(mm), X, Y, False{}, z), h => wk_seen_front(c, i, u, Mg.Quan.of(mm), X, Y, h, lok)))
    case 2n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      +T2 = t_id(Bk.Term.App{Mg.Quan.of(mm), X, Y})
      term_app(c, i, w, m, us, u, env, 2n, mm, a, b, e, T, X, Y, eq, r, px, py, ek, {==}, {==}, {==}, gt,
        ask_both(c, i, m, u, T, T2, 2n, True{}, ek, {==}, {==}, eq, hq, z => app_calls(WkGd(c, i, u), Mg.Quan.of(mm), X, Y, True{}, z), h => wk_front_no(u, T2, 2n, ek, {==}, lok)))
    case 3n Mg.View0{ok1, +eq, cu0}:
      +nm = Mg.Names.get(R.Known(c, no), S.Ref.at(WkT(u)))
      +eq2 = eq_known(c, no, S.Ref.at(WkT(u)), T, x => Bk.Term.Ref{x}, eq)
      term_3(c, i, w, m, us, u, env, T, nm, eq2, ek,
        ask_both(c, i, m, u, T, Bk.Term.Ref{nm}, 3n, False{}, ek, {==}, {==}, eq2, hq, z => ref_calls(WkGd(c, i, u), nm, False{}, z), h => wk_front_no(u, Bk.Term.Ref{nm}, 3n, ek, {==}, lok)))
    case 4n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, ok1, +eq}:
      term_4(c, i, w, m, us, u, env, mm, a, b, e, T, r, ek)
    case 5n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      +T2 = t_id(Bk.Term.Ann{X, Y})
      term_one(c, i, w, m, us, u, env, 5n, mm, a, b, e, a, T, T2, X, eq, r, px, R.fst(TermOk<X, WkL(u)>, TermOk<Y, WkL(u)>, of_two(X, Y, T2, WkL(u), {==}, {==}, term_is(T, T2, WkL(u), eq, gt))), ek, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 6n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      term_6(c, i, w, m, us, u, env, mm, a, b, e, T, X, Y, eq, r, px, py, ek, gt, lok)
    case 7n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      +T2 = t_id(Bk.Term.Rwt{X, Y, Z})
      term_two(c, i, w, m, us, u, env, 7n, mm, a, b, e, a, e, T, T2, X, Z, eq, r, px, pz, of_three(X, Y, Z, WkL(u), term_is(T, T2, WkL(u), eq, gt)), ek, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 8n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      +T2 = t_id(Bk.Term.Min{X, Y})
      term_two(c, i, w, m, us, u, env, 8n, mm, a, b, e, a, b, T, T2, X, Y, eq, r, px, py, of_two(X, Y, T2, WkL(u), {==}, {==}, term_is(T, T2, WkL(u), eq, gt)), ek, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 9n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      term_9(c, i, w, m, us, u, env, mm, a, b, e, T, X, eq, r, px, ek, gt, lok)
    case 10n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      +T2 = t_id(Bk.Term.Prj{X})
      term_one(c, i, w, m, us, u, env, 10n, mm, a, b, e, a, T, T2, X, eq, r, px, of_same(X, T2, WkL(u), {==}, {==}, term_is(T, T2, WkL(u), eq, gt)), ek, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 11n Mg.View2b{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      +T2 = t_id(Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y})
      +eq2 = eq_known(c, no, a, T, x => Bk.Term.Mat{x, X, Y}, eq)
      term_two(c, i, w, m, us, u, env, 11n, mm, a, b, e, b, e, T, T2, X, Y, eq2, r, px, py, of_two(X, Y, T2, WkL(u), {==}, {==}, term_is(T, T2, WkL(u), eq2, gt)), ek, {==}, {==}, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 12n Mg.View0{ok1, +eq, cu0}:
      term_noop(c, i, w, m, us, u, env, 12n, T, Bk.Term.Efq{}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 13n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      term_13(c, i, w, m, us, u, env, mm, a, b, e, T, X, Y, eq, r, px, py, ek, gt, lok)
    case 14n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, +ok1, +eq}:
      +sn = Mg.Names.get(R.Known(c, no), 5)
      +un = Mg.Names.get(R.Known(c, no), 4)
      +nn = K.pred(U32.to_nat(a))
      +eq2 = Equal.trans(Bk.Term, T, Mg.Sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X), Mg.Sucs(1n+nn, sn, un, X), eq, sucs_known(c, no, U32.to_nat(a), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok1)))))
      term_14(c, i, w, m, us, u, env, mm, a, b, e, T, X, nn, sn, un, eq2, r, px, ek, gt, lok)
    case 15n Mg.View0{ok1, +eq, cu0}:
      +T2 = t_id(Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(WkT(u)))})
      term_noop(c, i, w, m, us, u, env, 15n, T, T2, eq_known(c, no, S.Ref.at(WkT(u)), T, x => Bk.Term.Lab{x}, eq), ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 16n Mg.View0{ok1, +eq, cu0}:
      Rf.free_no(S.Ref.at(WkT(u)), (%eq : R.Tr(Mg.Term.below(_, 0n)); term_be(T, WkL(u), gt)), WkGo(c, i, w, m, us, u, T))
    case 17n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      term_noop(c, i, w, m, us, u, env, Nu.n17(), T, Bk.Term.All{Mg.Quan.of(mm), X, Y}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 18n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      term_noop(c, i, w, m, us, u, env, Nu.n18(), T, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 19n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      term_noop(c, i, w, m, us, u, env, Nu.n19(), T, Bk.Term.Typ{X}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 20n Mg.ViewL{+ks, ok1, p1, +eq}:
      term_noop(c, i, w, m, us, u, env, Nu.n20(), T, Bk.Term.Enu{ks}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 21n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      term_noop(c, i, w, m, us, u, env, Nu.n21(), T, Bk.Term.Eql{X, Y, Z}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 22n Mg.View0{ok1, +eq, cu0}:
      term_noop(c, i, w, m, us, u, env, Nu.n22(), T, Bk.Term.Rfl{}, eq, ek, {==}, {==}, {==}, {==}, Unit{}, lok)
    case 23n Mg.View0{ok1, +eq, cu0}:
      term_23(c, i, w, m, us, u, env, T, eq, ek, gt, lok)
    case 24n+j v:
      Empty.absurd(WkGo(c, i, w, m, us, u, T), v)

def term_at(k: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(Nu.n32(), P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Lf.Leaf<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +no: St.NamesOk<St.Ctx.N(c)>, +T: Bk.Term, +ek: {U.U(k) == S.Ref.kind(t) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T), +gt: TermOk<T, U32.to_nat(l)>, +lok: Leaf.ok(leaf, top, t),
  hq: St.May<m, Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>:
  term_at_go(k, c, i, w, m, us, WkH{d, most, p, l, g, kk, top, leaf, t, rest}, WkE{hd, ok, fu, gg, gr}, no, T, ek, v, gt, lok, hq)



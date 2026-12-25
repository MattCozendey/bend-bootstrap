import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../store.bend as S
import ../eval.bend as E
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_called.bend as Cl
import ./live_ref.bend as Rf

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

def its(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, es: Ens) -> Lt.Items:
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
      Ar.Both<{top == True{} : Bool}, R.Tr(Bool.or(S.Ref.is(t, S.K.APP()), S.Ref.is(t, S.K.FLT())))>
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
def Trail(-c: St.Ctx, -d: Nat, -i: Nat, -us: Ar.Tree<U32>, -es: Ens) -> Data:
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

def its_le(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, es: Ens, -l: Nat) -> R.Bl(Es.le(es, l), Lt.Its.le(its(N, ds, i, es), l)):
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
type Step<-c: St.Ctx, -d: Nat, -most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -p: Nat, -r: L.Walk, -us: Ar.Tree<U32>, -es: Ens> is Type:
  Turn.go{
    -w2: Mg.Rows, m2: St.M, us2: Ar.Tree<U32>, es2: Ens, e: {r == L.Walk{0n, St.st(m2), Ar.arr(U32, us2), td(es2)} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    fu: P.Full(U32, d, us2), g2: EsOk(c, d, most, w2, p, es2), k: Trail(c, d, i, us2, es2) -> St.May<m2, Trail(c, d, i, us, es)>}
  Turn.end{-w2: Mg.Rows, m2: St.M, e: {r == L.Walk{1n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, q: Trail(c, d, i, us, es)}
  Turn.no{-w2: Mg.Rows, m2: St.M, e: {r == L.Walk{2n, St.st(m2), Ar.arr(U32, us), L.Todo.nil{}} : L.Walk}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>}

type Run<-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, -r: L.Lived, -Q: Data> is Data:
  Run{
    -w2: Mg.Rows, m2: St.M, us2: Ar.Tree<U32>, b: Bool, e: {r == L.Lived{St.st(m2), Ar.arr(U32, us2), b} : L.Lived}, ok: St.Ok<c, w2, m2>,
    la: St.Later<w, m, w2, m2>, fu: P.Full(U32, d, us2), q: St.If<b, St.May<m2, Q>>}

def run_halt(-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, us: Ar.Tree<U32>, fu: P.Full(U32, d, us), -Q: Data, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Run<c, d, w, m, L.Lived{s, Ar.arr(U32, us), False{}}, Q>:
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

def run_end(p: Nat, way: Bool, -c: St.Ctx, -d: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, us: Ar.Tree<U32>, fu: P.Full(U32, d, us), +self: U32, -Q: Data, q: St.If<way, St.May<m, Q>>) ->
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

def use_go(x: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: Nat, +ex: {U32.to_nat(P.At(U32, us, U.U(v))) == x : Nat}, +es2: Ens, g2: EsOk(c, d, most, w, p, es2), -es: Ens,
  k: @us2: Ar.Tree<U32> -> @s: Lt.Spent<us, v, us2> -> @t: Trail(c, d, i, us2, es2) -> St.May<m, Trail(c, d, i, us, es)>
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
def use_of(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: Nat, +es2: Ens, g2: EsOk(c, d, most, w, p, es2), -es: Ens,
  k: @us2: Ar.Tree<U32> -> @s: Lt.Spent<us, v, us2> -> @t: Trail(c, d, i, us2, es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), U.U(v), td(es2)), us, es>:
  %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, us), U.U(v)), (Ar.arr(U32, us), P.At(U32, us, U.U(v))), P.get_is(U32, us, U.U(v))) : Step<c, d, most, i, w, m, p, L.Use.got(_, St.st(m), U.U(v), td(es2)), us, es>
  use_go(U32.to_nat(P.At(U32, us, U.U(v))), c, d, most, i, w, m, ok, p, us, fu, v, {==}, es2, g2, es, k)

# New variables
# -------------

def lt_uses(+d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +l: U32, h: R.Tr(U32.is_lt(l, L.USES()))) -> R.Tr(Nat.is_lt(U32.to_nat(l), P.Pow(d))):
  %Ix.to.from(P.Pow(d), hd) : R.Tr(Nat.is_lt(U32.to_nat(l), _))
  %R.lt_u(l, U.U(P.Pow(d))) : R.Tr(_)
  (%Equal.sym(U32, U.U(P.Pow(d)), L.USES(), ud) : R.Tr(U32.is_lt(l, _)); h)

def inc_level(+d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, +l: U32, +h: R.Tr(U32.is_lt(l, L.USES()))) -> {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}:
  Cl.inc_to(l, N.fits.le(32n, 1n+U32.to_nat(l), P.Pow(d), K.lt.le(U32.to_nat(l), P.Pow(d), lt_uses(d, hd, ud, l, h)), hd))

def bind_no(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -p: Nat, -us: Ar.Tree<U32>, -es: Ens, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Step<c, d, most, i, w, m, p, L.Walk.no(s, Ar.arr(U32, us)), us, es>:
  match z:
    case Sl.Halted{m2, e, ok, la, o}:
      %Equal.sym(S.St, s, St.st(m2), e) : Step<c, d, most, i, w, m, p, L.Walk.no(_, Ar.arr(U32, us)), us, es>
      Turn.no{w, m2, {==}, ok, la}

def bind_go(b: Bool, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +eb: {U32.is_lt(l, L.USES()) == b : Bool}, +q: U32, +es2: Ens, -es: Ens,
  g2: R.Tr(U32.is_lt(l, L.USES())) -> EsOk(c, d, most, w, p, es2),
  k: @h: R.Tr(U32.is_lt(l, L.USES())) -> @t: Trail(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), q), es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Walk.bind.if(b, St.st(m), Ar.arr(U32, us), l, q, td(es2)), us, es>:
  match b:
    case False{}:
      bind_no(c, d, most, i, w, m, p, us, es, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case True{}:
      +v = U32.to_nat(l)
      %R.u_to(l) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Array.set(U32, Ar.arr(U32, us), _, q), td(es2)), us, es>
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, us), U.U(v), q), Ar.arr(U32, P.With(U32, us, U.U(v), q)), P.set_is(U32, us, U.U(v), q)) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), _, td(es2)), us, es>
      Turn.go{w, m, P.With(U32, us, U.U(v), q), es2, {==}, ok, Sl.later_refl(w, m), P.with_full(U32, d, us, U.U(v), q, fu), g2(eb), k(eb)}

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

def its_if(b: Bool, -N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens) ->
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

def guard_bind(-c: St.Ctx, +d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -most: Nat, -p: Nat, +g: L.Guard, +k: Nat, +l: U32, +h: R.Tr(U32.is_lt(l, L.USES())), y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>) -> GuardOk<St.Ctx.N(c), d, most, p, g, 1n+k, U32.inc(l)>:
  match y:
    case GuardOk{hu, ho, hn, hm, hl}:
      GuardOk{bound(R.Gdepth(g), k, l, inc_level(d, hd, ud, l, h), hu), ho, hn, hm,
        (%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), inc_level(d, hd, ud, l, h)) : R.Tr(Nat.is_le(_, P.Pow(d))); K.lt.le(U32.to_nat(l), P.Pow(d), lt_uses(d, hd, ud, l, h)))}

def le_inc(es: Ens, +l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, h: R.Tr(Es.le(es, U32.to_nat(l)))) -> R.Tr(Es.le(es, U32.to_nat(U32.inc(l)))):
  %Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), e) : R.Tr(Es.le(es, _))
  le_up(es, U32.to_nat(l), h)

# the body of a binder at the front
def add_bind(-c: St.Ctx, +d: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, +g: L.Guard, +k: Nat, -t: U32, -T: Bk.Term, +es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, 1n+U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es), +h: R.Tr(U32.is_lt(l, L.USES()))) ->
  EsOk(c, d, most, w, p, Con{En.term{U32.inc(l), g, 1n+k, True{}, False{}, t, T}, es}):
  +e = inc_level(d, hd, ud, l, h)
  Ar.Both{
    Ar.Both{pt, Ar.Both{(%Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), e) : TermOk<T, _>; x), Ar.Both{guard_bind(c, d, hd, ud, most, p, g, k, l, h, y), Unit{}}}},
    Ar.Both{le_inc(es, l, e, R.fst(R.Tr(Es.le(es, U32.to_nat(l))), EsOk(c, d, most, w, p, es), r)), R.snd(R.Tr(Es.le(es, U32.to_nat(l))), EsOk(c, d, most, w, p, es), r)}}

# its items, as the kernel's binder gives them
def bind_its(-c: St.Ctx, -d: Nat, -i: Nat, -us: Ar.Tree<U32>, -l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, +g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens,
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
def front_no(leaf: Bool, -c: St.Ctx, -l: U32, -g: L.Guard, -k: Nat, -top: Bool, -t: U32, -T: Bk.Term, -rest: Ens, e: R.Fa(LeafK(S.Ref.kind(t))), x: Leaf.ok(leaf, top, t)) -> Front(Con{En.term{l, g, k, top, leaf, t, T}, rest}):
  match leaf x:
    case False{} x:
      Unit{}
    case True{} Ar.Both{et, h}:
      K.ff(Front(Con{En.term{l, g, k, top, True{}, t, T}, rest}), (%e : {_ == True{} : Bool}; h))

def term_5(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(5n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Ann{X, Y}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ann{X, Y}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ann{X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ann{X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ann{X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(5n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ann{X, Y}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}), add(c, d, most, w, p, l, g, kk, True{}, a, X, rest, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Ann{X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr)),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Ann{X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Ann{X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest})>, Front(Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}), x)}, hf}}}

def term_8(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(8n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Min{X, Y}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Min{X, Y}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Min{X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Min{X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Min{X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(8n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Min{X, Y}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}}), add(c, d, most, w, p, l, g, kk, True{}, a, X, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Min{X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add(c, d, most, w, p, l, g, kk, True{}, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Min{X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr))),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Min{X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Min{X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}})>, Front(Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}}), x)}, hf}}}

def term_11(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, b, X), +py: St.Is(c, w, e, Y), +ek: {U.U(11n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +nm: Mg.Name, +gt: TermOk<Bk.Term.Mat{nm, X, Y}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{nm, X, Y}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{nm, X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{nm, X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{nm, X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(11n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{nm, X, Y}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, b, X}, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, b, X}, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, b, X}, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}}), add(c, d, most, w, p, l, g, kk, True{}, b, X, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Mat{nm, X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add(c, d, most, w, p, l, g, kk, True{}, e, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Mat{nm, X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr))),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Mat{nm, X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Mat{nm, X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, b, X}, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}})>, Front(Con{En.term{l, g, kk, True{}, False{}, b, X}, Con{En.term{l, g, kk, True{}, False{}, e, Y}, rest}}), x)}, hf}}}

def term_7(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, +px: St.Is(c, w, a, X), +pz: St.Is(c, w, e, Z), +ek: {U.U(7n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Rwt{X, Y, Z}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rwt{X, Y, Z}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rwt{X, Y, Z}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rwt{X, Y, Z}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rwt{X, Y, Z}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(7n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rwt{X, Y, Z}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}}), add(c, d, most, w, p, l, g, kk, True{}, a, X, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Z, U32.to_nat(l)>, of_three(X, Y, Z, U32.to_nat(l), gt)), gg, add(c, d, most, w, p, l, g, kk, True{}, e, Z, rest, pz, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Z, U32.to_nat(l)>, of_three(X, Y, Z, U32.to_nat(l), gt)), gg, gr))),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Rwt{X, Y, Z}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Rwt{X, Y, Z}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}})>, Front(Con{En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, e, Z}, rest}}), x)}, hf}}}

def term_10(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +ek: {U.U(10n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Prj{X}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Prj{X}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Prj{X}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Prj{X}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Prj{X}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(10n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Prj{X}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}), add(c, d, most, w, p, l, g, kk, True{}, a, X, rest, px, of_same(X, Bk.Term.Prj{X}, U32.to_nat(l), {==}, {==}, gt), gg, gr)),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Prj{X}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Prj{X}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, a, X}, rest})>, Front(Con{En.term{l, g, kk, True{}, False{}, a, X}, rest}), x)}, hf}}}

def term_13(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(13n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(13n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest}>
  %td_if(S.Quan.live(S.Quan.of(mm)), l, g, kk, a, X, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), _), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}}, rest}>
  Turn.go{w, m, us, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}), {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}), U32.to_nat(l))), EsOk(c, d, most, w, p, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest})), add_if(S.Quan.live(S.Quan.of(mm)), c, d, most, w, p, l, g, kk, a, X, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add(c, d, most, w, p, l, g, kk, True{}, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr))),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), (%live_of(mm) : Lt.Trace<d, us, Lt.Live.if(_, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}))>;
      (%its_if(S.Quan.live(S.Quan.of(mm)), St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}) : Lt.Trace<d, us, _>; R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest}))>, Front(Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, Con{En.term{l, g, kk, True{}, False{}, b, Y}, rest})), x)))}, hf}}}

def term_1(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(1n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, hq: St.May<m, Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>>
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(1n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %td_if(S.Quan.live(S.Quan.of(mm)), l, g, kk, b, Y, rest) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, _}), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}), add(c, d, most, w, p, l, g, kk, False{}, a, X, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest), px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add_if(S.Quan.live(S.Quan.of(mm)), c, d, most, w, p, l, g, kk, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr))),
    x => Cp.may_map(m, Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>, Trail(c, d, i, us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), +h => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, R.fst(Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), h),
      (%live_of(mm) : Lt.Trace<d, us, Con{Lt.It.term{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), False{}, X}, Lt.Live.if(_, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest))}>;
      (%its_if(S.Quan.live(S.Quan.of(mm)), St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, b, Y, rest) : Lt.Trace<d, us, Con{Lt.It.term{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), False{}, X}, _}>; R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)})>, Front(Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}), x)))}, R.snd(Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), h)}, hq)}

def term_2(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(2n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, hq: St.May<m, Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>>
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(2n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  %td_if(S.Quan.live(S.Quan.of(mm)), l, g, kk, b, Y, rest) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, _}), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}), add(c, d, most, w, p, l, g, kk, False{}, a, X, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest), px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add_if(S.Quan.live(S.Quan.of(mm)), c, d, most, w, p, l, g, kk, b, Y, rest, py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr))),
    x => Cp.may_map(m, Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>, Trail(c, d, i, us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), +h => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, R.fst(Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), h),
      (%live_of(mm) : Lt.Trace<d, us, Con{Lt.It.term{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), False{}, X}, Lt.Live.if(_, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest))}>;
      (%its_if(S.Quan.live(S.Quan.of(mm)), St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, b, Y, rest) : Lt.Trace<d, us, Con{Lt.It.term{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), False{}, X}, _}>; R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)})>, Front(Con{En.term{l, g, kk, False{}, False{}, a, X}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, b, Y}, rest)}), x)))}, R.snd(Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest}), h)}, hq)}

def term_3(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +nm: Mg.Name, +ek: {U.U(3n) == S.Ref.kind(t) : U32}, hq: St.May<m, Ar.Both<Lt.Calls(top, Bk.Term.Ref{nm}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest})>>) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => Cp.may_map(m, Ar.Both<Lt.Calls(top, Bk.Term.Ref{nm}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest})>, Trail(c, d, i, us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest}), +h => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Ref{nm}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, R.fst(Lt.Calls(top, Bk.Term.Ref{nm}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest}), h), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, R.snd(Lt.Calls(top, Bk.Term.Ref{nm}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{nm}}, rest}), h)}, hq)}

def term_12(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest),  +ek: {U.U(12n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Efq{}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Efq{}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Efq{}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Efq{}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Efq{}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_15(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +nm: Mg.Name, +ek: {U.U(15n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lab{nm}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lab{nm}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lab{nm}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Lab{nm}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Lab{nm}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_17(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +X: Bk.Term, +Y: Bk.Term, +ek: {U.U(17n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.All{Mg.Quan.of(mm), X, Y}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.All{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.All{Mg.Quan.of(mm), X, Y}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.All{Mg.Quan.of(mm), X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.All{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_18(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +X: Bk.Term, +Y: Bk.Term, +ek: {U.U(18n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_19(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +X: Bk.Term, +ek: {U.U(19n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Typ{X}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Typ{X}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Typ{X}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Typ{X}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Typ{X}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_20(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +ks: List<&2, Mg.Name>, +ek: {U.U(20n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Enu{ks}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Enu{ks}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Enu{ks}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Enu{ks}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Enu{ks}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_21(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, +ek: {U.U(21n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Eql{X, Y, Z}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Eql{X, Y, Z}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Eql{X, Y, Z}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Eql{X, Y, Z}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Eql{X, Y, Z}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_22(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest),  +ek: {U.U(22n) == S.Ref.kind(t) : U32}, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rfl{}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rfl{}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rfl{}}, rest}>
  Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr),
    x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, Bk.Term.Rfl{}, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, {==}, calls_if(top, Bk.Term.Rfl{}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Unit{}), R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), x)}, hf}}}

def term_9(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, a, X), +ek: {U.U(9n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Lam{Mg.Quan.of(mm), X}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(9n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}>
  bind_go(U32.is_lt(l, L.USES()), c, d, most, i, w, m, ok, p, us, fu, l, {==}, S.Quan.of(mm), Con{En.term{U32.inc(l), g, 1n+kk, True{}, False{}, a, X}, rest}, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lam{Mg.Quan.of(mm), X}}, rest}, h => add_bind(c, d, hd, ud, most, w, p, l, g, kk, a, X, rest, px, of_lam(Mg.Quan.of(mm), X, U32.to_nat(l), gt), gg, gr, h),
    +h => x => St.May.yes{Ar.Both{Lt.Tr.lam{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, S.Quan.of(mm), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, lt_uses(d, hd, ud, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : R.Tr(_); R.fst(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr)), bind_its(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), l, inc_level(d, hd, ud, l, h), g, kk, a, X, rest, x)}, hf}})

def term_6(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +Y: Bk.Term, +px: St.Is(c, w, a, X), +py: St.Is(c, w, b, Y), +ek: {U.U(6n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +gt: TermOk<Bk.Term.Let{Mg.Quan.of(mm), X, Y}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(6n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}>
  %td_if(S.Quan.live(S.Quan.of(mm)), l, g, kk, a, X, rest) : Step<c, d, most, i, w, m, p, L.Walk.bind(St.st(m), Ar.arr(U32, us), l, S.Quan.of(mm), L.Todo.term{U32.inc(l), g, True{}, b, _}), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}>
  bind_go(U32.is_lt(l, L.USES()), c, d, most, i, w, m, ok, p, us, fu, l, {==}, S.Quan.of(mm), Con{En.term{U32.inc(l), g, 1n+kk, True{}, False{}, b, Y}, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, rest)}, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}}, rest}, h => add_bind(c, d, hd, ud, most, w, p, l, g, kk, b, Y, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, rest), py, R.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, of_bind(X, Y, Bk.Term.Let{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, add_if(S.Quan.live(S.Quan.of(mm)), c, d, most, w, p, l, g, kk, a, X, rest, px, R.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, of_bind(X, Y, Bk.Term.Let{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), {==}, {==}, gt)), gg, gr), h),
    +h => x => St.May.yes{Ar.Both{Lt.Tr.let{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, S.Quan.of(mm), X, Y, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, lt_uses(d, hd, ud, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : R.Tr(_); R.fst(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr)),
      (%live_of(mm) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), None{}), True{}, Y}, Lt.Live.if(_, U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest))}>;
      (%its_if(S.Quan.live(S.Quan.of(mm)), St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, rest) : Lt.Trace<d, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), None{}), True{}, Y}, _}>; bind_its(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), l, inc_level(d, hd, ud, l, h), g, kk, b, Y, Ifs(S.Quan.live(S.Quan.of(mm)), En.term{l, g, kk, True{}, False{}, a, X}, rest), x)))}, hf}})

def term_14(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +X: Bk.Term, +px: St.Is(c, w, b, X), +ek: {U.U(14n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  +n: Nat, +sn: Mg.Name, +un: Mg.Name, +gt: TermOk<Mg.Sucs(1n+n, sn, un, X), U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Mg.Sucs(1n+n, sn, un, X)}, rest})
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Mg.Sucs(1n+n, sn, un, X)}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Mg.Sucs(1n+n, sn, un, X)}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Mg.Sucs(1n+n, sn, un, X)}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(14n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Mg.Sucs(1n+n, sn, un, X)}, rest}>
  Turn.go{w, m, us, Con{En.term{l, g, kk, True{}, False{}, b, X}, rest}, {==}, ok, Sl.later_refl(w, m), fu, R.snd(R.Tr(Es.le(Con{En.term{l, g, kk, True{}, False{}, b, X}, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{En.term{l, g, kk, True{}, False{}, b, X}, rest}), add(c, d, most, w, p, l, g, kk, True{}, b, X, rest, px, of_sucs(1n+n, sn, un, X, U32.to_nat(l), gt), gg, gr)),
    x => St.May.yes{Ar.Both{Lt.Tr.suc{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, n, sn, un, X, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), {==}, R.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{En.term{l, g, kk, True{}, False{}, b, X}, rest})>, Front(Con{En.term{l, g, kk, True{}, False{}, b, X}, rest}), x)}, hf}}}

def term_4(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +mm: U32, +a: U32, +b: U32, +e: U32, +ek: {U.U(4n) == S.Ref.kind(t) : U32}, vw: {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, e} : S.View},
  -T: Bk.Term
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>:
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>
  %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, vw) : Step<c, d, most, i, w, m, p, L.Term.row(4n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>
  bind_no(c, d, most, i, w, m, p, us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))

def level_at(+l: U32, +x: U32, +h: R.Tr(Nat.is_le(1n+U32.to_nat(x), U32.to_nat(l)))) -> {U32.sub(l, U32.inc(x)) == U.U(Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))) : U32}:
  +n = U32.to_nat(l)
  %R.u_to(l) : {U32.sub(_, U32.inc(x)) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
  %R.u_to(U32.inc(x)) : {U32.sub(U.U(n), _) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
  %Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), Cl.inc_to(x, N.fits.le(32n, 1n+U32.to_nat(x), n, h, A.fits.u32(l)))) : {U32.sub(U.U(n), U.U(_)) == U.U(Nat.sub(n, 1n+U32.to_nat(x))) : U32}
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

def term_23(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +ek: {U.U(23n) == S.Ref.kind(t) : U32}, +gt: TermOk<Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, U32.to_nat(l)>, hf: Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}}, rest})) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}}, rest}>:
  +x = S.Ref.at(t)
  +lo = term_lo(Bk.Term.Var{U32.to_nat(x)}, U32.to_nat(l), gt)
  +v = Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))
  %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}}, rest}>
  %Equal.sym(U32, U32.sub(l, U32.inc(x)), U.U(v), level_at(l, x, lo)) : Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), _, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}}, rest}>
  use_of(c, d, most, i, w, m, ok, p, us, fu, v, rest, R.snd(R.Tr(Es.le(rest, U32.to_nat(l))), EsOk(c, d, most, w, p, rest), gr), Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}}, rest},
    us2 => s => y => St.May.yes{Ar.Both{Lt.Tr.var{U32.to_nat(l), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), top, U32.to_nat(x), v, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest), us2, {==}, level_is(U32.to_nat(l), U32.to_nat(x), lo),
      level_lt(U32.to_nat(l), U32.to_nat(x), P.Pow(d), lo, guard_l(St.Ctx.N(c), d, most, p, g, kk, l, gg)), s, R.fst(Lt.Trace<d, us2, its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)>, Front(rest), y)}, hf}})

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
      leafy_app(q, X, Y, R.snd(R.Tr(Lv.Term.called(G, Bk.Term.App{q, X, Y})), {Ev.Term.takes(Ev.Term.head(Bk.Term.App{q, X, Y})) == False{} : Bool}, x))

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

def term_at(k: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: R.Tr(N.fits(32n, P.Pow(d))), +ud: {U.U(P.Pow(d)) == L.USES() : U32}, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +no: St.NamesOk<St.Ctx.N(c)>, +T: Bk.Term, +ek: {U.U(k) == S.Ref.kind(t) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T), +gt: TermOk<T, U32.to_nat(l)>, +lok: Leaf.ok(leaf, top, t),
  hq: St.May<m, Asked(Bool.and(top, L.Ref.may_call(t)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Rf.Tk(t))>
) -> Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>:
  match k v:
    case 0n v:
      Empty.absurd(Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>, v)
    case 1n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_1(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), eq, gt), Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.App{Mg.Quan.of(mm), X, Y}, False{}), Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>, +h => Ar.Both{seen_calls(top, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.App{Mg.Quan.of(mm), X, Y}, False{}, h, z => app_calls(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Mg.Quan.of(mm), X, Y, False{}, z)), seen_front(top, leaf, l, g, kk, t, rest, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Mg.Quan.of(mm), X, Y, h, lok)}, ask_is(m, top, t, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, 1n, ek, eq, hq)))
    case 2n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_2(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), eq, gt), Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.App{Mg.Quan.of(mm), X, Y}, True{}), Ar.Both<Lt.Calls(top, Bk.Term.App{Mg.Quan.of(mm), X, Y}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}}, rest})>, +h => Ar.Both{seen_calls(top, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.App{Mg.Quan.of(mm), X, Y}, True{}, h, z => app_calls(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Mg.Quan.of(mm), X, Y, True{}, z)), front_no(leaf, c, l, g, kk, top, t, Bk.Term.App{Mg.Quan.of(mm), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok)}, ask_is(m, top, t, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Bk.Term.App{Mg.Quan.of(mm), X, Y}, 2n, ek, eq, hq)))
    case 3n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, Equal.trans(Bk.Term, T, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, eq, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Ref{x}, Mg.Names.get(St.Ctx.N(c), S.Ref.at(t)), Mg.Names.get(R.Known(c, no), S.Ref.at(t)), name_known(c, no, S.Ref.at(t))))) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_3(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, Mg.Names.get(R.Known(c, no), S.Ref.at(t)), ek, Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, False{}), Ar.Both<Lt.Calls(top, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk)), Front(Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}}, rest})>, +h => Ar.Both{seen_calls(top, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, False{}, h, z => ref_calls(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), Mg.Names.get(R.Known(c, no), S.Ref.at(t)), False{}, z)), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok)}, ask_is(m, top, t, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, kk), T, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, 3n, ek, Equal.trans(Bk.Term, T, Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, eq, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Ref{x}, Mg.Names.get(St.Ctx.N(c), S.Ref.at(t)), Mg.Names.get(R.Known(c, no), S.Ref.at(t)), name_known(c, no, S.Ref.at(t)))), hq)))
    case 4n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, ok1, +eq}:
      term_4(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), T)
    case 5n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Ann{X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_5(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Ann{X, Y}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Ann{X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 6n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Let{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_6(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Let{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Let{Mg.Quan.of(mm), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 7n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rwt{X, Y, Z}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_7(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, Z, px, pz, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Rwt{X, Y, Z}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Rwt{X, Y, Z}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 8n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Min{X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_8(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Min{X, Y}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Min{X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 9n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Lam{Mg.Quan.of(mm), X}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_9(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, px, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Lam{Mg.Quan.of(mm), X}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Lam{Mg.Quan.of(mm), X}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 10n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Prj{X}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_10(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, px, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Prj{X}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Prj{X}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 11n Mg.View2b{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, Equal.trans(Bk.Term, T, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, eq, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Mat{x, X, Y}, Mg.Names.get(St.Ctx.N(c), a), Mg.Names.get(R.Known(c, no), a), name_known(c, no, a)))) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_11(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), Mg.Names.get(R.Known(c, no), a), term_is(T, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, U32.to_nat(l), Equal.trans(Bk.Term, T, Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), a), X, Y}, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, eq, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Mat{x, X, Y}, Mg.Names.get(St.Ctx.N(c), a), Mg.Names.get(R.Known(c, no), a), name_known(c, no, a))), gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 12n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Bk.Term.Efq{}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_12(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Efq{}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 13n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_13(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, Y, px, py, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), term_is(T, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Tup{Mg.Quan.of(mm), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 14n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, +ok1, +eq}:
      %Equal.sym(Bk.Term, T, Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), Equal.trans(Bk.Term, T, Mg.Sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X), Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), eq, sucs_known(c, no, U32.to_nat(a), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok1)))))) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_14(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, a, b, e, X, px, ek, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r), K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), term_is(T, Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), U32.to_nat(l), Equal.trans(Bk.Term, T, Mg.Sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X), Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), eq, sucs_known(c, no, U32.to_nat(a), X, Cp.nz(a, K.not.t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ok1))))), gt), front_no(leaf, c, l, g, kk, top, t, Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 15n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, Equal.trans(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(t))}, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, eq, Equal.cong(Mg.Name, Bk.Term, x => Bk.Term.Lab{x}, Mg.Names.get(St.Ctx.N(c), S.Ref.at(t)), Mg.Names.get(R.Known(c, no), S.Ref.at(t)), name_known(c, no, S.Ref.at(t))))) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_15(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, Mg.Names.get(R.Known(c, no), S.Ref.at(t)), ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 16n Mg.View0{ok1, +eq, cu0}:
      Rf.free_no(S.Ref.at(t), (%eq : R.Tr(Mg.Term.below(_, 0n)); term_be(T, U32.to_nat(l), gt)), Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>)
    case 17n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.All{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_17(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, X, Y, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.All{Mg.Quan.of(mm), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 18n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, ok1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_18(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, mm, X, Y, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Sig{Mg.Quan.of(mm), X, Y}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 19n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Typ{X}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_19(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, X, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Typ{X}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 20n Mg.ViewL{+ks, ok1, p1, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_20(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, ks, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Enu{ks}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 21n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, +py, +pz, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Eql{X, Y, Z}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_21(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, X, Y, Z, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Eql{X, Y, Z}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 22n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_22(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, ek, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Rfl{}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 23n Mg.View0{ok1, +eq, cu0}:
      %Equal.sym(Bk.Term, T, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, eq) : Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      term_23(c, d, most, i, hd, ud, w, m, ok, p, us, fu, l, g, kk, top, leaf, t, rest, gg, gr, ek, term_is(T, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, U32.to_nat(l), eq, gt), front_no(leaf, c, l, g, kk, top, t, Bk.Term.Var{U32.to_nat(S.Ref.at(t))}, rest, (%ek : R.Fa(LeafK(_)); {==}), lok))
    case 24n+j v:
      Empty.absurd(Step<c, d, most, i, w, m, p, L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>, v)


import Base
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
import ./spine.bend as Sp
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ./live_called.bend as Cl
import ./live_ref.bend as Rf
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/nat.bend as Znat
import ../../../Compiler/Naive/proofs/terms.bend as Te
import ./terms.bend as Te2

# The walk of the live check
# ==========================

# What is to be walked
# --------------------

# a todo of the core with its term. leaf: it came from the case tree as a leaf, which Leafy tells of

def Ref.get(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>, t: U32) -> Bk.Term:
  Bk.Term.Ref{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}

type En is Data:
  En.tree{l: U32, g: L.Guard, ps: List<&2, L.Tag>, t: U32, T: Bk.Term}
  En.term{l: U32, g: L.Guard, k: Nat, top: Bool, leaf: Bool, t: U32, T: Bk.Term}

def term.of2(l: U32, g: L.Guard, k: Nat, t: U32, T: Bk.Term) -> En:
  En.term{l, g, k, True{}, False{}, t, T}


def Ens() -> Data:
  List<&2, En>

def td(es: Ens) -> L.Todo:
  match es:
    case Nil{}:
      L.Todo.nil{}
    case Con{En.tree{l, g, ps, t, T}, rest}:
      L.Todo.tree{l, g, ps, t, td(rest)}
    case Con{En.term{l, g, _, top, _, t, T}, rest}:
      L.Todo.term{l, g, top, t, td(rest)}

def go.way(+t: U32, m: St.M, us: Ar.Tree<U32>, l: U32, g: L.Guard, rest: Ens) -> L.Walk:
  L.Term.go(L.Term.way(t), St.st(m), Ar.arr(U32, us), l, g, t, td(rest))


def its(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, es: Ens) -> Lt.Items:
  match es:
    case Nil{}:
      es
    case Con{En.tree{l, g, ps, _, T}, rest}:
      Con{Lt.It.tree{U32.to_nat(l), R.gd(N, ds, i, g, 0n), R.tgs(ps), T}, its(N, ds, i, rest)}
    case Con{En.term{l, g, k, top, _, _, T}, rest}:
      Con{Lt.It.term{U32.to_nat(l), R.gd(N, ds, i, g, k), top, T}, its(N, ds, i, rest)}

def its.N(-c: St.Ctx, -i: Nat, rest: Ens) -> Lt.Items:
  its(St.Ctx.N(c), St.Ctx.ds(c), i, rest)


def En.l(en: En) -> U32:
  match en:
    case En.tree{l, _, _, _, T}:
      l
    case En.term{l, _, _, _, _, _, T}:
      l

# no level is over l
def Es.le(es: Ens, +l: Nat) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{en, rest}:
      Bool.and(Nat.is_le(U32.to_nat(En.l(en)), l), Es.le(rest, l))

def Yes.le(-es: Ens, -l: U32) -> Data:
  K.Yes(Es.le(es, U32.to_nat(l)))


def Gn(g: L.Guard) -> U32:
  match g:
    case L.Guard{_, _, _, n, _}:
      n

def Glen(g: L.Guard) -> Nat:
  List.length(&2, Bool, L.Guard.cols(g))

# the guard g under k binders is good at the level l, with p turns left, of the most top
type GuardOk<-N: Mg.Names, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -k: Nat, -l: U32> is Data:
  GuardOk{hu: R.Under(g, k, l), ho: R.HitsOk(N, R.Ghits(g)), hn: {U32.to_nat(Gn(g)) == Glen(g) : Nat}, hm: K.Yes(Nat.is_le(Nat.add(Glen(g), p), most)), hl: K.Yes(Nat.is_le(U32.to_nat(l), P.Pow(d)))}

type TermOk<-T: Bk.Term, -l: Nat> is Data:
  TermOk{lo: K.Yes(Nat.is_le(Mg.Term.loose(T), l)), be: K.Yes(Mg.Term.below(T, 0n))}

# a leaf of the case tree whose kind does not tell that it is one
def Leaf.ok(leaf: Bool, -top: Bool, -t: U32) -> Data:
  match leaf:
    case True{}:
      Ar.Both<{top == leaf : Bool}, K.Yes(Bool.or(S.Ref.is(t, S.K.APP()), S.Ref.is(t, S.K.FLT())))>
    case False{}:
      Unit

def EnOk(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, en: En) -> Data:
  match en:
    case En.tree{l, g, _, t, T}:
      Ar.Both<St.Is(c, w, t, T), Ar.Both<TermOk<T, U32.to_nat(l)>, GuardOk<St.Ctx.N(c), d, most, p, g, 0n, l>>>
    case En.term{l, g, k, top, leaf, t, T}:
      Ar.Both<St.Is(c, w, t, T), Ar.Both<TermOk<T, U32.to_nat(l)>, Ar.Both<GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, Leaf.ok(leaf, top, t)>>>

def EsOk(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, es: Ens) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{+en, +rest}:
      Ar.Both<EnOk(c, d, most, w, p, en), Ar.Both<K.Yes(Es.le(rest, U32.to_nat(En.l(en)))), EsOk(c, d, most, w, p, rest)>>

# the leaf at the front is one
def Front(es: Ens) -> Data:
  match es:
    case Con{En.term{_, _, _, _, True{}, _, T}, _}:
      K.Yes(Lt.Leafy(T))
    case _:
      Unit

# a walk of es that ends
def Trail(-c: St.Ctx, -d: Nat, -i: Nat, -us: Ar.Tree<U32>, -es: Ens) -> Data:
  Ar.Both<Lt.Trace<d, us, its.N(c, i, es)>, Front(es)>

def guard_less(-N: Mg.Names, -d: Nat, +most: Nat, +p: Nat, +g: L.Guard, -k: Nat, -l: U32, x: GuardOk<N, d, most, 1n+p, g, k, l>) -> GuardOk<N, d, most, p, g, k, l>:
  match x:
    case GuardOk{hu, ho, hn, hm, hl}:
      GuardOk{hu, ho, hn, K.le.trans(Nat.add(Glen(g), p), Nat.add(Glen(g), 1n+p), most, K.le.mono(Glen(g), p, 1n+p, K.le.succ(p, p, K.le.refl(p))), hm), hl}

def en_on(-c: St.Ctx, -d: Nat, +most: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, la: St.Later<w, m, w2, m2>, +p: Nat, en: En, h: EnOk(c, d, most, w, 1n+p, en)) -> EnOk(c, d, most, w2, p, en):
  match en h:
    case En.tree{l, +g, _, t, T} Ar.Both{pt, Ar.Both{x, y}}:
      Ar.Both{Sl.is_later(c, w, m, w2, m2, la, t, T, pt), Ar.Both{x, guard_less(St.Ctx.N(c), d, most, p, g, 0n, l, y)}}
    case En.term{l, +g, k, _, _, t, T} Ar.Both{pt, Ar.Both{x, Ar.Both{y, z}}}:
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
    case Con{En.tree{+l2, _, _, _, T}, +rest}:
      %its_le(N, ds, i, rest, l) : R.Bl(Bool.and(Nat.is_le(U32.to_nat(l2), l), Es.le(rest, l)), Bool.and(Nat.is_le(U32.to_nat(l2), l), _))
      {==}
    case Con{En.term{+l2, _, _, _, _, _, T}, +rest}:
      %its_le(N, ds, i, rest, l) : R.Bl(Bool.and(Nat.is_le(U32.to_nat(l2), l), Es.le(rest, l)), Bool.and(Nat.is_le(U32.to_nat(l2), l), _))
      {==}

def le_up(es: Ens, +l: Nat, h: K.Yes(Es.le(es, l))) -> K.Yes(Es.le(es, 1n+l)):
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
    case Sl.Halted{m2, e, ok, la, _}:
      %Equal.sym(S.St, s, St.st(m2), e) : Run<c, d, w, m, L.Lived{_, Ar.arr(U32, us), False{}}, Q>
      Run{w, m2, us, False{}, {==}, ok, la, fu, St.If.no{{==}}}

def run_up(-c: St.Ctx, -d: Nat, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -r: L.Lived, -A: Data, -B: Data, k: A -> St.May<m2, B>, z: Run<c, d, w2, m2, r, A>) -> Run<c, d, w, m, r, B>:
  match z:
    case Run{w3, +m3, us3, +b, e, ok, +la2, fu, q}:
      Run{w3, m3, us3, b, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), fu, {\{St.If.no: w2970 => St.If.no{w2970}; \{St.If.yes: x3 => St.If.yes{{\{St.May.dead: w2969 => St.May.dead{w2969}; \{St.May.yes: a => Sl.may_later(w2, m2, w3, m3, B, la2, k(a)); \{}}} : @x2: St.May<m3, A> -> St.May<m3, B>}(x3)}; \{}}} : @x4: St.If<b, St.May<m3, A>> -> St.If<b, St.May<m3, B>>}(q)}

def run_end(p: Nat, way: Bool, -c: St.Ctx, -d: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, us: Ar.Tree<U32>, fu: P.Full(U32, d, us), +self: U32, -Q: Data, q: St.If<way, St.May<m, Q>>) ->
  Run<c, d, w, m, L.Walk.go(p, L.Walk{Bool.pick(Nat, way, 1n, 2n), St.st(m), Ar.arr(U32, us), L.Todo.nil{}}, self), Q>:
  match p way:
    case 0n way:
      run_halt(c, d, w, m, us, fu, Q, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p True{}:
      Run{w, m, us, way, {==}, ok, Sl.later_refl(w, m), fu, q}
    case 1n+p False{}:
      Run{w, m, us, way, {==}, ok, Sl.later_refl(w, m), fu, q}

# Sizes
# -----

def under(a: Nat, +l: Nat, h: K.Yes(Nat.is_le(Nat.sub(a, 1n), l))) -> K.Yes(Nat.is_le(a, 1n+l)):
  match a:
    case 0n:
      {==}
    case 1n+a:
      (%K.sub.zero(a) : K.Yes(Nat.is_le(_, l)); h)

def of_two(+A: Bk.Term, +B: Bk.Term, -T: Bk.Term, +l: Nat, +el: {Mg.Term.loose(T) == Nat.max(Mg.Term.loose(A), Mg.Term.loose(B)) : Nat}, +eb: {Mg.Term.below(T, 0n) == Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)) : Bool}, x: TermOk<T, l>) -> Ar.Both<TermOk<A, l>, TermOk<B, l>>:
  match x:
    case TermOk{+lo, +be}:
      Ar.Both{ TermOk{K.most_l(Mg.Term.loose(A), Mg.Term.loose(B), l, (%el : K.Yes(Nat.is_le(_, l)); lo)), K.and.l(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), (%eb : K.Yes(_); be))}, TermOk{K.most_r(Mg.Term.loose(A), Mg.Term.loose(B), l, (%el : K.Yes(Nat.is_le(_, l)); lo)), K.and.r(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), (%eb : K.Yes(_); be))}}

# a new variable is around B
def of_bind(+A: Bk.Term, +B: Bk.Term, -T: Bk.Term, +l: Nat, +el: {Mg.Term.loose(T) == Nat.max(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 1n)) : Nat}, +eb: {Mg.Term.below(T, 0n) == Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)) : Bool}, x: TermOk<T, l>) -> Ar.Both<TermOk<A, l>, TermOk<B, 1n+l>>:
  match x:
    case TermOk{+lo, +be}:
      +b = Nat.sub(Mg.Term.loose(B), 1n)
      Ar.Both{ TermOk{K.most_l(Mg.Term.loose(A), b, l, (%el : K.Yes(Nat.is_le(_, l)); lo)), K.and.l(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), (%eb : K.Yes(_); be))}, TermOk{under(Mg.Term.loose(B), l, K.most_r(Mg.Term.loose(A), b, l, (%el : K.Yes(Nat.is_le(_, l)); lo))), K.and.r(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), (%eb : K.Yes(_); be))}}

def of_lam(+q: Bk.Quan, +B: Bk.Term, +l: Nat, x: TermOk<Bk.Term.Lam{q, B}, l>) -> TermOk<B, 1n+l>:
  match x:
    case TermOk{lo, be}:
      TermOk{under(Mg.Term.loose(B), l, lo), be}

def of_same(-A: Bk.Term, -T: Bk.Term, -l: Nat, el: {Mg.Term.loose(T) == Mg.Term.loose(A) : Nat}, eb: {Mg.Term.below(T, 0n) == Mg.Term.below(A, 0n) : Bool}, x: TermOk<T, l>) -> TermOk<A, l>:
  match x:
    case TermOk{lo, be}:
      TermOk{(%el : K.Yes(Nat.is_le(_, l)); lo), (%eb : K.Yes(_); be)}

def of_three(+A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +l: Nat, x: TermOk<Bk.Term.Rwt{A, B, C}, l>) -> Ar.Both<TermOk<A, l>, TermOk<C, l>>:
  match x:
    case TermOk{+lo, +be}:
      -t1 = Bool.and(Mg.Term.below(B, 0n), Mg.Term.below(C, 0n))
      +a = Mg.Term.loose(A)
      +b = Nat.sub(Mg.Term.loose(B), 2n)
      Ar.Both{
        TermOk{K.most_l(a, b, l, K.most_l(Nat.max(a, b), Mg.Term.loose(C), l, lo)), K.and.l(Mg.Term.below(A, 0n), t1, be)},
        TermOk{K.most_r(Nat.max(a, b), Mg.Term.loose(C), l, lo), K.and.r(Mg.Term.below(B, 0n), Mg.Term.below(C, 0n), K.and.r(Mg.Term.below(A, 0n), t1, be))}}

def of_sucs(n: Nat, +s: Mg.Name, +u: Mg.Name, +X: Bk.Term, +l: Nat, x: TermOk<Mg.Sucs(n, s, u, X), l>) -> TermOk<X, l>:
  match n:
    case 0n:
      x
    case 1n++p:
      +t1 = Mg.Sucs(p, s, u, X)
      of_sucs(p, s, u, X, l, {\{TermOk: lo => be => TermOk{K.most_l(Mg.Term.loose(t1), 0n, l, lo), (%K.and.t(Mg.Term.below(t1, 0n)) : K.Yes(_); be)}; \{}} : @x2: TermOk<Mg.Suc(s, u, t1), l> -> TermOk<t1, l>}(x))

def term_is(-T: Bk.Term, -T2: Bk.Term, -l: Nat, e: {T == T2 : Bk.Term}, x: TermOk<T, l>) -> TermOk<T2, l>:
  %e : TermOk<_, l>
  x

# a use of the variable of the level v
def use_of(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +v: Nat, +es2: Ens, g2: EsOk(c, d, most, w, p, es2), -es: Ens,
  k: @us2: Ar.Tree<U32> -> @s: Lt.Spent<us, v, us2> -> @t: Trail(c, d, i, us2, es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), U.U(v), td(es2)), us, es>:
  -t1 = Ar.arr(U32, us)
  %Equal.sym(Array<U32> & U32, Array.get(U32, t1, U.U(v)), (t1, P.At(U32, us, U.U(v))), P.get_is(U32, us, U.U(v))) : Step<c, d, most, i, w, m, p, L.Use.got(_, St.st(m), U.U(v), td(es2)), us, es>
  {\{Zero: ex2 => Turn.no{w, m, {==}, ok, Sl.later_refl(w, m)}; \{Succ: \{Zero: ex2 => (%Equal.sym(Array<U32>, Array.set(U32, t1, U.U(v), 0), Ar.arr(U32, P.With(U32, us, U.U(v), 0)), P.set_is(U32, us, U.U(v), 0)) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), _, td(es2)), us, es>; Turn.go{w, m, P.With(U32, us, U.U(v), 0), es2, {==}, ok, Sl.later_refl(w, m), P.with_full(U32, d, us, U.U(v), 0, fu), g2, k(P.With(U32, us, U.U(v), 0), Lt.Spent.last{Equal.sym(U32, 1, P.At(U32, us, U.U(v)), (%U321.back(P.At(U32, us, U.U(v))) : {1 == _ : U32}; (%Equal.sym(Nat, U32.to_nat(P.At(U32, us, U.U(v))), 1n, ex2) : {1 == U.U(_) : U32}; {==}))), {==}})}); \{Succ: x2 => ex2 => Turn.go{w, m, us, es2, {==}, ok, Sl.later_refl(w, m), fu, g2, k(us, Lt.Spent.many{x2, ex2, {==}})}; \{}}}; \{}}} : @x3: Nat -> @+ex2: {U32.to_nat(P.At(U32, us, U.U(v))) == x3 : Nat} -> Step<c, d, most, i, w, m, p, L.Use.go(x3, St.st(m), t1, U.U(v), td(es2)), us, es>}(U32.to_nat(P.At(U32, us, U.U(v))), {==})

# New variables
# -------------

def lt_uses(+d: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), +l: U32, h: K.Yes(U32.is_lt(l, U.U(P.Pow(d))))) -> K.Yes(Nat.is_lt(U32.to_nat(l), P.Pow(d))):
  %U321.to.from(P.Pow(d), hd) : K.Yes(Nat.is_lt(U32.to_nat(l), _))
  %Znat.lt.to(l, U.U(P.Pow(d))) : K.Yes(_)
  h

def bind_no(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, -m: St.M, -p: Nat, -us: Ar.Tree<U32>, -es: Ens, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Step<c, d, most, i, w, m, p, L.Walk.no(s, Ar.arr(U32, us)), us, es>:
  match z:
    case Sl.Halted{m2, e, ok, la, _}:
      %Equal.sym(S.St, s, St.st(m2), e) : Step<c, d, most, i, w, m, p, L.Walk.no(_, Ar.arr(U32, us)), us, es>
      Turn.no{w, m2, {==}, ok, la}

def bind(-c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +q: U32, +es2: Ens, -es: Ens,
  g2: K.Yes(U32.is_lt(l, U.U(P.Pow(d)))) -> EsOk(c, d, most, w, p, es2),
  k: @h: K.Yes(U32.is_lt(l, U.U(P.Pow(d)))) -> @t: Trail(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), q), es2) -> St.May<m, Trail(c, d, i, us, es)>
) -> Step<c, d, most, i, w, m, p, L.Walk.bind(St.st(m), Ar.arr(U32, us), l, q, td(es2)), us, es>:
  -t1 = Ar.arr(U32, us)
  %Equal.sym(Array<U32> & U32, Array.size(U32, t1), (t1, P.Size(U32, us)), P.size_go(U32, us)) : Step<c, d, most, i, w, m, p, L.Walk.bind.sized(_, St.st(m), l, q, td(es2)), us, es>
  %Equal.sym(U32, P.Size(U32, us), U.U(P.Pow(d)), P.full_size(U32, d, us, fu)) : Step<c, d, most, i, w, m, p, L.Walk.bind.if(U32.is_lt(l, _), St.st(m), t1, l, q, td(es2)), us, es>
  By.bool.of(U32.is_lt(l, U.U(P.Pow(d))), b => Step<c, d, most, i, w, m, p, L.Walk.bind.if(b, St.st(m), t1, l, q, td(es2)), us, es>, +eb => (+v = U32.to_nat(l); %U321.back(l) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Array.set(U32, t1, _, q), td(es2)), us, es>; %Equal.sym(Array<U32>, Array.set(U32, t1, U.U(v), q), Ar.arr(U32, P.With(U32, us, U.U(v), q)), P.set_is(U32, us, U.U(v), q)) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), _, td(es2)), us, es>; Turn.go{w, m, P.With(U32, us, U.U(v), q), es2, {==}, ok, Sl.later_refl(w, m), P.with_full(U32, d, us, U.U(v), q, fu), g2(eb), k(eb)}), eb => bind_no(c, d, most, i, w, m, p, us, es, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok)))

# Adding to a todo
# ----------------

# es with a level of l at most, all good
def Rest(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, l: Nat, es: Ens) -> Data:
  Ar.Both<K.Yes(Es.le(es, l)), EsOk(c, d, most, w, p, es)>

def add(-c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -k: Nat, -top: Bool, -t: U32, -T: Bk.Term, -es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  Rest(c, d, most, w, p, U32.to_nat(l), Con{En.term{l, g, k, top, False{}, t, T}, es}):
  Ar.Both{
    K.and.i(Nat.is_le(U32.to_nat(l), U32.to_nat(l)), Es.le(es, U32.to_nat(l)), K.le.refl(U32.to_nat(l)), Lt.fst(Yes.le(es, l), EsOk(c, d, most, w, p, es), r)),
    Ar.Both{Ar.Both{pt, Ar.Both{x, Ar.Both{y, Unit{}}}}, r}}

def Ifs(b: Bool, en: En, es: Ens) -> Ens:
  match b:
    case True{}:
      Con{en, es}
    case False{}:
      es

def add_if(b: Bool, -c: St.Ctx, -d: Nat, -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es)) ->
  Rest(c, d, most, w, p, U32.to_nat(l), Ifs(b, term.of2(l, g, k, t, T), es)):
  match b:
    case True{}:
      add(c, d, most, w, p, l, g, k, b, t, T, es, pt, x, y, r)
    case False{}:
      r

def td_if(b: Bool, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens) -> {td(Ifs(b, term.of2(l, g, k, t, T), es)) == L.Todo.if(b, l, g, t, td(es)) : L.Todo}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def its_if(b: Bool, -N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, -l: U32, -g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens) ->
  {its(N, ds, i, Ifs(b, term.of2(l, g, k, t, T), es)) == Lt.Live.if(b, U32.to_nat(l), R.gd(N, ds, i, g, k), T, its(N, ds, i, es)) : Lt.Items}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the live bit of a row's quantity
def live_of(+q: U32) -> R.Bl(S.Quan.live(S.Quan.of(q)), Ev.Quan.live(Mg.Quan.of(q))):
  Cl.live_nat(S.Quan.of(q))

def le_inc(es: Ens, +l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, h: Yes.le(es, l)) -> K.Yes(Es.le(es, U32.to_nat(U32.inc(l)))):
  %Equal.sym(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), e) : K.Yes(Es.le(es, _))
  le_up(es, U32.to_nat(l), h)

# the body of a binder at the front
def add_bind(-c: St.Ctx, +d: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -most: Nat, -w: Mg.Rows, -p: Nat, +l: U32, +g: L.Guard, +k: Nat, -t: U32, -T: Bk.Term, +es: Ens,
  pt: St.Is(c, w, t, T), x: TermOk<T, 1n+U32.to_nat(l)>, y: GuardOk<St.Ctx.N(c), d, most, p, g, k, l>, +r: Rest(c, d, most, w, p, U32.to_nat(l), es), +h: K.Yes(U32.is_lt(l, U.U(P.Pow(d))))) ->
  EsOk(c, d, most, w, p, Con{En.term{U32.inc(l), g, 1n+k, True{}, False{}, t, T}, es}):
  -t3 = U32.to_nat(U32.inc(l))
  -t2 = Nat.add(U32.to_nat(R.Gdepth(g)), 1n+k)
  +t1 = Znat.inc.to(l, U32.from_nat(P.Pow(d)), h)
  +e = t1
  Ar.Both{
    Ar.Both{pt, Ar.Both{(%Equal.sym(Nat, t3, 1n+U32.to_nat(l), e) : TermOk<T, _>; x), Ar.Both{{\{GuardOk: hu => ho => hn => hm => _ => GuardOk{Equal.trans(Nat, t3, 1n+U32.to_nat(l), t2, t1, (%Equal.sym(Nat, U32.to_nat(l), Nat.add(U32.to_nat(R.Gdepth(g)), k), hu) : {1n+_ == t2 : Nat}; Equal.sym(Nat, t2, 1n+Nat.add(U32.to_nat(R.Gdepth(g)), k), K.add.succ(U32.to_nat(R.Gdepth(g)), k)))), ho, hn, hm, (%Equal.sym(Nat, t3, 1n+U32.to_nat(l), t1) : K.Yes(Nat.is_le(_, P.Pow(d))); K.lt.le(U32.to_nat(l), P.Pow(d), lt_uses(d, hd, l, h)))}; \{}} : @y2: GuardOk<St.Ctx.N(c), d, most, p, g, k, l> -> GuardOk<St.Ctx.N(c), d, most, p, g, 1n+k, U32.inc(l)>}(y), Unit{}}}},
    Ar.Both{le_inc(es, l, e, Lt.fst(Yes.le(es, l), EsOk(c, d, most, w, p, es), r)), Lt.snd(Yes.le(es, l), EsOk(c, d, most, w, p, es), r)}}

# its items, as the kernel's binder gives them
def bind_its(-c: St.Ctx, -d: Nat, -i: Nat, -us: Ar.Tree<U32>, -l: U32, e: {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}, +g: L.Guard, -k: Nat, -t: U32, -T: Bk.Term, -es: Ens,
  x: Trail(c, d, i, us, Con{En.term{U32.inc(l), g, 1n+k, True{}, False{}, t, T}, es})) ->
  Lt.Trace<d, us, Con{Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd.N(c, i, g, k), None{}), True{}, T}, its.N(c, i, es)}>:
  match x:
    case Ar.Both{x, _}:
      %Equal.sym(Lv.Guard, Lv.Guard.bind(R.gd.N(c, i, g, k), None{}), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 1n+k), R.gd_bind(St.Ctx.N(c), St.Ctx.ds(c), i, g, k)) :
        Lt.Trace<d, us, Con{Lt.It.term{1n+U32.to_nat(l), _, True{}, T}, its.N(c, i, es)}>
      %e : Lt.Trace<d, us, Con{Lt.It.term{_, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, 1n+k), True{}, T}, its.N(c, i, es)}>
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
def front_no(leaf: Bool, -c: St.Ctx, -l: U32, -g: L.Guard, -k: Nat, -top: Bool, -t: U32, -T: Bk.Term, -rest: Ens, e: K.No(LeafK(S.Ref.kind(t))), x: Leaf.ok(leaf, top, t)) -> Front(Con{En.term{l, g, k, top, leaf, t, T}, rest}):
  match leaf x:
    case False{} x:
      Unit{}
    case True{} Ar.Both{_, h}:
      K.ff(Front(Con{En.term{l, g, k, top, leaf, t, T}, rest}), (%e : {_ == leaf : Bool}; h))

def level_at(+l: U32, +x: U32, +h: K.Yes(Nat.is_le(1n+U32.to_nat(x), U32.to_nat(l)))) -> {U32.sub(l, U32.inc(x)) == U.U(Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))) : U32}:
  +n = U32.to_nat(l)
  -t1 = U.U(Nat.sub(n, 1n+U32.to_nat(x)))
  %U321.back(l) : {U32.sub(_, U32.inc(x)) == t1 : U32}
  %U321.back(U32.inc(x)) : {U32.sub(U.U(n), _) == t1 : U32}
  %Equal.sym(Nat, U32.to_nat(U32.inc(x)), 1n+U32.to_nat(x), Cl.inc_to(x, N.fits.le(32n, 1n+U32.to_nat(x), n, h, Dou.fits.u32(l)))) : {U32.sub(U.U(n), U.U(_)) == t1 : U32}
  U.sub(n, 1n+U32.to_nat(x), h)

def level_is(+n: Nat, +i: Nat, h: K.Yes(Nat.is_le(1n+i, n))) -> {n == 1n+Nat.add(Nat.sub(n, 1n+i), i) : Nat}:
  %K.add.comm(i, Nat.sub(n, 1n+i)) : {n == 1n+_ : Nat}
  Equal.sym(Nat, 1n+Nat.add(i, Nat.sub(n, 1n+i)), n, K.le.sub(1n+i, n, h))

def level_lt(+n: Nat, +i: Nat, +most: Nat, +h: K.Yes(Nat.is_le(1n+i, n)), g: K.Yes(Nat.is_le(n, most))) -> K.Yes(Nat.is_lt(Nat.sub(n, 1n+i), most)):
  +v = Nat.sub(n, 1n+i)
  K.le.lt(v, most, K.le.trans(1n+v, 1n+Nat.add(v, i), most, K.le.add(v, i), (%level_is(n, i, h) : K.Yes(Nat.is_le(_, most)); g)))

def guard_l(-N: Mg.Names, -d: Nat, -most: Nat, -p: Nat, -g: L.Guard, -k: Nat, -l: U32, x: GuardOk<N, d, most, p, g, k, l>) -> K.Yes(Nat.is_le(U32.to_nat(l), P.Pow(d))):
  match x:
    case GuardOk{_, _, _, _, hl}:
      hl

def term_lo(-T: Bk.Term, -l: Nat, x: TermOk<T, l>) -> K.Yes(Mg.is_le.of2(T, l)):
  match x:
    case TermOk{lo, _}:
      lo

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
    case False{} True{} Ar.Both{e, _}:
      K.ff(K.Yes(Lt.Leafy(Bk.Term.App{q, X, Y})), e)
    case True{} True{} lok:
      {\{Bk.Term.Var: _ => (%Equal.sym(Bool, Te.takes.head(X), False{}, Lt.snd(K.Yes(Lv.Term.called(G, Bk.Term.App{q, X, Y})), K.No(Ev.Term.takes(Ev.Term.head(Bk.Term.App{q, X, Y}))), x)) : K.Yes(Bool.not(_)); {==}); \{Bk.Term.Ref: _ => {==}; \{Bk.Term.Ann: _ => _ => {==}; \{Bk.Term.Let: _ => _ => _ => {==}; \{Bk.Term.Typ: _ => {==}; \{Bk.Term.Min: _ => _ => {==}; \{Bk.Term.All: _ => _ => _ => {==}; \{Bk.Term.Lam: _ => _ => {==}; \{Bk.Term.App: _ => _ => _ => {==}; \{Bk.Term.Sig: _ => _ => _ => {==}; \{Bk.Term.Tup: _ => _ => _ => {==}; \{Bk.Term.Prj: _ => {==}; \{Bk.Term.Enu: _ => {==}; \{Bk.Term.Lab: _ => {==}; \{Bk.Term.Mat: _ => _ => _ => {==}; \{Bk.Term.Efq: {==}; \{Bk.Term.Eql: _ => _ => _ => {==}; \{Bk.Term.Rfl: {==}; \{Bk.Term.Rwt: _ => _ => _ => {==}; \{}}}}}}}}}}}}}}}}}}}} : @Y2: Bk.Term -> K.Yes(Lt.Leafy(Bk.Term.App{q, X, Y2}))}(Y)

def name_known(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, -x: U32) -> {Mg.Names.get(St.Ctx.N(c), x) == Mg.Names.get(R.Known(c, no), x) : Mg.Name}:
  %R.known_is(c, no) : {Mg.Names.get(_, x) == Mg.Names.get(R.Known(c, no), x) : Mg.Name}
  {==}

def sucs_known(-c: St.Ctx, +no: St.NamesOk<St.Ctx.N(c)>, +n: Nat, -X: Bk.Term, z: K.No(Nat.is_eq(n, 0n))) ->
  {Mg.Sucs(n, Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X) == Mg.Sucs(1n+K.pred(n), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X) : Bk.Term}:
  %R.known_is(c, no) : {Mg.Sucs(n, Mg.Names.get(_, 5), Mg.Names.get(_, 4), X) == Mg.Sucs(1n+K.pred(n), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X) : Bk.Term}
  Equal.cong(Nat, Bk.Term, a => Mg.Sucs(a, Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X), n, 1n+K.pred(n), By.nat(n, n2 => @z2: K.No(Nat.is_eq(n2, 0n)) -> {n2 == 1n+K.pred(n2) : Nat}, z2 => K.ft({0n == 1n+K.pred(0n) : Nat}, z2), p => z2 => {==})(z))

def app_calls(-G: Lv.Guard, -q: Bk.Quan, -X: Bk.Term, -Y: Bk.Term, -tk: Bool, x: Rf.Seen(G, Bk.Term.App{q, X, Y}, tk)) -> Lt.Calls(True{}, Bk.Term.App{q, X, Y}, G):
  Lt.fst(K.Yes(Lv.Term.called(G, Bk.Term.App{q, X, Y})), {Ev.Term.takes(Ev.Term.head(Bk.Term.App{q, X, Y})) == tk : Bool}, x)

def term_be(-T: Bk.Term, -l: Nat, x: TermOk<T, l>) -> K.Yes(Mg.Term.below(T, 0n)):
  match x:
    case TermOk{_, be}:
      be

def ask_is(-m: St.M, -top: Bool, -t: U32, -G: Lv.Guard, -T: Bk.Term, -T2: Bk.Term, -k: Nat, +ek: {U.U(k) == S.Ref.kind(t) : U32}, eq: {T == T2 : Bk.Term}, x: St.May<m, Asked(Bool.and(top, L.Ref.may_call(t)), G, T, Sp.Tk(t))>) -> St.May<m, Asked(Bool.and(top, MayK(U.U(k))), G, T2, Sp.Head.takes(U.U(k)))>:
  %eq : St.May<m, Asked(Bool.and(top, MayK(U.U(k))), G, _, Sp.Head.takes(U.U(k)))>
  %Equal.sym(U32, U.U(k), S.Ref.kind(t), ek) : St.May<m, Asked(Bool.and(top, MayK(_)), G, T, Sp.Head.takes(_))>
  x

def term_at(k: Nat, -c: St.Ctx, +d: Nat, +most: Nat, -i: Nat, +hd: K.Yes(N.fits(32n, P.Pow(d))), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: Nat, +us: Ar.Tree<U32>, +fu: P.Full(U32, d, us), +l: U32, +g: L.Guard, +kk: Nat, +top: Bool, +leaf: Bool, +t: U32, +rest: Ens, +gg: GuardOk<St.Ctx.N(c), d, most, p, g, kk, l>, +gr: Rest(c, d, most, w, p, U32.to_nat(l), rest), +no: St.NamesOk<St.Ctx.N(c)>, +T: Bk.Term, +ek: {U.U(k) == S.Ref.kind(t) : U32}, v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T), +gt: TermOk<T, U32.to_nat(l)>, +lok: Leaf.ok(leaf, top, t),
  hq: St.May<m, Asked(Bool.and(top, L.Ref.may_call(t)), R.gd.N(c, i, g, kk), T, Sp.Tk(t))>
) -> Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>:
  match k v:
    case 0n v:
      Empty.absurd(Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>, v)
    case 1n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      -t9: Lt.Item = Lt.It.term{U32.to_nat(l), R.gd.N(c, i, g, kk), False{}, X}
      +t7 = S.Quan.live(S.Quan.of(mm))
      +t4: En = En.term{l, g, kk, False{}, False{}, a, X}
      +t3 = Mg.App.of(mm, X, Y)
      +t6 = of_two(X, Y, t3, U32.to_nat(l), {==}, {==}, term_is(T, t3, U32.to_nat(l), eq, gt))
      -t5 = Lt.Calls(top, t3, R.gd.N(c, i, g, kk))
      +t2 = Ifs(t7, term.of2(l, g, kk, b, Y), rest)
      -t1: En = En.term{l, g, kk, top, leaf, t, t3}
      -t8 = Front(Con{t1, rest})
      %Equal.sym(Bk.Term, T, t3, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t1, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t1, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(1n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t1, rest}>
      %td_if(t7, l, g, kk, b, Y, rest) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, _}), us, Con{t1, rest}>
      Turn.go{w, m, us, Con{t4, t2}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t4, t2}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t4, t2}), add(c, d, most, w, p, l, g, kk, False{}, a, X, t2, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t6), gg, add_if(t7, c, d, most, w, p, l, g, kk, b, Y, rest, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t6), gg, gr))), x => Cp.may_map(m, Ar.Both<t5, t8>, Trail(c, d, i, us, Con{t1, rest}), +h2 => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t3, its.N(c, i, rest), {==}, {==}, Lt.fst(t5, t8, h2), (%live_of(mm) : Lt.Trace<d, us, Con{t9, Lt.Live.if(_, U32.to_nat(l), R.gd.N(c, i, g, kk), Y, its.N(c, i, rest))}>; (%its_if(t7, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, b, Y, rest) : Lt.Trace<d, us, Con{t9, _}>; Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t4, t2})>, Front(Con{t4, t2}), x)))}, Lt.snd(t5, t8, h2)}, Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd.N(c, i, g, kk), t3, False{}), Ar.Both<t5, t8>, +h => Ar.Both{seen_calls(top, R.gd.N(c, i, g, kk), t3, False{}, h, z => app_calls(R.gd.N(c, i, g, kk), Mg.Quan.of(mm), X, Y, False{}, z)), seen_front(top, leaf, l, g, kk, t, rest, R.gd.N(c, i, g, kk), Mg.Quan.of(mm), X, Y, h, lok)}, ask_is(m, top, t, R.gd.N(c, i, g, kk), T, t3, 1n, ek, eq, hq)))}
    case 2n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      -t18: Lt.Item = Lt.It.term{U32.to_nat(l), R.gd.N(c, i, g, kk), False{}, X}
      +t16 = S.Quan.live(S.Quan.of(mm))
      +t13: En = En.term{l, g, kk, False{}, False{}, a, X}
      +t12 = Mg.App.of(mm, X, Y)
      +t15 = of_two(X, Y, t12, U32.to_nat(l), {==}, {==}, term_is(T, t12, U32.to_nat(l), eq, gt))
      -t14 = Lt.Calls(top, t12, R.gd.N(c, i, g, kk))
      +t11 = Ifs(t16, term.of2(l, g, kk, b, Y), rest)
      -t10: En = En.term{l, g, kk, top, leaf, t, t12}
      -t17 = Front(Con{t10, rest})
      %Equal.sym(Bk.Term, T, t12, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t10, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t10, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(2n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t10, rest}>
      %td_if(t16, l, g, kk, b, Y, rest) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), L.Todo.term{l, g, False{}, a, _}), us, Con{t10, rest}>
      Turn.go{w, m, us, Con{t13, t11}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t13, t11}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t13, t11}), add(c, d, most, w, p, l, g, kk, False{}, a, X, t11, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t15), gg, add_if(t16, c, d, most, w, p, l, g, kk, b, Y, rest, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t15), gg, gr))), x => Cp.may_map(m, Ar.Both<t14, t17>, Trail(c, d, i, us, Con{t10, rest}), +h2 => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t12, its.N(c, i, rest), {==}, {==}, Lt.fst(t14, t17, h2), (%live_of(mm) : Lt.Trace<d, us, Con{t18, Lt.Live.if(_, U32.to_nat(l), R.gd.N(c, i, g, kk), Y, its.N(c, i, rest))}>; (%its_if(t16, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, b, Y, rest) : Lt.Trace<d, us, Con{t18, _}>; Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t13, t11})>, Front(Con{t13, t11}), x)))}, Lt.snd(t14, t17, h2)}, Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd.N(c, i, g, kk), t12, True{}), Ar.Both<t14, t17>, h => Ar.Both{seen_calls(top, R.gd.N(c, i, g, kk), t12, True{}, h, z => app_calls(R.gd.N(c, i, g, kk), Mg.Quan.of(mm), X, Y, True{}, z)), front_no(leaf, c, l, g, kk, top, t, t12, rest, (%ek : K.No(LeafK(_)); {==}), lok)}, ask_is(m, top, t, R.gd.N(c, i, g, kk), T, t12, 2n, ek, eq, hq)))}
    case 3n Mg.View0{_, +eq, _}:
      -t20 = Lt.Calls(top, Ref.get(c, no, t), R.gd.N(c, i, g, kk))
      -t19: En = En.term{l, g, kk, top, leaf, t, Ref.get(c, no, t)}
      -t21 = Front(Con{t19, rest})
      %Equal.sym(Bk.Term, T, Ref.get(c, no, t), (%name_known(c, no, S.Ref.at(t)) : {T == Bk.Term.Ref{_} : Bk.Term}; eq)) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t19, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x => Cp.may_map(m, Ar.Both<t20, t21>, Trail(c, d, i, us, Con{t19, rest}), +h2 => Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Ref.get(c, no, t), its.N(c, i, rest), {==}, {==}, Lt.fst(t20, t21, h2), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x)}, Lt.snd(t20, t21, h2)}, Cp.may_map(m, Asked(Bool.and(top, True{}), R.gd.N(c, i, g, kk), Ref.get(c, no, t), False{}), Ar.Both<t20, t21>, h => Ar.Both{seen_calls(top, R.gd.N(c, i, g, kk), Ref.get(c, no, t), False{}, h, z => Lt.fst(K.Yes(Lv.Term.called(R.gd.N(c, i, g, kk), Ref.get(c, no, t))), K.No(Ev.Term.takes(Ev.Term.head(Ref.get(c, no, t)))), z)), front_no(leaf, c, l, g, kk, top, t, Ref.get(c, no, t), rest, (%ek : K.No(LeafK(_)); {==}), lok)}, ask_is(m, top, t, R.gd.N(c, i, g, kk), T, Ref.get(c, no, t), 3n, ek, (%name_known(c, no, S.Ref.at(t)) : {T == Bk.Term.Ref{_} : Bk.Term}; eq), hq)))}
    case 4n Mg.View1b{+mm, +a, +b, +e, +X, r, _, _, _}:
      -t22: En = En.term{l, g, kk, top, leaf, t, T}
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t22, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t22, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(4n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t22, rest}>
      bind_no(c, d, most, i, w, m, p, us, Con{t22, rest}, S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 5n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      +t24 = term.of2(l, g, kk, a, X)
      +t23: Bk.Term = Bk.Term.Ann{X, Y}
      -t25: En = En.term{l, g, kk, top, leaf, t, t23}
      %Equal.sym(Bk.Term, T, t23, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t25, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t25, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(5n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t25, rest}>
      Turn.go{w, m, us, Con{t24, rest}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t24, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t24, rest}), add(c, d, most, w, p, l, g, kk, True{}, a, X, rest, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, t23, U32.to_nat(l), {==}, {==}, term_is(T, t23, U32.to_nat(l), eq, gt))), gg, gr)), x2 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t23, its.N(c, i, rest), {==}, {==}, calls_if(top, t23, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t24, rest})>, Front(Con{t24, rest}), x2)}, front_no(leaf, c, l, g, kk, top, t, t23, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 6n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      -t31: Lt.Item = Lt.It.term{1n+U32.to_nat(l), Lv.Guard.bind(R.gd.N(c, i, g, kk), None{}), True{}, Y}
      +t30 = S.Quan.live(S.Quan.of(mm))
      -t29 = P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm))
      +t28 = Ifs(t30, term.of2(l, g, kk, a, X), rest)
      -t26: Bk.Term = Bk.Term.Let{Mg.Quan.of(mm), X, Y}
      -t27: En = En.term{l, g, kk, top, leaf, t, t26}
      %Equal.sym(Bk.Term, T, t26, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t27, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t27, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(6n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t27, rest}>
      %td_if(t30, l, g, kk, a, X, rest) : Step<c, d, most, i, w, m, p, L.Walk.bind(St.st(m), Ar.arr(U32, us), l, S.Quan.of(mm), L.Todo.term{U32.inc(l), g, True{}, b, _}), us, Con{t27, rest}>
      bind(c, d, most, i, w, m, ok, p, us, fu, l, S.Quan.of(mm), Con{En.term{U32.inc(l), g, 1n+kk, True{}, False{}, b, Y}, t28}, Con{t27, rest}, h => add_bind(c, d, hd, most, w, p, l, g, kk, b, Y, t28, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, of_bind(X, Y, t26, U32.to_nat(l), {==}, {==}, term_is(T, t26, U32.to_nat(l), eq, gt))), gg, add_if(t30, c, d, most, w, p, l, g, kk, a, X, rest, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, 1n+U32.to_nat(l)>, of_bind(X, Y, t26, U32.to_nat(l), {==}, {==}, term_is(T, t26, U32.to_nat(l), eq, gt))), gg, gr), h), +h => x => St.May.yes{Ar.Both{Lt.Tr.let{U32.to_nat(l), R.gd.N(c, i, g, kk), top, S.Quan.of(mm), X, Y, its.N(c, i, rest), {==}, lt_uses(d, hd, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : K.Yes(_); Lt.fst(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr)), (%live_of(mm) : Lt.Trace<d, t29, Con{t31, Lt.Live.if(_, U32.to_nat(l), R.gd.N(c, i, g, kk), X, its.N(c, i, rest))}>; (%its_if(t30, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, rest) : Lt.Trace<d, t29, Con{t31, _}>; bind_its(c, d, i, t29, l, Znat.inc.to(l, U32.from_nat(P.Pow(d)), h), g, kk, b, Y, t28, x)))}, front_no(leaf, c, l, g, kk, top, t, t26, rest, (%ek : K.No(LeafK(_)); {==}), lok)}})
    case 7n Mg.View3{+mm, +a, +b, +e, +X, +Y, +Z, r, +px, _, +pz, +eq}:
      +t34 = term.of2(l, g, kk, a, X)
      +t33 = term.of2(l, g, kk, e, Z)
      +t32: Bk.Term = Bk.Term.Rwt{X, Y, Z}
      -t36: En = En.term{l, g, kk, top, leaf, t, t32}
      +t35 = of_three(X, Y, Z, U32.to_nat(l), term_is(T, t32, U32.to_nat(l), eq, gt))
      %Equal.sym(Bk.Term, T, t32, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t36, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t36, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(7n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t36, rest}>
      Turn.go{w, m, us, Con{t34, Con{t33, rest}}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t34, Con{t33, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t34, Con{t33, rest}}), add(c, d, most, w, p, l, g, kk, True{}, a, X, Con{t33, rest}, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Z, U32.to_nat(l)>, t35), gg, add(c, d, most, w, p, l, g, kk, True{}, e, Z, rest, pz, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Z, U32.to_nat(l)>, t35), gg, gr))), x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t32, its.N(c, i, rest), {==}, {==}, calls_if(top, t32, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t34, Con{t33, rest}})>, Front(Con{t34, Con{t33, rest}}), x)}, front_no(leaf, c, l, g, kk, top, t, t32, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 8n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      +t39 = term.of2(l, g, kk, a, X)
      +t38 = term.of2(l, g, kk, b, Y)
      +t37: Bk.Term = Bk.Term.Min{X, Y}
      -t41: En = En.term{l, g, kk, top, leaf, t, t37}
      +t40 = of_two(X, Y, t37, U32.to_nat(l), {==}, {==}, term_is(T, t37, U32.to_nat(l), eq, gt))
      %Equal.sym(Bk.Term, T, t37, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t41, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t41, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(8n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t41, rest}>
      Turn.go{w, m, us, Con{t39, Con{t38, rest}}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t39, Con{t38, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t39, Con{t38, rest}}), add(c, d, most, w, p, l, g, kk, True{}, a, X, Con{t38, rest}, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t40), gg, add(c, d, most, w, p, l, g, kk, True{}, b, Y, rest, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t40), gg, gr))), x3 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t37, its.N(c, i, rest), {==}, {==}, calls_if(top, t37, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t39, Con{t38, rest}})>, Front(Con{t39, Con{t38, rest}}), x3)}, front_no(leaf, c, l, g, kk, top, t, t37, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 9n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      -t43: Bk.Term = Bk.Term.Lam{Mg.Quan.of(mm), X}
      -t42: En = En.term{l, g, kk, top, leaf, t, t43}
      %Equal.sym(Bk.Term, T, t43, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t42, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t42, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(9n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t42, rest}>
      bind(c, d, most, i, w, m, ok, p, us, fu, l, S.Quan.of(mm), Con{En.term{U32.inc(l), g, 1n+kk, True{}, False{}, a, X}, rest}, Con{t42, rest}, h => add_bind(c, d, hd, most, w, p, l, g, kk, a, X, rest, px, of_lam(Mg.Quan.of(mm), X, U32.to_nat(l), term_is(T, t43, U32.to_nat(l), eq, gt)), gg, gr, h), +h => x => St.May.yes{Ar.Both{Lt.Tr.lam{U32.to_nat(l), R.gd.N(c, i, g, kk), top, S.Quan.of(mm), X, its.N(c, i, rest), {==}, lt_uses(d, hd, l, h), (%its_le(St.Ctx.N(c), St.Ctx.ds(c), i, rest, U32.to_nat(l)) : K.Yes(_); Lt.fst(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr)), bind_its(c, d, i, P.With(U32, us, U.U(U32.to_nat(l)), S.Quan.of(mm)), l, Znat.inc.to(l, U32.from_nat(P.Pow(d)), h), g, kk, a, X, rest, x)}, front_no(leaf, c, l, g, kk, top, t, t43, rest, (%ek : K.No(LeafK(_)); {==}), lok)}})
    case 10n Mg.View1{+mm, +a, +b, +e, +X, r, +px, +eq}:
      +t45: Bk.Term = Bk.Term.Prj{X}
      -t46: En = En.term{l, g, kk, top, leaf, t, t45}
      +t44 = term.of2(l, g, kk, a, X)
      %Equal.sym(Bk.Term, T, t45, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t46, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t46, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(10n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t46, rest}>
      Turn.go{w, m, us, Con{t44, rest}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t44, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t44, rest}), add(c, d, most, w, p, l, g, kk, True{}, a, X, rest, px, of_same(X, t45, U32.to_nat(l), {==}, {==}, term_is(T, t45, U32.to_nat(l), eq, gt)), gg, gr)), x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t45, its.N(c, i, rest), {==}, {==}, calls_if(top, t45, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t44, rest})>, Front(Con{t44, rest}), x)}, front_no(leaf, c, l, g, kk, top, t, t45, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 11n Mg.View2b{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      +t49 = term.of2(l, g, kk, b, X)
      +t48 = term.of2(l, g, kk, e, Y)
      -t47: En = En.term{l, g, kk, top, leaf, t, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}}
      %Equal.sym(Bk.Term, T, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, (%name_known(c, no, a) : {T == Bk.Term.Mat{_, X, Y} : Bk.Term}; eq)) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t47, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t47, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(11n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t47, rest}>
      Turn.go{w, m, us, Con{t49, Con{t48, rest}}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t49, Con{t48, rest}}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t49, Con{t48, rest}}), add(c, d, most, w, p, l, g, kk, True{}, b, X, Con{t48, rest}, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, U32.to_nat(l), {==}, {==}, term_is(T, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, U32.to_nat(l), (%name_known(c, no, a) : {T == Bk.Term.Mat{_, X, Y} : Bk.Term}; eq), gt))), gg, add(c, d, most, w, p, l, g, kk, True{}, e, Y, rest, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, of_two(X, Y, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, U32.to_nat(l), {==}, {==}, term_is(T, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, U32.to_nat(l), (%name_known(c, no, a) : {T == Bk.Term.Mat{_, X, Y} : Bk.Term}; eq), gt))), gg, gr))), x4 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t49, Con{t48, rest}})>, Front(Con{t49, Con{t48, rest}}), x4)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Mat{Mg.Names.get(R.Known(c, no), a), X, Y}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 12n Mg.View0{_, +eq, _}:
      %Equal.sym(Bk.Term, T, Bk.Term.Efq{}, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Efq{}}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x5 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Efq{}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Efq{}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x5)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Efq{}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 13n Mg.View2{+mm, +a, +b, +e, +X, +Y, r, +px, +py, _, +eq}:
      +t55 = S.Quan.live(S.Quan.of(mm))
      +t53 = term.of2(l, g, kk, b, Y)
      +t51 = Mg.Tup.of(mm, X, Y)
      +t54 = of_two(X, Y, t51, U32.to_nat(l), {==}, {==}, term_is(T, t51, U32.to_nat(l), eq, gt))
      -t52: En = En.term{l, g, kk, top, leaf, t, t51}
      +t50 = Ifs(t55, term.of2(l, g, kk, a, X), Con{t53, rest})
      %Equal.sym(Bk.Term, T, t51, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t52, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t52, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(13n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t52, rest}>
      %td_if(t55, l, g, kk, a, X, Con{t53, rest}) : Step<c, d, most, i, w, m, p, L.Walk.on(St.st(m), Ar.arr(U32, us), _), us, Con{t52, rest}>
      Turn.go{w, m, us, t50, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(t50, U32.to_nat(l))), EsOk(c, d, most, w, p, t50), add_if(t55, c, d, most, w, p, l, g, kk, a, X, Con{t53, rest}, px, Lt.fst(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t54), gg, add(c, d, most, w, p, l, g, kk, True{}, b, Y, rest, py, Lt.snd(TermOk<X, U32.to_nat(l)>, TermOk<Y, U32.to_nat(l)>, t54), gg, gr))), x => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t51, its.N(c, i, rest), {==}, {==}, calls_if(top, t51, R.gd.N(c, i, g, kk), Unit{}), (%live_of(mm) : Lt.Trace<d, us, Lt.Live.if(_, U32.to_nat(l), R.gd.N(c, i, g, kk), X, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t53, rest}))>; (%its_if(t55, St.Ctx.N(c), St.Ctx.ds(c), i, l, g, kk, a, X, Con{t53, rest}) : Lt.Trace<d, us, _>; Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, t50)>, Front(t50), x)))}, front_no(leaf, c, l, g, kk, top, t, t51, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 14n Mg.View1b{+mm, +a, +b, +e, +X, r, +px, +ok1, +eq}:
      +t57 = term.of2(l, g, kk, b, X)
      -t56 = Mg.Sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X)
      -t58: En = En.term{l, g, kk, top, leaf, t, t56}
      %Equal.sym(Bk.Term, T, t56, (%sucs_known(c, no, U32.to_nat(a), X, Cp.nz(a, K.t.l(a, ok1))) : {T == _ : Bk.Term}; eq)) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t58, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.row(U32.to_nat(_), S.Row.view(St.st(m), t), Ar.arr(U32, us), l, g, td(rest)), us, Con{t58, rest}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, e}, St.view_is(c, w, m, ok, t, mm, a, b, e, T, r)) : Step<c, d, most, i, w, m, p, L.Term.row(14n, _, Ar.arr(U32, us), l, g, td(rest)), us, Con{t58, rest}>
      Turn.go{w, m, us, Con{t57, rest}, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(K.Yes(Es.le(Con{t57, rest}, U32.to_nat(l))), EsOk(c, d, most, w, p, Con{t57, rest}), add(c, d, most, w, p, l, g, kk, True{}, b, X, rest, px, of_sucs(1n+K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X, U32.to_nat(l), term_is(T, t56, U32.to_nat(l), (%sucs_known(c, no, U32.to_nat(a), X, Cp.nz(a, K.t.l(a, ok1))) : {T == _ : Bk.Term}; eq), gt)), gg, gr)), x => St.May.yes{Ar.Both{Lt.Tr.suc{U32.to_nat(l), R.gd.N(c, i, g, kk), top, K.pred(U32.to_nat(a)), Mg.Names.get(R.Known(c, no), 5), Mg.Names.get(R.Known(c, no), 4), X, its.N(c, i, rest), {==}, Lt.fst(Lt.Trace<d, us, its(St.Ctx.N(c), St.Ctx.ds(c), i, Con{t57, rest})>, Front(Con{t57, rest}), x)}, front_no(leaf, c, l, g, kk, top, t, t56, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 15n Mg.View0{_, +eq, _}:
      %Equal.sym(Bk.Term, T, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, (%name_known(c, no, S.Ref.at(t)) : {T == Bk.Term.Lab{_} : Bk.Term}; eq)) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x6 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x6)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Lab{Mg.Names.get(R.Known(c, no), S.Ref.at(t))}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 16n Mg.View0{_, +eq, _}:
      Rf.free_no(S.Ref.at(t), (%eq : K.Yes(Mg.Term.below(_, 0n)); term_be(T, U32.to_nat(l), gt)), Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>)
    case 17n Mg.View2{+mm, _, _, _, +X, +Y, _, _, _, _, +eq}:
      +t59: Bk.Term = Bk.Term.All{Mg.Quan.of(mm), X, Y}
      %Equal.sym(Bk.Term, T, t59, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, t59}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x7 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t59, its.N(c, i, rest), {==}, {==}, calls_if(top, t59, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x7)}, front_no(leaf, c, l, g, kk, top, t, t59, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 18n Mg.View2{+mm, _, _, _, +X, +Y, _, _, _, _, +eq}:
      +t60: Bk.Term = Bk.Term.Sig{Mg.Quan.of(mm), X, Y}
      %Equal.sym(Bk.Term, T, t60, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, t60}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x8 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t60, its.N(c, i, rest), {==}, {==}, calls_if(top, t60, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x8)}, front_no(leaf, c, l, g, kk, top, t, t60, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 19n Mg.View1{_, _, _, _, +X, _, _, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Typ{X}, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Typ{X}}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x9 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Typ{X}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Typ{X}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x9)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Typ{X}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 20n Mg.ViewL{+ks, _, _, +eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Enu{ks}}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x10 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Enu{ks}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Enu{ks}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x10)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Enu{ks}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 21n Mg.View3{_, _, _, _, +X, +Y, +Z, _, _, _, _, +eq}:
      +t61: Bk.Term = Bk.Term.Eql{X, Y, Z}
      %Equal.sym(Bk.Term, T, t61, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, t61}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x11 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, t61, its.N(c, i, rest), {==}, {==}, calls_if(top, t61, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x11)}, front_no(leaf, c, l, g, kk, top, t, t61, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 22n Mg.View0{_, +eq, _}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{En.term{l, g, kk, top, leaf, t, Bk.Term.Rfl{}}, rest}>
      Turn.go{w, m, us, rest, {==}, ok, Sl.later_refl(w, m), fu, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), x12 => St.May.yes{Ar.Both{Lt.Tr.part{U32.to_nat(l), R.gd.N(c, i, g, kk), top, Bk.Term.Rfl{}, its.N(c, i, rest), {==}, {==}, calls_if(top, Bk.Term.Rfl{}, R.gd.N(c, i, g, kk), Unit{}), Lt.fst(Lt.Trace<d, us, its.N(c, i, rest)>, Front(rest), x12)}, front_no(leaf, c, l, g, kk, top, t, Bk.Term.Rfl{}, rest, (%ek : K.No(LeafK(_)); {==}), lok)}}}
    case 23n Mg.View0{_, +eq, _}:
      -t62: En = En.term{l, g, kk, top, leaf, t, Te2.Var.at(t)}
      %Equal.sym(Bk.Term, T, Te2.Var.at(t), eq) : Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, _}, rest}>
      +x = S.Ref.at(t)
      +lo = term_lo(Bk.Term.Var{U32.to_nat(x)}, U32.to_nat(l), term_is(T, Te2.Var.at(t), U32.to_nat(l), eq, gt))
      +v = Nat.sub(U32.to_nat(l), 1n+U32.to_nat(x))
      %ek : Step<c, d, most, i, w, m, p, L.Term.go(Tway(_), St.st(m), Ar.arr(U32, us), l, g, t, td(rest)), us, Con{t62, rest}>
      %Equal.sym(U32, U32.sub(l, U32.inc(x)), U.U(v), level_at(l, x, lo)) : Step<c, d, most, i, w, m, p, L.Use.of(St.st(m), Ar.arr(U32, us), _, td(rest)), us, Con{t62, rest}>
      use_of(c, d, most, i, w, m, ok, p, us, fu, v, rest, Lt.snd(Yes.le(rest, l), EsOk(c, d, most, w, p, rest), gr), Con{t62, rest}, us2 => s => y => St.May.yes{Ar.Both{Lt.Tr.var{U32.to_nat(l), R.gd.N(c, i, g, kk), top, U32.to_nat(x), v, its.N(c, i, rest), us2, {==}, level_is(U32.to_nat(l), U32.to_nat(x), lo), level_lt(U32.to_nat(l), U32.to_nat(x), P.Pow(d), lo, guard_l(St.Ctx.N(c), d, most, p, g, kk, l, gg)), s, Lt.fst(Lt.Trace<d, us2, its.N(c, i, rest)>, Front(rest), y)}, front_no(leaf, c, l, g, kk, top, t, Te2.Var.at(t), rest, (%ek : K.No(LeafK(_)); {==}), lok)}})
    case 24n+j v:
      Empty.absurd(Step<c, d, most, i, w, m, p, go.way(t, m, us, l, g, rest), us, Con{En.term{l, g, kk, top, leaf, t, T}, rest}>, v)


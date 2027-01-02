import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../../Shared/shared.bend as Sd
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./known_terms.bend as K2
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_grow.bend as Gr
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/table.bend as Tb
import ../../../Shared/proofs/double.bend as Do

# What a number says of its term
# ==============================

# Steps
# -----
# no step comes back, and none after it
def kept_two(-a: Bool, -b: Bool, -c: Bool, h: St.Kept<a, b>, g: St.Kept<b, c>) -> St.Kept<a, c>:
  match h g:
    case _ St.Kept.none{_}:
      g
    case St.Kept.same{e} St.Kept.same{e2}:
      St.Kept.same{Equal.trans(Bool, c, b, a, e2, e)}
    case St.Kept.none{e} St.Kept.same{e2}:
      St.Kept.none{Equal.trans(Bool, c, b, True{}, e2, e)}

def refl(-w: Mg.Rows, -m: St.M) -> St.Later<w, m, w, m>:
  St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}

def trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  match a b:
    case St.Later{x, dd, em, eo, ed} St.Later{x2, dd2, em2, eo2, ed2}:
      St.Later{
        Kp.ext_trans(w, w2, w3, x, x2), kept_two(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), U32.is_zero(St.M.left(m3)), dd, dd2),
        (%em : {St.World.mark(St.M.w(m3)) == _ : U32}; em2),
        (%eo : {St.World.open(St.M.w(m3)) == _ : Bool}; eo2),
        (%ed : {St.World.defs(St.M.w(m3)) == _ : Ar.Tree<S.Def>}; ed2)}

def may(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -P: Data, a: St.Later<w, m, w2, m2>, p: St.May<m, P>) -> St.May<m2, P>:
  match a p:
    case St.Later{_, dd, _, _, _} St.May.dead{e}:
      St.May.dead{{\{St.Kept.none: e2 => e2; \{St.Kept.same: e2 => (%e : {U32.is_zero(St.M.left(m2)) == _ : Bool}; e2); \{}}} : @h2: St.Kept<U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2))> -> St.Yes.left(m2)}(dd)}
    case _ St.May.yes{_}:
      p
# a state with no step left
type Halts<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Halts{m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: K.Yes(U32.is_zero(St.M.left(m2)))}

def halts(-c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>) -> Halts<c, w, m, S.St.halt(St.st(m))>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      Halts{
        St.M{rows, heads, mask, weak, n, g, new, 0, v}, {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, 0, K.le.of_zero(U32.to_nat(left)), By.bool(U32.is_zero(left), b => K.Yes(Bool.or(Bool.not(b), True{})), {==}, {==})),
        St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}, {==}}, {==}}

def min_zero(+x: U32, h: K.Yes(U32.is_zero(U32.min(x, 3)))) -> K.Yes(U32.is_zero(x)):
  match x:
    case U32{+x}:
      By.bool(U32.is_lt(U32{x}, 3), b => @h2: K.Yes(U32.is_zero(Bool.pick(U32, b, U32{x}, 3))) -> K.Yes(U32.is_zero(U32{x})), h2 => h2, h2 => K.ff(K.Yes(U32.is_zero(U32{x})), h2))(h)

def zero_nat(+x: U32, h: {U32.to_nat(x) == 0n : Nat}) -> {x == 0 : U32}:
  %U321.back(x) : {_ == 0 : U32}
  %h : {U.U(U32.to_nat(x)) == U.U(_) : U32}
  {==}

# A term with no index around it
# ------------------------------

def closed_zero(+t: U32, h: K.Yes(S.Ref.is_closed(t))) -> K.Yes(U32.is_zero(S.Ref.loose(t))):
  %B.closed_loose(t) : K.Yes(_)
  h

def zero_closed(+t: U32, h: {S.Ref.loose(t) == 0 : U32}) -> K.Yes(S.Ref.is_closed(t)):
  %Equal.sym(Bool, S.Ref.is_closed(t), U32.is_zero(S.Ref.loose(t)), B.closed_loose(t)) : K.Yes(_)
  %Equal.sym(U32, S.Ref.loose(t), 0, h) : K.Yes(U32.is_zero(_))
  {==}

def row_tight(-w: Mg.Rows, +t: U32, -T: Bk.Term, +m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: K.Yes(S.Ref.is_closed(t))) -> {Mg.Term.loose(T) == 0n : Nat}:
  match r:
    case Mg.Rowed{_, _, lm, cl, _}:
      %cl : {_ == 0n : Nat}
      %Equal.sym(U32, S.Mask.loose(m), 0, Q.eq.of(S.Mask.loose(m), 0, min_zero(S.Mask.loose(m), (%lm : K.Yes(U32.is_zero(_)); closed_zero(t, h))))) : {U32.to_nat(_) == 0n : Nat}
      {==}

def tight_row(-w: Mg.Rows, +t: U32, -T: Bk.Term, +m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: {Mg.Term.loose(T) == 0n : Nat}) -> K.Yes(S.Ref.is_closed(t)):
  match r:
    case Mg.Rowed{_, _, lm, cl, _}:
      zero_closed(t, (%zero_nat(S.Mask.loose(m), (%h : {U32.to_nat(S.Mask.loose(m)) == _ : Nat}; cl)) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm))

def leaf_tight(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: K.Yes(Mg.Leaf.ok(N, k, t)), h: K.Yes(S.Ref.is_closed(t))) -> {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat}:
  Tb.of(~Mg.Form, 0n, k => @+ok: K.Yes(Mg.Leaf.ok(N, k, t)) -> {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat}, k, f, m => {==}, ((ok => {==}), (ok => {==}), (ok => {==}), (ok => {==}), (ok => {==}), (ok => (+p = Bool.not(Mg.Ref.is_new(t)); +q = U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)); +r = U32.is_lt(S.Ref.at(t), S.LEVELS()); +ha = K.and.r(p, Bool.and(q, r), ok); +hz = Q.eq.of(U32.inc(S.Ref.at(t)), 0, min_zero(U32.inc(S.Ref.at(t)), (%Q.eq.of(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3), K.and.l(q, r, ha)) : K.Yes(U32.is_zero(_)); closed_zero(t, h)))); K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 23n, S.Ref.at(t))) == 0n : Nat}, U32.to_nat(S.Ref.at(t)), (%hz : {U32.to_nat(_) == 1n+U32.to_nat(S.Ref.at(t)) : Nat}; (+q2 = U32.to_nat(S.Ref.at(t)); +f2 = Equal.trans(Bool, N.fits(32n, 1n+q2), U32.is_lt(U.U(q2), 4294967295), True{}, Equal.sym(Bool, U32.is_lt(U.U(q2), 4294967295), N.fits(32n, 1n+q2), Q.below.top(q2, Do.fits.u32(S.Ref.at(t)))), (%Equal.sym(U32, U.U(q2), S.Ref.at(t), U321.back(S.Ref.at(t))) : K.Yes(U32.is_lt(_, 4294967295)); Q.lt.trans(S.Ref.at(t), 4294967290, 4294967295, Q.lt.trans(S.Ref.at(t), S.LEVELS(), 4294967290, K.and.r(q, r, ha), {==}), {==}))); %U321.back(S.Ref.at(t)) : {U32.to_nat(U32.inc(_)) == 1n+q2 : Nat}; U321.to.from(1n+q2, f2)))))), Unit{}))(ok)

def tight_leaf(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: K.Yes(Mg.Leaf.ok(N, k, t)), h: {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat}) -> K.Yes(S.Ref.is_closed(t)):
  +t3 = Mg.Ref.is_new(t)
  -t2 = Mg.Names.has(N, S.Ref.at(t))
  +t1 = S.Ref.is_closed(t)
  Tb.of(~Mg.Form, 0n, k => @+ok: K.Yes(Mg.Leaf.ok(N, k, t)) -> @h: {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat} -> K.Yes(t1), k, f, m => {==}, ((ok => h => K.and.l(t1, t2, K.and.r(Bool.not(t3), Bool.and(t1, t2), ok))), (ok => h => K.and.r(Bool.not(t3), t1, ok)), (ok => h => K.and.l(t1, t2, K.and.r(Bool.not(t3), Bool.and(t1, t2), ok))), (ok => h => K.and.l(t1, t3, ok)), (ok => h => K.and.r(Bool.not(t3), t1, ok)), (ok => h => K.zero.succ(K.Yes(t1), U32.to_nat(S.Ref.at(t)), Equal.sym(Nat, 1n+U32.to_nat(S.Ref.at(t)), 0n, h))), Unit{}))(ok)(h)

def tight(-N: Mg.Names, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: K.Yes(S.Ref.is_closed(t))) -> {Mg.Term.loose(T) == 0n : Nat}:
  match p:
    case Mg.Is.leaf{f, ok, eq, _}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : {Mg.Term.loose(_) == 0n : Nat}
      leaf_tight(N, t, Mg.Knd(t), f, ok, h)
    case Mg.Is.a{m, a, b, c, X, _, r, _, _}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, _, r, _, _, _}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, _, r, _, _, _, _}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, _, r, _, _, _, _}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, _, r, _, _, _, _}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{ks, _, _, _, eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : {Mg.Term.loose(_) == 0n : Nat}
      {==}

def closed(-N: Mg.Names, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: {Mg.Term.loose(T) == 0n : Nat}) -> K.Yes(S.Ref.is_closed(t)):
  match p:
    case Mg.Is.leaf{f, ok, eq, _}:
      tight_leaf(N, t, Mg.Knd(t), f, ok, (%eq : {Mg.Term.loose(_) == 0n : Nat}; h))
    case Mg.Is.a{m, a, b, c, X, _, r, _, _}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, _, r, _, _, _}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, _, r, _, _, _, _}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, _, r, _, _, _, _}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, _, r, _, _, _, _}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{_, _, ok, _, _}:
      ok

# Names
# -----

# the names of N from 1 on are R
type Rest<-N: Mg.Names, -x: U32, -R: Mg.Names> is Data:
  Rest{j: Nat, ej: {U32.to_nat(x) == 1n+j : Nat}, lt: K.Yes(Nat.is_lt(j, List.length(&2, Mg.Name, R))), eg: {Mg.Names.get(N, x) == Mg.Names.go(R, j) : Mg.Name}}

def rest_of(-N: Mg.Names, -k0: Mg.Name, -R: Mg.Names, +eq: {N == Con{k0, R} : Mg.Names}, +x: U32, +h: K.Yes(Mg.Names.has(N, x))) -> Rest<N, x, R>:
  -t1 = Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, N))
  +nz = K.not.t(U32.is_zero(x), K.and.l(Bool.not(U32.is_zero(x)), t1, h))
  +j = U32.to_nat(U32.sub(x, 1))
  +e = Gr.pred(x, nz)
  Rest{j, e,
    (%e : K.Yes(Nat.is_lt(_, List.length(&2, Mg.Name, Con{k0, R})));
     %eq : K.Yes(Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, _)));
     K.and.r(Bool.not(U32.is_zero(x)), t1, h)),
    (%Equal.sym(Mg.Names, N, Con{k0, R}, eq) : {Mg.Names.go(_, U32.to_nat(x)) == Mg.Names.go(R, j) : Mg.Name};
     %Equal.sym(Nat, U32.to_nat(x), 1n+j, e) : {Mg.Names.go(Con{k0, R}, _) == Mg.Names.go(R, j) : Mg.Name};
     {==})}

def solid_go(R: Mg.Names, j: Nat, +h: K.Yes(St.Names.solid(R))) -> K.Yes(Mg.Name.below(Mg.Names.go(R, j), 0n)):
  match R j:
    case Nil{} _:
      {==}
    case Con{+k, +rest} 0n:
      K.and.l(Mg.Name.below(k, 0n), St.Names.solid(rest), h)
    case Con{+k, +rest} 1n+j:
      solid_go(rest, j, K.and.r(Mg.Name.below(k, 0n), St.Names.solid(rest), h))

def has_go(R: Mg.Names, j: Nat, +h: K.Yes(Nat.is_lt(j, List.length(&2, Mg.Name, R)))) -> K.Yes(Th.Names.has(R, Mg.Names.go(R, j))):
  match R j:
    case Nil{} +j:
      K.lt.zero(K.Yes(False{}), j, h)
    case Con{+k, +rest} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nr.name.refl(k)) : K.Yes(Bool.or(_, Th.Names.has(rest, k)))
      {==}
    case Con{+k, +rest} 1n++j:
      %Equal.sym(Bool, Th.Names.has(rest, Mg.Names.go(rest, j)), True{}, has_go(rest, j, h)) : K.Yes(Bool.or(Sd.Name.is_eq(k, Mg.Names.go(rest, j)), _))
      K.or.t(Sd.Name.is_eq(k, Mg.Names.go(rest, j)))

def twice_no(-G: Type, +R: Mg.Names, -k: Mg.Name, +j: Nat, h: K.Yes(Nat.is_lt(j, List.length(&2, Mg.Name, R))), n: K.No(Th.Names.has(R, k)), e: {k == Mg.Names.go(R, j) : Mg.Name}) -> G:
  K.ff(G, (%n : {_ == True{} : Bool}; (%Equal.sym(Mg.Name, k, Mg.Names.go(R, j), e) : K.Yes(Th.Names.has(R, _)); has_go(R, j, h))))

def differ_go(R: Mg.Names, i: Nat, j: Nat, d: St.Names.Differ(R), hi: K.Yes(Nat.is_lt(i, List.length(&2, Mg.Name, R))), hj: K.Yes(Nat.is_lt(j, List.length(&2, Mg.Name, R))), e: {Mg.Names.go(R, i) == Mg.Names.go(R, j) : Mg.Name}) -> {i == j : Nat}:
  match R i j d:
    case Nil{} +i +j _:
      K.lt.zero({i == j : Nat}, i, hi)
    case Con{_, _} 0n 0n _:
      {==}
    case Con{+k, +rest} 0n 1n++j Ar.Both{n, _}:
      twice_no({0n == 1n+j : Nat}, rest, k, j, hj, n, e)
    case Con{+k, +rest} 1n++i 0n Ar.Both{n, _}:
      twice_no({1n+i == 0n : Nat}, rest, k, i, hi, n, Equal.sym(Mg.Name, Mg.Names.go(rest, i), k, e))
    case Con{_, rest} 1n++i 1n++j Ar.Both{_, d}:
      %differ_go(rest, i, j, d, hi, hj, e) : {1n+i == 1n+_ : Nat}
      {==}

def differ_rest(-N: Mg.Names, +R: Mg.Names, d: St.Names.Differ(R), +x: U32, +y: U32, a: Rest<N, x, R>, b: Rest<N, y, R>, e: {Mg.Names.get(N, x) == Mg.Names.get(N, y) : Mg.Name}) -> {x == y : U32}:
  match a b:
    case Rest{+i, ei, li, gi} Rest{+j, ej, lj, gj}:
      -t1 = U.U(U32.to_nat(x))
      %U321.back(x) : {_ == y : U32}
      %U321.back(y) : {t1 == _ : U32}
      %Equal.sym(Nat, U32.to_nat(y), 1n+j, ej) : {t1 == U.U(_) : U32}
      %differ_go(R, i, j, d, li, lj, (%gi : {_ == Mg.Names.go(R, j) : Mg.Name}; %gj : {Mg.Names.get(N, x) == _ : Mg.Name}; e)) : {t1 == U.U(1n+_) : U32}
      %ei : {t1 == U.U(_) : U32}
      {==}

def differ(-N: Mg.Names, no: St.NamesOk<N>, +x: U32, +y: U32, hx: K.Yes(Mg.Names.has(N, x)), hy: K.Yes(Mg.Names.has(N, y)), e: {Mg.Names.get(N, x) == Mg.Names.get(N, y) : Mg.Name}) -> {x == y : U32}:
  match no:
    case St.NamesOk{k0, +more, +eq, df, _}:
      differ_rest(N, K2.append.of2(more), df, x, y, rest_of(N, k0, K2.append.of2(more), eq, x, hx), rest_of(N, k0, K2.append.of2(more), eq, y, hy), e)

# A term with no free variable
# ----------------------------

def name_old(-N: Mg.Names, +t: U32, +ok: K.Yes(Mg.Leaf.ok(N, 3n, t)), no: St.NamesOk<N>) -> K.Yes(Mg.Name.below(Mg.Names.get(N, S.Ref.at(t)), 0n)):
  match no:
    case St.NamesOk{k0, +more, eq, _, so}:
      +t1 = K2.append.of2(more)
      {\{Rest: j2 => _ => _ => eg => (%Equal.sym(Mg.Name, Mg.Names.get(N, S.Ref.at(t)), Mg.Names.go(t1, j2), eg) : K.Yes(Mg.Name.below(_, 0n)); solid_go(t1, j2, so)); \{}} : @r2: Rest<N, S.Ref.at(t), t1> -> K.Yes(Mg.Name.below(Mg.Names.get(N, S.Ref.at(t)), 0n))}(rest_of(N, k0, t1, eq, S.Ref.at(t), K.and.r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))))

def leaf_old(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: K.Yes(Mg.Leaf.ok(N, k, t)), +no: St.NamesOk<N>, h: K.No(Mg.Ref.is_new(t))) -> K.Yes(Mg.Term.below(Mg.Leaf(N, k, S.Ref.at(t)), 0n)):
  Tb.of(~Mg.Form, 0n, k => @+ok: K.Yes(Mg.Leaf.ok(N, k, t)) -> K.Yes(Mg.Term.below(Mg.Leaf(N, k, S.Ref.at(t)), 0n)), k, f, m => {==}, ((ok => name_old(N, t, ok, no)), (ok => {==}), (ok => {==}), (ok => K.ff(K.Yes(Mg.Term.below(Mg.Leaf(N, 16n, S.Ref.at(t)), 0n)), (%h : {_ == True{} : Bool}; K.and.r(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok)))), (ok => {==}), (ok => {==}), Unit{}))(ok)

def row_old(-w: Mg.Rows, -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: K.No(Mg.Ref.is_new(t))) -> K.Yes(Mg.Term.below(T, 0n)):
  match r:
    case Mg.Rowed{_, _, _, _, nf}:
      %h : K.Yes(Bool.or(_, Mg.Term.below(T, 0n)))
      nf

def old(-N: Mg.Names, no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: K.No(Mg.Ref.is_new(t))) -> K.Yes(Mg.Term.below(T, 0n)):
  match p:
    case Mg.Is.leaf{f, ok, eq, _}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : K.Yes(Mg.Term.below(_, 0n))
      leaf_old(N, t, Mg.Knd(t), f, ok, no, h)
    case Mg.Is.a{m, a, b, c, X, _, r, _, _}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, _, r, _, _, _}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, _, r, _, _, _, _}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, _, r, _, _, _, _}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, _, r, _, _, _, _}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{ks, _, _, _, eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : K.Yes(Mg.Term.below(_, 0n))
      {==}

# The numbers with no row
# -----------------------

# 2^d in w bits
def One(d: Nat, w: Nat) -> Word(w):
  match d w:
    case _ 0n:
      WNil{}
    case 0n 1n+p:
      WCon{True{}, Word.zero(p)}
    case 1n+e 1n+p:
      WCon{False{}, One(e, p)}

def one_nat(d: Nat, w: Nat, h: K.Yes(Nat.is_lt(d, w))) -> {N.to(w, One(d, w)) == P.Pow(d) : Nat}:
  match d w:
    case +d 0n:
      K.lt.zero({N.to(0n, One(d, 0n)) == P.Pow(d) : Nat}, d, h)
    case 0n 1n+p:
      %Equal.sym(Nat, N.to(p, Word.zero(p)), 0n, N.to.zero(p)) : {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n++e 1n++p:
      %one_nat(e, p, h) : {Nat.double(N.to(p, One(e, p))) == Nat.double(_) : Nat}
      {==}

def fits_one(+d: Nat, +x: U32, g: K.Yes(Nat.is_lt(d, 32n)), h: K.Yes(U32.is_lt(x, U32{One(d, 32n)}))) -> K.Yes(B.Fits(d, x)):
  B.fits_nat(d, x, (%one_nat(d, 32n, g) : K.Yes(Nat.is_lt(U32.to_nat(x), _)); Q.lt.nat(x, U32{One(d, 32n)}, h)))

def shape_lt(+x: U32, h: K.Yes(U32.is_lt(x, 16777216))) -> B.Shape24<x>:
  B.shape24(x, fits_one(24n, x, {==}, h), B.bits(x))

def not_new(-t: U32, h: K.No(Mg.Ref.is_new(t))) -> K.Yes(Bool.not(Mg.Ref.is_new(t))):
  %Equal.sym(Bool, Mg.Ref.is_new(t), False{}, h) : K.Yes(Bool.not(_))
  {==}

# t is a leaf of the kind k and the place x
def leaf_made(-N: Mg.Names, -w: Mg.Rows, -t: U32, -x: U32, -k: U32, f: {Mg.Form(U32.to_nat(k)) == 0n : Nat}, +ek: {S.Ref.kind(t) == k : U32}, ea: {S.Ref.at(t) == x : U32}, ok: K.Yes(Mg.Leaf.ok(N, U32.to_nat(k), t)), cu: K.No(Mg.Leaf.cut(N, U32.to_nat(k), t))) -> Mg.Is<N, w, t, Mg.Leaf(N, U32.to_nat(k), x)>:
  Mg.Is.leaf{
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : {Mg.Form(U32.to_nat(_)) == 0n : Nat}; f),
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : K.Yes(Mg.Leaf.ok(N, U32.to_nat(_), t)); ok),
    (%ea : {Mg.Leaf(N, U32.to_nat(k), _) == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term};
     %ek : {Mg.Leaf(N, U32.to_nat(_), S.Ref.at(t)) == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term};
     {==}),
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : K.No(Mg.Leaf.cut(N, U32.to_nat(_), t)); cu)}

# a name's number has these bits
def name_ok(-N: Mg.Names, +t: U32, -x: U32, -k: U32, r: B.RefIs<t, k, x, 0, False{}>, h: K.Yes(Mg.Names.has(N, x))) -> K.Yes(Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))))):
  match r:
    case B.RefIs{_, ea, el, en}:
      K.and.i(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), not_new(t, en), K.and.i(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), zero_closed(t, el), (%Equal.sym(U32, S.Ref.at(t), x, ea) : K.Yes(Mg.Names.has(N, _)); h)))

def made_ref(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 3, x, 0, False{}>, h: K.Yes(Mg.Names.has(N, x)), cu: K.No(Mg.Names.cut(N, x))) -> Mg.Is<N, w, t, Bk.Term.Ref{Mg.Names.get(N, x)}>:
  match r:
    case B.RefIs{+ek, +ea, _, _}:
      leaf_made(N, w, t, x, 3, {==}, ek, ea, name_ok(N, t, x, 3, r, h), (%Equal.sym(U32, S.Ref.at(t), x, ea) : K.No(Mg.Names.cut(N, _)); cu))

def made_lab(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 15, x, 0, False{}>, h: K.Yes(Mg.Names.has(N, x))) -> Mg.Is<N, w, t, Bk.Term.Lab{Mg.Names.get(N, x)}>:
  match r:
    case B.RefIs{+ek, +ea, _, _}:
      leaf_made(N, w, t, x, 15, {==}, ek, ea, name_ok(N, t, x, 15, r, h), {==})

def made_free(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 16, x, 0, True{}>) -> Mg.Is<N, w, t, Bk.Term.Ref{Mg.Free.name(x)}>:
  match r:
    case B.RefIs{ek, ea, el, en}:
      leaf_made(N, w, t, x, 16, {==}, ek, ea, K.and.i(S.Ref.is_closed(t), Mg.Ref.is_new(t), zero_closed(t, el), en), {==})

def made_var(-N: Mg.Names, -w: Mg.Rows, +t: U32, +x: U32, r: B.RefIs<t, 23, x, U32.min(U32.inc(x), 3), False{}>, h: K.Yes(U32.is_lt(x, S.LEVELS()))) -> Mg.Is<N, w, t, Bk.Term.Var{U32.to_nat(x)}>:
  match r:
    case B.RefIs{ek, +ea, el, en}:
      leaf_made(N, w, t, x, 23, {==}, ek, ea,
        K.and.i(Bool.not(Mg.Ref.is_new(t)), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS())), not_new(t, en), (%Equal.sym(U32, S.Ref.at(t), x, ea) : K.Yes(Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(_), 3)), U32.is_lt(_, S.LEVELS())));
           %Equal.sym(U32, S.Ref.loose(t), U32.min(U32.inc(x), 3), el) : K.Yes(Bool.and(U32.is_eq(_, U32.min(U32.inc(x), 3)), U32.is_lt(x, S.LEVELS())));
           K.and.i(U32.is_eq(U32.min(U32.inc(x), 3), U32.min(U32.inc(x), 3)), U32.is_lt(x, S.LEVELS()), Q.eq.same(U32.min(U32.inc(x), 3)), h))), {==})

# A number stands for one term
# ----------------------------

type Same4<-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32> is Data:
  Same4{em: {m == m2 : U32}, ea: {a == a2 : U32}, eb: {b == b2 : U32}, ec: {c == c2 : U32}}

def Row.m(r: S.Row) -> U32:
  match r:
    case S.Row{x, _, _, _, _}:
      x

def Row.a(r: S.Row) -> U32:
  match r:
    case S.Row{_, x, _, _, _}:
      x

def Row.b(r: S.Row) -> U32:
  match r:
    case S.Row{_, _, x, _, _}:
      x

def Row.c(r: S.Row) -> U32:
  match r:
    case S.Row{_, _, _, x, _}:
      x

# the rows of a good state have one row at each place
def same_row(-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, x: Mg.In<w, Mg.Ent{i, m, a, b, c}>, y: Mg.In<w, Mg.Ent{i, m2, a2, b2, c2}>) -> Same4<m, a, b, c, m2, a2, b2, c2>:
  {\{St.Held: +n => e => (-t1: S.Row = S.Row{m, a, b, c, n}; \{St.Held: +n2 => e2 => (+g = Equal.trans(S.Row, t1, P.At(S.Row, rows, S.Ref.at(i)), S.Row{m2, a2, b2, c2, n2}, Equal.sym(S.Row, P.At(S.Row, rows, S.Ref.at(i)), t1, e), e2); Same4{ Equal.cong(S.Row, U32, Row.m, t1, S.Row{m2, a2, b2, c2, n2}, g), (%g : {Row.a(t1) == Row.a(_) : U32}; {==}), (%g : {Row.b(t1) == Row.b(_) : U32}; {==}), (%g : {Row.c(t1) == Row.c(_) : U32}; {==})}); \{}}); \{}} : @x2: St.Held<rows, S.Ref.at(i), m, a, b, c> -> @y2: St.Held<rows, S.Ref.at(i), m2, a2, b2, c2> -> Same4<m, a, b, c, m2, a2, b2, c2>}(St.row_held(k, M, w, w, rows, i, m, a, b, c, x, ok), St.row_held(k, M, w, w, rows, i, m2, a2, b2, c2, y, ok))

def zero_no(-G: Type, -x: U32, e: {x == 0 : U32}, h: K.No(U32.is_zero(x))) -> G:
  K.ff(G, Equal.sym(Bool, True{}, False{}, (%e : K.No(U32.is_zero(_)); h)))

def labs_one(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -x: U32, -ks: List<&2, Mg.Name>, -ks2: List<&2, Mg.Name>, p: Mg.Labs<N, w, x, ks>, q: Mg.Labs<N, w, x, ks2>) -> {ks == ks2 : List<&2, Mg.Name>}:
  match p q:
    case Mg.Labs.none{_, eq} Mg.Labs.none{_, eq2}:
      %Equal.sym(List<&2, Mg.Name>, ks2, Nil{}, eq2) : {ks == _ : List<&2, Mg.Name>}
      eq
    case Mg.Labs.none{ex, _} Mg.Labs.more{_, _, _, _, _, _, _, _, ne2, _, _}:
      zero_no({ks == ks2 : List<&2, Mg.Name>}, S.Ref.at(x), ex, ne2)
    case Mg.Labs.more{_, _, _, _, _, _, _, _, ne, _, _} Mg.Labs.none{ex2, _}:
      zero_no({ks == ks2 : List<&2, Mg.Name>}, S.Ref.at(x), ex2, ne)
    case Mg.Labs.more{+m, +a, +b, +c, +js, in, _, _, _, p, eq} Mg.Labs.more{+m2, +a2, +b2, +c2, +js2, in2, _, _, _, p2, eq2}:
      -t1 = Mg.Names.get(N, a)
      %Equal.sym(List<&2, Mg.Name>, ks, Con{t1, js}, eq) : {_ == ks2 : List<&2, Mg.Name>}
      %Equal.sym(List<&2, Mg.Name>, ks2, Con{Mg.Names.get(N, a2), js2}, eq2) : {Con{t1, js} == _ : List<&2, Mg.Name>}
      {\{Same4: _ => ea => eb => _ => (%ea : {Con{t1, js} == Con{Mg.Names.get(N, _), js2} : List<&2, Mg.Name>}; (%labs_one(N, k, w, rows, M, ok, Mg.Idx(b), js, js2, p, (%Equal.sym(U32, b, b2, eb) : Mg.Labs<N, w, Mg.Idx(_), js2>; p2)) : {Con{t1, js} == Con{t1, _} : List<&2, Mg.Name>}; {==})); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {Con{t1, js} == Con{Mg.Names.get(N, a2), js2} : List<&2, Mg.Name>}}(same_row(k, w, rows, M, ok, x, m, a, b, c, m2, a2, b2, c2, in, in2))

def same_rowed(-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -T2: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, r2: Mg.Rowed<w, t, m2, a2, b2, c2, T2>) -> Same4<m, a, b, c, m2, a2, b2, c2>:
  match r r2:
    case Mg.Rowed{in, _, _, _, _} Mg.Rowed{in2, _, _, _, _}:
      same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, in, in2)

# one part of two rows that are the same
def Part(-N: Mg.Names, -w: Mg.Rows, -a: U32, -X: Bk.Term) -> Type:
  @-X2: Bk.Term -> @p: Mg.Is<N, w, a, X2> -> {X == X2 : Bk.Term}

def part(-N: Mg.Names, -w: Mg.Rows, -a: U32, -a2: U32, -X: Bk.Term, -X2: Bk.Term, rec: Part(N, w, a, X), e: {a == a2 : U32}, p: Mg.Is<N, w, a2, X2>) -> {X == X2 : Bk.Term}:
  rec(X2, (%Equal.sym(U32, a, a2, e) : Mg.Is<N, w, _, X2>; p))

def one_a(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made1(N, k, m, a, X) : Bk.Term}, rx: Part(N, w, a, X), v: Mg.View1<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View1{+m2, +a2, +b2, +c2, +X2, r2, px, eq2}:
      -t1 = Mg.Made1(N, k, m, a, X)
      %Equal.sym(Bk.Term, T, t1, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made1(N, k, m2, a2, X2), eq2) : {t1 == _ : Bk.Term}
      {\{Same4: em => +ea => _ => _ => (%em : {t1 == Mg.Made1(N, k, _, a2, X2) : Bk.Term}; %ea : {t1 == Mg.Made1(N, k, m, _, X2) : Bk.Term}; %part(N, w, a, a2, X, X2, rx, ea, px) : {t1 == Mg.Made1(N, k, m, a, _) : Bk.Term}; {==}); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {t1 == Mg.Made1(N, k, m2, a2, X2) : Bk.Term}}(same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_b(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made1(N, k, m, a, X) : Bk.Term}, rx: Part(N, w, b, X), v: Mg.View1b<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View1b{+m2, +a2, +b2, +c2, +X2, r2, px, _, eq2}:
      -t1 = Mg.Made1(N, k, m, a, X)
      %Equal.sym(Bk.Term, T, t1, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made1(N, k, m2, a2, X2), eq2) : {t1 == _ : Bk.Term}
      {\{Same4: em => ea => eb => _ => (%em : {t1 == Mg.Made1(N, k, _, a2, X2) : Bk.Term}; %ea : {t1 == Mg.Made1(N, k, m, _, X2) : Bk.Term}; %part(N, w, b, b2, X, X2, rx, eb, px) : {t1 == Mg.Made1(N, k, m, a, _) : Bk.Term}; {==}); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {t1 == Mg.Made1(N, k, m2, a2, X2) : Bk.Term}}(same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_ab(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, rx: Part(N, w, a, X), ry: Part(N, w, b, Y), v: Mg.View2<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, r2, px, py, _, eq2}:
      -t1 = Mg.Made2(N, k, m, a, X, Y)
      %Equal.sym(Bk.Term, T, t1, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made2(N, k, m2, a2, X2, Y2), eq2) : {t1 == _ : Bk.Term}
      {\{Same4: em => +ea => eb => _ => (%em : {t1 == Mg.Made2(N, k, _, a2, X2, Y2) : Bk.Term}; %ea : {t1 == Mg.Made2(N, k, m, _, X2, Y2) : Bk.Term}; %part(N, w, a, a2, X, X2, rx, ea, px) : {t1 == Mg.Made2(N, k, m, a, _, Y2) : Bk.Term}; %part(N, w, b, b2, Y, Y2, ry, eb, py) : {t1 == Mg.Made2(N, k, m, a, X, _) : Bk.Term}; {==}); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {t1 == Mg.Made2(N, k, m2, a2, X2, Y2) : Bk.Term}}(same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_bc(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, rx: Part(N, w, b, X), ry: Part(N, w, c, Y), v: Mg.View2b<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View2b{+m2, +a2, +b2, +c2, +X2, +Y2, r2, px, py, _, eq2}:
      -t1 = Mg.Made2(N, k, m, a, X, Y)
      %Equal.sym(Bk.Term, T, t1, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made2(N, k, m2, a2, X2, Y2), eq2) : {t1 == _ : Bk.Term}
      {\{Same4: em => ea => eb => ec => (%em : {t1 == Mg.Made2(N, k, _, a2, X2, Y2) : Bk.Term}; %ea : {t1 == Mg.Made2(N, k, m, _, X2, Y2) : Bk.Term}; %part(N, w, b, b2, X, X2, rx, eb, px) : {t1 == Mg.Made2(N, k, m, a, _, Y2) : Bk.Term}; %part(N, w, c, c2, Y, Y2, ry, ec, py) : {t1 == Mg.Made2(N, k, m, a, X, _) : Bk.Term}; {==}); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {t1 == Mg.Made2(N, k, m2, a2, X2, Y2) : Bk.Term}}(same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_abc(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made3(k, X, Y, Z) : Bk.Term}, rx: Part(N, w, a, X), ry: Part(N, w, b, Y), rz: Part(N, w, c, Z), v: Mg.View3<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, r2, px, py, pz, eq2}:
      -t1 = Mg.Made3(k, X, Y, Z)
      %Equal.sym(Bk.Term, T, t1, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made3(k, X2, Y2, Z2), eq2) : {t1 == _ : Bk.Term}
      {\{Same4: _ => ea => eb => ec => (%part(N, w, a, a2, X, X2, rx, ea, px) : {t1 == Mg.Made3(k, _, Y2, Z2) : Bk.Term}; %part(N, w, b, b2, Y, Y2, ry, eb, py) : {t1 == Mg.Made3(k, X, _, Z2) : Bk.Term}; %part(N, w, c, c2, Z, Z2, rz, ec, pz) : {t1 == Mg.Made3(k, X, Y, _) : Bk.Term}; {==}); \{}} : @s2: Same4<m, a, b, c, m2, a2, b2, c2> -> {t1 == Mg.Made3(k, X2, Y2, Z2) : Bk.Term}}(same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -T2: Bk.Term, p: Mg.Is<N, w, t, T>, q: Mg.Is<N, w, t, T2>) -> {T == T2 : Bk.Term}:
  match p:
    case Mg.Is.leaf{f, _, eq, _}:
      {\{Mg.View0: _ => eq2 => _ => (%Equal.sym(Bk.Term, T2, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq2) : {T == _ : Bk.Term}; eq); \{}} : @v2: Mg.View0<N, t, Mg.Knd(t), T2> -> {T == T2 : Bk.Term}}((%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, eq}:
      one_a(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, _, eq}:
      one_b(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, r, eq, X2 => q => one(N, k, w, rows, M, ok, b, X, X2, px, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, f, r, px, py, _, eq}:
      one_ab(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, b, Y, X2, py, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, _, eq}:
      one_bc(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, r, eq, X2 => q => one(N, k, w, rows, M, ok, b, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, c, Y, X2, py, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, eq}:
      one_abc(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, Z, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, b, Y, X2, py, q), X2 => q => one(N, k, w, rows, M, ok, c, Z, X2, pz, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.labs{+ks, f, _, p, eq}:
      {\{Mg.ViewL: +ks2 => _ => q2 => eq22 => (%Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : {_ == T2 : Bk.Term}; %Equal.sym(Bk.Term, T2, Bk.Term.Enu{ks2}, eq22) : {Bk.Term.Enu{ks} == _ : Bk.Term}; (%labs_one(N, k, w, rows, M, ok, Mg.Idx(t), ks, ks2, p, q2) : {Bk.Term.Enu{ks} == Bk.Term.Enu{_} : Bk.Term}; {==})); \{}} : @v3: Mg.ViewL<N, w, t, T2> -> {T == T2 : Bk.Term}}((%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))

# Nothing is meant where a cut name is
# -----------------------------------

def Same4.ea(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {a2 == a : U32}:
  match s:
    case Same4{_, ea, _, _}:
      Equal.sym(U32, a, a2, ea)

def Same4.eb(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {b2 == b : U32}:
  match s:
    case Same4{_, _, eb, _}:
      Equal.sym(U32, b, b2, eb)

def Same4.ec(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {c2 == c : U32}:
  match s:
    case Same4{_, _, _, ec}:
      Equal.sym(U32, c, c2, ec)

# t has no meaning in N where it has a leaf of a cut name
def unmeant(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, u: Mg.Unmeant<N, w, t>, p: Mg.Is<N, w, t, T>) -> Empty:
  match u:
    case Mg.Unmeant.leaf{f, k3, _, cu}:
      {\{Mg.View0: _ => _ => cu2 => (+c2 : K.No(Mg.Names.cut(N, S.Ref.at(t))) = (%k3 : K.No(Mg.Leaf.cut(N, _, t)); cu2); K.ff(Empty, (%c2 : {_ == True{} : Bool}; cu))); \{}} : @v2: Mg.View0<N, t, Mg.Knd(t), T> -> Empty}((%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)))
    case Mg.Unmeant.part{m, a, b, c, i, n, +x, +e, u}:
      {\{Mg.Parted.leaf: f => K.none.some(U32, Empty, x, (%f : {List.get(&2, U32, Mg.Parts(_, a, b, c), n) == Some{x} : Maybe<&2, U32>}; e)); \{Mg.Parted.labs: f => K.none.some(U32, Empty, x, (%f : {List.get(&2, U32, Mg.Parts(_, a, b, c), n) == Some{x} : Maybe<&2, U32>}; e)); \{Mg.Parted.row: j => +m2 => +a2 => +b2 => +c2 => f => i2 => h => (+s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, i2);
        {\{Mg.Meant: X => q => unmeant(N, k, w, rows, M, ok, x, X, u, q); \{}} : Mg.Meant<N, w, x> -> Empty}(Mg.Each.at(y => Mg.Meant<N, w, y>, Mg.Parts(j, a2, b2, c2), n, x, h,
          (%f : {List.get(&2, U32, Mg.Parts(_, a2, b2, c2), n) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, a2, a, Same4.ea(m, a, b, c, m2, a2, b2, c2, s)) : {List.get(&2, U32, Mg.Parts(Mg.Form(Mg.Knd(t)), _, b2, c2), n) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, b2, b, Same4.eb(m, a, b, c, m2, a2, b2, c2, s)) : {List.get(&2, U32, Mg.Parts(Mg.Form(Mg.Knd(t)), a, _, c2), n) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, c2, c, Same4.ec(m, a, b, c, m2, a2, b2, c2, s)) : {List.get(&2, U32, Mg.Parts(Mg.Form(Mg.Knd(t)), a, b, _), n) == Some{x} : Maybe<&2, U32>}; e)))); \{}}}} : Mg.Parted<N, w, t> -> Empty}(Mg.Is.parts(N, w, t, T, p))

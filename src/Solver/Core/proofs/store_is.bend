import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as U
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

# What a number says of its term
# ==============================

# Steps
# -----

def left_is(m: St.M) -> {S.St.left(St.st(m)) == (St.st(m), St.M.left(m)) : S.St & U32}:
  match m:
    case St.M{rows, heads, mask, weak, n, g, new, left, w}:
      {==}

# no step comes back, and none after it
def kept_two(-a: Bool, -b: Bool, -c: Bool, h: St.Kept<a, b>, g: St.Kept<b, c>) -> St.Kept<a, c>:
  match h g:
    case _ St.Kept.none{e}:
      St.Kept.none{e}
    case St.Kept.same{e} St.Kept.same{e2}:
      St.Kept.same{Equal.trans(Bool, c, b, a, e2, e)}
    case St.Kept.none{e} St.Kept.same{e2}:
      St.Kept.none{Equal.trans(Bool, c, b, True{}, e2, e)}

def kept_zero(-a: Bool, -b: Bool, h: St.Kept<a, b>, z: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match h:
    case St.Kept.none{e}:
      e
    case St.Kept.same{e}:
      Equal.trans(Bool, b, a, True{}, e, z)

def refl(-w: Mg.Rows, -m: St.M) -> St.Later<w, m, w, m>:
  St.Later{Mg.Ext.same{{==}}, St.Kept.same{{==}}, {==}, {==}, {==}}

def trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  match a b:
    case St.Later{x, dd, em, eo, ed} St.Later{x2, dd2, em2, eo2, ed2}:
      St.Later{
        Kp.ext_trans(w, w2, w3, x, x2), kept_two(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), U32.is_zero(St.M.left(m3)), dd, dd2),
        Equal.trans(U32, St.World.mark(St.M.w(m3)), St.World.mark(St.M.w(m2)), St.World.mark(St.M.w(m)), em2, em),
        Equal.trans(Bool, St.World.open(St.M.w(m3)), St.World.open(St.M.w(m2)), St.World.open(St.M.w(m)), eo2, eo),
        Equal.trans(Ar.Tree<S.Def>, St.World.defs(St.M.w(m3)), St.World.defs(St.M.w(m2)), St.World.defs(St.M.w(m)), ed2, ed)}

def may(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -P: Data, a: St.Later<w, m, w2, m2>, p: St.May<m, P>) -> St.May<m2, P>:
  match a p:
    case St.Later{x, dd, em, eo, ed} St.May.dead{e}:
      St.May.dead{kept_zero(U32.is_zero(St.M.left(m)), U32.is_zero(St.M.left(m2)), dd, e)}
    case _ St.May.yes{q}:
      St.May.yes{q}

def zero_le(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def no_steps(b: Bool) -> {Bool.or(Bool.not(b), True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a state with no step left
type Halts<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Halts{m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}

def halts(-c: St.Ctx, -w: Mg.Rows, m: St.M, ok: St.Ok<c, w, m>) -> Halts<c, w, m, S.St.halt(St.st(m))>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      Halts{
        St.M{rows, heads, mask, weak, n, g, new, 0, v}, {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, 0, zero_le(U32.to_nat(left)), no_steps(U32.is_zero(left))),
        St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}, {==}}, {==}}

# Bits
# ----

# U32.min(x, 3) is 0 for x = 0 alone
def min_pick(b: Bool, -x: U32, h: {U32.is_zero(Bool.pick(U32, b, x, 3)) == True{} : Bool}) -> {U32.is_zero(x) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Ar.no({U32.is_zero(x) == True{} : Bool}, h)

def min_zero(x: U32, h: {U32.is_zero(U32.min(x, 3)) == True{} : Bool}) -> {U32.is_zero(x) == True{} : Bool}:
  match x:
    case U32{+x}:
      min_pick(U32.is_lt(U32{x}, 3), U32{x}, h)

def zero_nat(+x: U32, h: {U32.to_nat(x) == 0n : Nat}) -> {x == 0 : U32}:
  %Gr.back(x) : {_ == 0 : U32}
  Equal.cong(Nat, U32, n => U.U(n), U32.to_nat(x), 0n, h)

def inc_nat(+x: U32, h: {U32.is_lt(x, 4294967290) == True{} : Bool}) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +q = U32.to_nat(x)
  +f = Equal.trans(Bool, N.fits(32n, 1n+q), U32.is_lt(U.U(q), 4294967295), True{}, Equal.sym(Bool, U32.is_lt(U.U(q), 4294967295), N.fits(32n, 1n+q), Q.below.top(q, Gr.nat_ok(x))),
    (%Equal.sym(U32, U.U(q), x, Gr.back(x)) : {U32.is_lt(_, 4294967295) == True{} : Bool}; Q.lt.trans(x, 4294967290, 4294967295, h, {==})))
  %Gr.back(x) : {U32.to_nat(U32.inc(_)) == 1n+q : Nat}
  Ix.to.from(1n+q, f)

# a variable needs an index
def var_no(-G: Type, -N: Mg.Names, +t: U32, +ok: {Mg.Leaf.ok(N, 23n, t) == True{} : Bool}, h: {U32.is_zero(S.Ref.loose(t)) == True{} : Bool}) -> G:
  +p = Bool.not(Mg.Ref.is_new(t))
  +q = U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3))
  +r = U32.is_lt(S.Ref.at(t), S.LEVELS())
  +ha = K.and.r(p, Bool.and(q, r), ok)
  +hz = U.zero.eq(U32.inc(S.Ref.at(t)), min_zero(U32.inc(S.Ref.at(t)), (%Q.eq.of(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3), K.and.l(q, r, ha)) : {U32.is_zero(_) == True{} : Bool}; h)))
  K.zero.succ(G, U32.to_nat(S.Ref.at(t)), (%hz : {U32.to_nat(_) == 1n+U32.to_nat(S.Ref.at(t)) : Nat}; inc_nat(S.Ref.at(t), Q.lt.trans(S.Ref.at(t), S.LEVELS(), 4294967290, K.and.r(q, r, ha), {==}))))

# A term with no index around it
# ------------------------------

def closed_zero(+t: U32, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {U32.is_zero(S.Ref.loose(t)) == True{} : Bool}:
  %B.closed_loose(t) : {_ == True{} : Bool}
  h

def zero_closed(+t: U32, h: {S.Ref.loose(t) == 0 : U32}) -> {S.Ref.is_closed(t) == True{} : Bool}:
  %Equal.sym(Bool, S.Ref.is_closed(t), U32.is_zero(S.Ref.loose(t)), B.closed_loose(t)) : {_ == True{} : Bool}
  %Equal.sym(U32, S.Ref.loose(t), 0, h) : {U32.is_zero(_) == True{} : Bool}
  {==}

def row_tight(-w: Mg.Rows, +t: U32, -T: Bk.Term, +m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {Mg.Term.loose(T) == 0n : Nat}:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      %cl : {_ == 0n : Nat}
      %Equal.sym(U32, S.Mask.loose(m), 0, U.zero.eq(S.Mask.loose(m), min_zero(S.Mask.loose(m), (%lm : {U32.is_zero(_) == True{} : Bool}; closed_zero(t, h))))) : {U32.to_nat(_) == 0n : Nat}
      {==}

def tight_row(-w: Mg.Rows, +t: U32, -T: Bk.Term, +m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: {Mg.Term.loose(T) == 0n : Nat}) -> {S.Ref.is_closed(t) == True{} : Bool}:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      zero_closed(t, (%zero_nat(S.Mask.loose(m), Equal.trans(Nat, U32.to_nat(S.Mask.loose(m)), Mg.Term.loose(T), 0n, cl, h)) : {S.Ref.loose(t) == U32.min(_, 3) : U32}; lm))


def leaf_tight(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat}:
  match k:
    case 0n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 0n, S.Ref.at(t))) == 0n : Nat}, 6n, Equal.sym(Nat, 7n, 0n, f))
    case 1n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 1n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 2n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 2n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 3n:
      {==}
    case 4n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 4n, S.Ref.at(t))) == 0n : Nat}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 5n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 5n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 6n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 6n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 7n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 7n, S.Ref.at(t))) == 0n : Nat}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 8n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 8n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 9n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 9n, S.Ref.at(t))) == 0n : Nat}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 10n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 10n, S.Ref.at(t))) == 0n : Nat}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 11n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 11n, S.Ref.at(t))) == 0n : Nat}, 3n, Equal.sym(Nat, 4n, 0n, f))
    case 12n:
      {==}
    case 13n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 13n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 14n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 14n, S.Ref.at(t))) == 0n : Nat}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 15n:
      {==}
    case 16n:
      {==}
    case 17n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 17n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 18n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 18n, S.Ref.at(t))) == 0n : Nat}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 19n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 19n, S.Ref.at(t))) == 0n : Nat}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 20n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 20n, S.Ref.at(t))) == 0n : Nat}, 5n, Equal.sym(Nat, 6n, 0n, f))
    case 21n:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 21n, S.Ref.at(t))) == 0n : Nat}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 22n:
      {==}
    case 23n:
      var_no({Mg.Term.loose(Mg.Leaf(N, 23n, S.Ref.at(t))) == 0n : Nat}, N, t, ok, closed_zero(t, h))
    case 24n+j:
      K.zero.succ({Mg.Term.loose(Mg.Leaf(N, 24n+j, S.Ref.at(t))) == 0n : Nat}, 6n, Equal.sym(Nat, 7n, 0n, f))

def tight_leaf(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, h: {Mg.Term.loose(Mg.Leaf(N, k, S.Ref.at(t))) == 0n : Nat}) -> {S.Ref.is_closed(t) == True{} : Bool}:
  match k:
    case 0n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 6n, Equal.sym(Nat, 7n, 0n, f))
    case 1n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 2n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 3n:
      K.and.l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))
    case 4n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 5n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 6n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 7n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 8n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 9n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 10n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 11n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 3n, Equal.sym(Nat, 4n, 0n, f))
    case 12n:
      K.and.r(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok)
    case 13n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 14n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 15n:
      K.and.l(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok))
    case 16n:
      K.and.l(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok)
    case 17n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 18n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 19n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 20n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 5n, Equal.sym(Nat, 6n, 0n, f))
    case 21n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 22n:
      K.and.r(Bool.not(Mg.Ref.is_new(t)), S.Ref.is_closed(t), ok)
    case 23n:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, U32.to_nat(S.Ref.at(t)), Equal.sym(Nat, 1n+U32.to_nat(S.Ref.at(t)), 0n, h))
    case 24n+j:
      K.zero.succ({S.Ref.is_closed(t) == True{} : Bool}, 6n, Equal.sym(Nat, 7n, 0n, f))

def tight(-N: Mg.Names, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: {S.Ref.is_closed(t) == True{} : Bool}) -> {Mg.Term.loose(T) == 0n : Nat}:
  match p:
    case Mg.Is.leaf{f, ok, eq, cu}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : {Mg.Term.loose(_) == 0n : Nat}
      leaf_tight(N, t, Mg.Knd(t), f, ok, h)
    case Mg.Is.a{m, a, b, c, X, f, r, px, eq}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, f, r, px, ok, eq}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, px, py, pz, eq}:
      row_tight(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{ks, f, ok, p, eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : {Mg.Term.loose(_) == 0n : Nat}
      {==}

def closed(-N: Mg.Names, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: {Mg.Term.loose(T) == 0n : Nat}) -> {S.Ref.is_closed(t) == True{} : Bool}:
  match p:
    case Mg.Is.leaf{f, ok, eq, cu}:
      tight_leaf(N, t, Mg.Knd(t), f, ok, (%eq : {Mg.Term.loose(_) == 0n : Nat}; h))
    case Mg.Is.a{m, a, b, c, X, f, r, px, eq}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, f, r, px, ok, eq}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, px, py, pz, eq}:
      tight_row(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{ks, f, ok, p, eq}:
      ok

# Names
# -----

# the names of N from 1 on are R
type Rest<-N: Mg.Names, -x: U32, -R: Mg.Names> is Data:
  Rest{j: Nat, ej: {U32.to_nat(x) == 1n+j : Nat}, lt: {Nat.is_lt(j, List.length(&2, Mg.Name, R)) == True{} : Bool}, eg: {Mg.Names.get(N, x) == Mg.Names.go(R, j) : Mg.Name}}

def rest_of(-N: Mg.Names, -k0: Mg.Name, -R: Mg.Names, +eq: {N == Con{k0, R} : Mg.Names}, +x: U32, +h: {Mg.Names.has(N, x) == True{} : Bool}) -> Rest<N, x, R>:
  +nz = K.not.t(U32.is_zero(x), K.and.l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, N)), h))
  +j = U32.to_nat(U32.sub(x, 1))
  +e = Gr.pred(x, nz)
  Rest{j, e,
    (%e : {Nat.is_lt(_, List.length(&2, Mg.Name, Con{k0, R})) == True{} : Bool};
     %eq : {Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, _)) == True{} : Bool};
     K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), List.length(&2, Mg.Name, N)), h)),
    (%Equal.sym(Mg.Names, N, Con{k0, R}, eq) : {Mg.Names.go(_, U32.to_nat(x)) == Mg.Names.go(R, j) : Mg.Name};
     %Equal.sym(Nat, U32.to_nat(x), 1n+j, e) : {Mg.Names.go(Con{k0, R}, _) == Mg.Names.go(R, j) : Mg.Name};
     {==})}

def solid_go(R: Mg.Names, j: Nat, +h: {St.Names.solid(R) == True{} : Bool}) -> {Mg.Name.below(Mg.Names.go(R, j), 0n) == True{} : Bool}:
  match R j:
    case Nil{} _:
      {==}
    case Con{+k, +rest} 0n:
      K.and.l(Mg.Name.below(k, 0n), St.Names.solid(rest), h)
    case Con{+k, +rest} 1n+j:
      solid_go(rest, j, K.and.r(Mg.Name.below(k, 0n), St.Names.solid(rest), h))

def solid_rest(-N: Mg.Names, -x: U32, +R: Mg.Names, r: Rest<N, x, R>, h: {St.Names.solid(R) == True{} : Bool}) -> {Mg.Name.below(Mg.Names.get(N, x), 0n) == True{} : Bool}:
  match r:
    case Rest{j, ej, lt, eg}:
      %Equal.sym(Mg.Name, Mg.Names.get(N, x), Mg.Names.go(R, j), eg) : {Mg.Name.below(_, 0n) == True{} : Bool}
      solid_go(R, j, h)

# no name of N is the name of a free variable
def solid_get(-N: Mg.Names, no: St.NamesOk<N>, +x: U32, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Mg.Name.below(Mg.Names.get(N, x), 0n) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, +more, eq, df, so}:
      solid_rest(N, x, List.append(&2, Mg.Name, K2.Kt.names(), more), rest_of(N, k0, List.append(&2, Mg.Name, K2.Kt.names(), more), eq, x, h), so)

def has_go(R: Mg.Names, j: Nat, +h: {Nat.is_lt(j, List.length(&2, Mg.Name, R)) == True{} : Bool}) -> {Th.Names.has(R, Mg.Names.go(R, j)) == True{} : Bool}:
  match R j:
    case Nil{} +j:
      K.lt.zero({False{} == True{} : Bool}, j, h)
    case Con{+k, +rest} 0n:
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nr.name.refl(k)) : {Bool.or(_, Th.Names.has(rest, k)) == True{} : Bool}
      {==}
    case Con{+k, +rest} 1n++j:
      %Equal.sym(Bool, Th.Names.has(rest, Mg.Names.go(rest, j)), True{}, has_go(rest, j, h)) : {Bool.or(Sd.Name.is_eq(k, Mg.Names.go(rest, j)), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(k, Mg.Names.go(rest, j)))

def twice_no(-G: Type, +R: Mg.Names, -k: Mg.Name, +j: Nat, h: {Nat.is_lt(j, List.length(&2, Mg.Name, R)) == True{} : Bool}, n: {Th.Names.has(R, k) == False{} : Bool}, e: {k == Mg.Names.go(R, j) : Mg.Name}) -> G:
  Ar.no(G, Equal.trans(Bool, False{}, Th.Names.has(R, k), True{}, Equal.sym(Bool, Th.Names.has(R, k), False{}, n),
    (%Equal.sym(Mg.Name, k, Mg.Names.go(R, j), e) : {Th.Names.has(R, _) == True{} : Bool}; has_go(R, j, h))))

def differ_go(R: Mg.Names, i: Nat, j: Nat, d: St.Names.Differ(R), hi: {Nat.is_lt(i, List.length(&2, Mg.Name, R)) == True{} : Bool}, hj: {Nat.is_lt(j, List.length(&2, Mg.Name, R)) == True{} : Bool}, e: {Mg.Names.go(R, i) == Mg.Names.go(R, j) : Mg.Name}) -> {i == j : Nat}:
  match R i j d:
    case Nil{} +i +j _:
      K.lt.zero({i == j : Nat}, i, hi)
    case Con{k, rest} 0n 0n _:
      {==}
    case Con{+k, +rest} 0n 1n++j Ar.Both{n, _}:
      twice_no({0n == 1n+j : Nat}, rest, k, j, hj, n, e)
    case Con{+k, +rest} 1n++i 0n Ar.Both{n, _}:
      twice_no({1n+i == 0n : Nat}, rest, k, i, hi, n, Equal.sym(Mg.Name, Mg.Names.go(rest, i), k, e))
    case Con{k, rest} 1n++i 1n++j Ar.Both{_, d}:
      Equal.cong(Nat, Nat, n => 1n+n, i, j, differ_go(rest, i, j, d, hi, hj, e))

def differ_rest(-N: Mg.Names, +R: Mg.Names, d: St.Names.Differ(R), +x: U32, +y: U32, a: Rest<N, x, R>, b: Rest<N, y, R>, e: {Mg.Names.get(N, x) == Mg.Names.get(N, y) : Mg.Name}) -> {x == y : U32}:
  match a b:
    case Rest{+i, ei, li, gi} Rest{+j, ej, lj, gj}:
      %Gr.back(x) : {_ == y : U32}
      %Gr.back(y) : {U.U(U32.to_nat(x)) == _ : U32}
      Equal.cong(Nat, U32, n => U.U(n), U32.to_nat(x), U32.to_nat(y),
        Equal.trans(Nat, U32.to_nat(x), 1n+i, U32.to_nat(y), ei,
          Equal.trans(Nat, 1n+i, 1n+j, U32.to_nat(y),
            Equal.cong(Nat, Nat, n => 1n+n, i, j, differ_go(R, i, j, d, li, lj, Equal.trans(Mg.Name, Mg.Names.go(R, i), Mg.Names.get(N, x), Mg.Names.go(R, j), Equal.sym(Mg.Name, Mg.Names.get(N, x), Mg.Names.go(R, i), gi), Equal.trans(Mg.Name, Mg.Names.get(N, x), Mg.Names.get(N, y), Mg.Names.go(R, j), e, gj)))),
            Equal.sym(Nat, U32.to_nat(y), 1n+j, ej))))

def differ(-N: Mg.Names, no: St.NamesOk<N>, +x: U32, +y: U32, hx: {Mg.Names.has(N, x) == True{} : Bool}, hy: {Mg.Names.has(N, y) == True{} : Bool}, e: {Mg.Names.get(N, x) == Mg.Names.get(N, y) : Mg.Name}) -> {x == y : U32}:
  match no:
    case St.NamesOk{k0, +more, +eq, df, so}:
      differ_rest(N, List.append(&2, Mg.Name, K2.Kt.names(), more), df, x, y, rest_of(N, k0, List.append(&2, Mg.Name, K2.Kt.names(), more), eq, x, hx), rest_of(N, k0, List.append(&2, Mg.Name, K2.Kt.names(), more), eq, y, hy), e)

# A term with no free variable
# ----------------------------


def leaf_old(-N: Mg.Names, +t: U32, k: Nat, f: {Mg.Form(k) == 0n : Nat}, +ok: {Mg.Leaf.ok(N, k, t) == True{} : Bool}, no: St.NamesOk<N>, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Term.below(Mg.Leaf(N, k, S.Ref.at(t)), 0n) == True{} : Bool}:
  match k:
    case 0n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 0n, S.Ref.at(t)), 0n) == True{} : Bool}, 6n, Equal.sym(Nat, 7n, 0n, f))
    case 1n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 1n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 2n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 2n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 3n:
      solid_get(N, no, S.Ref.at(t), K.and.r(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), K.and.r(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), ok)))
    case 4n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 4n, S.Ref.at(t)), 0n) == True{} : Bool}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 5n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 5n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 6n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 6n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 7n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 7n, S.Ref.at(t)), 0n) == True{} : Bool}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 8n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 8n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 9n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 9n, S.Ref.at(t)), 0n) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 10n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 10n, S.Ref.at(t)), 0n) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 11n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 11n, S.Ref.at(t)), 0n) == True{} : Bool}, 3n, Equal.sym(Nat, 4n, 0n, f))
    case 12n:
      {==}
    case 13n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 13n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 14n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 14n, S.Ref.at(t)), 0n) == True{} : Bool}, 1n, Equal.sym(Nat, 2n, 0n, f))
    case 15n:
      {==}
    case 16n:
      Ar.no({Mg.Term.below(Mg.Leaf(N, 16n, S.Ref.at(t)), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Mg.Ref.is_new(t), True{}, Equal.sym(Bool, Mg.Ref.is_new(t), False{}, h), K.and.r(S.Ref.is_closed(t), Mg.Ref.is_new(t), ok)))
    case 17n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 17n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 18n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 18n, S.Ref.at(t)), 0n) == True{} : Bool}, 2n, Equal.sym(Nat, 3n, 0n, f))
    case 19n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 19n, S.Ref.at(t)), 0n) == True{} : Bool}, 0n, Equal.sym(Nat, 1n, 0n, f))
    case 20n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 20n, S.Ref.at(t)), 0n) == True{} : Bool}, 5n, Equal.sym(Nat, 6n, 0n, f))
    case 21n:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 21n, S.Ref.at(t)), 0n) == True{} : Bool}, 4n, Equal.sym(Nat, 5n, 0n, f))
    case 22n:
      {==}
    case 23n:
      {==}
    case 24n+j:
      K.zero.succ({Mg.Term.below(Mg.Leaf(N, 24n+j, S.Ref.at(t)), 0n) == True{} : Bool}, 6n, Equal.sym(Nat, 7n, 0n, f))

def row_old(-w: Mg.Rows, -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Term.below(T, 0n) == True{} : Bool}:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      %h : {Bool.or(_, Mg.Term.below(T, 0n)) == True{} : Bool}
      nf

def old(-N: Mg.Names, no: St.NamesOk<N>, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Term.below(T, 0n) == True{} : Bool}:
  match p:
    case Mg.Is.leaf{f, ok, eq, cu}:
      %Equal.sym(Bk.Term, T, Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)), eq) : {Mg.Term.below(_, 0n) == True{} : Bool}
      leaf_old(N, t, Mg.Knd(t), f, ok, no, h)
    case Mg.Is.a{m, a, b, c, X, f, r, px, eq}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.b{m, a, b, c, X, f, r, px, ok, eq}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.ab{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.bc{m, a, b, c, X, Y, f, r, px, py, ok, eq}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.abc{m, a, b, c, X, Y, Z, f, r, px, py, pz, eq}:
      row_old(w, t, T, m, a, b, c, r, h)
    case Mg.Is.labs{ks, f, ok, p, eq}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : {Mg.Term.below(_, 0n) == True{} : Bool}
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

def one_nat(d: Nat, w: Nat, h: {Nat.is_lt(d, w) == True{} : Bool}) -> {N.to(w, One(d, w)) == P.Pow(d) : Nat}:
  match d w:
    case +d 0n:
      K.lt.zero({N.to(0n, One(d, 0n)) == P.Pow(d) : Nat}, d, h)
    case 0n 1n+p:
      %Equal.sym(Nat, N.to(p, Word.zero(p)), 0n, N.to.zero(p)) : {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n++e 1n++p:
      Equal.cong(Nat, Nat, n => Nat.double(n), N.to(p, One(e, p)), P.Pow(e), one_nat(e, p, h))

def fits_one(+d: Nat, +x: U32, g: {Nat.is_lt(d, 32n) == True{} : Bool}, h: {U32.is_lt(x, U32{One(d, 32n)}) == True{} : Bool}) -> {B.Fits(d, x) == True{} : Bool}:
  B.fits_nat(d, x, (%one_nat(d, 32n, g) : {Nat.is_lt(U32.to_nat(x), _) == True{} : Bool}; Q.lt.nat(x, U32{One(d, 32n)}, h)))

def shape_lt(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> B.Shape24<x>:
  B.shape24(x, fits_one(24n, x, {==}, h), B.bits(x))

def and_two(-a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.and(_, b) == True{} : Bool}
  g

def not_new(-t: U32, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Bool.not(Mg.Ref.is_new(t)) == True{} : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(t), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# t is a leaf of the kind k and the place x
def leaf_made(-N: Mg.Names, -w: Mg.Rows, -t: U32, -x: U32, -k: U32, f: {Mg.Form(U32.to_nat(k)) == 0n : Nat}, +ek: {S.Ref.kind(t) == k : U32}, ea: {S.Ref.at(t) == x : U32}, ok: {Mg.Leaf.ok(N, U32.to_nat(k), t) == True{} : Bool}, cu: {Mg.Leaf.cut(N, U32.to_nat(k), t) == False{} : Bool}) -> Mg.Is<N, w, t, Mg.Leaf(N, U32.to_nat(k), x)>:
  Mg.Is.leaf{
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : {Mg.Form(U32.to_nat(_)) == 0n : Nat}; f),
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : {Mg.Leaf.ok(N, U32.to_nat(_), t) == True{} : Bool}; ok),
    (%ea : {Mg.Leaf(N, U32.to_nat(k), _) == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term};
     %ek : {Mg.Leaf(N, U32.to_nat(_), S.Ref.at(t)) == Mg.Leaf(N, Mg.Knd(t), S.Ref.at(t)) : Bk.Term};
     {==}),
    (%Equal.sym(U32, S.Ref.kind(t), k, ek) : {Mg.Leaf.cut(N, U32.to_nat(_), t) == False{} : Bool}; cu)}

# a name's number has these bits
def name_ok(-N: Mg.Names, +t: U32, -x: U32, -k: U32, r: B.RefIs<t, k, x, 0, False{}>, h: {Mg.Names.has(N, x) == True{} : Bool}) -> {Bool.and(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)))) == True{} : Bool}:
  match r:
    case B.RefIs{ek, ea, el, en}:
      and_two(Bool.not(Mg.Ref.is_new(t)), Bool.and(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t))), not_new(t, en),
        and_two(S.Ref.is_closed(t), Mg.Names.has(N, S.Ref.at(t)), zero_closed(t, el), (%Equal.sym(U32, S.Ref.at(t), x, ea) : {Mg.Names.has(N, _) == True{} : Bool}; h)))

def made_ref(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 3, x, 0, False{}>, h: {Mg.Names.has(N, x) == True{} : Bool}, cu: {Mg.Names.cut(N, x) == False{} : Bool}) -> Mg.Is<N, w, t, Bk.Term.Ref{Mg.Names.get(N, x)}>:
  match r:
    case B.RefIs{+ek, +ea, el, en}:
      leaf_made(N, w, t, x, 3, {==}, ek, ea, name_ok(N, t, x, 3, B.RefIs{ek, ea, el, en}, h), (%Equal.sym(U32, S.Ref.at(t), x, ea) : {Mg.Names.cut(N, _) == False{} : Bool}; cu))

def made_lab(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 15, x, 0, False{}>, h: {Mg.Names.has(N, x) == True{} : Bool}) -> Mg.Is<N, w, t, Bk.Term.Lab{Mg.Names.get(N, x)}>:
  match r:
    case B.RefIs{+ek, +ea, el, en}:
      leaf_made(N, w, t, x, 15, {==}, ek, ea, name_ok(N, t, x, 15, B.RefIs{ek, ea, el, en}, h), {==})

def made_free(-N: Mg.Names, -w: Mg.Rows, +t: U32, -x: U32, r: B.RefIs<t, 16, x, 0, True{}>) -> Mg.Is<N, w, t, Bk.Term.Ref{Mg.Free.name(x)}>:
  match r:
    case B.RefIs{ek, ea, el, en}:
      leaf_made(N, w, t, x, 16, {==}, ek, ea, and_two(S.Ref.is_closed(t), Mg.Ref.is_new(t), zero_closed(t, el), en), {==})

def made_var(-N: Mg.Names, -w: Mg.Rows, +t: U32, +x: U32, r: B.RefIs<t, 23, x, U32.min(U32.inc(x), 3), False{}>, h: {U32.is_lt(x, S.LEVELS()) == True{} : Bool}) -> Mg.Is<N, w, t, Bk.Term.Var{U32.to_nat(x)}>:
  match r:
    case B.RefIs{ek, +ea, el, en}:
      leaf_made(N, w, t, x, 23, {==}, ek, ea,
        and_two(Bool.not(Mg.Ref.is_new(t)), Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(S.Ref.at(t)), 3)), U32.is_lt(S.Ref.at(t), S.LEVELS())), not_new(t, en),
          (%Equal.sym(U32, S.Ref.at(t), x, ea) : {Bool.and(U32.is_eq(S.Ref.loose(t), U32.min(U32.inc(_), 3)), U32.is_lt(_, S.LEVELS())) == True{} : Bool};
           %Equal.sym(U32, S.Ref.loose(t), U32.min(U32.inc(x), 3), el) : {Bool.and(U32.is_eq(_, U32.min(U32.inc(x), 3)), U32.is_lt(x, S.LEVELS())) == True{} : Bool};
           and_two(U32.is_eq(U32.min(U32.inc(x), 3), U32.min(U32.inc(x), 3)), U32.is_lt(x, S.LEVELS()), Q.eq.same(U32.min(U32.inc(x), 3)), h))), {==})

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

def same_held(-rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, x: St.Held<rows, i, m, a, b, c>, y: St.Held<rows, i, m2, a2, b2, c2>) -> Same4<m, a, b, c, m2, a2, b2, c2>:
  match x y:
    case St.Held{+n, e} St.Held{+n2, e2}:
      +g = Equal.trans(S.Row, S.Row{m, a, b, c, n}, P.At(S.Row, rows, i), S.Row{m2, a2, b2, c2, n2}, Equal.sym(S.Row, P.At(S.Row, rows, i), S.Row{m, a, b, c, n}, e), e2)
      Same4{
        Equal.cong(S.Row, U32, Row.m, S.Row{m, a, b, c, n}, S.Row{m2, a2, b2, c2, n2}, g), Equal.cong(S.Row, U32, Row.a, S.Row{m, a, b, c, n}, S.Row{m2, a2, b2, c2, n2}, g),
        Equal.cong(S.Row, U32, Row.b, S.Row{m, a, b, c, n}, S.Row{m2, a2, b2, c2, n2}, g), Equal.cong(S.Row, U32, Row.c, S.Row{m, a, b, c, n}, S.Row{m2, a2, b2, c2, n2}, g)}

# the rows of a good state have one row at each place
def same_row(-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, x: Mg.In<w, Mg.Ent{i, m, a, b, c}>, y: Mg.In<w, Mg.Ent{i, m2, a2, b2, c2}>) -> Same4<m, a, b, c, m2, a2, b2, c2>:
  same_held(rows, S.Ref.at(i), m, a, b, c, m2, a2, b2, c2, St.row_held(k, M, w, w, rows, i, m, a, b, c, x, ok), St.row_held(k, M, w, w, rows, i, m2, a2, b2, c2, y, ok))

def zero_no(-G: Type, -x: U32, e: {x == 0 : U32}, h: {U32.is_zero(x) == False{} : Bool}) -> G:
  Ar.no(G, Equal.sym(Bool, True{}, False{}, (%e : {U32.is_zero(_) == False{} : Bool}; h)))

def labs_more(-N: Mg.Names, -a: U32, -b: U32, -m: U32, -c: U32, -a2: U32, -b2: U32, -m2: U32, -c2: U32, +js: List<&2, Mg.Name>, -js2: List<&2, Mg.Name>, -w: Mg.Rows, s: Same4<m, a, b, c, m2, a2, b2, c2>, q: Mg.Labs<N, w, Mg.Idx(b2), js2>, rec: Mg.Labs<N, w, Mg.Idx(b), js2> -> {js == js2 : List<&2, Mg.Name>}) -> {Con{Mg.Names.get(N, a), js} == Con{Mg.Names.get(N, a2), js2} : List<&2, Mg.Name>}:
  match s:
    case Same4{em, ea, eb, ec}:
      %ea : {Con{Mg.Names.get(N, a), js} == Con{Mg.Names.get(N, _), js2} : List<&2, Mg.Name>}
      Equal.cong(List<&2, Mg.Name>, List<&2, Mg.Name>, l => Con{Mg.Names.get(N, a), l}, js, js2, rec((%Equal.sym(U32, b, b2, eb) : Mg.Labs<N, w, Mg.Idx(_), js2>; q)))


def labs_one(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -x: U32, -ks: List<&2, Mg.Name>, -ks2: List<&2, Mg.Name>, p: Mg.Labs<N, w, x, ks>, q: Mg.Labs<N, w, x, ks2>) -> {ks == ks2 : List<&2, Mg.Name>}:
  match p q:
    case Mg.Labs.none{ex, eq} Mg.Labs.none{ex2, eq2}:
      Equal.trans(List<&2, Mg.Name>, ks, Nil{}, ks2, eq, Equal.sym(List<&2, Mg.Name>, ks2, Nil{}, eq2))
    case Mg.Labs.none{ex, eq} Mg.Labs.more{m2, a2, b2, c2, js2, in2, km2, na2, ne2, p2, eq2}:
      zero_no({ks == ks2 : List<&2, Mg.Name>}, S.Ref.at(x), ex, ne2)
    case Mg.Labs.more{m, a, b, c, js, in, km, na, ne, p, eq} Mg.Labs.none{ex2, eq2}:
      zero_no({ks == ks2 : List<&2, Mg.Name>}, S.Ref.at(x), ex2, ne)
    case Mg.Labs.more{+m, +a, +b, +c, +js, in, km, na, ne, p, eq} Mg.Labs.more{+m2, +a2, +b2, +c2, +js2, in2, km2, na2, ne2, p2, eq2}:
      %Equal.sym(List<&2, Mg.Name>, ks, Con{Mg.Names.get(N, a), js}, eq) : {_ == ks2 : List<&2, Mg.Name>}
      %Equal.sym(List<&2, Mg.Name>, ks2, Con{Mg.Names.get(N, a2), js2}, eq2) : {Con{Mg.Names.get(N, a), js} == _ : List<&2, Mg.Name>}
      labs_more(N, a, b, m, c, a2, b2, m2, c2, js, js2, w, same_row(k, w, rows, M, ok, x, m, a, b, c, m2, a2, b2, c2, in, in2), p2, q => labs_one(N, k, w, rows, M, ok, Mg.Idx(b), js, js2, p, q))

def same_rowed(-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -T2: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, r: Mg.Rowed<w, t, m, a, b, c, T>, r2: Mg.Rowed<w, t, m2, a2, b2, c2, T2>) -> Same4<m, a, b, c, m2, a2, b2, c2>:
  match r r2:
    case Mg.Rowed{in, km, lm, cl, nf} Mg.Rowed{in2, km2, lm2, cl2, nf2}:
      same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, in, in2)

# one part of two rows that are the same
def Part(-N: Mg.Names, -w: Mg.Rows, -a: U32, -X: Bk.Term) -> Type:
  @-X2: Bk.Term -> @p: Mg.Is<N, w, a, X2> -> {X == X2 : Bk.Term}

def part(-N: Mg.Names, -w: Mg.Rows, -a: U32, -a2: U32, -X: Bk.Term, -X2: Bk.Term, rec: Part(N, w, a, X), e: {a == a2 : U32}, p: Mg.Is<N, w, a2, X2>) -> {X == X2 : Bk.Term}:
  rec(X2, (%Equal.sym(U32, a, a2, e) : Mg.Is<N, w, _, X2>; p))


def one_a_at(
  -N: Mg.Names, -w: Mg.Rows, -k: Nat, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -X: Bk.Term, -X2: Bk.Term,
  rx: Part(N, w, a, X), px: Mg.Is<N, w, a2, X2>, s: Same4<m, a, b, c, m2, a2, b2, c2>
) -> {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m2, a2, X2) : Bk.Term}:
  match s:
    case Same4{em, +ea, eb, ec}:
      %em : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, _, a2, X2) : Bk.Term}
      %ea : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m, _, X2) : Bk.Term}
      %part(N, w, a, a2, X, X2, rx, ea, px) : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m, a, _) : Bk.Term}
      {==}

def one_a(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made1(N, k, m, a, X) : Bk.Term}, rx: Part(N, w, a, X), v: Mg.View1<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View1{+m2, +a2, +b2, +c2, +X2, r2, px, eq2}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, k, m, a, X), eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made1(N, k, m2, a2, X2), eq2) : {Mg.Made1(N, k, m, a, X) == _ : Bk.Term}
      one_a_at(N, w, k, m, a, b, c, m2, a2, b2, c2, X, X2, rx, px, same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_b_at(
  -N: Mg.Names, -w: Mg.Rows, -k: Nat, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -X: Bk.Term, -X2: Bk.Term,
  rx: Part(N, w, b, X), px: Mg.Is<N, w, b2, X2>, s: Same4<m, a, b, c, m2, a2, b2, c2>
) -> {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m2, a2, X2) : Bk.Term}:
  match s:
    case Same4{em, +ea, eb, ec}:
      %em : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, _, a2, X2) : Bk.Term}
      %ea : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m, _, X2) : Bk.Term}
      %part(N, w, b, b2, X, X2, rx, eb, px) : {Mg.Made1(N, k, m, a, X) == Mg.Made1(N, k, m, a, _) : Bk.Term}
      {==}

def one_b(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made1(N, k, m, a, X) : Bk.Term}, rx: Part(N, w, b, X), v: Mg.View1b<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View1b{+m2, +a2, +b2, +c2, +X2, r2, px, ok2, eq2}:
      %Equal.sym(Bk.Term, T, Mg.Made1(N, k, m, a, X), eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made1(N, k, m2, a2, X2), eq2) : {Mg.Made1(N, k, m, a, X) == _ : Bk.Term}
      one_b_at(N, w, k, m, a, b, c, m2, a2, b2, c2, X, X2, rx, px, same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_ab_at(
  -N: Mg.Names, -w: Mg.Rows, -k: Nat, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -X: Bk.Term, -Y: Bk.Term, -X2: Bk.Term, -Y2: Bk.Term,
  rx: Part(N, w, a, X), ry: Part(N, w, b, Y), px: Mg.Is<N, w, a2, X2>, py: Mg.Is<N, w, b2, Y2>, s: Same4<m, a, b, c, m2, a2, b2, c2>
) -> {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m2, a2, X2, Y2) : Bk.Term}:
  match s:
    case Same4{em, +ea, eb, ec}:
      %em : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, _, a2, X2, Y2) : Bk.Term}
      %ea : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, _, X2, Y2) : Bk.Term}
      %part(N, w, a, a2, X, X2, rx, ea, px) : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, a, _, Y2) : Bk.Term}
      %part(N, w, b, b2, Y, Y2, ry, eb, py) : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, a, X, _) : Bk.Term}
      {==}

def one_ab(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, rx: Part(N, w, a, X), ry: Part(N, w, b, Y), v: Mg.View2<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View2{+m2, +a2, +b2, +c2, +X2, +Y2, r2, px, py, ok2, eq2}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, k, m, a, X, Y), eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made2(N, k, m2, a2, X2, Y2), eq2) : {Mg.Made2(N, k, m, a, X, Y) == _ : Bk.Term}
      one_ab_at(N, w, k, m, a, b, c, m2, a2, b2, c2, X, Y, X2, Y2, rx, ry, px, py, same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_bc_at(
  -N: Mg.Names, -w: Mg.Rows, -k: Nat, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -X: Bk.Term, -Y: Bk.Term, -X2: Bk.Term, -Y2: Bk.Term,
  rx: Part(N, w, b, X), ry: Part(N, w, c, Y), px: Mg.Is<N, w, b2, X2>, py: Mg.Is<N, w, c2, Y2>, s: Same4<m, a, b, c, m2, a2, b2, c2>
) -> {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m2, a2, X2, Y2) : Bk.Term}:
  match s:
    case Same4{em, +ea, eb, ec}:
      %em : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, _, a2, X2, Y2) : Bk.Term}
      %ea : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, _, X2, Y2) : Bk.Term}
      %part(N, w, b, b2, X, X2, rx, eb, px) : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, a, _, Y2) : Bk.Term}
      %part(N, w, c, c2, Y, Y2, ry, ec, py) : {Mg.Made2(N, k, m, a, X, Y) == Mg.Made2(N, k, m, a, X, _) : Bk.Term}
      {==}

def one_bc(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made2(N, k, m, a, X, Y) : Bk.Term}, rx: Part(N, w, b, X), ry: Part(N, w, c, Y), v: Mg.View2b<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View2b{+m2, +a2, +b2, +c2, +X2, +Y2, r2, px, py, ok2, eq2}:
      %Equal.sym(Bk.Term, T, Mg.Made2(N, k, m, a, X, Y), eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made2(N, k, m2, a2, X2, Y2), eq2) : {Mg.Made2(N, k, m, a, X, Y) == _ : Bk.Term}
      one_bc_at(N, w, k, m, a, b, c, m2, a2, b2, c2, X, Y, X2, Y2, rx, ry, px, py, same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_abc_at(
  -N: Mg.Names, -w: Mg.Rows, -k: Nat, -m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, -X: Bk.Term, -Y: Bk.Term, -Z: Bk.Term, -X2: Bk.Term, -Y2: Bk.Term, -Z2: Bk.Term,
  rx: Part(N, w, a, X), ry: Part(N, w, b, Y), rz: Part(N, w, c, Z), px: Mg.Is<N, w, a2, X2>, py: Mg.Is<N, w, b2, Y2>, pz: Mg.Is<N, w, c2, Z2>, s: Same4<m, a, b, c, m2, a2, b2, c2>
) -> {Mg.Made3(k, X, Y, Z) == Mg.Made3(k, X2, Y2, Z2) : Bk.Term}:
  match s:
    case Same4{em, +ea, eb, ec}:
      %part(N, w, a, a2, X, X2, rx, ea, px) : {Mg.Made3(k, X, Y, Z) == Mg.Made3(k, _, Y2, Z2) : Bk.Term}
      %part(N, w, b, b2, Y, Y2, ry, eb, py) : {Mg.Made3(k, X, Y, Z) == Mg.Made3(k, X, _, Z2) : Bk.Term}
      %part(N, w, c, c2, Z, Z2, rz, ec, pz) : {Mg.Made3(k, X, Y, Z) == Mg.Made3(k, X, Y, _) : Bk.Term}
      {==}

def one_abc(
  -N: Mg.Names, -kk: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, ok: St.Rows.Ok(kk, M, w, w, rows), -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, +m: U32, +a: U32, +b: U32, +c: U32, +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term,
  r: Mg.Rowed<w, t, m, a, b, c, T>, eq: {T == Mg.Made3(k, X, Y, Z) : Bk.Term}, rx: Part(N, w, a, X), ry: Part(N, w, b, Y), rz: Part(N, w, c, Z), v: Mg.View3<N, w, t, k, T2>
) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View3{+m2, +a2, +b2, +c2, +X2, +Y2, +Z2, r2, px, py, pz, eq2}:
      %Equal.sym(Bk.Term, T, Mg.Made3(k, X, Y, Z), eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Mg.Made3(k, X2, Y2, Z2), eq2) : {Mg.Made3(k, X, Y, Z) == _ : Bk.Term}
      one_abc_at(N, w, k, m, a, b, c, m2, a2, b2, c2, X, Y, Z, X2, Y2, Z2, rx, ry, rz, px, py, pz, same_rowed(kk, w, rows, M, ok, t, T, T2, m, a, b, c, m2, a2, b2, c2, r, r2))

def one_leaf(-N: Mg.Names, -t: U32, -k: Nat, -T: Bk.Term, -T2: Bk.Term, eq: {T == Mg.Leaf(N, k, S.Ref.at(t)) : Bk.Term}, v: Mg.View0<N, t, k, T2>) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.View0{ok, eq2, cu0}:
      Equal.trans(Bk.Term, T, Mg.Leaf(N, k, S.Ref.at(t)), T2, eq, Equal.sym(Bk.Term, T2, Mg.Leaf(N, k, S.Ref.at(t)), eq2))

def one_labs(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -T2: Bk.Term, +ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, Mg.Idx(t), ks>, eq: {T == Bk.Term.Enu{ks} : Bk.Term}, v: Mg.ViewL<N, w, t, T2>) -> {T == T2 : Bk.Term}:
  match v:
    case Mg.ViewL{+ks2, lo, q, eq2}:
      %Equal.sym(Bk.Term, T, Bk.Term.Enu{ks}, eq) : {_ == T2 : Bk.Term}
      %Equal.sym(Bk.Term, T2, Bk.Term.Enu{ks2}, eq2) : {Bk.Term.Enu{ks} == _ : Bk.Term}
      Equal.cong(List<&2, Mg.Name>, Bk.Term, l => Bk.Term.Enu{l}, ks, ks2, labs_one(N, k, w, rows, M, ok, Mg.Idx(t), ks, ks2, p, q))


def one(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -T2: Bk.Term, p: Mg.Is<N, w, t, T>, q: Mg.Is<N, w, t, T2>) -> {T == T2 : Bk.Term}:
  match p:
    case Mg.Is.leaf{f, lo, eq, cu}:
      one_leaf(N, t, Mg.Knd(t), T, T2, eq, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.a{+m, +a, +b, +c, +X, f, r, px, eq}:
      one_a(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.b{+m, +a, +b, +c, +X, f, r, px, ko, eq}:
      one_b(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, r, eq, X2 => q => one(N, k, w, rows, M, ok, b, X, X2, px, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, f, r, px, py, ko, eq}:
      one_ab(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, b, Y, X2, py, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, r, px, py, ko, eq}:
      one_bc(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, r, eq, X2 => q => one(N, k, w, rows, M, ok, b, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, c, Y, X2, py, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, r, px, py, pz, eq}:
      one_abc(N, k, w, rows, M, ok, t, Mg.Knd(t), T, T2, m, a, b, c, X, Y, Z, r, eq, X2 => q => one(N, k, w, rows, M, ok, a, X, X2, px, q), X2 => q => one(N, k, w, rows, M, ok, b, Y, X2, py, q), X2 => q => one(N, k, w, rows, M, ok, c, Z, X2, pz, q), (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))
    case Mg.Is.labs{+ks, f, lo, p, eq}:
      one_labs(N, k, w, rows, M, ok, t, T, T2, ks, p, eq, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T2); Mg.Is.view.at(N, w, t, T2, q)))

# Nothing is meant where a cut name is
# -----------------------------------

def Same4.ea(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {a2 == a : U32}:
  match s:
    case Same4{em, ea, eb, ec}:
      Equal.sym(U32, a, a2, ea)

def Same4.eb(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {b2 == b : U32}:
  match s:
    case Same4{em, ea, eb, ec}:
      Equal.sym(U32, b, b2, eb)

def Same4.ec(-m: U32, -a: U32, -b: U32, -c: U32, -m2: U32, -a2: U32, -b2: U32, -c2: U32, s: Same4<m, a, b, c, m2, a2, b2, c2>) -> {c2 == c : U32}:
  match s:
    case Same4{em, ea, eb, ec}:
      Equal.sym(U32, c, c2, ec)

def unmeant_leaf(-N: Mg.Names, -t: U32, -T: Bk.Term, k3: {Mg.Knd(t) == 3n : Nat}, cu: {Mg.Names.cut(N, S.Ref.at(t)) == True{} : Bool}, v: Mg.View0<N, t, Mg.Knd(t), T>) -> Empty:
  match v:
    case Mg.View0{ok, eq, cu2}:
      +c2 : {Mg.Names.cut(N, S.Ref.at(t)) == False{} : Bool} = (%k3 : {Mg.Leaf.cut(N, _, t) == False{} : Bool}; cu2)
      Ar.no(Empty, Equal.trans(Bool, False{}, Mg.Names.cut(N, S.Ref.at(t)), True{}, Equal.sym(Bool, Mg.Names.cut(N, S.Ref.at(t)), False{}, c2), cu))

def unm_1(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View1<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, a, X> -> Empty) -> Empty:
  match v:
    case Mg.View1{+m2, +a2, +b2, +c2, X, r, px, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(X, (%Same4.ea(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, X>; px))

def unm_1b(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View1b<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, b, X> -> Empty) -> Empty:
  match v:
    case Mg.View1b{+m2, +a2, +b2, +c2, X, r, px, ko, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(X, (%Same4.eb(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, X>; px))

def unm_2a(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View2<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, a, X> -> Empty) -> Empty:
  match v:
    case Mg.View2{+m2, +a2, +b2, +c2, X, Y, r, px, py, ko, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(X, (%Same4.ea(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, X>; px))

def unm_2b(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View2<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, b, X> -> Empty) -> Empty:
  match v:
    case Mg.View2{+m2, +a2, +b2, +c2, X, Y, r, px, py, ko, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(Y, (%Same4.eb(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, Y>; py))

def unm_2b_b(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View2b<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, b, X> -> Empty) -> Empty:
  match v:
    case Mg.View2b{+m2, +a2, +b2, +c2, X, Y, r, px, py, ko, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(X, (%Same4.eb(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, X>; px))

def unm_2b_c(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View2b<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, c, X> -> Empty) -> Empty:
  match v:
    case Mg.View2b{+m2, +a2, +b2, +c2, X, Y, r, px, py, ko, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(Y, (%Same4.ec(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, Y>; py))

def unm_3a(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View3<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, a, X> -> Empty) -> Empty:
  match v:
    case Mg.View3{+m2, +a2, +b2, +c2, X, Y, Z, r, px, py, pz, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(X, (%Same4.ea(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, X>; px))

def unm_3b(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View3<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, b, X> -> Empty) -> Empty:
  match v:
    case Mg.View3{+m2, +a2, +b2, +c2, X, Y, Z, r, px, py, pz, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(Y, (%Same4.eb(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, Y>; py))

def unm_3c(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, -m: U32, -a: U32, -b: U32, -c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, v: Mg.View3<N, w, t, Mg.Knd(t), T>, g: @-X: Bk.Term -> Mg.Is<N, w, c, X> -> Empty) -> Empty:
  match v:
    case Mg.View3{+m2, +a2, +b2, +c2, X, Y, Z, r, px, py, pz, eq}:
      +s = same_row(k, w, rows, M, ok, Mg.Idx(t), m, a, b, c, m2, a2, b2, c2, i, Mg.Rowed.in(w, t, m2, a2, b2, c2, T, r))
      g(Z, (%Same4.ec(m, a, b, c, m2, a2, b2, c2, s) : Mg.Is<N, w, _, Z>; pz))

# t has no meaning in N where it has a leaf of a cut name
def unmeant(-N: Mg.Names, -k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, -M: Nat, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, u: Mg.Unmeant<N, w, t>, p: Mg.Is<N, w, t, T>) -> Empty:
  match u:
    case Mg.Unmeant.leaf{f, k3, hk, cu}:
      unmeant_leaf(N, t, T, k3, cu, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)))
    case Mg.Unmeant.a{m, a, b, c, f, i, u}:
      unm_1(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, a, X, u, q))
    case Mg.Unmeant.b{m, a, b, c, f, i, u}:
      unm_1b(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, b, X, u, q))
    case Mg.Unmeant.ab_a{m, a, b, c, f, i, u}:
      unm_2a(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, a, X, u, q))
    case Mg.Unmeant.ab_b{m, a, b, c, f, i, u}:
      unm_2b(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, b, X, u, q))
    case Mg.Unmeant.bc_b{m, a, b, c, f, i, u}:
      unm_2b_b(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, b, X, u, q))
    case Mg.Unmeant.bc_c{m, a, b, c, f, i, u}:
      unm_2b_c(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, c, X, u, q))
    case Mg.Unmeant.abc_a{m, a, b, c, f, i, u}:
      unm_3a(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, a, X, u, q))
    case Mg.Unmeant.abc_b{m, a, b, c, f, i, u}:
      unm_3b(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, b, X, u, q))
    case Mg.Unmeant.abc_c{m, a, b, c, f, i, u}:
      unm_3c(N, k, w, rows, M, ok, t, T, m, a, b, c, i, (%f : Mg.Viewed(N, w, t, _, Mg.Knd(t), T); Mg.Is.view.at(N, w, t, T, p)), X => q => unmeant(N, k, w, rows, M, ok, c, X, u, q))

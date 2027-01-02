# The host: the places of the parts
# =================================
#
# The parts of a program have the places 0, 1, 2 and so on (all.places), so a place has one
# part (uniq).

import Base
import ../../../Compiler/Wasm/Link/impl.bend as Lk
import ../../../Shared/proofs/nat.bend as T
import ../../../Compiler/Wasm/Link/proofs/num_tree.bend as R
import ../../../Compiler/Wasm/Link/proofs/num_parts.bend as P
import ../../../Compiler/Wasm/Link/proofs/num_tiles.bend as Ti
import ../../../Compiler/Wasm/Link/proofs/num_whole.bend as W
import ../../../Compiler/Wasm/Link/proofs/num_hash.bend as Hs
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as Nu
import ../../../Shared/proofs/numop.bend as Q
import ./host_at.bend as A
import ./host_looks.bend as L
import ./host_sent.bend as S
import ./host_join.bend as J
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/sums.bend as Su
import ../../../Shared/proofs/lin.bend as L1
import ../../../Shared/proofs/arith.bend as A1

def Len(ps: L.Parts()) -> Nat:
  List.length(&2, Lk.Part, ps)

# FACT: the pages have the places from 1 + a on
def tree.places(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: L.Parts(), +hd: K.Yes(Nat.is_le(d, 32n)), g: R.Good(d, n, a, y, deep, t), +h: J.Places(r, 1n+Nat.add(a, Ti.Num(d, n)))) -> J.Places(P.Of(d, t, a, y, r), 1n+a):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : J.Places(P.Of(0n, _, a, y, r), 1n+a)
      By.nat(n, n2 => @h2: J.Places(r, 1n+Nat.add(a, Ti.Num(0n, n2))) -> J.Places(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, r), 1n+a), h2 => (%K.add.zero(a) : J.Places(r, 1n+_); h2), m => h2 => ({==}, (%K.add.comm(a, 1n) : J.Places(r, 1n+_); (%T.min.zero(m) : J.Places(r, 1n+Nat.add(a, 1n+_)); h2))))(h)
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      -t2 = Nat.sub(n, R.Two(e))
      +he = K.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      -t1 = P.Of(e, hi, Nat.add(a, R.Two(e)), y, r)
      +z = R.Two(e)
      +g2 = {(%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), y, deep, hi); gh) : R.Good(e, Nat.sub(n, z), Nat.add(a, z), y, deep, hi)}
      %Equal.sym(L.Parts(), P.Of(1n+e, t, a, y, r), P.Of(e, Lk.Pages.lo(t), a, y, P.Of(e, hi, Nat.add(a, z), y, r)), P.node.parts(e, n, a, y, deep, t, r, p)) : J.Places(_, 1n+a)
      tree.places(e, n, a, y, deep, Lk.Pages.lo(t), P.Of(e, hi, Nat.add(a, z), y, r), he, gl,
        By.bool(Nat.is_le(z, n), b => @+eb: {Nat.is_le(R.Two(e), n) == b : Bool} -> J.Places(t1, 1n+Nat.add(a, Ti.Num(e, n))), +eb => (%Equal.sym(Nat, Ti.Num(e, n), R.Two(e), K.min.far(n, R.Two(e), eb)) : J.Places(t1, 1n+Nat.add(a, _)); tree.places(e, Nat.sub(n, z), Nat.add(a, z), y, deep, hi, r, he, g2, (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Ti.Num(e, t2)), Nat.add(a, Nat.add(R.Two(e), Ti.Num(e, t2))), K.add.assoc(a, R.Two(e), Ti.Num(e, t2))) : J.Places(r, 1n+_); (%K.min.far(n, R.Two(e), eb) : J.Places(r, 1n+Nat.add(a, Nat.add(_, Ti.Num(e, t2)))); (%Ti.num.split(e, n) : J.Places(r, 1n+Nat.add(a, _)); h))))), +eb => (%Equal.sym(L.Parts(), t1, r, Ti.zero.parts(e, Nat.add(a, R.Two(e)), y, deep, hi, r, (%K.sub.no(R.Two(e), n, eb) : R.Good(e, _, Nat.add(a, R.Two(e)), y, deep, hi); g2))) : J.Places(_, 1n+Nat.add(a, Ti.Num(e, n))); %K.add.zero(Ti.Num(e, n)) : J.Places(r, 1n+Nat.add(a, _)); %K.sub.no(R.Two(e), n, eb) : J.Places(r, 1n+Nat.add(a, Nat.add(Ti.Num(e, n), Ti.Num(e, _)))); %Ti.num.split(e, n) : J.Places(r, 1n+Nat.add(a, _)); h))({==}))

# FACT: how many pages there are
def tree.len(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: L.Parts(), +hd: K.Yes(Nat.is_le(d, 32n)), g: R.Good(d, n, a, y, deep, t)) -> {Len(P.Of(d, t, a, y, r)) == Nat.add(Ti.Num(d, n), Len(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {Len(P.Of(0n, _, a, y, r)) == Nat.add(Ti.Num(0n, n), Len(r)) : Nat}
      By.nat(n, n2 => {Len(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, r)) == Nat.add(Ti.Num(0n, n2), Len(r)) : Nat}, {==}, +m => (%Equal.sym(Nat, Nat.min(m, 0n), 0n, T.min.zero(m)) : {1n+Len(r) == 1n+Nat.add(_, Len(r)) : Nat}; {==}))
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      +he = K.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      +z = R.Two(e)
      -t1 = Nat.add(Ti.Num(e, n), Ti.Num(e, Nat.sub(n, z)))
      +g2 = {(%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), y, deep, hi); gh) : R.Good(e, Nat.sub(n, z), Nat.add(a, z), y, deep, hi)}
      +s = P.Of(e, hi, Nat.add(a, z), y, r)
      -t3 = Nat.add(Ti.Num(e, n), Len(s))
      -t2 = P.Of(e, Lk.Pages.lo(t), a, y, s)
      %Equal.sym(L.Parts(), P.Of(1n+e, t, a, y, r), t2, P.node.parts(e, n, a, y, deep, t, r, p)) : {Len(_) == Nat.add(Ti.Num(1n+e, n), Len(r)) : Nat}
      %Equal.sym(Nat, Ti.Num(1n+e, n), t1, Ti.num.split(e, n)) : {Len(t2) == Nat.add(_, Len(r)) : Nat}
      Equal.trans(Nat, Len(t2), t3, Nat.add(t1, Len(r)), tree.len(e, n, a, y, deep, Lk.Pages.lo(t), s, he, gl),
        (%Equal.sym(Nat, Nat.add(t1, Len(r)), Nat.add(Ti.Num(e, n), Nat.add(Ti.Num(e, Nat.sub(n, z)), Len(r))), K.add.assoc(Ti.Num(e, n), Ti.Num(e, Nat.sub(n, z)), Len(r))) : {t3 == _ : Nat};
         (%tree.len(e, Nat.sub(n, z), Nat.add(a, z), y, deep, hi, r, he, g2) : {t3 == Nat.add(Ti.Num(e, n), _) : Nat}; {==})))

# The program
# -----------

def deep.le(+deep: Nat, dp: Hs.Deep(deep)) -> K.Yes(Nat.is_le(deep, 32n)):
  K.le.pred(deep, 32n, Hs.deep.few(deep, dp))

# FACT: how many there are
def all.len(+deep: Nat, +l: Lk.Linked, +dp: Hs.Deep(deep), g: W.Good(deep, l), +w: W.Fits(deep, l)) -> {Len(W.All(deep, l)) == 2n+W.Wide(l) : Nat}:
  %K.add.comm(W.Wide(l), 1n) : {1n+Len(W.Tail(deep, l)) == 1n+_ : Nat}
  Equal.cong(Nat, Nat, x => 1n+x, Len(W.Tail(deep, l)), Nat.add(W.Wide(l), 1n), (%W.num.is(deep, l, w) : {Len(W.Tail(deep, l)) == Nat.add(_, 1n) : Nat}; tree.len(deep, W.Wide(l), 0n, P.Lay(W.End(l), W.W(l)), deep, Lk.Linked.pages(l), [Lk.Linked.over(l)], deep.le(deep, dp), g)))

# One part for a place
# --------------------

def ne.nums(+a: Nat, +b: Nat, +ha: K.Yes(Nu.fits(32n, a)), +hb: K.Yes(Nu.fits(32n, b)), h: K.No(Nat.is_eq(a, b))) -> K.No(U32.is_eq(Su.U(a), Su.U(b))):
  %Equal.sym(Bool, U32.is_eq(Su.U(a), Su.U(b)), Nat.is_eq(U32.to_nat(Su.U(a)), U32.to_nat(Su.U(b))), T.eq.to(Su.U(a), Su.U(b))) : K.No(_)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(a)), a, U321.to.from(a, ha)) : K.No(Nat.is_eq(_, U32.to_nat(Su.U(b))))
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(b)), b, U321.to.from(b, hb)) : K.No(Nat.is_eq(a, _))
  h

def At(ps: L.Parts(), k: Nat) -> Maybe<&2, Lk.Part>:
  List.get(&2, Lk.Part, ps, k)

# the part q is the k-th one of ps, the first of which has the place n
def Spot(+ps: L.Parts(), +n: Nat, +q: Lk.Part) -> Data:
  Sigma<&2, &2, Nat, k => K.P2({A.Index(q) == Su.U(Nat.add(n, k)) : U32}, K.P2(K.Yes(Nat.is_lt(k, Len(ps))), {At(ps, k) == Some{q} : Maybe<&2, Lk.Part>}))>

def spot(ps: L.Parts(), +n: Nat, +q: Lk.Part, i: L.In(ps, q), c: J.Places(ps, n)) -> Spot(ps, n, q):
  match ps i:
    case Nil{} +e:
      K.ff(Spot(ps, n, q), e)
    case Con{+p, _} Inl{+e}:
      (a, _) = c
      (0n, ((%Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {A.Index(q) == Su.U(_) : U32}; (%e : {A.Index(_) == Su.U(n) : U32}; a)), ({==}, (%e : {Some{p} == Some{_} : Maybe<&2, Lk.Part>}; {==}))))
    case Con{+p, +rest} Inr{j}:
      (_, b) = c
      {\{Tuple: +k => \{Tuple: e2 => w => (1n+k, ((%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), K.add.succ(n, k)) : {A.Index(q) == Su.U(_) : U32}; e2), w)); \{}}; \{}} : @h2: Spot(rest, 1n+n, q) -> Spot(Con{p, rest}, n, q)}(spot(rest, 1n+n, q, j, b))

# the place m of q is before those of ps
def uniq.past(ps: L.Parts(), +n: Nat, +m: Nat, +q: Lk.Part, c: J.Places(ps, n), +lt: K.Yes(Nat.is_lt(m, n)), +ei: {A.Index(q) == Su.U(m) : U32}, +f: K.Yes(Nu.fits(32n, Nat.add(n, Len(ps))))) -> S.Uniq(ps, q):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      (a, b) = c
      (S.when.not(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}, (%Equal.sym(U32, A.Index(q), Su.U(m), ei) : K.No(U32.is_eq(_, A.Index(p))); (%Equal.sym(U32, A.Index(p), Su.U(n), a) : K.No(U32.is_eq(Su.U(m), _));
        ne.nums(m, n, Nu.fits.le(32n, m, Nat.add(n, 1n+Len(rest)), K.le.trans(m, n, Nat.add(n, 1n+Len(rest)), K.lt.weak(m, n, lt), K.le.add(n, 1n+Len(rest))), f), Nu.fits.le(32n, n, Nat.add(n, 1n+Len(rest)), K.le.add(n, 1n+Len(rest)), f), K.lt.ne(m, n, lt))))),
        uniq.past(rest, 1n+n, m, q, b, K.lt.succ(m, n, lt), ei, (%K.add.succ(n, Len(rest)) : K.Yes(Nu.fits(32n, _)); f)))

def uniq.at(ps: L.Parts(), k: Nat, +n: Nat, +q: Lk.Part, c: J.Places(ps, n), +lt: K.Yes(Nat.is_lt(k, Len(ps))), g: {At(ps, k) == Some{q} : Maybe<&2, Lk.Part>}, +ei: {A.Index(q) == Su.U(Nat.add(n, k)) : U32}, +f: K.Yes(Nu.fits(32n, Nat.add(n, Len(ps))))) -> S.Uniq(ps, q):
  match ps k:
    case Nil{} +j:
      Unit{}
    case Con{+p, +rest} 0n:
      (_, b) = c
      (By.bool(U32.is_eq(A.Index(q), A.Index(p)), b2 => L1.When(b2, {p == q : Lk.Part}), K.some.inj(Lk.Part, p, q, g), Unit{}),
        uniq.past(rest, 1n+n, n, q, b, A1.lt.next(n), (%K.add.zero(n) : {A.Index(q) == Su.U(_) : U32}; ei), (%K.add.succ(n, Len(rest)) : K.Yes(Nu.fits(32n, _)); f)))
    case Con{+p, +rest} 1n++j:
      (a, b) = c
      +m = Nat.add(n, 1n+j)
      +e2 = {(%K.add.succ(n, j) : {A.Index(q) == Su.U(_) : U32}; ei) : {A.Index(q) == Su.U(1n+Nat.add(n, j)) : U32}}
      +f2 = {(%K.add.succ(n, Len(rest)) : K.Yes(Nu.fits(32n, _)); f) : K.Yes(Nu.fits(32n, 1n+Nat.add(n, Len(rest))))}
      +le = {K.le.mono(n, 1n+j, Len(rest), K.lt.le(j, Len(rest), lt)) : K.Yes(Nat.is_le(Nat.add(n, 1n+j), Nat.add(n, Len(rest))))}
      (S.when.not(U32.is_eq(A.Index(q), A.Index(p)), {p == q : Lk.Part}, (%Equal.sym(U32, A.Index(q), Su.U(m), ei) : K.No(U32.is_eq(_, A.Index(p))); (%Equal.sym(U32, A.Index(p), Su.U(n), a) : K.No(U32.is_eq(Su.U(m), _));
        Q.eq.sym(Su.U(n), Su.U(m), False{}, ne.nums(n, m, Nu.fits.le(32n, n, Nat.add(n, 1n+Len(rest)), K.le.add(n, 1n+Len(rest)), f), Nu.fits.le(32n, m, Nat.add(n, 1n+Len(rest)), K.le.trans(m, Nat.add(n, Len(rest)), Nat.add(n, 1n+Len(rest)), le, K.le.mono(n, Len(rest), 1n+Len(rest), K.le.succ(Len(rest), Len(rest), K.le.refl(Len(rest))))), f),
          K.lt.ne(n, m, (%Equal.sym(Nat, m, 1n+Nat.add(n, j), K.add.succ(n, j)) : K.Yes(Nat.is_lt(n, _)); K.lt.le.lt(n, 1n+n, 1n+Nat.add(n, j), A1.lt.next(n), K.le.add(n, j))))))))),
        uniq.at(rest, j, 1n+n, q, b, lt, g, e2, f2))

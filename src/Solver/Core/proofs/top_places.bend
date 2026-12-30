import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./top_nums.bend as T
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx
import ../../../Shared/proofs/nums.bend as Nu

# A place of any number
# =====================
#
# An array of 2^d elements reads the number k as its last d bits, which are a place.

def and_none(w: Nat, x: Word(w)) -> {Word.to_nat(w, Word.and(w, x, N.from(w, 0n))) == 0n : Nat}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{b, t}:
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) : {Word.to_nat(1n+p, WCon{_, Word.and(p, t, N.from(p, 0n))}) == 0n : Nat}
      Equal.cong(Nat, Nat, n => Nat.double(n), Word.to_nat(p, Word.and(p, t, N.from(p, 0n))), 0n, and_none(p, t))

def and_low(d: Nat, w: Nat, x: Word(w)) -> Bo.True(Nat.is_lt(Word.to_nat(w, Word.and(w, x, N.from(w, P.Ones(d)))), P.Pow(d))):
  match d w x:
    case 0n +w +x:
      %Equal.sym(Nat, Word.to_nat(w, Word.and(w, x, N.from(w, 0n))), 0n, and_none(w, x)) : Bo.True(Nat.is_lt(_, 1n))
      {==}
    case 1n++p 0n WNil{}:
      P.pow_pos(1n+p)
    case 1n++p 1n++w WCon{+b, +t}:
      %Equal.sym(Word(1n+w), N.from(1n+w, P.Ones(1n+p)), WCon{True{}, N.from(w, P.Ones(p))}, Q.from.bit(True{}, P.Ones(p), w)) : Bo.True(Nat.is_lt(Word.to_nat(1n+w, Word.and(1n+w, WCon{b, t}, _)), P.Pow(1n+p)))
      %Equal.sym(Nat, N.to(1n+w, WCon{Bool.and(b, True{}), Word.and(w, t, N.from(w, P.Ones(p)))}), Q.bit(Bool.and(b, True{}), N.to(w, Word.and(w, t, N.from(w, P.Ones(p))))), Q.to.bit(w, Bool.and(b, True{}), Word.and(w, t, N.from(w, P.Ones(p))))) : Bo.True(Nat.is_lt(_, P.Pow(1n+p)))
      B.bit_lt(Bool.and(b, True{}), Word.to_nat(w, Word.and(w, t, N.from(w, P.Ones(p)))), P.Pow(p), and_low(p, w, t))

def wrap_is(+d: Nat, x: U32) -> {P.Wrap(U.U(P.Pow(d)), x) == U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))}) : U32}:
  %Equal.sym(Nat, P.Pow(d), 1n+P.Ones(d), P.pow_ones(d)) : {P.Wrap(U.U(_), x) == U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))}) : U32}
  %Equal.sym(U32, U32.sub(U.U(1n+P.Ones(d)), 1), U.U(P.Ones(d)), U321.succ.pred(P.Ones(d))) : {U32.and(x, _) == U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))}) : U32}
  %Equal.sym(U32, U.U(P.Ones(d)), U32{N.from(Nu.n32(), P.Ones(d))}, N.u32.from(P.Ones(d))) : {U32.and(x, _) == U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))}) : U32}
  {==}

def cut_low(+d: Nat, x: U32) -> Bo.True(Nat.is_lt(U32.to_nat(U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))})), P.Pow(d))):
  match x:
    case U32{w}:
      and_low(d, Nu.n32(), w)

# the place that the number k is
def Place(d: Nat, k: U32) -> Nat:
  U32.to_nat(P.Wrap(U.U(P.Pow(d)), k))

def place_low(+d: Nat, +x: U32) -> Bo.True(Nat.is_lt(Place(d, x), P.Pow(d))):
  %Equal.sym(U32, P.Wrap(U.U(P.Pow(d)), x), U32.and(x, U32{N.from(Nu.n32(), P.Ones(d))}), wrap_is(d, x)) : Bo.True(Nat.is_lt(U32.to_nat(_), P.Pow(d)))
  cut_low(d, x)

def place_wrap(+d: Nat, +x: U32) -> {P.Wrap(U.U(P.Pow(d)), U.U(Place(d, x))) == P.Wrap(U.U(P.Pow(d)), x) : U32}:
  Equal.trans(U32, P.Wrap(U.U(P.Pow(d)), U.U(Place(d, x))), U.U(Place(d, x)), P.Wrap(U.U(P.Pow(d)), x),
    P.wrap_u(d, Place(d, x), place_low(d, x)), T.u_nat(P.Wrap(U.U(P.Pow(d)), x)))

def at_place(-T: Data, +d: Nat, +a: Lf.Leaf<T>, +x: U32, f: P.Full(T, d, a)) -> {P.At(T, a, U.U(Place(d, x))) == P.At(T, a, x) : T}:
  +n = P.Size(T, a)
  %Equal.sym(U32, n, U.U(P.Pow(d)), P.full_size(T, d, a, f)) : {Ar.Look(T, a, _, P.Wrap(_, U.U(Place(d, x))), P.First(_, P.Wrap(_, U.U(Place(d, x))))) == Ar.Look(T, a, _, P.Wrap(_, x), P.First(_, P.Wrap(_, x))) : T}
  %Equal.sym(U32, P.Wrap(U.U(P.Pow(d)), U.U(Place(d, x))), P.Wrap(U.U(P.Pow(d)), x), place_wrap(d, x)) : {Ar.Look(T, a, U.U(P.Pow(d)), _, P.First(U.U(P.Pow(d)), _)) == Ar.Look(T, a, U.U(P.Pow(d)), P.Wrap(U.U(P.Pow(d)), x), P.First(U.U(P.Pow(d)), P.Wrap(U.U(P.Pow(d)), x))) : T}
  {==}

# Defs
# ----

# the def of the number k, which may be any
type AnyDef<-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -x: S.Def> is Data:
  AnyDef{k: U32, o: St.DefOk<N, ds, w, k, x>}

def defs_go(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -defs: Lf.Leaf<S.Def>, r: Nat, -p: Nat, o: St.DefsOk(N, ds, w, defs, Nat.add(r, 1n+p))) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  match r:
    case 0n:
      Ar.Both{l, _} = o
      l
    case 1n+q:
      Ar.Both{_, t} = o
      defs_go(N, ds, w, defs, q, p, t)

def defs_at(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -defs: Lf.Leaf<S.Def>, +n: Nat, +p: Nat, h: Bo.True(Nat.is_lt(p, n)), o: St.DefsOk(N, ds, w, defs, n)) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  defs_go(N, ds, w, defs, Nat.sub(n, 1n+p), p,
    (%(Equal.sym(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), n, Equal.trans(Nat, Nat.add(Nat.sub(n, 1n+p), 1n+p), Nat.add(1n+p, Nat.sub(n, 1n+p)), n, K.add.comm(Nat.sub(n, 1n+p), 1n+p), K.le.sub(1n+p, n, K.lt.le(p, n, h)))) : {n == Nat.add(Nat.sub(n, 1n+p), 1n+p) : Nat}) : St.DefsOk(N, ds, w, defs, _);
     o))

def defs_any(-N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, +defs: Lf.Leaf<S.Def>, +d: Nat, +k: U32, f: P.Full(S.Def, d, defs), o: St.DefsOk(N, ds, w, defs, P.Pow(d))) -> AnyDef<N, ds, w, P.At(S.Def, defs, k)>:
  %at_place(S.Def, d, defs, k, f) : AnyDef<N, ds, w, _>
  AnyDef{U.U(Place(d, k)), defs_at(N, ds, w, defs, P.Pow(d), Place(d, k), place_low(d, k), o)}

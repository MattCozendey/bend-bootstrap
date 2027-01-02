import Base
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
import ../../../Shared/proofs/u32.bend as U321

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

def and_low(d: Nat, w: Nat, x: Word(w)) -> K.Yes(Nat.is_lt(Word.to_nat(w, Word.and(w, x, N.from(w, P.Ones(d)))), P.Pow(d))):
  match d w x:
    case 0n +w +x:
      %Equal.sym(Nat, Word.to_nat(w, Word.and(w, x, N.from(w, 0n))), 0n, and_none(w, x)) : K.Yes(Nat.is_lt(_, 1n))
      {==}
    case 1n++p 0n WNil{}:
      P.pow_pos(1n+p)
    case 1n++p 1n++w WCon{+b, +t}:
      +t1 = N.from(w, P.Ones(p))
      %Equal.sym(Word(1n+w), N.from(1n+w, P.Ones(1n+p)), WCon{True{}, t1}, Q.from.bit(True{}, P.Ones(p), w)) : K.Yes(Nat.is_lt(Word.to_nat(1n+w, Word.and(1n+w, x, _)), P.Pow(1n+p)))
      %Equal.sym(Nat, N.to(1n+w, WCon{Bool.and(b, True{}), Word.and(w, t, t1)}), Q.bit(Bool.and(b, True{}), N.to(w, Word.and(w, t, t1))), Q.to.bit(w, Bool.and(b, True{}), Word.and(w, t, t1))) : K.Yes(Nat.is_lt(_, P.Pow(1n+p)))
      B.bit_lt(Bool.and(b, True{}), Word.to_nat(w, Word.and(w, t, t1)), P.Pow(p), and_low(p, w, t))

# the place that the number k is
def Place(d: Nat, k: U32) -> Nat:
  U32.to_nat(P.Wrap(U.U(P.Pow(d)), k))

def place_low(+d: Nat, +x: U32) -> K.Yes(Nat.is_lt(Place(d, x), P.Pow(d))):
  -t2 = N.from(32n, P.Ones(d))
  -t1 = U32.and(x, U32{t2})
  %Equal.sym(U32, P.Wrap(U.U(P.Pow(d)), x), t1, (%Equal.sym(Nat, P.Pow(d), 1n+P.Ones(d), P.pow_ones(d)) : {P.Wrap(U.U(_), x) == t1 : U32}; %Equal.sym(U32, U32.sub(U.U(1n+P.Ones(d)), 1), U.U(P.Ones(d)), U321.succ.pred(P.Ones(d))) : {U32.and(x, _) == t1 : U32}; %Equal.sym(U32, U.U(P.Ones(d)), U32{t2}, N.u32.from(P.Ones(d))) : {U32.and(x, _) == t1 : U32}; {==})) : K.Yes(Nat.is_lt(U32.to_nat(_), P.Pow(d)))
  {\{U32: w => and_low(d, 32n, w); \{}} : @x2: U32 -> K.Yes(Nat.is_lt(U32.to_nat(U32.and(x2, U32{t2})), P.Pow(d)))}(x)

# Defs
# ----

# the def of the number k, which may be any
type AnyDef<-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -x: S.Def> is Data:
  AnyDef{k: U32, o: St.DefOk<N, ds, w, k, x>}

def defs_go(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, r: Nat, -p: Nat, o: St.DefsOk(N, ds, w, defs, Nat.add(r, 1n+p))) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  match r:
    case 0n:
      Ar.Both{l, _} = o
      l
    case 1n+q:
      Ar.Both{_, t} = o
      defs_go(N, ds, w, defs, q, p, t)

def defs_at(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -defs: Ar.Tree<S.Def>, +n: Nat, +p: Nat, h: K.Yes(Nat.is_lt(p, n)), o: St.DefsOk(N, ds, w, defs, n)) -> St.DefOk<N, ds, w, U.U(p), P.At(S.Def, defs, U.U(p))>:
  -t1 = Nat.add(Nat.sub(n, 1n+p), 1n+p)
  defs_go(N, ds, w, defs, Nat.sub(n, 1n+p), p,
    (%(Equal.sym(Nat, t1, n, (%K.le.sub(1n+p, n, K.lt.le(p, n, h)) : {t1 == _ : Nat}; K.add.comm(Nat.sub(n, 1n+p), 1n+p))) : {n == t1 : Nat}) : St.DefsOk(N, ds, w, defs, _);
     o))

def defs_any(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, +defs: Ar.Tree<S.Def>, +d: Nat, +k: U32, f: P.Full(S.Def, d, defs), o: St.DefsOk(N, ds, w, defs, P.Pow(d))) -> AnyDef<N, ds, w, P.At(S.Def, defs, k)>:
  +t2 = P.Wrap(U.U(P.Pow(d)), k)
  +t1 = U.U(Place(d, k))
  %{(+n = P.Size(S.Def, defs); %Equal.sym(U32, n, U.U(P.Pow(d)), P.full_size(S.Def, d, defs, f)) : {Ar.Look(S.Def, defs, _, P.Wrap(_, t1), P.First(_, P.Wrap(_, t1))) == Ar.Look(S.Def, defs, _, P.Wrap(_, k), P.First(_, P.Wrap(_, k))) : S.Def}; %Equal.sym(U32, P.Wrap(U.U(P.Pow(d)), t1), t2, (%U321.back(t2) : {P.Wrap(U.U(P.Pow(d)), t1) == _ : U32}; P.wrap_u(d, Place(d, k), place_low(d, k)))) : {Ar.Look(S.Def, defs, U.U(P.Pow(d)), _, P.First(U.U(P.Pow(d)), _)) == Ar.Look(S.Def, defs, U.U(P.Pow(d)), t2, P.First(U.U(P.Pow(d)), t2)) : S.Def}; {==}) : {P.At(S.Def, defs, t1) == P.At(S.Def, defs, k) : S.Def}} : AnyDef<N, ds, w, _>
  AnyDef{t1, defs_at(N, ds, w, defs, P.Pow(d), Place(d, k), place_low(d, k), o)}

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./store_keep.bend as Kp
import ./top_nums.bend as T
import ./top_data.bend as Da
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_keep.bend as Rk
import ./top_over.bend as Ov
import ../../../Compiler/Prims/proofs/kit.bend as Pk
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# A number for a name of the reader
# =================================

# Names with one more
# -------------------

def len_app(M: Mg.Names, -k: Mg.Name) -> {Sd.Names.len(Rk.Named(M, k)) == 1n+Sd.Names.len(M) : Nat}:
  match M:
    case Nil{}:
      {==}
    case Con{_, t}:
      %len_app(t, k) : {1n+Sd.Names.len(Rk.Named(t, k)) == 1n+_ : Nat}
      {==}

def go_app(M: Mg.Names, -k: Mg.Name, i: Nat, h: K.Yes(Nat.is_lt(i, Sd.Names.len(M)))) -> {Mg.Names.go(Rk.Named(M, k), i) == Mg.Names.go(M, i) : Mg.Name}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Names.go(Rk.Named(M, k), i) == Mg.Names.go(M, i) : Mg.Name}, i, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+j:
      go_app(t, k, j, h)

def go_last(M: Mg.Names, -k: Mg.Name) -> {Mg.Names.go(Rk.Named(M, k), Sd.Names.len(M)) == k : Mg.Name}:
  match M:
    case Nil{}:
      {==}
    case Con{_, t}:
      go_last(t, k)

def get_app(+M: Mg.Names, -k: Mg.Name, +x: U32, h: K.Yes(Mg.Names.has(M, x))) -> {Mg.Names.get(Rk.Named(M, k), x) == Mg.Names.get(M, x) : Mg.Name}:
  go_app(M, k, U32.to_nat(x), K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), Sd.Names.len(M)), h))

def num_up(+M: Mg.Names, -k0: Mg.Name, -k: Mg.Name, +x: U32, r: Rn.Num<M, k, x>) -> Rn.Num<Rk.Named(M, k0), k, x>:
  match r:
    case Rn.Num.none{_}:
      r
    case Rn.Num.some{+h, e}:
      Rn.Num.some{(%Equal.sym(Nat, Sd.Names.len(Rk.Named(M, k0)), 1n+Sd.Names.len(M), len_app(M, k0)) : K.Yes(Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _))); %Equal.sym(Bool, Bool.not(U32.is_zero(x)), True{}, K.and.l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), Sd.Names.len(M)), h)) : K.Yes(Bool.and(_, Nat.is_lt(U32.to_nat(x), 1n+Sd.Names.len(M)))); K.lt.succ(U32.to_nat(x), Sd.Names.len(M), K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), Sd.Names.len(M)), h))), (%e : {Mg.Names.get(Rk.Named(M, k0), x) == _ : Mg.Name}; get_app(M, k0, x, h))}

def zero_u(+n: Nat, fm: K.Yes(N.fits(32n, n)), h: K.No(Nat.is_eq(n, 0n))) -> K.No(U32.is_zero(U.U(n))):
  %Equal.sym(Bool, U32.is_eq(U.U(n), 0), Nat.is_eq(U32.to_nat(U.U(n)), 0n), Na.eq.to(U.U(n), 0)) : K.No(_)
  %Equal.sym(Nat, U32.to_nat(U.U(n)), n, T.nat_u(n, fm)) : K.No(Nat.is_eq(_, 0n))
  h

# the last number
def last_has(+M: Mg.Names, -k: Mg.Name, +fm: K.Yes(N.fits(32n, Sd.Names.len(M))), m1: K.No(Nat.is_eq(Sd.Names.len(M), 0n))) -> K.Yes(Mg.Names.has(Rk.Named(M, k), U.U(Sd.Names.len(M)))):
  -t1 = U.U(Sd.Names.len(M))
  %Equal.sym(Nat, Sd.Names.len(Rk.Named(M, k)), 1n+Sd.Names.len(M), len_app(M, k)) : K.Yes(Bool.and(Bool.not(U32.is_zero(t1)), Nat.is_lt(U32.to_nat(t1), _)))
  %Equal.sym(Nat, U32.to_nat(t1), Sd.Names.len(M), T.nat_u(Sd.Names.len(M), fm)) : K.Yes(Bool.and(Bool.not(U32.is_zero(t1)), Nat.is_lt(_, 1n+Sd.Names.len(M))))
  %Equal.sym(Bool, U32.is_zero(t1), False{}, zero_u(Sd.Names.len(M), fm, m1)) : K.Yes(Bool.and(Bool.not(_), Nat.is_lt(Sd.Names.len(M), 1n+Sd.Names.len(M))))
  A1.lt.next(Sd.Names.len(M))

def last_get(+M: Mg.Names, -k: Mg.Name, +fm: K.Yes(N.fits(32n, Sd.Names.len(M)))) -> {Mg.Names.get(Rk.Named(M, k), U.U(Sd.Names.len(M))) == k : Mg.Name}:
  %Equal.sym(Nat, U32.to_nat(U.U(Sd.Names.len(M))), Sd.Names.len(M), T.nat_u(Sd.Names.len(M), fm)) : {Mg.Names.go(Rk.Named(M, k), _) == k : Mg.Name}
  go_last(M, k)

def sub_tail(-h: Se.Lt, -t: Se.Lts, -l: Se.Lts, s: Se.Sub<Con{h, t}, l>) -> Se.Sub<t, l>:
  match s:
    case Se.Sub.same{e}:
      Se.Sub.more{h, t, Se.Sub.same{{==}}, e}
    case Se.Sub.more{h2, r, s, e}:
      Se.Sub.more{h2, r, sub_tail(h, t, r, s), e}

def at_low(+v: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(v, rows), fl: K.Yes(N.fits(32n, Se.Len(v))), -i: U32, -k: Mg.Name, a: Rn.At<v, i, k>) -> K.Yes(Nat.is_lt(U32.to_nat(i), Se.Len(v))):
  match a:
    case Rn.At{b, p, n, in}:
      {\{Se.Row.Is: _ => _ => _ => sm => sm; \{}} : @r2: Se.Row.Is<v, rows, Se.Lt{i, b, p, n, k}> -> K.Yes(Nat.is_lt(U32.to_nat(Se.Place(Se.Lt{i, b, p, n, k})), Se.Len(v)))}(Se.row_is(v, rows, Se.Lt{i, b, p, n, k}, ok, in, fl))

def dense_up(t: Se.Lts, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +fl: K.Yes(N.fits(32n, Se.Len(v))), +M: Mg.Names, +dense: Ar.Tree<U32>, +d: Nat, +fd: P.Full(U32, d, dense), +fp: K.Yes(N.fits(32n, P.Pow(d))), +ls: K.Yes(Nat.is_le(Se.Len(v), P.Pow(d))),
  +i: U32, +k0: Mg.Name, +a: Rn.At<v, i, k0>, +fm: K.Yes(N.fits(32n, Sd.Names.len(M))), +m1: K.No(Nat.is_eq(Sd.Names.len(M), 0n)), +s: Se.Sub<t, v>, r: Rn.Dense(t, dense, M)) ->
  Rn.Dense(t, P.With(U32, dense, i, U.U(Sd.Names.len(M))), Rk.Named(M, k0)):
  match t:
    case Nil{}:
      r
    case Con{Se.Lt{+j, +b, +p, +n, +k}, +t}:
      Ar.Both{x, y} = r
      -t4 = Rk.Named(M, k0)
      +t3 = U.U(U32.to_nat(j))
      -t2 = U.U(Sd.Names.len(M))
      -t1 = P.With(U32, dense, U.U(U32.to_nat(i)), t2)
      +aj : Rn.At<v, j, k> = Rn.At{b, p, n, Se.in_sub(Con{Se.Lt{j, b, p, n, k}, t}, v, Se.Lt{j, b, p, n, k}, s, Se.In.here{t, {==}})}
      Ar.Both{
        (%U3.back(j) : Rn.Num<t4, k, P.At(U32, P.With(U32, dense, i, t2), _)>; %U3.back(i) : Rn.Num<t4, k, P.At(U32, P.With(U32, dense, _, t2), t3)>; By.bool.of(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), z => Rn.Num<t4, k, P.At(U32, t1, t3)>, +e => (+t5 = K.eq.nat(U32.to_nat(i), U32.to_nat(j), e); (%t5 : Rn.Num<t4, k, P.At(U32, t1, U.U(_))>; %Equal.sym(U32, P.At(U32, t1, U.U(U32.to_nat(i))), t2, P.with_same(U32, dense, U.U(U32.to_nat(i)), t2)) : Rn.Num<t4, k, _>; Rn.Num.some{last_has(M, k0, fm, m1), (%Rl.name_at(v, rows, ok, fl, j, k0, k, (%T.to_inj(i, j, t5) : Rn.At<v, _, k0>; a), aj) : {Mg.Names.get(t4, t2) == _ : Mg.Name}; last_get(M, k0, fm))})), e => (%Equal.sym(U32, P.At(U32, t1, t3), P.At(U32, dense, t3), P.with_other(U32, d, dense, U32.to_nat(i), U32.to_nat(j), t2, fd, fp, K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, i, k0, a), ls), K.lt.le.lt(U32.to_nat(j), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, j, k, aj), ls), e)) : Rn.Num<t4, k, _>; num_up(M, k0, k, P.At(U32, dense, t3), (%Equal.sym(U32, t3, j, U3.back(j)) : Rn.Num<M, k, P.At(U32, dense, _)>; x))))),
        dense_up(t, v, rows, ok, fl, M, dense, d, fd, fp, ls, i, k0, a, fm, m1, sub_tail(Se.Lt{j, b, p, n, k}, t, v, s), y)}

def cov_write(L: Mg.Names, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +fl: K.Yes(N.fits(32n, Se.Len(v))), +dense: Ar.Tree<U32>, +d: Nat, +fd: P.Full(U32, d, dense), +fp: K.Yes(N.fits(32n, P.Pow(d))), +ls: K.Yes(Nat.is_le(Se.Len(v), P.Pow(d))),
  +i: U32, +x: U32, +nx: K.No(U32.is_zero(x)), -k0: Mg.Name, +a: Rn.At<v, i, k0>, r: Rn.Covered(L, v, dense)) -> Rn.Covered(List.append(&2, Mg.Name, L, [k0]), v, P.With(U32, dense, i, x)):
  match L:
    case Nil{}:
      Ar.Both{{\{Rn.At: b2 => p2 => n2 => in2 => Rn.Cov{i, b2, p2, n2, in2, (%Equal.sym(U32, P.At(U32, P.With(U32, dense, i, x), i), x, P.with_same(U32, dense, i, x)) : K.No(U32.is_zero(_)); nx)}; \{}} : @a2: Rn.At<v, i, k0> -> Rn.Cov<k0, v, P.With(U32, dense, i, x)>}(a), r}
    case Con{+k, t}:
      Ar.Both{Rn.Cov{+j, +b, +p, +n, +in, nz}, y} = r
      -t2 = U.U(U32.to_nat(j))
      -t1 = P.With(U32, dense, U.U(U32.to_nat(i)), x)
      Ar.Both{
        Rn.Cov{j, b, p, n, in,
          (%U3.back(j) : K.No(U32.is_zero(P.At(U32, P.With(U32, dense, i, x), _))); %U3.back(i) : K.No(U32.is_zero(P.At(U32, P.With(U32, dense, _, x), t2))); By.bool.of(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), z => K.No(U32.is_zero(P.At(U32, t1, t2))), +e => (%K.eq.nat(U32.to_nat(i), U32.to_nat(j), e) : K.No(U32.is_zero(P.At(U32, t1, U.U(_)))); %Equal.sym(U32, P.At(U32, t1, U.U(U32.to_nat(i))), x, P.with_same(U32, dense, U.U(U32.to_nat(i)), x)) : K.No(U32.is_zero(_)); nx), e => (%Equal.sym(U32, P.At(U32, t1, t2), P.At(U32, dense, t2), P.with_other(U32, d, dense, U32.to_nat(i), U32.to_nat(j), x, fd, fp, K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, i, k0, a), ls), K.lt.le.lt(U32.to_nat(j), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, j, k, Rn.At{b, p, n, in}), ls), e)) : K.No(U32.is_zero(_)); (%Equal.sym(U32, t2, j, U3.back(j)) : K.No(U32.is_zero(P.At(U32, dense, _))); nz))))},
        cov_write(t, v, rows, ok, fl, dense, d, fd, fp, ls, i, x, nx, k0, a, y)}

def blank_write(n: Nat, +d: Nat, +hn: K.Yes(Nat.is_le(n, P.Pow(d))), +dense: Ar.Tree<U32>, +fd: P.Full(U32, d, dense), +fp: K.Yes(N.fits(32n, P.Pow(d))), +i: Nat, +hi: K.Yes(Nat.is_lt(i, P.Pow(d))), +c: Nat, +ic: K.Yes(Nat.is_lt(i, c)), +x: U32,
  r: Rn.Blank(n, dense, c)) -> Rn.Blank(n, P.With(U32, dense, U.U(i), x), c):
  match n:
    case 0n:
      r
    case 1n++p:
      Ar.Both{x0, y} = r
      -t1 = P.At(U32, P.With(U32, dense, U.U(i), x), U.U(p))
      +hp = K.le.lt(p, P.Pow(d), hn)
      Ar.Both{By.bool.of(Nat.is_eq(i, p), z => K.Yes(Bool.or(Nat.is_lt(p, c), U32.is_zero(t1))), +e => (%K.eq.nat(i, p, e) : K.Yes(Bool.or(Nat.is_lt(_, c), U32.is_zero(t1))); %Equal.sym(Bool, Nat.is_lt(i, c), True{}, ic) : K.Yes(Bool.or(_, U32.is_zero(t1))); {==}), e => (%Equal.sym(U32, t1, P.At(U32, dense, U.U(p)), P.with_other(U32, d, dense, i, p, x, fd, fp, hi, hp, e)) : K.Yes(Bool.or(Nat.is_lt(p, c), U32.is_zero(_))); x0)), blank_write(p, d, K.lt.weak(p, P.Pow(d), hp), dense, fd, fp, i, hi, c, ic, x, y)}

def not_there(L: Mg.Names, +k: Mg.Name, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +dense: Ar.Tree<U32>, -i: U32, +a: Rn.At<v, i, k>, +z: K.Yes(U32.is_zero(P.At(U32, dense, i))), c: Rn.Covered(L, v, dense)) -> K.No(Th.Names.has(L, k)):
  match L:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      Ar.Both{x, y} = c
      By.bool(Sd.Name.is_eq(j, k), z2 => @f: (@h: K.Yes(z2) -> {j == k : Mg.Name}) -> K.No(Te.or.of2(z2, t, k)), f => Empty.absurd(K.No(True{}), {\{Rn.Cov: j2 => b => p => n => in => nz => K.no.both(Empty, U32.is_zero(P.At(U32, dense, i)), z, (%Rn.name_one(k, v, rows, ok, j2, i, Rn.At{b, p, n, in}, a) : K.No(U32.is_zero(P.At(U32, dense, _))); nz)); \{}} : @c2: Rn.Cov<k, v, dense> -> Empty}((%f({==}) : Rn.Cov<_, v, dense>; x))), f => not_there(t, k, v, rows, ok, dense, i, a, z, y))(h => Pk.name.eq(j, k, h))

# The tables with a number more
# -----------------------------

# what the reader has after it looked for the number of the name k
type Dense<-l: Se.Lts, -M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Dense.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Dense.old{n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, tb: Rn.Tb<n, l, M, e>, h: K.Yes(Mg.Names.has(M, x)), g: {Mg.Names.get(M, x) == k : Mg.Name}}
  Dense.new{n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, tb: Rn.Tb<n, l, Rk.Named(M, k), e>, h: K.Yes(Mg.Names.has(Rk.Named(M, k), x)), g: {Mg.Names.get(Rk.Named(M, k), x) == k : Mg.Name},
    no: K.No(Th.Names.has(Rk.Rest(M), k)), lt: K.Yes(Nat.is_lt(Sd.Names.len(M), P.Pow(e)))}

# The number of a name
# --------------------

def NumOf(-M: Mg.Names, -dense: Ar.Tree<U32>, e: Se.Lt) -> Data:
  match e:
    case Se.Lt{i, _, _, _, k}:
      Rn.Num<M, k, P.At(U32, dense, i)>

def dense_at(l: Se.Lts, -M: Mg.Names, -dense: Ar.Tree<U32>, -e: Se.Lt, p: Se.In<l, e>, r: Rn.Dense(l, dense, M)) -> NumOf(M, dense, e):
  match l:
    case Nil{}:
      Se.in_nil(e, NumOf(M, dense, e), p)
    case Con{Se.Lt{+i, +b, +q, +n, +k}, +t}:
      -t1: Se.Lt = Se.Lt{i, b, q, n, k}
      {\{Se.Was.now: eq => \{Ar.Both: x => _ => (%Equal.sym(Se.Lt, e, t1, eq) : NumOf(M, dense, _); x); \{}}; \{Se.Was.old: p2 => \{Ar.Both: _ => y2 => dense_at(t, M, dense, e, p2, y2); \{}}; \{}}} : @w2: Se.Was<t1, t, e> -> @r2: Ar.Both<NumOf(M, dense, t1), Rn.Dense(t, dense, M)> -> NumOf(M, dense, e)}(Se.was(t1, t, e, p), r)

def number_old(-l: Se.Lts, +n: Da.NM, -M: Mg.Names, -e: Nat, -k: Mg.Name, +x: U32, nz: K.No(U32.is_zero(x)), tb: Rn.Tb<n, l, M, e>, r: Rn.Num<M, k, x>) -> Dense<l, M, e, k, R.Named{Da.na(n), x}>:
  match r:
    case Rn.Num.none{e0}:
      K.no.both(Dense<l, M, e, k, R.Named{Da.na(n), x}>, U32.is_zero(x), (%Equal.sym(U32, x, 0, e0) : K.Yes(U32.is_zero(_)); {==}), nz)
    case Rn.Num.some{h, g}:
      Dense.old{n, x, {==}, tb, h, g}

def number_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +i: U32, +k: Mg.Name, +a: Rn.At<l, i, k>, t: Rn.Tb<n, l, M, e>) -> Dense<l, M, e, k, R.Name.dense(Da.na(n), i)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, +he, +fr, +fh, +fd, +ok, +lk, +hv, +de, +cv, +bl, +ls, +l1, +m1, +ms}:
      +t7 = Kp.pow_fits(d, hd)
      -t6 = Rk.Named(M, k)
      -t5 = Ar.arr(U32, heads)
      -t4 = Ar.arr(R.Letter, rows)
      -t3 = Ar.arr(U32, dense)
      +t2 = U.U(Se.Len(v))
      +t1 = U.U(Sd.Names.len(M))
      %Equal.sym(Da.NM, n, Rl.NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Dense<l, M, e, k, R.Name.dense(Da.na(_), i)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, t3, i), (t3, P.At(U32, dense, i)), P.get_is(U32, dense, i)) :
        Dense<l, M, e, k, R.Name.numbered(_, i, t4, t5, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), t1, U.U(P.Pow(e)))>
      +a2 = {(%Equal.sym(Se.Lts, v, l, el) : Rn.At<_, i, k>; a) : Rn.At<v, i, k>}
      By.bool.of(U32.is_zero(P.At(U32, dense, i)), z => Dense<l, M, e, k, R.Name.number(Bool.pick(Nat, z, Bool.pick(Nat, U32.is_lt(t1, U.U(P.Pow(e))), 1n, 2n), 0n), t3, i, P.At(U32, dense, i), t4, t5, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), t1, U.U(P.Pow(e)))>, ez => {\{False: ez2 => Dense.no{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, 0, dense, t1, U.U(P.Pow(e))}, {==}, {==}}; \{True: ez2 => (+hc2 = Rl.lt_back(Sd.Names.len(M), e, he, ms, ez2); +fm2 = N.fits.le(32n, Sd.Names.len(M), P.Pow(e), ms, Kp.pow_fits(e, he)); %Equal.sym(Array<U32>, Array.set(U32, t3, i, t1), Ar.arr(U32, P.With(U32, dense, i, t1)), P.set_is(U32, dense, i, t1)) : Dense<l, M, e, k, R.Named{R.Names{t4, t5, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), _, U32.inc(t1), U.U(P.Pow(e))}, t1}>; Dense.new{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), P.With(U32, dense, i, t1), U32.inc(t1), U.U(P.Pow(e))}, t1, {==}, (%el : Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), P.With(U32, dense, i, t1), U32.inc(t1), U.U(P.Pow(e))}, _, t6, e>; (+fl = N.fits.le(32n, Se.Len(v), P.Pow(d), ls, t7); +fm = N.fits.le(32n, Sd.Names.len(M), P.Pow(e), K.lt.weak(Sd.Names.len(M), P.Pow(e), hc2), Kp.pow_fits(e, he)); +il = at_low(v, rows, ok, fl, i, k, a2); Rn.Tb{rows, heads, P.With(U32, dense, i, t1), d, v, {==}, (%Equal.sym(Nat, Sd.Names.len(t6), 1n+Sd.Names.len(M), len_app(M, k)) : {Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), P.With(U32, dense, i, t1), U32.inc(t1), U.U(P.Pow(e))} == Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), P.With(U32, dense, i, t1), U.U(_), U.U(P.Pow(e))} : Da.NM}; {==}), hd, he, fr, fh, P.with_full(U32, d, dense, i, t1, fd), ok, lk, hv, dense_up(v, v, rows, ok, fl, M, dense, d, fd, t7, ls, i, k, a2, fm, m1, Se.Sub.same{{==}}, de), (%Equal.sym(Mg.Names, Rn.Rest(t6), List.append(&2, Mg.Name, Rn.Rest(M), [k]), {\{Nil: m12 => K.ff({Rn.Rest(Rk.Named(Nil{}, k)) == List.append(&2, Mg.Name, Rn.Rest(Nil{}), [k]) : Mg.Names}, Equal.sym(Bool, True{}, False{}, m12)); \{Con: _ => _ => m12 => {==}; \{}}} : @M22: Mg.Names -> @m12: K.No(Nat.is_eq(Sd.Names.len(M22), 0n)) -> {Rn.Rest(Rk.Named(M22, k)) == List.append(&2, Mg.Name, Rn.Rest(M22), [k]) : Mg.Names}}(M, m1)) : Rn.Covered(_, v, P.With(U32, dense, i, t1)); cov_write(Rn.Rest(M), v, rows, ok, fl, dense, d, fd, t7, ls, i, t1, zero_u(Sd.Names.len(M), fm, m1), k, a2, cv)), (%U3.back(i) : Rn.Blank(P.Pow(d), P.With(U32, dense, _, t1), Se.Len(v)); blank_write(P.Pow(d), d, K.le.refl(P.Pow(d)), dense, fd, t7, U32.to_nat(i), K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), il, ls), Se.Len(v), il, t1, bl)), ls, l1, (%Equal.sym(Nat, Sd.Names.len(t6), 1n+Sd.Names.len(M), len_app(M, k)) : K.No(Nat.is_eq(_, 0n)); {==}), (%Equal.sym(Nat, Sd.Names.len(t6), 1n+Sd.Names.len(M), len_app(M, k)) : K.Yes(Nat.is_le(_, P.Pow(e))); K.lt.le(Sd.Names.len(M), P.Pow(e), hc2))})), last_has(M, k, fm2, m1), last_get(M, k, fm2), (%Equal.sym(Mg.Names, Rk.Rest(M), Rn.Rest(M), {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @M2: Mg.Names -> {Rk.Rest(M2) == Rn.Rest(M2) : Mg.Names}}(M)) : K.No(Th.Names.has(_, k)); not_there(Rn.Rest(M), k, v, rows, ok, dense, i, a2, ez, cv)), hc2}); \{}}} : @z2: Bool -> @ez2: {U32.is_lt(t1, U.U(P.Pow(e))) == z2 : Bool} -> Dense<l, M, e, k, R.Name.number(Bool.pick(Nat, z2, 1n, 2n), t3, i, P.At(U32, dense, i), t4, t5, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), t1, U.U(P.Pow(e)))>}(U32.is_lt(t1, U.U(P.Pow(e))), {==}), ez => number_old(l, Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), t2, U.U(P.Pow(d)), dense, t1, U.U(P.Pow(e))}, M, e, k, P.At(U32, dense, i), ez, (%en : Rn.Tb<_, l, M, e>; tb), {\{Rn.At: b => p => n2 => in => dense_at(v, M, dense, Se.Lt{i, b, p, n2, k}, in, de); \{}} : @a3: Rn.At<v, i, k> -> Rn.Num<M, k, P.At(U32, dense, i)>}(a2)))

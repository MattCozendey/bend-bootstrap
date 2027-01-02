import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store_bits.bend as B
import ./rows_bits.bend as Rb
import ./store_rows.bend as R
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/logic.bend as Log

# The rows that stay
# ==================
#
# A check ends and its rows are gone: what stays is the rows of the book and of its arena, St.Base. A number with no
# bit 31 has its row there, and so do its parts

# Bits
# ----

def new_or(+x: U32, +y: U32) -> {Mg.Ref.is_new(U32.or(x, y)) == Mg.or.is_new(x, y) : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), B.Top(U32.or(x, y)), B.is_top(U32.or(x, y))) : {_ == Mg.or.is_new(x, y) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(x), B.Top(x), B.is_top(x)) : {B.Top(U32.or(x, y)) == Bool.or(_, Mg.Ref.is_new(y)) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(y), B.Top(y), B.is_top(y)) : {B.Top(U32.or(x, y)) == Bool.or(B.Top(x), _) : Bool}
  B.top_or(x, y)
# the parts of a row that stays
type Old<-a: U32, -b: U32, -c: U32, -n: U32> is Data:
  Old{
    na: K.No(Mg.Ref.is_new(a)), nb: K.No(Mg.Ref.is_new(b)), nc: K.No(Mg.Ref.is_new(c)),
    nn: K.No(Mg.Ref.is_new(n))}

def Old.na(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> K.No(Mg.Ref.is_new(a)):
  match o:
    case Old{x, _, _, _}:
      x

def Old.nb(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> K.No(Mg.Ref.is_new(b)):
  match o:
    case Old{_, x, _, _}:
      x

def Old.nc(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> K.No(Mg.Ref.is_new(c)):
  match o:
    case Old{_, _, x, _}:
      x
def Old.parts(f: Nat, -a: U32, -b: U32, -c: U32, -n: U32, +o: Old<a, b, c, n>) -> Mg.Each(x => K.No(Mg.Ref.is_new(x)), Mg.Parts(f, a, b, c)):
  match f:
    case 0n:
      Unit{}
    case 1n:
      Ar.Both{Old.na(a, b, c, n, o), Unit{}}
    case 2n:
      Ar.Both{Old.nb(a, b, c, n, o), Unit{}}
    case 3n:
      Ar.Both{Old.na(a, b, c, n, o), Ar.Both{Old.nb(a, b, c, n, o), Unit{}}}
    case 4n:
      Ar.Both{Old.nb(a, b, c, n, o), Ar.Both{Old.nc(a, b, c, n, o), Unit{}}}
    case 5n:
      Ar.Both{Old.na(a, b, c, n, o), Ar.Both{Old.nb(a, b, c, n, o), Ar.Both{Old.nc(a, b, c, n, o), Unit{}}}}
    case 6n+_:
      Unit{}

def stays_old(+i: U32, +a: U32, +b: U32, +c: U32, +n: U32, h: K.Yes(St.Stays(i, a, b, c, n)), ni: K.No(Mg.Ref.is_new(i))) -> Old<a, b, c, n>:
  -t3 = Mg.is_new.of2(b, c, n)
  +t2 = Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n))))
  -t1 = Mg.Ref.is_new(U32.or(c, n))
  +h1 : K.No(Bool.or(Mg.Ref.is_new(a), t3)) = (%new_or(a, U32.or(b, U32.or(c, n))) : K.No(_); K.not.t(t2, (%ni : K.Yes(Bool.or(_, Bool.not(t2))); h)))
  +h2 : K.No(Bool.or(Mg.Ref.is_new(b), t1)) = (%new_or(b, U32.or(c, n)) : K.No(_); K.or.r(Mg.Ref.is_new(a), t3, h1))
  +h3 : K.No(Mg.or.is_new(c, n)) = (%new_or(c, n) : K.No(_); K.or.r(Mg.Ref.is_new(b), t1, h2))
  Old{ K.or.l(Mg.Ref.is_new(a), t3, h1), K.or.l(Mg.Ref.is_new(b), t1, h2), K.or.l(Mg.Ref.is_new(c), Mg.Ref.is_new(n), h3), K.or.r(Mg.Ref.is_new(c), Mg.Ref.is_new(n), h3)}

def idx_old(+t: U32, h: K.No(Mg.Ref.is_new(t))) -> K.No(Mg.Ref.is_new(Mg.Idx(t))):
  %h : {Mg.Ref.is_new(Mg.Idx(t)) == _ : Bool}
  %Equal.sym(U32, U32.and(Mg.Idx(t), 2147483648), U32.and(t, U32.and(2164260863, 2147483648)), Log.u32.and.assoc(t, 2164260863, 2147483648)) : {Bool.not(U32.is_zero(_)) == Mg.Ref.is_new(t) : Bool}
  {==}

def nb_base(w: Mg.Rows) -> {St.Nb(St.Base(w)) == St.Nb(w) : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      By.bool.of(Mg.Ref.is_new(i), nw => {St.Nb(Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)})) == Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)) : Nat}, en => nb_base(t), en => (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {Bool.pick(Nat, _, St.Nb(St.Base(t)), 1n+St.Nb(St.Base(t))) == 1n+St.Nb(t) : Nat}; (%nb_base(t) : {1n+St.Nb(St.Base(t)) == 1n+_ : Nat}; {==})))

def nc_base(w: Mg.Rows) -> {St.Nc(St.Base(w)) == 0n : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      By.bool.of(Mg.Ref.is_new(i), nw => {St.Nc(Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)})) == 0n : Nat}, en => nc_base(t), en => (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {Bool.pick(Nat, _, 1n+St.Nc(St.Base(t)), St.Nc(St.Base(t))) == 0n : Nat}; nc_base(t)))

def in_base(-w: Mg.Rows, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, p: Mg.In<w, Mg.Ent{i, m, a, b, c}>, +ni: K.No(Mg.Ref.is_new(i))) -> Mg.In<St.Base(w), Mg.Ent{i, m, a, b, c}>:
  match p:
    case Mg.In.here{+t, eq}:
      -t1: Mg.Ent = Mg.Ent{i, m, a, b, c}
      %Equal.sym(Mg.Rows, w, Con{t1, t}, eq) : Mg.In<St.Base(_), t1>
      By.bool.of(Mg.Ref.is_new(i), nw => Mg.In<Bool.pick(Mg.Rows, nw, St.Base(t), Con{t1, St.Base(t)}), t1>, en => K.ft(Mg.In<St.Base(t), t1>, (%en : {_ == False{} : Bool}; ni)), en => Mg.In.here{St.Base(t), {==}})
    case Mg.In.there{+h, +t, +q, eq}:
      %Equal.sym(Mg.Rows, w, Con{h, t}, eq) : Mg.In<St.Base(_), Mg.Ent{i, m, a, b, c}>
      {\{Mg.Ent: +j => +m2 => +a2 => +b2 => +c2 => By.bool.of(Mg.Ref.is_new(j), nw2 => Mg.In<Bool.pick(Mg.Rows, nw2, St.Base(t), Con{Mg.Ent{j, m2, a2, b2, c2}, St.Base(t)}), Mg.Ent{i, m, a, b, c}>, en2 => in_base(t, i, m, a, b, c, q, ni), en2 => Mg.In.there{Mg.Ent{j, m2, a2, b2, c2}, St.Base(t), in_base(t, i, m, a, b, c, q, ni), {==}}); \{}} : @+h2: Mg.Ent -> Mg.In<St.Base(Con{h2, t}), Mg.Ent{i, m, a, b, c}>}(h)

def num_base(-k: Bool, -w: Mg.Rows, +r: U32, n: St.Num<k, w, r>, nr: K.No(Mg.Ref.is_new(r))) -> St.Num<k, St.Base(w), r>:
  match n:
    case St.Num.none{_}:
      n
    case St.Num.some{+m, +a, +b, +c, nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, in_base(w, Mg.Idx(r), m, a, b, c, in, idx_old(r, nr)), km, lm, nw, ol}

# what stays of the rows of the store
def rows_base(-k: Bool, +M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(k, M, St.Base(w), St.Base(all), rows):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      {\{St.Row.Ok: +i => +m => +a => +b => +c => +next => ee => ei => ea => nz => at => op => +bo => nx => _ => (+t1 = Mg.Ref.is_new(i); (%Equal.sym(Mg.Ent, h, Mg.Ent{i, m, a, b, c}, ee) : St.Rows.Ok(k, M, St.Base(Con{_, t}), St.Base(all), rows); By.bool.of(t1, nw => St.Rows.Ok(k, M, Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}), St.Base(all), rows), +en => rows_base(k, M, t, all, rows, St.row_rest(k, M, h, t, all, rows, ok)), +en => (+nb = nb_base(t); St.Row.Ok{i, m, a, b, c, next, {==}, (%Equal.sym(Bool, t1, False{}, en) : {i == St.Place(M, _, St.Base(t)) : U32}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {i == U.U(1n+_) : U32}; %en : {i == St.Place(M, _, t) : U32}; ei), (%Equal.sym(Bool, t1, False{}, en) : {S.Ref.at(i) == U.U(St.PlaceN(M, _, St.Base(t))) : U32}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {S.Ref.at(i) == U.U(1n+_) : U32}; %en : {S.Ref.at(i) == U.U(St.PlaceN(M, _, t)) : U32}; ea), nz, (%Equal.sym(Bool, t1, False{}, en) : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, St.Base(t)))) == S.Row{m, a, b, c, next} : S.Row}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {P.At(S.Row, rows, U.U(1n+_)) == S.Row{m, a, b, c, next} : S.Row}; %en : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, t))) == S.Row{m, a, b, c, next} : S.Row}; at), op, bo, num_base(k, all, next, nx, {\{Old: _ => _ => _ => x => x; \{}} : @o2: Old<a, b, c, next> -> K.No(Mg.Ref.is_new(next))}(stays_old(i, a, b, c, next, bo, en))), rows_base(k, M, t, all, rows, St.row_rest(k, M, h, t, all, rows, ok))})))); \{}} : @ok2: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)> -> St.Rows.Ok(k, M, St.Base(Con{h, t}), St.Base(all), rows)}(ok)

# Meanings
# --------

# the number t, to look at while t itself is erased

def rowed_base(-w: Mg.Rows, -t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, lt: Mg.Live<t>, nt: K.No(Mg.Ref.is_new(t))) -> Mg.Rowed<St.Base(w), t, m, a, b, c, T>:
  match lt:
    case Mg.Live{+u, +e}:
      %e : Mg.Rowed<St.Base(w), _, m, a, b, c, T>
      {\{Mg.Rowed: in => km => lm => cl => nf => Mg.Rowed{in_base(w, Mg.Idx(u), m, a, b, c, in, idx_old(u, (%Equal.sym(U32, u, t, e) : K.No(Mg.Ref.is_new(_)); nt))), km, lm, cl, nf}; \{}} : @r2: Mg.Rowed<w, u, m, a, b, c, T> -> Mg.Rowed<St.Base(w), u, m, a, b, c, T>}((%Equal.sym(U32, u, t, e) : Mg.Rowed<w, _, m, a, b, c, T>; r))

def rowed_whole(-k: Bool, -w: Mg.Rows, -rows: Ar.Tree<S.Row>, +t: U32, +m: U32, +a: U32, +b: U32, +c: U32, h: R.Whole<k, w, rows, Mg.Idx(t), m, a, b, c>, +nt: K.No(Mg.Ref.is_new(t))) -> Old<a, b, c, 0>:
  match h:
    case R.Whole{+next, _, _, _, bo, _}:
      {\{Old: na => nb => nc => _ => Old{na, nb, nc, {==}}; \{}} : @o2: Old<a, b, c, next> -> Old<a, b, c, 0>}(stays_old(Mg.Idx(t), a, b, c, next, bo, idx_old(t, nt)))

def rowed_old(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, lt: Mg.Live<t>, nt: K.No(Mg.Ref.is_new(t))) -> Old<a, b, c, 0>:
  match lt:
    case Mg.Live{+u, +e}:
      {\{Mg.Rowed: in => _ => _ => _ => _ => rowed_whole(k, w, rows, u, m, a, b, c, R.whole(k, M, w, w, rows, Mg.Idx(u), m, a, b, c, in, ok), (%Equal.sym(U32, u, t, e) : K.No(Mg.Ref.is_new(_)); nt)); \{}} : @r2: Mg.Rowed<w, u, m, a, b, c, T> -> Old<a, b, c, 0>}((%Equal.sym(U32, u, t, e) : Mg.Rowed<w, _, m, a, b, c, T>; r))

def labs_go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, x, ks>, lt: Mg.Live<x>, nx: K.No(Mg.Ref.is_new(x))) -> Mg.Labs<N, St.Base(w), x, ks>:
  match p lt:
    case Mg.Labs.none{_, _} _:
      p
    case Mg.Labs.more{+m, +a, +b, +c, +js, in, km, na, ne, q, eq} Mg.Live{+u, +e}:
      +iu : Mg.In<w, Mg.Ent{u, m, a, b, c}> = (%Equal.sym(U32, u, x, e) : Mg.In<w, Mg.Ent{_, m, a, b, c}>; in)
      +nu : K.No(Mg.Ref.is_new(u)) = (%Equal.sym(U32, u, x, e) : K.No(Mg.Ref.is_new(_)); nx)
      Mg.Labs.more{m, a, b, c, js, (%e : Mg.In<St.Base(w), Mg.Ent{_, m, a, b, c}>; in_base(w, u, m, a, b, c, iu, nu)), km, na, ne,
        labs_go(k, M, N, w, rows, ok, Mg.Idx(b), js, q, Mg.Live{Mg.Idx(b), {==}}, idx_old(b, {\{R.Whole: +next => _ => _ => _ => bo => _ => Old.nb(a, b, c, next, stays_old(u, a, b, c, next, bo, nu)); \{}} : @h2: R.Whole<k, w, rows, u, m, a, b, c> -> K.No(Mg.Ref.is_new(b))}(R.whole(k, M, w, w, rows, u, m, a, b, c, iu, ok)))), eq}

def is_go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +lt: Mg.Live<t>, +nt: K.No(Mg.Ref.is_new(t))) -> Mg.Is<N, St.Base(w), t, T>:
  match p:
    case Mg.Is.leaf{_, _, _, _}:
      p
    case Mg.Is.a{+m, +a, +b, +c, +X, f, +r, px, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.a{m, a, b, c, X, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Mg.Live{a, {==}}, Old.na(a, b, c, 0, o)), eq}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, +r, px, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.b{m, a, b, c, X, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, b, X, px, Mg.Live{b, {==}}, Old.nb(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, f, +r, px, py, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.ab{m, a, b, c, X, Y, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Mg.Live{a, {==}}, Old.na(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, b, Y, py, Mg.Live{b, {==}}, Old.nb(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, +r, px, py, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.bc{m, a, b, c, X, Y, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, b, X, px, Mg.Live{b, {==}}, Old.nb(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, c, Y, py, Mg.Live{c, {==}}, Old.nc(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, +r, px, py, pz, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Mg.Live{a, {==}}, Old.na(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, b, Y, py, Mg.Live{b, {==}}, Old.nb(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, c, Z, pz, Mg.Live{c, {==}}, Old.nc(a, b, c, 0, o)), eq}
    case Mg.Is.labs{+ks, f, ok2, q, eq}:
      Mg.Is.labs{ks, f, ok2, labs_go(k, M, N, w, rows, ok, Mg.Idx(t), ks, q, {\{Mg.Live: +u => e => Mg.Live{Mg.Idx(u), Equal.cong(U32, U32, Mg.Idx, u, t, e)}; \{}} : @lt2: Mg.Live<t> -> Mg.Live<Mg.Idx(t)>}(lt), {\{Mg.Live: +u2 => +e2 => (%e2 : K.No(Mg.Ref.is_new(Mg.Idx(_))); idx_old(u2, (%Equal.sym(U32, u2, t, e2) : K.No(Mg.Ref.is_new(_)); nt))); \{}} : @lt3: Mg.Live<t> -> K.No(Mg.Ref.is_new(Mg.Idx(t)))}(lt)), eq}

# a number with no bit 31 means the same with the rows that stay
def is_base(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +nt: K.No(Mg.Ref.is_new(t))) -> Mg.Is<N, St.Base(w), t, T>:
  is_go(k, M, N, w, rows, ok, t, T, p, Mg.Live{t, {==}}, nt)

def rows_mark(-k: Bool, +M: Nat, +M2: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, nc: {St.Nc(w) == 0n : Nat}, +ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(k, M2, w, all, rows):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      {\{St.Row.Ok: +i => +m => +a => +b => +c => +next => +ee => ei => ea => nz => at => op => bo => nx => _ => (+t2 = Mg.Ref.is_new(i); (-t1 = St.Rows.Ok(k, M2, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows); (%Equal.sym(Mg.Ent, h, Mg.Ent{i, m, a, b, c}, ee) : St.Rows.Ok(k, M2, Con{_, t}, all, rows); By.bool.of(t2, nw => @h2: {Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)) == 0n : Nat} -> t1, +en => h2 => K.ff(t1, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+St.Nc(t), 0n, h2)), +en => h2 => St.Row.Ok{i, m, a, b, c, next, {==}, (%Equal.sym(Bool, t2, False{}, en) : {i == St.Place(M2, _, t) : U32}; %en : {i == St.Place(M, _, t) : U32}; ei), (%Equal.sym(Bool, t2, False{}, en) : {S.Ref.at(i) == U.U(St.PlaceN(M2, _, t)) : U32}; %en : {S.Ref.at(i) == U.U(St.PlaceN(M, _, t)) : U32}; ea), nz, (%Equal.sym(Bool, t2, False{}, en) : {P.At(S.Row, rows, U.U(St.PlaceN(M2, _, t))) == S.Row{m, a, b, c, next} : S.Row}; %en : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, t))) == S.Row{m, a, b, c, next} : S.Row}; at), op, bo, nx, rows_mark(k, M, M2, t, all, rows, h2, St.row_rest(k, M, h, t, all, rows, ok))})((%ee : {St.Nc(Con{_, t}) == 0n : Nat}; nc))))); \{}} : @ok2: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)> -> St.Rows.Ok(k, M2, Con{h, t}, all, rows)}(ok)

def in_old_l(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, lt: Mg.Live<t>, +m: U32, +a: U32, +b: U32, +c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, nt: K.No(Mg.Ref.is_new(t))) -> Old<a, b, c, 0>:
  match lt:
    case Mg.Live{+x, +e}:
      rowed_whole(k, w, rows, x, m, a, b, c, R.whole(k, M, w, w, rows, Mg.Idx(x), m, a, b, c, (%Equal.sym(U32, x, t, e) : Mg.In<w, Mg.Ent{Mg.Idx(_), m, a, b, c}>; i), ok), (%Equal.sym(U32, x, t, e) : K.No(Mg.Ref.is_new(_)); nt))

def in_base_l(-w: Mg.Rows, -t: U32, lt: Mg.Live<t>, +m: U32, +a: U32, +b: U32, +c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, nt: K.No(Mg.Ref.is_new(t))) -> Mg.In<St.Base(w), Mg.Ent{Mg.Idx(t), m, a, b, c}>:
  match lt:
    case Mg.Live{+x, +e}:
      %e : Mg.In<St.Base(w), Mg.Ent{Mg.Idx(_), m, a, b, c}>
      in_base(w, Mg.Idx(x), m, a, b, c, (%Equal.sym(U32, x, t, e) : Mg.In<w, Mg.Ent{Mg.Idx(_), m, a, b, c}>; i), idx_old(x, (%Equal.sym(U32, x, t, e) : K.No(Mg.Ref.is_new(_)); nt)))

def unmeant_base.go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, u: Mg.Unmeant<N, w, t>, +lt: Mg.Live<t>, +nt: K.No(Mg.Ref.is_new(t))) -> Mg.Unmeant<N, St.Base(w), t>:
  match u:
    case Mg.Unmeant.leaf{_, _, _, _}:
      u
    case Mg.Unmeant.part{+m, +a, +b, +c, +i, +n, +x, +e, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.part{m, a, b, c, in_base_l(w, t, lt, m, a, b, c, i, nt), n, x, e, unmeant_base.go(k, M, N, w, rows, ok, x, u, Mg.Live{x, {==}},
        Mg.live(t, lt, t => {List.get(&2, U32, Mg.Parts(Mg.Form(Mg.Knd(t)), a, b, c), n) == Some{x} : Maybe<&2, U32>} -> K.No(Mg.Ref.is_new(x)), v => Mg.Each.at(y => K.No(Mg.Ref.is_new(y)), Mg.Parts(Mg.Form(Mg.Knd(v)), a, b, c), n, x, Old.parts(Mg.Form(Mg.Knd(v)), a, b, c, 0, o)))(e))}

def unmeant_base(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, u: Mg.Unmeant<N, w, t>, +nt: K.No(Mg.Ref.is_new(t))) -> Mg.Unmeant<N, St.Base(w), t>:
  unmeant_base.go(k, M, N, w, rows, ok, t, u, Mg.Live{t, {==}}, nt)

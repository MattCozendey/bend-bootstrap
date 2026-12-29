import Base
import ../../../Shared/leaf.bend as Lf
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

# The rows that stay
# ==================
#
# A check ends and its rows are gone: what stays is the rows of the book and of its arena, St.Base. A number with no
# bit 31 has its row there, and so do its parts

# Bits
# ----

def new_or(+x: U32, +y: U32) -> {Mg.Ref.is_new(U32.or(x, y)) == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) : Bool}:
  %Equal.sym(Bool, Mg.Ref.is_new(U32.or(x, y)), B.Top(U32.or(x, y)), B.is_top(U32.or(x, y))) : {_ == Bool.or(Mg.Ref.is_new(x), Mg.Ref.is_new(y)) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(x), B.Top(x), B.is_top(x)) : {B.Top(U32.or(x, y)) == Bool.or(_, Mg.Ref.is_new(y)) : Bool}
  %Equal.sym(Bool, Mg.Ref.is_new(y), B.Top(y), B.is_top(y)) : {B.Top(U32.or(x, y)) == Bool.or(B.Top(x), _) : Bool}
  B.top_or(x, y)

def or_l(p: Bool, -q: Bool, h: {Bool.or(p, q) == False{} : Bool}) -> {p == False{} : Bool}:
  match p:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, h)

def or_r(p: Bool, -q: Bool, h: {Bool.or(p, q) == False{} : Bool}) -> {q == False{} : Bool}:
  match p:
    case False{}:
      h
    case True{}:
      K.ft({q == False{} : Bool}, h)

def not_true(x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, h)

# the parts of a row that stays
type Old<-a: U32, -b: U32, -c: U32, -n: U32> is Data:
  Old{
    na: {Mg.Ref.is_new(a) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool}, nc: {Mg.Ref.is_new(c) == False{} : Bool},
    nn: {Mg.Ref.is_new(n) == False{} : Bool}}

def Old.na(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> {Mg.Ref.is_new(a) == False{} : Bool}:
  match o:
    case Old{x, _, _, _}:
      x

def Old.nb(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> {Mg.Ref.is_new(b) == False{} : Bool}:
  match o:
    case Old{_, x, _, _}:
      x

def Old.nc(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> {Mg.Ref.is_new(c) == False{} : Bool}:
  match o:
    case Old{_, _, x, _}:
      x

def Old.nn(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> {Mg.Ref.is_new(n) == False{} : Bool}:
  match o:
    case Old{_, _, _, x}:
      x

def old_all(+a: U32, +b: U32, +c: U32, +n: U32, h: {Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n)))) == False{} : Bool}) -> Old<a, b, c, n>:
  +h1 : {Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, U32.or(c, n)))) == False{} : Bool} = (%new_or(a, U32.or(b, U32.or(c, n))) : {_ == False{} : Bool}; h)
  +h2 : {Bool.or(Mg.Ref.is_new(b), Mg.Ref.is_new(U32.or(c, n))) == False{} : Bool} = (%new_or(b, U32.or(c, n)) : {_ == False{} : Bool}; or_r(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, U32.or(c, n))), h1))
  +h3 : {Bool.or(Mg.Ref.is_new(c), Mg.Ref.is_new(n)) == False{} : Bool} = (%new_or(c, n) : {_ == False{} : Bool}; or_r(Mg.Ref.is_new(b), Mg.Ref.is_new(U32.or(c, n)), h2))
  Old{
    or_l(Mg.Ref.is_new(a), Mg.Ref.is_new(U32.or(b, U32.or(c, n))), h1), or_l(Mg.Ref.is_new(b), Mg.Ref.is_new(U32.or(c, n)), h2),
    or_l(Mg.Ref.is_new(c), Mg.Ref.is_new(n), h3), or_r(Mg.Ref.is_new(c), Mg.Ref.is_new(n), h3)}

def stays_old(+i: U32, +a: U32, +b: U32, +c: U32, +n: U32, h: {St.Stays(i, a, b, c, n) == True{} : Bool}, ni: {Mg.Ref.is_new(i) == False{} : Bool}) -> Old<a, b, c, n>:
  old_all(a, b, c, n, not_true(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n)))),
    (%ni : {Bool.or(_, Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, U32.or(c, n)))))) == True{} : Bool}; h)))

def idx_old(+t: U32, h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Ref.is_new(Mg.Idx(t)) == False{} : Bool}:
  Equal.trans(Bool, Mg.Ref.is_new(Mg.Idx(t)), Mg.Ref.is_new(t), False{}, Rb.idx_new(t), h)

# Counts
# ------

def nb_at(nw: Bool, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +t: Mg.Rows, en: {Mg.Ref.is_new(i) == nw : Bool}, r: {St.Nb(St.Base(t)) == St.Nb(t) : Nat}) -> {St.Nb(Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)})) == Bool.pick(Nat, nw, St.Nb(t), 1n+St.Nb(t)) : Nat}:
  match nw:
    case True{}:
      r
    case False{}:
      %Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {Bool.pick(Nat, _, St.Nb(St.Base(t)), 1n+St.Nb(St.Base(t))) == 1n+St.Nb(t) : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, St.Nb(St.Base(t)), St.Nb(t), r)

def nb_base(w: Mg.Rows) -> {St.Nb(St.Base(w)) == St.Nb(w) : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      nb_at(Mg.Ref.is_new(i), i, m, a, b, c, t, {==}, nb_base(t))

def nc_at(nw: Bool, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +t: Mg.Rows, en: {Mg.Ref.is_new(i) == nw : Bool}, r: {St.Nc(St.Base(t)) == 0n : Nat}) -> {St.Nc(Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)})) == 0n : Nat}:
  match nw:
    case True{}:
      r
    case False{}:
      %Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {Bool.pick(Nat, _, 1n+St.Nc(St.Base(t)), St.Nc(St.Base(t))) == 0n : Nat}
      r

def nc_base(w: Mg.Rows) -> {St.Nc(St.Base(w)) == 0n : Nat}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      nc_at(Mg.Ref.is_new(i), i, m, a, b, c, t, {==}, nc_base(t))

# Entries
# -------

def in_here(nw: Bool, -i: U32, -m: U32, -a: U32, -b: U32, -c: U32, +t: Mg.Rows, en: {Mg.Ref.is_new(i) == nw : Bool}, ni: {Mg.Ref.is_new(i) == False{} : Bool}) -> Mg.In<Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}), Mg.Ent{i, m, a, b, c}>:
  match nw:
    case True{}:
      K.ft(Mg.In<St.Base(t), Mg.Ent{i, m, a, b, c}>, Equal.trans(Bool, True{}, Mg.Ref.is_new(i), False{}, Equal.sym(Bool, Mg.Ref.is_new(i), True{}, en), ni))
    case False{}:
      Mg.In.here{St.Base(t), {==}}

def in_there(nw: Bool, +j: U32, +m: U32, +a: U32, +b: U32, +c: U32, +t: Mg.Rows, -e: Mg.Ent, en: {Mg.Ref.is_new(j) == nw : Bool}, p: Mg.In<St.Base(t), e>) -> Mg.In<Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{j, m, a, b, c}, St.Base(t)}), e>:
  match nw:
    case True{}:
      p
    case False{}:
      Mg.In.there{Mg.Ent{j, m, a, b, c}, St.Base(t), p, {==}}

def in_con(+h: Mg.Ent, +t: Mg.Rows, -e: Mg.Ent, p: Mg.In<St.Base(t), e>) -> Mg.In<St.Base(Con{h, t}), e>:
  match h:
    case Mg.Ent{+j, +m, +a, +b, +c}:
      in_there(Mg.Ref.is_new(j), j, m, a, b, c, t, e, {==}, p)

def in_base(-w: Mg.Rows, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, p: Mg.In<w, Mg.Ent{i, m, a, b, c}>, +ni: {Mg.Ref.is_new(i) == False{} : Bool}) -> Mg.In<St.Base(w), Mg.Ent{i, m, a, b, c}>:
  match p:
    case Mg.In.here{+t, eq}:
      %Equal.sym(Mg.Rows, w, Con{Mg.Ent{i, m, a, b, c}, t}, eq) : Mg.In<St.Base(_), Mg.Ent{i, m, a, b, c}>
      in_here(Mg.Ref.is_new(i), i, m, a, b, c, t, {==}, ni)
    case Mg.In.there{+h, +t, q, eq}:
      %Equal.sym(Mg.Rows, w, Con{h, t}, eq) : Mg.In<St.Base(_), Mg.Ent{i, m, a, b, c}>
      in_con(h, t, Mg.Ent{i, m, a, b, c}, in_base(t, i, m, a, b, c, q, ni))

def num_base(-k: Bool, -w: Mg.Rows, +r: U32, n: St.Num<k, w, r>, nr: {Mg.Ref.is_new(r) == False{} : Bool}) -> St.Num<k, St.Base(w), r>:
  match n:
    case St.Num.none{e}:
      St.Num.none{e}
    case St.Num.some{+m, +a, +b, +c, nz, in, km, lm, nw, ol}:
      St.Num.some{m, a, b, c, nz, in_base(w, Mg.Idx(r), m, a, b, c, in, idx_old(r, nr)), km, lm, nw, ol}

# Rows
# ----

def row_old(
  -k: Bool, +M: Nat, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +ni: {Mg.Ref.is_new(i) == False{} : Bool},
  ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32}, ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: {U32.is_zero(S.Ref.at(i)) == False{} : Bool},
  at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool},
  +bo: {St.Stays(i, a, b, c, next) == True{} : Bool}, nx: St.Num<k, all, next>, r: St.Rows.Ok(k, M, St.Base(t), St.Base(all), rows)
) -> St.Rows.Ok(k, M, Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}, St.Base(all), rows):
  +nb = nb_base(t)
  St.Row.Ok{i, m, a, b, c, next, {==},
    (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, ni) : {i == St.Place(M, _, St.Base(t)) : U32}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {i == U.U(1n+_) : U32}; %ni : {i == St.Place(M, _, t) : U32}; ei),
    (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, ni) : {S.Ref.at(i) == U.U(St.PlaceN(M, _, St.Base(t))) : U32}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {S.Ref.at(i) == U.U(1n+_) : U32}; %ni : {S.Ref.at(i) == U.U(St.PlaceN(M, _, t)) : U32}; ea), nz,
    (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, ni) : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, St.Base(t)))) == S.Row{m, a, b, c, next} : S.Row}; %Equal.sym(Nat, St.Nb(St.Base(t)), St.Nb(t), nb) : {P.At(S.Row, rows, U.U(1n+_)) == S.Row{m, a, b, c, next} : S.Row};
     %ni : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, t))) == S.Row{m, a, b, c, next} : S.Row}; at),
    op, bo, num_base(k, all, next, nx, Old.nn(a, b, c, next, stays_old(i, a, b, c, next, bo, ni))), r}

def row_base(
  nw: Bool, -k: Bool, +M: Nat, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +en: {Mg.Ref.is_new(i) == nw : Bool},
  ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32}, ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: {U32.is_zero(S.Ref.at(i)) == False{} : Bool},
  at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool},
  bo: {St.Stays(i, a, b, c, next) == True{} : Bool}, nx: St.Num<k, all, next>, r: St.Rows.Ok(k, M, St.Base(t), St.Base(all), rows)
) -> St.Rows.Ok(k, M, Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}), St.Base(all), rows):
  match nw:
    case True{}:
      r
    case False{}:
      row_old(k, M, i, m, a, b, c, next, t, all, rows, en, ei, ea, nz, at, op, bo, nx, r)

def row_con(
  -k: Bool, +M: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, ok: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)>,
  r: St.Rows.Ok(k, M, St.Base(t), St.Base(all), rows)
) -> St.Rows.Ok(k, M, St.Base(Con{h, t}), St.Base(all), rows):
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, ee, ei, ea, nz, at, op, bo, nx, _}:
      %Equal.sym(Mg.Ent, h, Mg.Ent{i, m, a, b, c}, ee) : St.Rows.Ok(k, M, St.Base(Con{_, t}), St.Base(all), rows)
      row_base(Mg.Ref.is_new(i), k, M, i, m, a, b, c, next, t, all, rows, {==}, ei, ea, nz, at, op, bo, nx, r)

# what stays of the rows of the store
def rows_base(-k: Bool, +M: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(k, M, St.Base(w), St.Base(all), rows):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      row_con(k, M, h, t, all, rows, ok, rows_base(k, M, t, all, rows, St.row_rest(k, M, h, t, all, rows, ok)))

# Meanings
# --------

# the number t, to look at while t itself is erased
type Live<-t: U32> is Data:
  Live{u: U32, e: {u == t : U32}}

def rowed_base.at(-w: Mg.Rows, +t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Rowed<St.Base(w), t, m, a, b, c, T>:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      Mg.Rowed{in_base(w, Mg.Idx(t), m, a, b, c, in, idx_old(t, nt)), km, lm, cl, nf}

def rowed_base(-w: Mg.Rows, -t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, lt: Live<t>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Rowed<St.Base(w), t, m, a, b, c, T>:
  match lt:
    case Live{+u, +e}:
      %e : Mg.Rowed<St.Base(w), _, m, a, b, c, T>
      rowed_base.at(w, u, m, a, b, c, T, (%Equal.sym(U32, u, t, e) : Mg.Rowed<w, _, m, a, b, c, T>; r), (%Equal.sym(U32, u, t, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nt))

def old_zero(-a: U32, -b: U32, -c: U32, -n: U32, o: Old<a, b, c, n>) -> Old<a, b, c, 0>:
  match o:
    case Old{na, nb, nc, nn}:
      Old{na, nb, nc, {==}}

def rowed_whole(-k: Bool, -w: Mg.Rows, -rows: Lf.Leaf<S.Row>, +t: U32, +m: U32, +a: U32, +b: U32, +c: U32, h: R.Whole<k, w, rows, Mg.Idx(t), m, a, b, c>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Old<a, b, c, 0>:
  match h:
    case R.Whole{+next, e, op, nx, bo, _}:
      old_zero(a, b, c, next, stays_old(Mg.Idx(t), a, b, c, next, bo, idx_old(t, nt)))

def rowed_old.at(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Old<a, b, c, 0>:
  match r:
    case Mg.Rowed{in, km, lm, cl, nf}:
      rowed_whole(k, w, rows, t, m, a, b, c, R.whole(k, M, w, w, rows, Mg.Idx(t), m, a, b, c, in, ok), nt)

def rowed_old(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, +m: U32, +a: U32, +b: U32, +c: U32, -T: Bk.Term, r: Mg.Rowed<w, t, m, a, b, c, T>, lt: Live<t>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Old<a, b, c, 0>:
  match lt:
    case Live{+u, +e}:
      rowed_old.at(k, M, w, rows, ok, u, m, a, b, c, T, (%Equal.sym(U32, u, t, e) : Mg.Rowed<w, _, m, a, b, c, T>; r), (%Equal.sym(U32, u, t, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nt))

def labs_whole(-k: Bool, -w: Mg.Rows, -rows: Lf.Leaf<S.Row>, +x: U32, +m: U32, +a: U32, +b: U32, +c: U32, h: R.Whole<k, w, rows, x, m, a, b, c>, +nx: {Mg.Ref.is_new(x) == False{} : Bool}) -> {Mg.Ref.is_new(b) == False{} : Bool}:
  match h:
    case R.Whole{+next, e, op, nn, bo, _}:
      Old.nb(a, b, c, next, stays_old(x, a, b, c, next, bo, nx))

def labs_go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<N, w, x, ks>, lt: Live<x>, nx: {Mg.Ref.is_new(x) == False{} : Bool}) -> Mg.Labs<N, St.Base(w), x, ks>:
  match p lt:
    case Mg.Labs.none{ex, eq} _:
      Mg.Labs.none{ex, eq}
    case Mg.Labs.more{+m, +a, +b, +c, +js, in, km, na, ne, q, eq} Live{+u, +e}:
      +iu : Mg.In<w, Mg.Ent{u, m, a, b, c}> = (%Equal.sym(U32, u, x, e) : Mg.In<w, Mg.Ent{_, m, a, b, c}>; in)
      +nu : {Mg.Ref.is_new(u) == False{} : Bool} = (%Equal.sym(U32, u, x, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nx)
      Mg.Labs.more{m, a, b, c, js, (%e : Mg.In<St.Base(w), Mg.Ent{_, m, a, b, c}>; in_base(w, u, m, a, b, c, iu, nu)), km, na, ne,
        labs_go(k, M, N, w, rows, ok, Mg.Idx(b), js, q, Live{Mg.Idx(b), {==}}, idx_old(b, labs_whole(k, w, rows, u, m, a, b, c, R.whole(k, M, w, w, rows, u, m, a, b, c, iu, ok), nu))), eq}

def live_idx(-t: U32, lt: Live<t>) -> Live<Mg.Idx(t)>:
  match lt:
    case Live{+u, +e}:
      Live{Mg.Idx(u), Equal.cong(U32, U32, Mg.Idx, u, t, e)}

def idx_old_l(-t: U32, lt: Live<t>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Ref.is_new(Mg.Idx(t)) == False{} : Bool}:
  match lt:
    case Live{+u, +e}:
      %e : {Mg.Ref.is_new(Mg.Idx(_)) == False{} : Bool}
      idx_old(u, (%Equal.sym(U32, u, t, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nt))

def is_go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +lt: Live<t>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Is<N, St.Base(w), t, T>:
  match p:
    case Mg.Is.leaf{f, ok2, eq, cu}:
      Mg.Is.leaf{f, ok2, eq, cu}
    case Mg.Is.a{+m, +a, +b, +c, +X, f, +r, px, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.a{m, a, b, c, X, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Live{a, {==}}, Old.na(a, b, c, 0, o)), eq}
    case Mg.Is.b{+m, +a, +b, +c, +X, f, +r, px, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.b{m, a, b, c, X, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, b, X, px, Live{b, {==}}, Old.nb(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.ab{+m, +a, +b, +c, +X, +Y, f, +r, px, py, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.ab{m, a, b, c, X, Y, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Live{a, {==}}, Old.na(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, b, Y, py, Live{b, {==}}, Old.nb(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.bc{+m, +a, +b, +c, +X, +Y, f, +r, px, py, ok2, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.bc{m, a, b, c, X, Y, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, b, X, px, Live{b, {==}}, Old.nb(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, c, Y, py, Live{c, {==}}, Old.nc(a, b, c, 0, o)), ok2, eq}
    case Mg.Is.abc{+m, +a, +b, +c, +X, +Y, +Z, f, +r, px, py, pz, eq}:
      +o = rowed_old(k, M, w, rows, ok, t, m, a, b, c, T, r, lt, nt)
      Mg.Is.abc{m, a, b, c, X, Y, Z, f, rowed_base(w, t, m, a, b, c, T, r, lt, nt), is_go(k, M, N, w, rows, ok, a, X, px, Live{a, {==}}, Old.na(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, b, Y, py, Live{b, {==}}, Old.nb(a, b, c, 0, o)), is_go(k, M, N, w, rows, ok, c, Z, pz, Live{c, {==}}, Old.nc(a, b, c, 0, o)), eq}
    case Mg.Is.labs{+ks, f, ok2, q, eq}:
      Mg.Is.labs{ks, f, ok2, labs_go(k, M, N, w, rows, ok, Mg.Idx(t), ks, q, live_idx(t, lt), idx_old_l(t, lt, nt)), eq}

# a number with no bit 31 means the same with the rows that stay
def is_base(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, -T: Bk.Term, p: Mg.Is<N, w, t, T>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Is<N, St.Base(w), t, T>:
  is_go(k, M, N, w, rows, ok, t, T, p, Live{t, {==}}, nt)

# The first row of a check
# ------------------------
#
# Rows that all stay do not hang on the place of the first row of a check

def row_mark.at(
  nw: Bool, -k: Bool, +M: Nat, +M2: Nat, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +next: U32, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, +en: {Mg.Ref.is_new(i) == nw : Bool},
  h: {Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)) == 0n : Nat},
  ei: {i == St.Place(M, Mg.Ref.is_new(i), t) : U32}, ea: {S.Ref.at(i) == U.U(St.PlaceN(M, Mg.Ref.is_new(i), t)) : U32}, nz: {U32.is_zero(S.Ref.at(i)) == False{} : Bool},
  at: {P.At(S.Row, rows, U.U(St.PlaceN(M, Mg.Ref.is_new(i), t))) == S.Row{m, a, b, c, next} : S.Row}, op: {St.Parts.ok(k, m, a, b, c) == True{} : Bool},
  bo: {St.Stays(i, a, b, c, next) == True{} : Bool}, nx: St.Num<k, all, next>, r: {St.Nc(t) == 0n : Nat} -> St.Rows.Ok(k, M2, t, all, rows)
) -> St.Rows.Ok(k, M2, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows):
  match nw:
    case True{}:
      K.ff(St.Rows.Ok(k, M2, Con{Mg.Ent{i, m, a, b, c}, t}, all, rows), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+St.Nc(t), 0n, h))
    case False{}:
      St.Row.Ok{i, m, a, b, c, next, {==},
        (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {i == St.Place(M2, _, t) : U32}; %en : {i == St.Place(M, _, t) : U32}; ei),
        (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {S.Ref.at(i) == U.U(St.PlaceN(M2, _, t)) : U32}; %en : {S.Ref.at(i) == U.U(St.PlaceN(M, _, t)) : U32}; ea), nz,
        (%Equal.sym(Bool, Mg.Ref.is_new(i), False{}, en) : {P.At(S.Row, rows, U.U(St.PlaceN(M2, _, t))) == S.Row{m, a, b, c, next} : S.Row}; %en : {P.At(S.Row, rows, U.U(St.PlaceN(M, _, t))) == S.Row{m, a, b, c, next} : S.Row}; at),
        op, bo, nx, r(h)}

def row_mark(
  -k: Bool, +M: Nat, +M2: Nat, +h: Mg.Ent, +t: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, ok: St.Row.Ok<k, M, h, t, all, rows, St.Rows.Ok(k, M, t, all, rows)>,
  nc: {St.Nc(Con{h, t}) == 0n : Nat}, r: {St.Nc(t) == 0n : Nat} -> St.Rows.Ok(k, M2, t, all, rows)
) -> St.Rows.Ok(k, M2, Con{h, t}, all, rows):
  match ok:
    case St.Row.Ok{+i, +m, +a, +b, +c, +next, +ee, ei, ea, nz, at, op, bo, nx, _}:
      %Equal.sym(Mg.Ent, h, Mg.Ent{i, m, a, b, c}, ee) : St.Rows.Ok(k, M2, Con{_, t}, all, rows)
      row_mark.at(Mg.Ref.is_new(i), k, M, M2, i, m, a, b, c, next, t, all, rows, {==}, (%ee : {St.Nc(Con{_, t}) == 0n : Nat}; nc), ei, ea, nz, at, op, bo, nx, r)

def rows_mark(-k: Bool, +M: Nat, +M2: Nat, w: Mg.Rows, -all: Mg.Rows, -rows: Lf.Leaf<S.Row>, nc: {St.Nc(w) == 0n : Nat}, +ok: St.Rows.Ok(k, M, w, all, rows)) -> St.Rows.Ok(k, M2, w, all, rows):
  match w:
    case Nil{}:
      Unit{}
    case Con{+h, +t}:
      row_mark(k, M, M2, h, t, all, rows, ok, nc, g => rows_mark(k, M, M2, t, all, rows, g, St.row_rest(k, M, h, t, all, rows, ok)))

# a term without meaning has none in the rows that stay
def in_old(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, +m: U32, +a: U32, +b: U32, +c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Old<a, b, c, 0>:
  rowed_whole(k, w, rows, t, m, a, b, c, R.whole(k, M, w, w, rows, Mg.Idx(t), m, a, b, c, i, ok), nt)

def in_old_l(-k: Bool, +M: Nat, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, lt: Live<t>, +m: U32, +a: U32, +b: U32, +c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Old<a, b, c, 0>:
  match lt:
    case Live{+x, +e}:
      in_old(k, M, w, rows, ok, x, m, a, b, c, (%Equal.sym(U32, x, t, e) : Mg.In<w, Mg.Ent{Mg.Idx(_), m, a, b, c}>; i), (%Equal.sym(U32, x, t, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nt))

def in_base_l(-w: Mg.Rows, -t: U32, lt: Live<t>, +m: U32, +a: U32, +b: U32, +c: U32, i: Mg.In<w, Mg.Ent{Mg.Idx(t), m, a, b, c}>, nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.In<St.Base(w), Mg.Ent{Mg.Idx(t), m, a, b, c}>:
  match lt:
    case Live{+x, +e}:
      %e : Mg.In<St.Base(w), Mg.Ent{Mg.Idx(_), m, a, b, c}>
      in_base(w, Mg.Idx(x), m, a, b, c, (%Equal.sym(U32, x, t, e) : Mg.In<w, Mg.Ent{Mg.Idx(_), m, a, b, c}>; i), idx_old(x, (%Equal.sym(U32, x, t, e) : {Mg.Ref.is_new(_) == False{} : Bool}; nt)))

def unmeant_base.go(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -t: U32, u: Mg.Unmeant<N, w, t>, +lt: Live<t>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Unmeant<N, St.Base(w), t>:
  match u:
    case Mg.Unmeant.leaf{f, k3, hk, cu}:
      Mg.Unmeant.leaf{f, k3, hk, cu}
    case Mg.Unmeant.a{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.a{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, a, u, Live{a, {==}}, Old.na(a, b, c, 0, o))}
    case Mg.Unmeant.b{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.b{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, b, u, Live{b, {==}}, Old.nb(a, b, c, 0, o))}
    case Mg.Unmeant.ab_a{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.ab_a{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, a, u, Live{a, {==}}, Old.na(a, b, c, 0, o))}
    case Mg.Unmeant.ab_b{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.ab_b{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, b, u, Live{b, {==}}, Old.nb(a, b, c, 0, o))}
    case Mg.Unmeant.bc_b{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.bc_b{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, b, u, Live{b, {==}}, Old.nb(a, b, c, 0, o))}
    case Mg.Unmeant.bc_c{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.bc_c{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, c, u, Live{c, {==}}, Old.nc(a, b, c, 0, o))}
    case Mg.Unmeant.abc_a{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.abc_a{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, a, u, Live{a, {==}}, Old.na(a, b, c, 0, o))}
    case Mg.Unmeant.abc_b{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.abc_b{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, b, u, Live{b, {==}}, Old.nb(a, b, c, 0, o))}
    case Mg.Unmeant.abc_c{+m, +a, +b, +c, f, +i, u}:
      +o = in_old_l(k, M, w, rows, ok, t, lt, m, a, b, c, i, nt)
      Mg.Unmeant.abc_c{m, a, b, c, f, in_base_l(w, t, lt, m, a, b, c, i, nt), unmeant_base.go(k, M, N, w, rows, ok, c, u, Live{c, {==}}, Old.nc(a, b, c, 0, o))}

def unmeant_base(-k: Bool, +M: Nat, -N: Mg.Names, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), +t: U32, u: Mg.Unmeant<N, w, t>, +nt: {Mg.Ref.is_new(t) == False{} : Bool}) -> Mg.Unmeant<N, St.Base(w), t>:
  unmeant_base.go(k, M, N, w, rows, ok, t, u, Live{t, {==}}, nt)

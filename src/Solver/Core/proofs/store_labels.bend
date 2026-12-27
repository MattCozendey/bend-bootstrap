import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/impl.bend as Th
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./known_terms.bend as K2
import ./state.bend as St
import ./store_bits.bend as B
import ./store_keep.bend as Kp
import ./store_grow.bend as Gr
import ./store_mk.bend as Mk
import ./store_raw.bend as Rw
import ./store_two.bend as Tw
import ./store_is.bend as Si

# Lists of labels
# ===============

# From a good state
# -----------------

def names_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>) -> St.NamesOk<St.Ctx.N(c)>:
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      no

def few_go(+n: Nat, +j: Nat, -k: Bool, -NN: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -m: St.M, -x: St.World, e: {n == List.length(&2, Mg.Name, NN) : Nat}, h: {Nat.is_lt(j, n) == True{} : Bool}, wk: St.WorldOk<k, NN, ds, w, m, x>) -> {Nat.is_lt(j, P.Pow(24n)) == True{} : Bool}:
  match wk:
    case St.WorldOk{hb, +dn, fd, fn, ln, de, sa, so}:
      K.lt.le.lt(j, P.Pow(dn), P.Pow(24n), K.lt.le.lt(j, n, P.Pow(dn), h, (%Equal.sym(Nat, n, List.length(&2, Mg.Name, NN), e) : {Nat.is_le(_, P.Pow(dn)) == True{} : Bool}; ln)), Kp.pow_le(dn, 24n, fn))

def name_lt(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, M: Tw.Names<St.Ctx.N(c)>, +j: U32, h: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(j), P.Pow(24n)) == True{} : Bool}:
  match ok M:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk} Tw.Names{+M, +e}:
      few_go(List.length(&2, Mg.Name, M), U32.to_nat(j), St.Ctx.checks(c), St.Ctx.N(c), St.Ctx.ds(c), w, m, St.M.w(m), Equal.cong(Mg.Names, Nat, z => List.length(&2, Mg.Name, z), M, St.Ctx.N(c), e),
        (%Equal.sym(Mg.Names, M, St.Ctx.N(c), e) : {Nat.is_lt(U32.to_nat(j), List.length(&2, Mg.Name, _)) == True{} : Bool}; K.and.r(Bool.not(U32.is_zero(j)), Nat.is_lt(U32.to_nat(j), List.length(&2, Mg.Name, St.Ctx.N(c))), h)), wk)

# the number of a name has 24 bits
def name_fits(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +j: U32, h: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}) -> {B.Fits(24n, j) == True{} : Bool}:
  B.fits_nat(24n, j, name_lt(c, w, m, ok, Tw.names(c, w, m, ok), j, h))

def small_old.go(-j: U32, s: B.Shape24<j>) -> {B.Top(j) == False{} : Bool}:
  match s:
    case B.Shape24{b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, e}:
      %Equal.sym(U32, j, B.W(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}), e) : {B.Top(_) == False{} : Bool}
      {==}

# so it has no bit 31
def small_old(+j: U32, h: {B.Fits(24n, j) == True{} : Bool}) -> {Mg.Ref.is_new(j) == False{} : Bool}:
  Equal.trans(Bool, Mg.Ref.is_new(j), B.Top(j), False{}, B.is_top(j), small_old.go(j, B.shape24(j, h, B.bits(j))))

def older_small(-c: St.Ctx, -j: U32, kn: Mk.Knows<St.Ctx.checks(c)>, h: {Mg.Ref.is_new(j) == False{} : Bool}) -> St.Older(c, j):
  match kn:
    case Mk.Knows{x, e}:
      %e : {Bool.or(_, Bool.not(Mg.Ref.is_new(j))) == True{} : Bool}
      %Equal.sym(Bool, Mg.Ref.is_new(j), False{}, h) : {Bool.or(x, Bool.not(_)) == True{} : Bool}
      Mk.or_true(x)

def older_check(-c: St.Ctx, -t: U32, hc: {St.Ctx.checks(c) == True{} : Bool}) -> St.Older(c, t):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}
  {==}

def same_name(-NN: Mg.Names, n: Tw.Names<NN>, +x: U32) -> {Sd.Name.is_eq(Mg.Names.get(NN, x), Mg.Names.get(NN, x)) == True{} : Bool}:
  match n:
    case Tw.Names{+M, e}:
      %e : {Sd.Name.is_eq(Mg.Names.get(_, x), Mg.Names.get(_, x)) == True{} : Bool}
      Nr.name.refl(Mg.Names.get(M, x))

def other_if(b: Bool, -NN: Mg.Names, +M: Mg.Names, +e: {M == NN : Mg.Names}, no: St.NamesOk<NN>, +x: U32, +y: U32, hx: {Mg.Names.has(NN, x) == True{} : Bool}, hy: {Mg.Names.has(NN, y) == True{} : Bool}, h: {U32.is_eq(x, y) == False{} : Bool}, +eb: {Sd.Name.is_eq(Mg.Names.get(M, x), Mg.Names.get(M, y)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ar.no({True{} == False{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(x, y), True{}, Equal.sym(Bool, U32.is_eq(x, y), False{}, h),
        (%Si.differ(NN, no, x, y, hx, hy, (%e : {Mg.Names.get(_, x) == Mg.Names.get(_, y) : Mg.Name}; Nr.name.eq(Mg.Names.get(M, x), Mg.Names.get(M, y), eb))) : {U32.is_eq(x, _) == True{} : Bool}; Q.eq.same(x))))

# two numbers are of two names
def other_name(-NN: Mg.Names, n: Tw.Names<NN>, no: St.NamesOk<NN>, +x: U32, +y: U32, hx: {Mg.Names.has(NN, x) == True{} : Bool}, hy: {Mg.Names.has(NN, y) == True{} : Bool}, h: {U32.is_eq(x, y) == False{} : Bool}) -> {Sd.Name.is_eq(Mg.Names.get(NN, x), Mg.Names.get(NN, y)) == False{} : Bool}:
  match n:
    case Tw.Names{+M, +e}:
      %e : {Sd.Name.is_eq(Mg.Names.get(_, x), Mg.Names.get(_, y)) == False{} : Bool}
      other_if(Sd.Name.is_eq(Mg.Names.get(M, x), Mg.Names.get(M, y)), NN, M, e, no, x, y, hx, hy, h, {==})

# Rows
# ----

type Viewed<-m: St.M, -v: S.View> is Data:
  Viewed{mm: U32, a: U32, b: U32, cc: U32, e: {v == S.View{St.st(m), mm, a, b, cc} : S.View}}

def view_row(+m: St.M, +r: S.Row) -> Viewed<m, S.View.of((Ar.arr(S.Row, St.M.rows(m)), r), St.M.left(m), S.Stay{Ar.arr(S.Head, St.M.heads(m)), St.M.mask(m), Ar.arr(S.Weak, St.M.weak(m)), St.M.n(m), St.M.g(m), St.M.new(m), St.wo(St.M.w(m))})>:
  match r:
    case S.Row{+mm, +a, +b, +cc, next}:
      Viewed{mm, a, b, cc, St.view_st(m, mm, a, b, cc)}

# what is at any place
def view_any(+m: St.M, +t: U32) -> Viewed<m, S.Row.view(St.st(m), t)>:
  %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View.of((Ar.arr(S.Row, St.M.rows(m)), P.At(S.Row, St.M.rows(m), S.Ref.at(t))), St.M.left(m), S.Stay{Ar.arr(S.Head, St.M.heads(m)), St.M.mask(m), Ar.arr(S.Weak, St.M.weak(m)), St.M.n(m), St.M.g(m), St.M.new(m), St.wo(St.M.w(m))}), St.view_go(m, t)) : Viewed<m, _>
  view_row(m, P.At(S.Row, St.M.rows(m), S.Ref.at(t)))

def view_in(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +t: U32, -mm: U32, -a: U32, -b: U32, -cc: U32, in: Mg.In<w, Mg.Ent{S.Ref.at(t), mm, a, b, cc}>) -> {S.Row.view(St.st(m), t) == S.View{St.st(m), mm, a, b, cc} : S.View}:
  St.row_view(m, t, mm, a, b, cc, St.row_held(St.Ctx.checks(c), w, w, St.M.rows(m), S.Ref.at(t), mm, a, b, cc, in, St.ok_rows(c, w, m, ok)))

def Part.ok(k: Bool, e: Mg.Ent) -> Bool:
  match e:
    case Mg.Ent{_, m, a, b, cc}:
      St.Parts.ok(k, m, a, b, cc)

def part_here(-k: Bool, -t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -e: Mg.Ent, ok: St.Rows.Ok(k, Con{e, t}, all, rows)) -> {Part.ok(k, e) == True{} : Bool}:
  match ok:
    case St.Row.Ok{i, m, a, b, cc, next, ee, ei, at, op, nx, r}:
      %Equal.sym(Mg.Ent, e, Mg.Ent{i, m, a, b, cc}, ee) : {Part.ok(k, _) == True{} : Bool}
      op

# what holds of the parts of each row
def part_ok(-k: Bool, -w: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -e: Mg.Ent, in: Mg.In<w, e>, ok: St.Rows.Ok(k, w, all, rows)) -> {Part.ok(k, e) == True{} : Bool}:
  match in:
    case Mg.In.here{t, eq}:
      part_here(k, t, all, rows, e, (%eq : St.Rows.Ok(k, _, all, rows); ok))
    case Mg.In.there{h, t, p, eq}:
      part_ok(k, t, all, rows, e, p, St.row_rest(k, h, t, all, rows, (%eq : St.Rows.Ok(k, _, all, rows); ok)))

def second(-k: Bool, kn: Mk.Knows<k>, y: Bool, -z: Bool, h: {Bool.and(Bool.or(k, y), z) == True{} : Bool}) -> {z == True{} : Bool}:
  match kn:
    case Mk.Knows{+x, e}:
      K.and.r(Bool.or(x, y), z, (%Equal.sym(Bool, x, k, e) : {Bool.and(Bool.or(_, y), z) == True{} : Bool}; h))

# the rest of a list needs no index
def rest_closed(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, -i: U32, +mm: U32, +a: U32, +b: U32, +cc: U32, in: Mg.In<w, Mg.Ent{i, mm, a, b, cc}>, km: {U32.shrn(mm, 27n) == 24 : U32}) -> {S.Ref.is_closed(b) == True{} : Bool}:
  %km : {Bool.or(Bool.not(U32.is_eq(_, 24)), S.Ref.is_closed(b)) == True{} : Bool}
  second(St.Ctx.checks(c), Mk.knows(c, w, m, ok), Bool.not(Mg.Ref.is_new(U32.or(a, U32.or(b, cc)))), Bool.or(Bool.not(U32.is_eq(U32.shrn(mm, 27n), 24)), S.Ref.is_closed(b)), part_ok(St.Ctx.checks(c), w, w, St.M.rows(m), Mg.Ent{i, mm, a, b, cc}, in, St.ok_rows(c, w, m, ok)))

# no row is at the place 0
def nz_here(-k: Bool, +t: Mg.Rows, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -cc: U32, ok: St.Rows.Ok(k, Con{Mg.Ent{i, m, a, b, cc}, t}, all, rows), h: {N.fits(32n, 1n+Kp.Len(t)) == True{} : Bool}) -> {U32.is_zero(i) == False{} : Bool}:
  match ok:
    case St.Row.Ok{i2, m2, a2, b2, c2, next, ee, ei, at, op, nx, r}:
      %Equal.sym(U32, i, U.U(1n+Kp.Len(t)), Equal.trans(U32, i, i2, U.U(1n+Kp.Len(t)), Equal.cong(Mg.Ent, U32, St.ent_i, Mg.Ent{i, m, a, b, cc}, Mg.Ent{i2, m2, a2, b2, c2}, ee), ei)) : {U32.is_zero(_) == False{} : Bool}
      Ix.succ.zero(Kp.Len(t), h)

def tail_of(l: Mg.Rows) -> Mg.Rows:
  match l:
    case Nil{}:
      Nil{}
    case Con{_, t}:
      t

def nz_go(w: Mg.Rows, -k: Bool, -all: Mg.Rows, -rows: Ar.Tree<S.Row>, -i: U32, -m: U32, -a: U32, -b: U32, -cc: U32, in: Mg.In<w, Mg.Ent{i, m, a, b, cc}>, ok: St.Rows.Ok(k, w, all, rows), +h: {N.fits(32n, Kp.Len(w)) == True{} : Bool}) -> {U32.is_zero(i) == False{} : Bool}:
  match w in:
    case Nil{} Mg.In.here{t, eq}:
      K.zero.succ({U32.is_zero(i) == False{} : Bool}, Kp.Len(t), Equal.cong(Mg.Rows, Nat, l => Kp.Len(l), Nil{}, Con{Mg.Ent{i, m, a, b, cc}, t}, eq))
    case Nil{} Mg.In.there{h2, t, p, eq}:
      K.zero.succ({U32.is_zero(i) == False{} : Bool}, Kp.Len(t), Equal.cong(Mg.Rows, Nat, l => Kp.Len(l), Nil{}, Con{h2, t}, eq))
    case Con{+h1, +t1} Mg.In.here{+t, +eq}:
      nz_here(k, t, all, rows, i, m, a, b, cc, (%eq : St.Rows.Ok(k, _, all, rows); ok), (%eq : {N.fits(32n, Kp.Len(_)) == True{} : Bool}; h))
    case Con{+h1, +t1} Mg.In.there{+h2, +t, p, +eq}:
      +et = Equal.cong(Mg.Rows, Mg.Rows, tail_of, Con{h1, t1}, Con{h2, t}, eq)
      nz_go(t1, k, all, rows, i, m, a, b, cc, (%Equal.sym(Mg.Rows, t1, t, et) : Mg.In<_, Mg.Ent{i, m, a, b, cc}>; p), St.row_rest(k, h1, t1, all, rows, ok), N.fits.part(1n, 32n, Kp.Len(t1), h))

def few_rows(-c: St.Ctx, +w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>) -> {N.fits(32n, Kp.Len(w)) == True{} : Bool}:
  match ok:
    case St.Ok{no, x0, +d, St.Room{hd, eh}, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      P.fits_below(Kp.Len(w), P.Pow(d), Gr.len_lt(Kp.Len(w), U32.to_nat(St.M.left(m)), P.Pow(d), ro), Kp.pow_fits(d, hd))

def nz_live(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -i: U32, -mm: U32, -a: U32, -b: U32, -cc: U32, in: Mg.In<w, Mg.Ent{i, mm, a, b, cc}>, u: Gr.Live<c, w, m>) -> {U32.is_zero(i) == False{} : Bool}:
  match u:
    case Gr.Live{+w1, e, +ok}:
      nz_go(w1, St.Ctx.checks(c), w1, St.M.rows(m), i, mm, a, b, cc, (%Equal.sym(Mg.Rows, w1, w, e) : Mg.In<_, Mg.Ent{i, mm, a, b, cc}>; in), St.ok_rows(c, w1, m, ok), few_rows(c, w1, m, ok))

def row_nz(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -i: U32, -mm: U32, -a: U32, -b: U32, -cc: U32, in: Mg.In<w, Mg.Ent{i, mm, a, b, cc}>) -> {U32.is_zero(i) == False{} : Bool}:
  nz_live(c, w, m, i, mm, a, b, cc, in, Gr.live(c, w, m, ok))

# One label more
# --------------

# the number that comes back is a list of labels: those of ks, while there are steps
type Listed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -ks: List<&2, Mg.Name>> is Data:
  Listed{
    -w2: Mg.Rows, m2: St.M, t: U32, js: List<&2, Mg.Name>, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    p: Mg.Labs<St.Ctx.N(c), w2, S.Ref.at(t), js>, tt: {S.Ref.is_closed(t) == True{} : Bool}, ot: St.Older(c, t),
    q: St.May<m2, {js == ks : List<&2, Mg.Name>}>}

def labs_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -i: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, i, ks>) -> Mg.Labs<St.Ctx.N(c), w2, i, ks>:
  match a:
    case St.Later{+x, dd, em, eo, ed}:
      Mg.Labs.up(St.Ctx.N(c), w, w2, x, i, ks, p)

# the list of the live names N
type Cons<-NN: Mg.Names, -k: U32, -ks: List<&2, Mg.Name>> is Data:
  Cons{js: List<&2, Mg.Name>, e: {js == Con{Mg.Names.get(NN, k), ks} : List<&2, Mg.Name>}}

def cons(-NN: Mg.Names, n: Tw.Names<NN>, +k: U32, +ks: List<&2, Mg.Name>) -> Cons<NN, k, ks>:
  match n:
    case Tw.Names{+M, e}:
      Cons{Con{Mg.Names.get(M, k), ks}, Equal.cong(Mg.Names, List<&2, Mg.Name>, z => Con{Mg.Names.get(z, k), ks}, M, NN, e)}

def labeled(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, +k: U32, +x: U32, +ks: List<&2, Mg.Name>, n: Cons<St.Ctx.N(c), k, ks>, px: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(x), ks>, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool},
  a: Rw.Raw<c, w, m, r, B.Mask.of(0, 0, 24), 24, 0, k, x, 0>
) -> Listed<c, w, m, r, Con{Mg.Names.get(St.Ctx.N(c), k), ks}>:
  match n a:
    case _ Rw.Raw{w2, m2, t, e, ok, la, ol, Rw.Gave.dead{+et, el}, _}:
      Listed{w2, m2, S.RFL(), Nil{}, (%et : {r == (St.st(m2), _) : S.St & U32}; e), ok, la, Mg.Labs.none{{==}, {==}}, {==}, (%et : St.Older(c, _); ol), St.May.dead{el}}
    case Cons{+js, +ej} Rw.Raw{w2, +m2, +t, e, +ok, +la, ol, Rw.Gave.yes{nz, +in, km, lm, nw}, _}:
      Listed{w2, m2, t, js, e, ok, la,
        Mg.Labs.more{B.Mask.of(0, 0, 24), k, x, 0, ks, in, {==}, hk, row_nz(c, w2, m2, ok, S.Ref.at(t), B.Mask.of(0, 0, 24), k, x, 0, in), labs_later(c, w, m, w2, m2, la, S.Ref.at(x), ks, px), ej},
        Si.zero_closed(t, lm), ol, St.May.yes{ej}}

# k is the first label of a new list
def label(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +x: U32, +ks: List<&2, Mg.Name>, px: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(x), ks>,
  tx: {S.Ref.is_closed(x) == True{} : Bool}, +hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, ox: St.Older(c, x)
) -> Listed<c, w, m, S.Mk(St.st(m), 24, 0, k, x, 0, 0), Con{Mg.Names.get(St.Ctx.N(c), k), ks}>:
  +kn = Mk.knows(c, w, m, ok)
  labeled(c, w, m, S.Mk(St.st(m), 24, 0, k, x, 0, 0), k, x, ks, cons(St.Ctx.N(c), Tw.names(c, w, m, ok), k, ks), px, hk,
    Rw.raw(c, w, m, ok, 0, k, x, 0, 24, 0, {==}, {==}, {==},
      Tw.older_or(k, U32.or(x, 0), St.Ctx.checks(c), older_small(c, k, kn, small_old(k, name_fits(c, w, m, ok, k, hk))), Tw.older_or(x, 0, St.Ctx.checks(c), ox, Tw.older_zero(c, kn))), tx))

# Is k there
# ----------

def not_said(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Q: Data, h: Si.Halts<c, w, m, S.St.halt(St.st(m))>) -> St.Said<c, w, m, (S.St.halt(St.st(m)), False{}), Q>:
  match h:
    case Si.Halts{+m2, e, ok, la, o}:
      %Equal.sym(S.St, S.St.halt(St.st(m)), St.st(m2), e) : St.Said<c, w, m, (_, False{}), Q>
      St.Said{w, m2, False{}, {==}, ok, la, St.If.no{{==}}}

def said_more(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -a: Bool, -b: Bool, s: St.Said<c, w, m, r, {b == True{} : Bool}>, f: {b == True{} : Bool} -> {a == True{} : Bool}) -> St.Said<c, w, m, r, {a == True{} : Bool}>:
  match s:
    case St.Said{w2, m2, b1, e, ok, la, St.If.no{h}}:
      St.Said{w2, m2, b1, e, ok, la, St.If.no{h}}
    case St.Said{w2, m2, b1, e, ok, la, St.If.yes{St.May.dead{h}}}:
      St.Said{w2, m2, b1, e, ok, la, St.If.yes{St.May.dead{h}}}
    case St.Said{w2, m2, b1, e, ok, la, St.If.yes{St.May.yes{h}}}:
      St.Said{w2, m2, b1, e, ok, la, St.If.yes{St.May.yes{f(h)}}}

# the first label is not k
def has_not(-NN: Mg.Names, n: Tw.Names<NN>, +a: U32, +k: U32, -js: List<&2, Mg.Name>, h: {Th.Names.has(js, Mg.Names.get(NN, k)) == True{} : Bool}) -> {Th.Names.has(Con{Mg.Names.get(NN, a), js}, Mg.Names.get(NN, k)) == True{} : Bool}:
  match n:
    case Tw.Names{+M, +e}:
      %Equal.sym(Bool, Th.Names.has(js, Mg.Names.get(NN, k)), True{}, h) : {Bool.or(Sd.Name.is_eq(Mg.Names.get(NN, a), Mg.Names.get(NN, k)), _) == True{} : Bool}
      %e : {Bool.or(Sd.Name.is_eq(Mg.Names.get(_, a), Mg.Names.get(_, k)), True{}) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(Mg.Names.get(M, a), Mg.Names.get(M, k)))

def has_yes(-NN: Mg.Names, n: Tw.Names<NN>, +a: U32, +k: U32, -js: List<&2, Mg.Name>, h: {U32.is_eq(a, k) == True{} : Bool}) -> {Th.Names.has(Con{Mg.Names.get(NN, a), js}, Mg.Names.get(NN, k)) == True{} : Bool}:
  %Equal.sym(U32, a, k, Q.eq.of(a, k, h)) : {Bool.or(Sd.Name.is_eq(Mg.Names.get(NN, _), Mg.Names.get(NN, k)), Th.Names.has(js, Mg.Names.get(NN, k))) == True{} : Bool}
  %Equal.sym(Bool, Sd.Name.is_eq(Mg.Names.get(NN, k), Mg.Names.get(NN, k)), True{}, same_name(NN, n, k)) : {Bool.or(_, Th.Names.has(js, Mg.Names.get(NN, k))) == True{} : Bool}
  {==}

def has_step(
  n: Nat, b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +a: U32, +t: U32, +k: U32, -js: List<&2, Mg.Name>, eb: {U32.is_eq(a, k) == b : Bool},
  rec: St.Said<c, w, m, S.Labels.has.go(n, S.Seek{Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t}, k), {Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>
) -> St.Said<c, w, m, S.Labels.has.go(n, S.Seek{Bool.pick(Nat, b, 1n, Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n)), St.st(m), t}, k), {Th.Names.has(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>:
  match n b:
    case +n False{}:
      said_more(c, w, m, S.Labels.has.go(n, S.Seek{Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t}, k), Th.Names.has(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)), Th.Names.has(js, Mg.Names.get(St.Ctx.N(c), k)), rec,
        h => has_not(St.Ctx.N(c), Tw.names(c, w, m, ok), a, k, js, h))
    case 0n True{}:
      not_said(c, w, m, {Th.Names.has(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}, Si.halts(c, w, m, ok))
    case 1n+_ True{}:
      St.Said{w, m, True{}, {==}, ok, Si.refl(w, m), St.If.yes{St.May.yes{has_yes(St.Ctx.N(c), Tw.names(c, w, m, ok), a, k, js, eb)}}}

def has_go(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +k: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(t), ks>
) -> St.Said<c, w, m, S.Labels.has.go(n, S.Seek{Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t}, k), {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>:
  match n p:
    case 0n _:
      not_said(c, w, m, {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}, Si.halts(c, w, m, ok))
    case 1n+n Mg.Labs.none{ex, eq}:
      %Equal.sym(U32, S.Ref.at(t), 0, ex) : St.Said<c, w, m, S.Labels.has.go(1n+n, S.Seek{Bool.pick(Nat, U32.is_zero(_), 2n, 0n), St.st(m), t}, k), {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>
      St.Said{w, m, False{}, {==}, ok, Si.refl(w, m), St.If.no{{==}}}
    case 1n++n Mg.Labs.more{+mm, +a, +b, +cc, +js, +in, km, na, ne, p, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, Con{Mg.Names.get(St.Ctx.N(c), a), js}, eq) : St.Said<c, w, m, S.Labels.has.go(1n+n, S.Seek{Bool.pick(Nat, U32.is_zero(S.Ref.at(t)), 2n, 0n), St.st(m), t}, k), {Th.Names.has(_, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>
      %Equal.sym(Bool, U32.is_zero(S.Ref.at(t)), False{}, ne) : St.Said<c, w, m, S.Labels.has.go(1n+n, S.Seek{Bool.pick(Nat, _, 2n, 0n), St.st(m), t}, k), {Th.Names.has(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, view_in(c, w, m, ok, t, mm, a, b, cc, in)) : St.Said<c, w, m, S.Labels.has.go(n, S.Seek.next(_, k), k), {Th.Names.has(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>
      has_step(n, U32.is_eq(a, k), c, w, m, ok, a, b, k, js, {==}, has_go(n, c, w, m, ok, b, k, js, p))

# Without k
# ---------

def none_left(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -ks: List<&2, Mg.Name>, hc: {St.Ctx.checks(c) == True{} : Bool}, h: Si.Halts<c, w, m, S.St.halt(St.st(m))>) -> Listed<c, w, m, (S.St.halt(St.st(m)), 0), ks>:
  match h:
    case Si.Halts{+m2, e, ok, la, o}:
      %Equal.sym(S.St, S.St.halt(St.st(m)), St.st(m2), e) : Listed<c, w, m, (_, 0), ks>
      Listed{w, m2, 0, Nil{}, {==}, ok, la, Mg.Labs.none{{==}, {==}}, {==}, older_check(c, 0, hc), St.May.dead{o}}

def erase_yes(-NN: Mg.Names, n: Tw.Names<NN>, +a: U32, +k: U32, -js: List<&2, Mg.Name>, h: {U32.is_eq(a, k) == True{} : Bool}) -> {js == Th.Names.erase(Con{Mg.Names.get(NN, a), js}, Mg.Names.get(NN, k)) : List<&2, Mg.Name>}:
  %Equal.sym(U32, a, k, Q.eq.of(a, k, h)) : {js == Th.Names.erase.if(Sd.Name.is_eq(Mg.Names.get(NN, _), Mg.Names.get(NN, k)), Mg.Names.get(NN, _), js, Th.Names.erase(js, Mg.Names.get(NN, k))) : List<&2, Mg.Name>}
  %Equal.sym(Bool, Sd.Name.is_eq(Mg.Names.get(NN, k), Mg.Names.get(NN, k)), True{}, same_name(NN, n, k)) : {js == Th.Names.erase.if(_, Mg.Names.get(NN, k), js, Th.Names.erase(js, Mg.Names.get(NN, k))) : List<&2, Mg.Name>}
  {==}

def may_erase(-m: St.M, -m2: St.M, -w: Mg.Rows, -w2: Mg.Rows, -l2: List<&2, Mg.Name>, -l1: List<&2, Mg.Name>, -g: Mg.Name, -js: List<&2, Mg.Name>, -f: Mg.Name, h: {Sd.Name.is_eq(g, f) == False{} : Bool}, a: St.May<m2, {l2 == Con{g, l1} : List<&2, Mg.Name>}>, b: St.May<m2, {l1 == Th.Names.erase(js, f) : List<&2, Mg.Name>}>) -> St.May<m2, {l2 == Th.Names.erase(Con{g, js}, f) : List<&2, Mg.Name>}>:
  match a b:
    case St.May.dead{e} _:
      St.May.dead{e}
    case _ St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{
        (%Equal.sym(Bool, Sd.Name.is_eq(g, f), False{}, h) : {l2 == Th.Names.erase.if(_, g, js, Th.Names.erase(js, f)) : List<&2, Mg.Name>};
         %y : {l2 == Con{g, _} : List<&2, Mg.Name>};
         x)}

def put_done(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, -r: S.St & U32, -g: Mg.Name, -l1: List<&2, Mg.Name>, -js: List<&2, Mg.Name>, -f: Mg.Name, h: {Sd.Name.is_eq(g, f) == False{} : Bool},
  q: St.May<m1, {l1 == Th.Names.erase(js, f) : List<&2, Mg.Name>}>, a: Listed<c, w1, m1, r, Con{g, l1}>
) -> Listed<c, w, m, r, Th.Names.erase(Con{g, js}, f)>:
  match a:
    case Listed{w2, +m2, t, +l2, e, ok, +la2, p, tt, ot, q2}:
      Listed{w2, m2, t, l2, e, ok, Si.trans(w, m, w1, m1, w2, m2, la, la2), p, tt, ot, may_erase(m, m2, w, w2, l2, l1, g, js, f, h, q2, Si.may(w1, m1, w2, m2, {l1 == Th.Names.erase(js, f) : List<&2, Mg.Name>}, la2, q))}

# the first label j stays
def put(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +j: U32, -r: S.St & U32, -js: List<&2, Mg.Name>, -f: Mg.Name, h: {Sd.Name.is_eq(Mg.Names.get(St.Ctx.N(c), j), f) == False{} : Bool}, hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool},
  a: Listed<c, w, m, r, Th.Names.erase(js, f)>
) -> Listed<c, w, m, S.Labels.put(j, r), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), j), js}, f)>:
  match a:
    case Listed{w1, +m1, +t, +l1, e, +ok, la, p, tt, ot, q}:
      %Equal.sym(S.St & U32, r, (St.st(m1), t), e) : Listed<c, w, m, S.Labels.put(j, _), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), j), js}, f)>
      put_done(c, w, m, w1, m1, la, S.Mk(St.st(m1), 24, 0, j, t, 0, 0), Mg.Names.get(St.Ctx.N(c), j), l1, js, f, h, q, label(c, w1, m1, ok, j, t, l1, p, tt, hj, ot))

def erase_step(
  +n: Nat, b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +a: U32, +t: U32, +k: U32, +js: List<&2, Mg.Name>, eb: {U32.is_eq(a, k) == b : Bool},
  +hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, +ha: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, +hc: {St.Ctx.checks(c) == True{} : Bool}, tt: {S.Ref.is_closed(t) == True{} : Bool}, +p: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(t), js>,
  rec: Listed<c, w, m, S.Labels.erase.go(n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(js, Mg.Names.get(St.Ctx.N(c), k))>
) -> Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase{Bool.pick(Nat, b, 1n, 0n), St.st(m), a, t}, k), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k))>:
  match b:
    case True{}:
      Listed{w, m, t, js, {==}, ok, Si.refl(w, m), p, tt, older_check(c, t, hc), St.May.yes{erase_yes(St.Ctx.N(c), Tw.names(c, w, m, ok), a, k, js, eb)}}
    case False{}:
      put(c, w, m, a, S.Labels.erase.go(n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), js, Mg.Names.get(St.Ctx.N(c), k), other_name(St.Ctx.N(c), Tw.names(c, w, m, ok), names_ok(c, w, m, ok), a, k, ha, hk, eb), ha, rec)

def nil_erase(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +hc: {St.Ctx.checks(c) == True{} : Bool}, -v: S.View, u: Viewed<m, v>) -> Listed<c, w, m, S.Labels.erase.go(n, S.Erase.at(v, True{}, k), k), Nil{}>:
  match n u:
    case 0n Viewed{+mm, +a, +b, +cc, e}:
      %Equal.sym(S.View, v, S.View{St.st(m), mm, a, b, cc}, e) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(_, True{}, k), k), Nil{}>
      none_left(c, w, m, Nil{}, hc, Si.halts(c, w, m, ok))
    case 1n++n1 Viewed{+mm, +a, +b, +cc, e}:
      %Equal.sym(S.View, v, S.View{St.st(m), mm, a, b, cc}, e) : Listed<c, w, m, S.Labels.erase.go(1n+n1, S.Erase.at(_, True{}, k), k), Nil{}>
      Listed{w, m, 0, Nil{}, {==}, ok, Si.refl(w, m), Mg.Labs.none{{==}, {==}}, {==}, older_check(c, 0, hc), St.May.yes{{==}}}

def erase_go(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +t: U32, +k: U32, -ks: List<&2, Mg.Name>, p: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(t), ks>,
  +hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, +hc: {St.Ctx.checks(c) == True{} : Bool}
) -> Listed<c, w, m, S.Labels.erase.go(n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(ks, Mg.Names.get(St.Ctx.N(c), k))>:
  match n p:
    case 0n Mg.Labs.none{ex, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, Nil{}, eq) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(_, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(U32, S.Ref.at(t), 0, ex) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(_), k), k), Th.Names.erase(Nil{}, Mg.Names.get(St.Ctx.N(c), k))>
      nil_erase(0n, c, w, m, ok, k, hc, S.Row.view(St.st(m), t), view_any(m, t))
    case 1n++n Mg.Labs.none{ex, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, Nil{}, eq) : Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(_, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(U32, S.Ref.at(t), 0, ex) : Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(_), k), k), Th.Names.erase(Nil{}, Mg.Names.get(St.Ctx.N(c), k))>
      nil_erase(1n+n, c, w, m, ok, k, hc, S.Row.view(St.st(m), t), view_any(m, t))
    case 0n Mg.Labs.more{+mm, +a, +b, +cc, +js, in, km, na, ne, p, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, Con{Mg.Names.get(St.Ctx.N(c), a), js}, eq) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(_, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(Bool, U32.is_zero(S.Ref.at(t)), False{}, ne) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(S.Row.view(St.st(m), t), _, k), k), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, view_in(c, w, m, ok, t, mm, a, b, cc, in)) : Listed<c, w, m, S.Labels.erase.go(0n, S.Erase.at(_, False{}, k), k), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k))>
      none_left(c, w, m, Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k)), hc, Si.halts(c, w, m, ok))
    case 1n++n Mg.Labs.more{+mm, +a, +b, +cc, +js, +in, km, na, ne, +p, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, Con{Mg.Names.get(St.Ctx.N(c), a), js}, eq) : Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase.at(S.Row.view(St.st(m), t), U32.is_zero(S.Ref.at(t)), k), k), Th.Names.erase(_, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(Bool, U32.is_zero(S.Ref.at(t)), False{}, ne) : Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase.at(S.Row.view(St.st(m), t), _, k), k), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k))>
      %Equal.sym(S.View, S.Row.view(St.st(m), t), S.View{St.st(m), mm, a, b, cc}, view_in(c, w, m, ok, t, mm, a, b, cc, in)) : Listed<c, w, m, S.Labels.erase.go(1n+n, S.Erase.at(_, False{}, k), k), Th.Names.erase(Con{Mg.Names.get(St.Ctx.N(c), a), js}, Mg.Names.get(St.Ctx.N(c), k))>
      erase_step(n, U32.is_eq(a, k), c, w, m, ok, a, b, k, js, {==}, hk, na, hc, rest_closed(c, w, m, ok, S.Ref.at(t), mm, a, b, cc, in, km), p, erase_go(n, c, w, m, ok, b, k, js, p, hk, hc))

# The enum
# --------

def enu_of(T: Bk.Term) -> List<&2, Mg.Name>:
  match T:
    case Bk.Term.Enu{ks}:
      ks
    case _:
      Nil{}

def labs_view(-NN: Mg.Names, -w: Mg.Rows, -t: U32, -ks: List<&2, Mg.Name>, v: Mg.ViewL<NN, w, t, Bk.Term.Enu{ks}>) -> Mg.Labs<NN, w, S.Ref.at(t), ks>:
  match v:
    case Mg.ViewL{js, ok, p, eq}:
      %Equal.sym(List<&2, Mg.Name>, ks, js, Equal.cong(Bk.Term, List<&2, Mg.Name>, enu_of, Bk.Term.Enu{ks}, Bk.Term.Enu{js}, eq)) : Mg.Labs<NN, w, S.Ref.at(t), _>
      p

# a number of the kind of an enum has its labels
def labs_of(-NN: Mg.Names, -w: Mg.Rows, +t: U32, -ks: List<&2, Mg.Name>, p: Mg.Is<NN, w, t, Bk.Term.Enu{ks}>, h: {S.Ref.is(t, S.K.ENU()) == True{} : Bool}) -> Mg.Labs<NN, w, S.Ref.at(t), ks>:
  labs_view(NN, w, t, ks, Mg.Is.view(NN, w, t, Bk.Term.Enu{ks}, p, 20n, Equal.cong(U32, Nat, x => U32.to_nat(x), S.Ref.kind(t), 20, Q.eq.of(S.Ref.kind(t), 20, h))))

def enum_as(-NN: Mg.Names, -w: Mg.Rows, -t: U32, +e: U32, +js: List<&2, Mg.Name>, -a: U32, -l: U32, -b: Bool, el: {l == 0 : U32}, ea: {S.Ref.at(t) == a : U32}, r: B.RefIs<e, 20, a, l, b>, p: Mg.Labs<NN, w, S.Ref.at(t), js>) -> Mg.Is<NN, w, e, Bk.Term.Enu{js}>:
  match r:
    case B.RefIs{ek, ea2, el2, en}:
      Mg.Is.labs{js, (%Equal.sym(U32, S.Ref.kind(e), 20, ek) : {Mg.Form(U32.to_nat(_)) == 6n : Nat}; {==}), Si.zero_closed(e, Equal.trans(U32, S.Ref.loose(e), l, 0, el2, el)),
        (%Equal.sym(U32, S.Ref.at(e), S.Ref.at(t), Equal.trans(U32, S.Ref.at(e), a, S.Ref.at(t), ea2, Equal.sym(U32, S.Ref.at(t), a, ea))) : Mg.Labs<NN, w, _, js>; p), {==}}

def may_enum(-m: St.M, -js: List<&2, Mg.Name>, -ks: List<&2, Mg.Name>, q: St.May<m, {js == ks : List<&2, Mg.Name>}>) -> St.May<m, {Bk.Term.Enu{js} == Bk.Term.Enu{ks} : Bk.Term}>:
  match q:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x}:
      St.May.yes{Equal.cong(List<&2, Mg.Name>, Bk.Term, l => Bk.Term.Enu{l}, js, ks, x)}

def enum_ran(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -ks: List<&2, Mg.Name>, +hc: {St.Ctx.checks(c) == True{} : Bool}, a: Listed<c, w, m, r, ks>) -> St.Ran<c, w, m, S.Labels.erase.enum(r), T => {Mg.Term.loose(T) == 0n : Nat}, T => {T == Bk.Term.Enu{ks} : Bk.Term}>:
  match a:
    case Listed{w2, m2, +t, +js, e, ok, la, p, tt, ot, q}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : St.Ran<c, w, m, S.Labels.erase.enum(_), T => {Mg.Term.loose(T) == 0n : Nat}, T => {T == Bk.Term.Enu{ks} : Bk.Term}>
      St.Ran{w2, m2, S.Labels.enum(t), Bk.Term.Enu{js}, {==}, ok, la,
        enum_as(St.Ctx.N(c), w2, t, S.Labels.enum(t), js, S.Ref.at(t), S.Ref.loose(t), Mg.Ref.is_new(t), U.zero.eq(S.Ref.loose(t), Si.closed_zero(t, tt)), {==}, B.enum_is(t), p),
        older_check(c, S.Labels.enum(t), hc), {==}, may_enum(m2, js, ks, q)}

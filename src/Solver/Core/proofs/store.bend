import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./array.bend as Ar
import ./state.bend as St
import ./store_two.bend as Tw
import ./store_mat.bend as Ma
import ./store_suc.bend as Uc
import ./store_ops.bend as Op
import ./store_bits.bend as B
import ./store_fill.bend as Fi
import ./store_grow.bend as Gr
import ./store_is.bend as Si
import ./store_name.bend as Nm

# The laws of the store
# =====================

# Numbers with no row
# -------------------

# T needs no index around it
def Tight(-T: Bk.Term) -> Data:
  {Mg.Term.loose(T) == 0n : Nat}

# a number that needs no index, by its bits, is of such a term
def is_tight(-c: St.Ctx, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), h: {S.Ref.is_closed(t) == True{} : Bool}) -> Tight(T):
  Si.tight(St.Ctx.N(c), w, t, T, p, h)

def tight_is(-c: St.Ctx, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), h: Tight(T)) -> {S.Ref.is_closed(t) == True{} : Bool}:
  Si.closed(St.Ctx.N(c), w, t, T, p, h)

# without bit 31, no free variable is in T: no name of N is the name of one
def is_old(-c: St.Ctx, -w: Mg.Rows, no: St.NamesOk<St.Ctx.N(c)>, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), h: {Mg.Ref.is_new(t) == False{} : Bool}) -> {Mg.Term.below(T, 0n) == True{} : Bool}:
  Si.old(St.Ctx.N(c), no, w, t, T, p, h)

# a number stands for one term
def is_one(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -t: U32, -T: Bk.Term, -T2: Bk.Term, p: St.Is(c, w, t, T), p2: St.Is(c, w, t, T2)) -> {T == T2 : Bk.Term}:
  Si.one(St.Ctx.N(c), St.Ctx.checks(c), w, St.M.rows(m), St.ok_rows(c, w, m, ok), t, T, T2, p, p2)

def is_rfl(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.RFL(), Bk.Term.Rfl{}):
  Mg.Is.leaf{{==}, {==}, {==}}

def is_efq(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.EFQ(), Bk.Term.Efq{}):
  Mg.Is.leaf{{==}, {==}, {==}}

def is_empty(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.EMPTY(), Bk.Term.Enu{Nil{}}):
  Mg.Is.labs{Nil{}, {==}, {==}, Mg.Labs.none{{==}, {==}}, {==}}

def is_ref(-c: St.Ctx, -w: Mg.Rows, +k: U32, h: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, h2: {U32.is_lt(k, 16777216) == True{} : Bool}) -> St.Is(c, w, S.Ref.ref(k), Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k)}):
  Si.made_ref(St.Ctx.N(c), w, S.Ref.ref(k), k, B.leaf_is(3, k, B.shape5(3, {==}, B.bits(3)), Si.shape_lt(k, h2)), h)

def is_lab(-c: St.Ctx, -w: Mg.Rows, +k: U32, h: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, h2: {U32.is_lt(k, 16777216) == True{} : Bool}) -> St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), k)}):
  Si.made_lab(St.Ctx.N(c), w, S.Ref.lab(k), k, B.leaf_is(15, k, B.shape5(15, {==}, B.bits(15)), Si.shape_lt(k, h2)), h)

def is_free(-c: St.Ctx, -w: Mg.Rows, +l: U32, h: {U32.is_lt(l, 16777216) == True{} : Bool}) -> St.Is(c, w, S.Ref.free(l), Bk.Term.Ref{Mg.Free.name(l)}):
  Si.made_free(St.Ctx.N(c), w, S.Ref.free(l), l, B.free_is(l, Si.shape_lt(l, h)))

def is_var(-c: St.Ctx, -w: Mg.Rows, +i: U32, +h: {U32.is_lt(i, S.LEVELS()) == True{} : Bool}) -> St.Is(c, w, S.Ref.var(i), Bk.Term.Var{U32.to_nat(i)}):
  Si.made_var(St.Ctx.N(c), w, S.Ref.var(i), i, B.var_is(i, U32.min(U32.inc(i), 3), Si.shape_lt(i, Q.lt.trans(i, S.LEVELS(), 16777216, h, {==})), Fi.min_shape(U32.inc(i))), h)

# the kind of a number says what its term is, with the parts of its row: Mg.Is.view. The names of its labels
# and defs, and what a free variable is, by the bits
type Leafed<-c: St.Ctx, -t: U32, -T: Bk.Term> is Data:
  Leafed{ok: {Mg.Leaf.ok(St.Ctx.N(c), Mg.Knd(t), t) == True{} : Bool}, eq: {T == Mg.Leaf(St.Ctx.N(c), Mg.Knd(t), S.Ref.at(t)) : Bk.Term}}

# numbers of names that differ are of names that differ
def name_ne(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: {Mg.Names.has(St.Ctx.N(c), i) == True{} : Bool}, hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, h: {Mg.Names.get(St.Ctx.N(c), i) == Mg.Names.get(St.Ctx.N(c), j) : Mg.Name}) -> {i == j : U32}:
  Si.differ(St.Ctx.N(c), no, i, j, hi, hj, h)

# the number of a name has 24 bits, for the table of the defs has a place for each
def name_small(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +ok: St.Ok<c, w, m>, +k: U32, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}) -> {U32.is_lt(k, 16777216) == True{} : Bool}:
  Nm.name_small(c, w, m, ok, k, hk)

# Steps
# -----

# no step is left
type Over<-m: St.M, -b: Bool> is Data:
  Over.no{e: {b == False{} : Bool}}
  Over.yes{e: {U32.is_zero(St.M.left(m)) == True{} : Bool}}

type Ticked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool> is Data:
  Ticked{m2: St.M, b: Bool, e: {r == (St.st(m2), b) : S.St & Bool}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: Over<m2, b>}

def over(-m: St.M, b: Bool, +e: {U32.is_zero(St.M.left(m)) == b : Bool}) -> Over<m, b>:
  match b:
    case True{}:
      Over.yes{e}
    case False{}:
      Over.no{{==}}

def tick(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Ticked<c, w, m, S.St.tick(St.st(m))>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      +dd = Op.step_dead(U32.is_zero(left), left)
      Ticked{St.M{rows, heads, mask, weak, n, g, new, l, v}, U32.is_zero(l), {==},
        Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, l, Op.step_le(U32.is_zero(left), left, {==}), dd),
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(l), dd), {==}, {==}},
        over(St.M{rows, heads, mask, weak, n, g, new, l, v}, U32.is_zero(l), {==})}

type Halted<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Halted{m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Halted<c, w, m, S.St.halt(St.st(m))>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      Halted{
        St.M{rows, heads, mask, weak, n, g, new, 0, v}, {==}, Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, 0, Si.zero_le(U32.to_nat(left)), Si.no_steps(U32.is_zero(left))),
        St.Later{Mg.Ext.same{{==}}, St.Kept.none{{==}}, {==}, {==}}, {==}}

def left(+m: St.M) -> {S.St.left(St.st(m)) == (St.st(m), St.M.left(m)) : S.St & U32}:
  Si.left_is(m)

def later_refl(-w: Mg.Rows, -m: St.M) -> St.Later<w, m, w, m>:
  Si.refl(w, m)

def later_trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  Si.trans(w, m, w2, m2, w3, m3, a, b)

def is_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, dd, em, eo}:
      Mg.Is.up(St.Ctx.N(c), w, w2, x, t, T, p)

def may_later(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -P: Data, a: St.Later<w, m, w2, m2>, p: St.May<m, P>) -> St.May<m2, P>:
  Si.may(w, m, w2, m2, P, a, p)

# Making a term
# -------------
#
# Each part stands for a term; while the book is read none of them has bit 31 (St.Older). The number that comes
# back stands for the term of these parts, while there are steps. P of Ran: it needs an index only if the
# parts do.

# how many binders are around the second part
def Dep(k: Nat) -> Nat:
  Mg.Dep(k)

# a term that a step made, or {==}: so its indexes and its free variables are those of X, or none
type Made<-T: Bk.Term, -X: Bk.Term> is Data:
  Made.is{e: {T == X : Bk.Term}}
  Made.rfl{e: {T == Bk.Term.Rfl{} : Bk.Term}}

def made(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X: Bk.Term) -> Data:
  St.Ran<c, w, m, r, T => Made<T, X>, T => {T == X : Bk.Term}>

def done(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -X: Bk.Term, x: Tw.Term<X>, g: Tw.Done<c, w, m, r, X>) -> made(c, w, m, r, X):
  match x g:
    case _ Tw.Done.dead{w2, m2, e, ok, la, ol, el}:
      St.Ran{w2, m2, S.RFL(), Bk.Term.Rfl{}, e, ok, la, is_rfl(c, w2), ol, Made.rfl{{==}}, St.May.dead{el}}
    case Tw.Term{T, +eT} Tw.Done.yes{w2, m2, t, e, ok, la, ol, pt}:
      St.Ran{w2, m2, t, T, e, ok, la, (%Equal.sym(Bk.Term, T, X, eT) : St.Is(c, w2, t, _); pt), ol, Made.is{eT}, St.May.yes{eT}}

def old_if(b: Bool, -c: St.Ctx, -w: Mg.Rows, no: St.NamesOk<St.Ctx.N(c)>, +t: U32, +T: Bk.Term, p: St.Is(c, w, t, T), e: {Mg.Ref.is_new(t) == b : Bool}) -> {Bool.or(b, Mg.Term.below(T, 0n)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      is_old(c, w, no, t, T, p, e)

def old(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, +t: U32, +T: Bk.Term, p: St.Is(c, w, t, T)) -> Tw.Old(t, T):
  match ok:
    case St.Ok{no, x0, d, hd, fr, rk, en, ro, hs, ws, nw, gb, mk, ml, wk}:
      old_if(Mg.Ref.is_new(t), c, w, no, t, T, p, {==})

# two parts, a and b, at the kinds with Form 3
def mk_two(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B),
  oa: St.Older(c, a), ob: St.Older(c, b), hb: {Mg.Row.ab.ok(k, q, a, B) == True{} : Bool}
) -> made(c, w, m, S.Mk.two(St.st(m), U32.from_nat(k), q, a, b, U32.from_nat(Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, B)):
  done(c, w, m, S.Mk.two(St.st(m), U32.from_nat(k), q, a, b, U32.from_nat(Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, B),
    Tw.term_two(St.Ctx.N(c), Tw.names(c, w, m, ok), k, q, a, A, B), Tw.two(c, w, m, ok, k, q, a, b, A, B, f, hq, pa, pb, oa, ob, old(c, w, m, ok, a, A, pa), old(c, w, m, ok, b, B, pb), hb))

def mk_app(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), oa: St.Older(c, a), ob: St.Older(c, b)
) -> made(c, w, m, S.Mk.app(St.st(m), q, a, b), Bk.Term.App{Mg.Quan.of(q), A, B}):
  done(c, w, m, S.Mk.app(St.st(m), q, a, b), Bk.Term.App{Mg.Quan.of(q), A, B}, Tw.Term{Bk.Term.App{Mg.Quan.of(q), A, B}, {==}},
    Op.app_if(Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL())), c, w, m, ok, q, a, b, A, B, hq, pa, pb, oa, ob, old(c, w, m, ok, a, A, pa), old(c, w, m, ok, b, B, pb), {==}))

# one part a, at the kinds with Form 1
def mk_one(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term,
  f: {Mg.Form(k) == 1n : Nat}, hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> made(c, w, m, S.Mk.one(St.st(m), U32.from_nat(k), q, a, U32.from_nat(Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A)):
  done(c, w, m, S.Mk.one(St.st(m), U32.from_nat(k), q, a, U32.from_nat(Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A),
    Tw.term_one(St.Ctx.N(c), Tw.names(c, w, m, ok), k, q, a, A), Op.one(c, w, m, ok, k, q, a, A, f, hq, pa, oa, old(c, w, m, ok, a, A, pa)))

# three parts, at the kinds with Form 5
def mk_three(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +a: U32, +b: U32, +d: U32, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term,
  f: {Mg.Form(k) == 5n : Nat}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), +pd: St.Is(c, w, d, D), oa: St.Older(c, a), ob: St.Older(c, b), od: St.Older(c, d)
) -> made(c, w, m, S.Mk.three(St.st(m), U32.from_nat(k), a, b, d, U32.from_nat(Dep(k))), Mg.Made3(k, A, B, D)):
  done(c, w, m, S.Mk.three(St.st(m), U32.from_nat(k), a, b, d, U32.from_nat(Dep(k))), Mg.Made3(k, A, B, D), Tw.Term{Mg.Made3(k, A, B, D), {==}},
    Op.three(c, w, m, ok, k, a, b, d, A, B, D, f, pa, pb, pd, oa, ob, od, old(c, w, m, ok, a, A, pa), old(c, w, m, ok, b, B, pb), old(c, w, m, ok, d, D, pd)))

def mk_mat(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  hj: {Mg.Names.has(St.Ctx.N(c), j) == True{} : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), oa: St.Older(c, a), ob: St.Older(c, b)
) -> made(c, w, m, S.Mk.mat(St.st(m), j, a, b), Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, B}):
  +h = hj
  +p = pa
  +q = pb
  done(c, w, m, S.Mk.mat(St.st(m), j, a, b), Bk.Term.Mat{Mg.Names.get(St.Ctx.N(c), j), A, B}, Tw.term_two(St.Ctx.N(c), Tw.names(c, w, m, ok), 11n, 0, j, A, B),
    Ma.mat(c, w, m, ok, j, a, b, A, B, h, p, q, oa, ob, old(c, w, m, ok, a, A, p), old(c, w, m, ok, b, B, q)))

# the variable of the level l with the value x
def mk_flt(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +A: Bk.Term,
  hl: {U32.is_lt(l, 16777216) == True{} : Bool}, pa: St.Is(c, w, a, A), ta: Tight(A), ba: {Mg.Term.below(A, U32.to_nat(l)) == True{} : Bool}, oa: St.Older(c, a)
) -> made(c, w, m, S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0), A):
  +p = pa
  done(c, w, m, S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0), A, Tw.Term{A, {==}},
    Ma.flt(c, w, m, ok, l, a, A, Ma.small_new(l, Si.shape_lt(l, hl)), p, ta, ba, oa, old(c, w, m, ok, a, A, p)))

# n successors of X, with the names of N
def Suced(+c: St.Ctx, n: U32, X: Bk.Term) -> Bk.Term:
  Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X)

def mk_suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term,
  hn: {U32.is_lt(n, 2147483648) == True{} : Bool}, pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> made(c, w, m, S.Mk.suc(St.st(m), n, a), Suced(c, n, A)):
  +p = pa
  done(c, w, m, S.Mk.suc(St.st(m), n, a), Suced(c, n, A), Tw.term_one(St.Ctx.N(c), Tw.names(c, w, m, ok), 14n, 0, n, A),
    Uc.suc(c, w, m, ok, n, a, A, hn, p, oa, old(c, w, m, ok, a, A, p)))

def mk_tup(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  hq: {S.Mask.keep(q) == q : U32}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), oa: St.Older(c, a), ob: St.Older(c, b)
) -> made(c, w, m, S.Mk.tup(St.st(m), q, a, b), Bk.Term.Tup{Mg.Quan.of(q), A, B}):
  done(c, w, m, S.Mk.tup(St.st(m), q, a, b), Bk.Term.Tup{Mg.Quan.of(q), A, B}, Tw.Term{Bk.Term.Tup{Mg.Quan.of(q), A, B}, {==}},
    Uc.tup(c, w, m, ok, q, a, b, A, B, hq, pa, pb, oa, ob))

# Pairs in parts
# --------------

# A and B are the parts of X, while there are steps
type Parted<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.Parts, -X: Bk.Term> is Data:
  # the term is no pair, as far as its number says
  Parted.no{q: U32, a: U32, b: U32, e: {r == S.Parts{St.st(m), q, a, b} : S.Parts}, h: {U32.is_lt(q, 3) == False{} : Bool}}
  Parted.yes{
    -w2: Mg.Rows, m2: St.M, q: U32, a: U32, b: U32, A: Bk.Term, B: Bk.Term, e: {r == S.Parts{St.st(m2), q, a, b} : S.Parts},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, hq: {U32.is_lt(q, 3) == True{} : Bool}, pa: St.Is(c, w2, a, A), pb: St.Is(c, w2, b, B),
    ta: {Nat.is_le(Mg.Term.loose(A), Mg.Term.loose(X)) == True{} : Bool}, tb: {Nat.is_le(Mg.Term.loose(B), Mg.Term.loose(X)) == True{} : Bool},
    h: St.May<m2, {X == Bk.Term.Tup{Mg.Quan.of(q), A, B} : Bk.Term}>}

def parts(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), ox: St.Older(c, x)
) -> Parted<c, w, m, S.Parts.of(St.st(m), x), X>:
  {==}

# Labels
# ------

# the enum x has the label of the name k, when the answer is True
def labels_has(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +k: U32, -ks: List<&2, Mg.Name>, px: St.Is(c, w, x, Bk.Term.Enu{ks})
) -> St.Said<c, w, m, S.Labels.has(St.st(m), x, k), {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>:
  {==}

def labels_erase(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +k: U32, -ks: List<&2, Mg.Name>, px: St.Is(c, w, x, Bk.Term.Enu{ks}),
  hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, ox: St.Older(c, x), hc: {St.Ctx.checks(c) == True{} : Bool}
) -> St.Ran<c, w, m, S.Labels.erase(St.st(m), x, k), T => Tight(T), T => {T == Bk.Term.Enu{Th.Names.erase(ks, Mg.Names.get(St.Ctx.N(c), k))} : Bk.Term}>:
  {==}

# the number that comes back is a list of labels: those of ks and one before them, while there are steps
type Listed<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & U32, -ks: List<&2, Mg.Name>> is Data:
  Listed{
    -w2: Mg.Rows, m2: St.M, t: U32, js: List<&2, Mg.Name>, e: {r == (St.st(m2), t) : S.St & U32}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    p: Mg.Labs<St.Ctx.N(c), w2, S.Ref.at(t), js>, tt: {S.Ref.is_closed(t) == True{} : Bool}, ot: St.Older(c, t),
    q: St.May<m2, {js == ks : List<&2, Mg.Name>}>}

def mk_label(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +x: U32, +ks: List<&2, Mg.Name>, px: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(x), ks>,
  tx: {S.Ref.is_closed(x) == True{} : Bool}, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, ox: St.Older(c, x)
) -> Listed<c, w, m, S.Mk(St.st(m), 24, 0, k, x, 0, 0), Con{Mg.Names.get(St.Ctx.N(c), k), ks}>:
  {==}

# The terms that each book has first
# ----------------------------------

# so: no def has the name of a free variable, or one in its body. The table does not say it, for ds may have more defs
type Base<-c: St.Ctx> is Data:
  Base{
    so: Fr.Solid(St.Ctx.ds(c)),
    t1: St.Is(c, St.Ctx.w0(c), S.T1(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q1{})}}),
    t2: St.Is(c, St.Ctx.w0(c), S.T2(), Bk.Term.Typ{Bk.Term.Lab{Ev.Quan.name(Bk.Quan.Q2{})}}),
    qs: St.Is(c, St.Ctx.w0(c), S.QS(), Bk.Term.Enu{Th.Names.quans()}),
    ze: St.Is(c, St.Ctx.w0(c), S.ZERO(), Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 6)}, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), 4)}})}

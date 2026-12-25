import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Compiler/shared/wasm/kit.bend as K2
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
import ./store_labels.bend as La
import ./store_mk.bend as Mk
import ./store_parts.bend as Pr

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
  Mg.Is.leaf{{==}, {==}, {==}, {==}}

def is_efq(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.EFQ(), Bk.Term.Efq{}):
  Mg.Is.leaf{{==}, {==}, {==}, {==}}

def is_empty(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.EMPTY(), Bk.Term.Enu{Nil{}}):
  Mg.Is.labs{Nil{}, {==}, {==}, Mg.Labs.none{{==}, {==}}, {==}}

def is_ref(-c: St.Ctx, -w: Mg.Rows, +k: U32, h: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, h2: {U32.is_lt(k, 16777216) == True{} : Bool}, cu: {Mg.Names.cut(St.Ctx.N(c), k) == False{} : Bool}) -> St.Is(c, w, S.Ref.ref(k), Bk.Term.Ref{Mg.Names.get(St.Ctx.N(c), k)}):
  Si.made_ref(St.Ctx.N(c), w, S.Ref.ref(k), k, B.leaf_is(3, k, B.shape5(3, {==}, B.bits(3)), Si.shape_lt(k, h2)), h, cu)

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
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(l), dd), {==}, {==}, {==}},
        over(St.M{rows, heads, mask, weak, n, g, new, l, v}, U32.is_zero(l), {==})}

type Halted<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Halted{m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: {U32.is_zero(St.M.left(m2)) == True{} : Bool}}

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St, h: Si.Halts<c, w, m, r>) -> Halted<c, w, m, r>:
  match h:
    case Si.Halts{m2, e, ok, la, o}:
      Halted{m2, e, ok, la, o}

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Halted<c, w, m, S.St.halt(St.st(m))>:
  halted(c, w, m, S.St.halt(St.st(m)), Si.halts(c, w, m, ok))

def left(+m: St.M) -> {S.St.left(St.st(m)) == (St.st(m), St.M.left(m)) : S.St & U32}:
  Si.left_is(m)

def later_refl(-w: Mg.Rows, -m: St.M) -> St.Later<w, m, w, m>:
  Si.refl(w, m)

def later_trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  Si.trans(w, m, w2, m2, w3, m3, a, b)

def is_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, dd, em, eo, ed}:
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

def parts_two(b: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +mm: U32, +a: U32, +b2: U32, +A: Bk.Term, +B: Bk.Term, +e: {U32.is_lt(S.Quan.of(mm), 3) == b : Bool}, pa: St.Is(c, w, a, A), pb: St.Is(c, w, b2, B)) -> Parted<c, w, m, S.Parts{St.st(m), S.Quan.of(mm), a, b2}, Bk.Term.Tup{Mg.Quan.of(mm), A, B}>:
  match b:
    case False{}:
      Parted.no{S.Quan.of(mm), a, b2, {==}, e}
    case True{}:
      Parted.yes{w, m, S.Quan.of(mm), a, b2, A, B, {==}, ok, later_refl(w, m), e, pa, pb,
        Pr.most_a(Mg.Term.loose(A), Mg.Term.loose(B)), Pr.most_b(Mg.Term.loose(A), Mg.Term.loose(B)),
        St.May.yes{Equal.cong(Bk.Quan, Bk.Term, q => Bk.Term.Tup{q, A, B}, Mg.Quan.of(mm), Mg.Quan.of(S.Quan.of(mm)), Pr.quan_part(mm))}}

def parts_tup(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, v: Mg.View2<St.Ctx.N(c), w, x, 13n, X>) -> Parted<c, w, m, S.Parts.tup(S.Row.view(St.st(m), x)), X>:
  match v:
    case Mg.View2{+mm, +a, +b, +cc, +A, +B, Mg.Rowed{in, km, lm, cl, nf}, pa, pb, ko, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, a, b, cc}, La.view_in(c, w, m, ok, x, mm, a, b, cc, in)) : Parted<c, w, m, S.Parts.tup(_), X>
      %Equal.sym(Bk.Term, X, Bk.Term.Tup{Mg.Quan.of(mm), A, B}, eq) : Parted<c, w, m, S.Parts{St.st(m), S.Quan.of(mm), a, b}, _>
      parts_two(U32.is_lt(S.Quan.of(mm), 3), c, w, m, ok, mm, a, b, A, B, {==}, pa, pb)

# the second part of a run: Y and ()
def suc_le(+u: Mg.Name, +Y: Bk.Term, -T1: Bk.Term, -T2: Bk.Term, p1: Made<T1, Y>, p2: Made<T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}>) -> {Nat.is_le(Mg.Term.loose(T2), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}:
  match p1 p2:
    case _ Made.rfl{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Rfl{}, e) : {Nat.is_le(Mg.Term.loose(_), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}
      K2.le.of_zero(Mg.Most(Mg.Term.loose(Y), 0n))
    case Made.rfl{e1} Made.is{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, e) : {Nat.is_le(Mg.Term.loose(_), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}
      %Equal.sym(Bk.Term, T1, Bk.Term.Rfl{}, e1) : {Nat.is_le(Mg.Most(Mg.Term.loose(_), 0n), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}
      K2.le.of_zero(Mg.Most(Mg.Term.loose(Y), 0n))
    case Made.is{e1} Made.is{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, e) : {Nat.is_le(Mg.Term.loose(_), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}
      %Equal.sym(Bk.Term, T1, Y, e1) : {Nat.is_le(Mg.Most(Mg.Term.loose(_), 0n), Mg.Most(Mg.Term.loose(Y), 0n)) == True{} : Bool}
      K2.le.refl(Mg.Most(Mg.Term.loose(Y), 0n))

def suc_may(-m: St.M, -s: Mg.Name, -u: Mg.Name, -Y: Bk.Term, -T1: Bk.Term, -T2: Bk.Term, p: St.May<m, {T1 == Y : Bk.Term}>, q: St.May<m, {T2 == Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}} : Bk.Term}>) -> St.May<m, {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, T2} : Bk.Term}>:
  match p q:
    case St.May.dead{e} _:
      St.May.dead{e}
    case _ St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{
        (%Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, y) : {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, _} : Bk.Term};
         %Equal.sym(Bk.Term, T1, Y, x) : {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{u}}} : Bk.Term};
         {==})}

def parts_suc_b(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, +s: Mg.Name, +u: Mg.Name, es: {s == Mg.Names.get(St.Ctx.N(c), 5) : Mg.Name}, h5: {Mg.Names.has(St.Ctx.N(c), 5) == True{} : Bool}, +Y: Bk.Term, -T1: Bk.Term,
  p1: Made<T1, Y>, q1: St.May<m1, {T1 == Y : Bk.Term}>, -r: S.St & U32, a: made(c, w1, m1, r, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}})
) -> Parted<c, w, m, S.Parts.suc.b(r), Mg.Suc(s, u, Y)>:
  match a:
    case St.Ran{w2, +m2, +t, +T2, e, ok, +l2, pt, ol, p2, q2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Parted<c, w, m, S.Parts.suc.b(_), Mg.Suc(s, u, Y)>
      Parted.yes{w2, m2, 1, S.Lab.succ(), t, Bk.Term.Lab{s}, T2, {==}, ok, later_trans(w, m, w1, m1, w2, m2, la, l2), {==},
        (%Equal.sym(Mg.Name, s, Mg.Names.get(St.Ctx.N(c), 5), es) : St.Is(c, w2, S.Lab.succ(), Bk.Term.Lab{_}); is_lab(c, w2, 5, h5, {==})), pt,
        K2.le.of_zero(Mg.Most(Mg.Term.loose(Y), 0n)), suc_le(u, Y, T1, T2, p1, p2), suc_may(m2, s, u, Y, T1, T2, may_later(w1, m1, w2, m2, {T1 == Y : Bk.Term}, l2, q1), q2)}

def parts_suc_a(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, hc: Mk.Knows<St.Ctx.checks(c)>, +s: Mg.Name, +u: Mg.Name, es: {s == Mg.Names.get(St.Ctx.N(c), 5) : Mg.Name}, eu: {u == Mg.Names.get(St.Ctx.N(c), 4) : Mg.Name}, h5: {Mg.Names.has(St.Ctx.N(c), 5) == True{} : Bool}, h4: {Mg.Names.has(St.Ctx.N(c), 4) == True{} : Bool}, +Y: Bk.Term,
  -r: S.St & U32, a: made(c, w, m, r, Y)
) -> Parted<c, w, m, S.Parts.suc.a(r), Mg.Suc(s, u, Y)>:
  match a:
    case St.Ran{w1, +m1, +t, +T1, e, ok, la, pt, ol, p1, q1}:
      %Equal.sym(S.St & U32, r, (St.st(m1), t), e) : Parted<c, w, m, S.Parts.suc.a(_), Mg.Suc(s, u, Y)>
      parts_suc_b(c, w, m, w1, m1, la, s, u, es, h5, Y, T1, p1, q1, S.Mk.two(St.st(m1), 13, 1, t, S.Lab.unit(), 0),
        mk_two(c, w1, m1, ok, 13n, 1, t, S.Lab.unit(), T1, Bk.Term.Lab{u}, {==}, {==}, pt, (%Equal.sym(Mg.Name, u, Mg.Names.get(St.Ctx.N(c), 4), eu) : St.Is(c, w1, S.Lab.unit(), Bk.Term.Lab{_}); is_lab(c, w1, 4, h4, {==})),
          ol, La.older_small(c, S.Lab.unit(), hc, {==}), {==}))

def named(-N: Mg.Names, -k0: Mg.Name, -more: Mg.Names, +j: U32, eq: {N == Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)} : Mg.Names}, h: {Mg.Names.has(Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, j) == True{} : Bool}) -> {Mg.Names.has(N, j) == True{} : Bool}:
  %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : {Mg.Names.has(_, j) == True{} : Bool}
  h

# .Succ and () have names
def has_five(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> {Mg.Names.has(St.Ctx.N(c), 5) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      named(St.Ctx.N(c), k0, more, 5, eq, {==})

def has_four(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>) -> {Mg.Names.has(St.Ctx.N(c), 4) == True{} : Bool}:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      named(St.Ctx.N(c), k0, more, 4, eq, {==})

def parts_suc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, n: Tw.Names<St.Ctx.N(c)>, v: Mg.View1b<St.Ctx.N(c), w, x, 14n, X>) -> Parted<c, w, m, S.Parts.suc(S.Row.view(St.st(m), x)), X>:
  match n v:
    case Tw.Names{+M, +eM} Mg.View1b{+mm, +a, +b, +cc, +A, Mg.Rowed{+in, km, lm, cl, nf}, pb, +ko, eq}:
      +s = Mg.Names.get(M, 5)
      +u = Mg.Names.get(M, 4)
      +es = Equal.cong(Mg.Names, Mg.Name, z => Mg.Names.get(z, 5), M, St.Ctx.N(c), eM)
      +eu = Equal.cong(Mg.Names, Mg.Name, z => Mg.Names.get(z, 4), M, St.Ctx.N(c), eM)
      +nz = K2.not.t(U32.is_zero(a), K2.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ko))
      +Y = Mg.Sucs(U32.to_nat(U32.sub(a, 1)), s, u, A)
      %Equal.sym(S.View, S.Row.view(St.st(m), x), S.View{St.st(m), mm, a, b, cc}, La.view_in(c, w, m, ok, x, mm, a, b, cc, in)) : Parted<c, w, m, S.Parts.suc(_), X>
      %Equal.sym(Bk.Term, X, Mg.Sucs(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), A), eq) : Parted<c, w, m, S.Parts.suc.a(S.Mk.suc(St.st(m), U32.sub(a, 1), b)), _>
      %es : Parted<c, w, m, S.Parts.suc.a(S.Mk.suc(St.st(m), U32.sub(a, 1), b)), Mg.Sucs(U32.to_nat(a), _, Mg.Names.get(St.Ctx.N(c), 4), A)>
      %eu : Parted<c, w, m, S.Parts.suc.a(S.Mk.suc(St.st(m), U32.sub(a, 1), b)), Mg.Sucs(U32.to_nat(a), s, _, A)>
      %Equal.sym(Nat, U32.to_nat(a), 1n+U32.to_nat(U32.sub(a, 1)), Gr.pred(a, nz)) : Parted<c, w, m, S.Parts.suc.a(S.Mk.suc(St.st(m), U32.sub(a, 1), b)), Mg.Sucs(_, s, u, A)>
      parts_suc_a(c, w, m, Mk.knows(c, w, m, ok), s, u, es, eu, has_five(c, La.names_ok(c, w, m, ok)), has_four(c, La.names_ok(c, w, m, ok)), Y, S.Mk.suc(St.st(m), U32.sub(a, 1), b),
        (%Equal.sym(Mg.Name, s, Mg.Names.get(St.Ctx.N(c), 5), es) : made(c, w, m, S.Mk.suc(St.st(m), U32.sub(a, 1), b), Mg.Sucs(U32.to_nat(U32.sub(a, 1)), _, u, A));
         %Equal.sym(Mg.Name, u, Mg.Names.get(St.Ctx.N(c), 4), eu) : made(c, w, m, S.Mk.suc(St.st(m), U32.sub(a, 1), b), Mg.Sucs(U32.to_nat(U32.sub(a, 1)), Mg.Names.get(St.Ctx.N(c), 5), _, A));
         mk_suc(c, w, m, ok, U32.sub(a, 1), b, A, Pr.less_lt(a, 2147483648, nz, K2.and.r(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ko)), pb,
           Pr.older_b(c, Mk.knows(c, w, m, ok), a, b, cc, Bool.or(Bool.not(U32.is_eq(U32.shrn(mm, 27n), 24)), S.Ref.is_closed(b)), La.part_ok(St.Ctx.checks(c), w, w, St.M.rows(m), Mg.Ent{S.Ref.at(x), mm, a, b, cc}, in, St.ok_rows(c, w, m, ok))))))

# by the kind of x
def parts_if(b: Bool, d: Bool, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), eb: {S.Ref.is(x, S.K.TUP()) == b : Bool}, ed: {S.Ref.is(x, S.K.SUC()) == d : Bool}) -> Parted<c, w, m, S.Parts.go(Bool.pick(Nat, b, 0n, Bool.pick(Nat, d, 1n, 2n)), St.st(m), x), X>:
  match b d:
    case True{} _:
      parts_tup(c, w, m, ok, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 13n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(x), 13, Q.eq.of(S.Ref.kind(x), 13, eb))))
    case False{} True{}:
      parts_suc(c, w, m, ok, x, X, Tw.names(c, w, m, ok), Mg.Is.view(St.Ctx.N(c), w, x, X, px, 14n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(x), 14, Q.eq.of(S.Ref.kind(x), 14, ed))))
    case False{} False{}:
      Parted.no{3, 0, 0, {==}, {==}}

def parts(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), ox: St.Older(c, x)
) -> Parted<c, w, m, S.Parts.of(St.st(m), x), X>:
  parts_if(S.Ref.is(x, S.K.TUP()), S.Ref.is(x, S.K.SUC()), c, w, m, ok, x, X, px, {==}, {==})

# Labels
# ------

# the enum x has the label of the name k, when the answer is True. hx: the number of a variable with a value can be
# one of an enum too, and its row is no list
def labels_has(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +k: U32, -ks: List<&2, Mg.Name>, px: St.Is(c, w, x, Bk.Term.Enu{ks}), hx: {S.Ref.is(x, S.K.ENU()) == True{} : Bool}
) -> St.Said<c, w, m, S.Labels.has(St.st(m), x, k), {Th.Names.has(ks, Mg.Names.get(St.Ctx.N(c), k)) == True{} : Bool}>:
  La.has_go(S.Steps.of(x), c, w, m, ok, x, k, ks, La.labs_of(St.Ctx.N(c), w, x, ks, px, hx))

def labels_erase(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +k: U32, -ks: List<&2, Mg.Name>, px: St.Is(c, w, x, Bk.Term.Enu{ks}),
  hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, ox: St.Older(c, x), +hc: {St.Ctx.checks(c) == True{} : Bool}, hx: {S.Ref.is(x, S.K.ENU()) == True{} : Bool}
) -> St.Ran<c, w, m, S.Labels.erase(St.st(m), x, k), T => Tight(T), T => {T == Bk.Term.Enu{Th.Names.erase(ks, Mg.Names.get(St.Ctx.N(c), k))} : Bk.Term}>:
  La.enum_ran(c, w, m, S.Labels.erase.go(S.Steps.of(x), S.Erase.at(S.Row.view(St.st(m), x), U32.is_zero(S.Ref.at(x)), k), k), Th.Names.erase(ks, Mg.Names.get(St.Ctx.N(c), k)), hc,
    La.erase_go(S.Steps.of(x), c, w, m, ok, x, k, ks, La.labs_of(St.Ctx.N(c), w, x, ks, px, hx), hk, hc))

# k is the first label of a new list
def mk_label(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, +x: U32, +ks: List<&2, Mg.Name>, px: Mg.Labs<St.Ctx.N(c), w, S.Ref.at(x), ks>,
  tx: {S.Ref.is_closed(x) == True{} : Bool}, +hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, ox: St.Older(c, x)
) -> La.Listed<c, w, m, S.Mk(St.st(m), 24, 0, k, x, 0, 0), Con{Mg.Names.get(St.Ctx.N(c), k), ks}>:
  La.label(c, w, m, ok, k, x, ks, px, tx, hk, ox)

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

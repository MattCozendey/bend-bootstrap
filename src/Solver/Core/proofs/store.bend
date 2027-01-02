import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/proofs/free.bend as Fr
import ../../../Shared/proofs/kit.bend as K2
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store_two.bend as Tw
import ./store_mat.bend as Ma
import ./store_suc.bend as Uc
import ./store_ops.bend as Op
import ./store_bits.bend as B
import ./store_fill.bend as Fi
import ./store_grow.bend as Gr
import ./store_is.bend as Si
import ./store_labels.bend as La
import ./store_mk.bend as Mk
import ./store_parts.bend as Pr
import ../../../Shared/proofs/split.bend as By
import ./rows_bits.bend as Ro
import ../../../Shared/proofs/arith.bend as A1
import ./store_loose.bend as Sto
import ../../../Shared/proofs/sums.bend as Sum
import ../../../Shared/proofs/nat.bend as Nat2

# The laws of the store
# =====================

# Numbers with no row
# -------------------

# T needs no index around it

def Tight(-T: Bk.Term) -> Data:
  {Mg.Term.loose(T) == 0n : Nat}

# a number that needs no index, by its bits, is of such a term
def is_tight(-c: St.Ctx, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: St.Is(c, w, t, T), h: K2.Yes(S.Ref.is_closed(t))) -> Tight(T):
  Si.tight(St.Ctx.N(c), w, t, T, p, h)

# a number stands for one term
def is_one(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -t: U32, -T: Bk.Term, -T2: Bk.Term, p: St.Is(c, w, t, T), p2: St.Is(c, w, t, T2)) -> {T == T2 : Bk.Term}:
  Si.one(St.Ctx.N(c), St.Ctx.checks(c), w, St.M.rows(m), St.Mark(m), St.ok_rows(c, w, m, ok), t, T, T2, p, p2)

# a number of a cut name means nothing
def unmeant_ok(-c: St.Ctx, -w: Mg.Rows, -m: St.M, ok: St.Ok<c, w, m>, -t: U32, -T: Bk.Term, u: Mg.Unmeant<St.Ctx.N(c), w, t>, p: St.Is(c, w, t, T)) -> Empty:
  Si.unmeant(St.Ctx.N(c), St.Ctx.checks(c), w, St.M.rows(m), St.Mark(m), St.ok_rows(c, w, m, ok), t, T, u, p)

def is_rfl(-c: St.Ctx, -w: Mg.Rows) -> St.Is(c, w, S.RFL(), Bk.Term.Rfl{}):
  Mg.Is.leaf{{==}, {==}, {==}, {==}}

def is_lab(-c: St.Ctx, -w: Mg.Rows, +k: U32, h: St.Yes.has(c, k), h2: K2.Yes(U32.is_lt(k, 16777216))) -> St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), k)}):
  Si.made_lab(St.Ctx.N(c), w, S.Ref.lab(k), k, B.leaf_is(15, k, B.shape5(15, {==}, B.bits(15)), Si.shape_lt(k, h2)), h)

def is_free(-c: St.Ctx, -w: Mg.Rows, +l: U32, h: K2.Yes(U32.is_lt(l, 16777216))) -> St.Is(c, w, S.Ref.free(l), Bk.Term.Ref{Mg.Free.name(l)}):
  Si.made_free(St.Ctx.N(c), w, S.Ref.free(l), l, B.free_is(l, Si.shape_lt(l, h)))

def is_var(-c: St.Ctx, -w: Mg.Rows, +i: U32, +h: K2.Yes(U32.is_lt(i, S.LEVELS()))) -> St.Is(c, w, S.Ref.var(i), Bk.Term.Var{U32.to_nat(i)}):
  Si.made_var(St.Ctx.N(c), w, S.Ref.var(i), i, B.var_is(i, U32.min(U32.inc(i), 3), Si.shape_lt(i, Q.lt.trans(i, S.LEVELS(), 16777216, h, {==})), Fi.min_shape(U32.inc(i))), h)

# numbers of names that differ are of names that differ
def name_ne(-c: St.Ctx, no: St.NamesOk<St.Ctx.N(c)>, +i: U32, +j: U32, hi: St.Yes.has(c, i), hj: St.Yes.has(c, j), h: {Mg.Names.get(St.Ctx.N(c), i) == Mg.Names.get(St.Ctx.N(c), j) : Mg.Name}) -> {i == j : U32}:
  Si.differ(St.Ctx.N(c), no, i, j, hi, hj, h)
# Steps
# -----

# no step is left
type Over<-m: St.M, -b: Bool> is Data:
  Over.no{e: K2.No(b)}
  Over.yes{e: K2.Yes(U32.is_zero(St.M.left(m)))}

type Ticked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool> is Data:
  Ticked{m2: St.M, b: Bool, e: {r == (St.st(m2), b) : S.St & Bool}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: Over<m2, b>}
def tick(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Ticked<c, w, m, S.St.tick(St.st(m))>:
  match m:
    case St.M{+rows, +heads, +mask, +weak, +n, +g, +new, +left, +v}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      +dd = Op.step_dead(U32.is_zero(left), left)
      Ticked{St.M{rows, heads, mask, weak, n, g, new, l, v}, U32.is_zero(l), {==},
        Gr.fewer(c, w, rows, heads, mask, weak, n, g, new, left, v, ok, l, Op.step_le(U32.is_zero(left), left, {==}), dd),
        St.Later{Mg.Ext.same{{==}}, St.kept(U32.is_zero(left), U32.is_zero(l), dd), {==}, {==}, {==}},
        By.bool(U32.is_zero(l), b => @+e: {U32.is_zero(St.M.left(St.M{rows, heads, mask, weak, n, g, new, l, v})) == b : Bool} -> Over<St.M{rows, heads, mask, weak, n, g, new, l, v}, b>, +e => Over.yes{e}, e => Over.no{{==}})({==})}

type Halted<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St> is Data:
  Halted{m2: St.M, e: {r == St.st(m2) : S.St}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, o: K2.Yes(U32.is_zero(St.M.left(m2)))}

def halt(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>) -> Halted<c, w, m, S.St.halt(St.st(m))>:
  {\{Si.Halts: m2 => e => ok2 => la => o => Halted{m2, e, ok2, la, o}; \{}} : @h2: Si.Halts<c, w, m, S.St.halt(St.st(m))> -> Halted<c, w, m, S.St.halt(St.st(m))>}(Si.halts(c, w, m, ok))

def later_refl(-w: Mg.Rows, -m: St.M) -> St.Later<w, m, w, m>:
  Si.refl(w, m)

def later_trans(-w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -w3: Mg.Rows, -m3: St.M, a: St.Later<w, m, w2, m2>, b: St.Later<w2, m2, w3, m3>) -> St.Later<w, m, w3, m3>:
  Si.trans(w, m, w2, m2, w3, m3, a, b)

def is_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, a: St.Later<w, m, w2, m2>, -t: U32, -T: Bk.Term, p: St.Is(c, w, t, T)) -> St.Is(c, w2, t, T):
  match a:
    case St.Later{x, _, _, _, _}:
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

def sub.Dep(S: Bk.Term, k: Nat) -> Nat:
  Nat.sub(Mg.Term.loose(S), Dep(k))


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

# two parts, a and b, at the kinds with Form 3
def mk_two(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  f: {Mg.Form(k) == 3n : Nat}, hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B),
  oa: St.Older(c, a), ob: St.Older(c, b), hb: K2.Yes(Mg.Row.ab.ok(k, q, a, B))
) -> made(c, w, m, S.Mk.two(St.st(m), U32.from_nat(k), q, a, b, U32.from_nat(Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, B)):
  done(c, w, m, S.Mk.two(St.st(m), U32.from_nat(k), q, a, b, U32.from_nat(Dep(k))), Mg.Made2(St.Ctx.N(c), k, q, a, A, B),
    Tw.term_two(St.Ctx.N(c), Tw.names(c, w, m, ok), k, q, a, A, B), Tw.two(c, w, m, ok, k, q, a, b, A, B, f, hq, pa, pb, oa, ob, Uc.old(c, w, m, ok, a, A, pa), Uc.old(c, w, m, ok, b, B, pb), hb))

def mk_app(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), oa: St.Older(c, a), ob: St.Older(c, b)
) -> made(c, w, m, S.Mk.app(St.st(m), q, a, b), Mg.App.of(q, A, B)):
  done(c, w, m, S.Mk.app(St.st(m), q, a, b), Mg.App.of(q, A, B), Tw.Term{Mg.App.of(q, A, B), {==}},
    Op.app_if(Bool.or(S.Ref.takes(a), S.Ref.is(a, S.K.APL())), c, w, m, ok, q, a, b, A, B, hq, pa, pb, oa, ob, Uc.old(c, w, m, ok, a, A, pa), Uc.old(c, w, m, ok, b, B, pb), {==}))

# one part a, at the kinds with Form 1
def mk_one(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +q: U32, +a: U32, +A: Bk.Term,
  f: {Mg.Form(k) == 1n : Nat}, hq: {S.Mask.keep(q) == q : U32}, +pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> made(c, w, m, S.Mk.one(St.st(m), U32.from_nat(k), q, a, U32.from_nat(Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A)):
  done(c, w, m, S.Mk.one(St.st(m), U32.from_nat(k), q, a, U32.from_nat(Dep(k))), Mg.Made1(St.Ctx.N(c), k, q, a, A),
    Tw.term_one(St.Ctx.N(c), Tw.names(c, w, m, ok), k, q, a, A), Op.one(c, w, m, ok, k, q, a, A, f, hq, pa, oa, Uc.old(c, w, m, ok, a, A, pa)))

# three parts, at the kinds with Form 5
def mk_three(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: Nat, +a: U32, +b: U32, +d: U32, +A: Bk.Term, +B: Bk.Term, +D: Bk.Term,
  f: {Mg.Form(k) == 5n : Nat}, +pa: St.Is(c, w, a, A), +pb: St.Is(c, w, b, B), +pd: St.Is(c, w, d, D), oa: St.Older(c, a), ob: St.Older(c, b), od: St.Older(c, d)
) -> made(c, w, m, S.Mk.three(St.st(m), U32.from_nat(k), a, b, d, U32.from_nat(Dep(k))), Mg.Made3(k, A, B, D)):
  done(c, w, m, S.Mk.three(St.st(m), U32.from_nat(k), a, b, d, U32.from_nat(Dep(k))), Mg.Made3(k, A, B, D), Tw.Term{Mg.Made3(k, A, B, D), {==}},
    Op.three(c, w, m, ok, k, a, b, d, A, B, D, f, pa, pb, pd, oa, ob, od, Uc.old(c, w, m, ok, a, A, pa), Uc.old(c, w, m, ok, b, B, pb), Uc.old(c, w, m, ok, d, D, pd)))

def mk_mat(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +j: U32, +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term,
  hj: St.Yes.has(c, j), pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), oa: St.Older(c, a), ob: St.Older(c, b)
) -> made(c, w, m, S.Mk.mat(St.st(m), j, a, b), St.Mat.get(c, j, A, B)):
  -t2 = S.Loose.pair(St.st(m), a, b, Sum.U(0n))
  -t1 = St.Mat.get(c, j, A, B)
  +h = hj
  +p = pa
  +q = pb
  done(c, w, m, S.Mk.mat(St.st(m), j, a, b), t1, Tw.term_two(St.Ctx.N(c), Tw.names(c, w, m, ok), 11n, 0, j, A, B),
    {\{Sto.Loosed: +l2 => e => nl => fl => (-t3 = S.Mk(St.st(m), Sum.U(11n), 0, j, a, b, l2); (%Equal.sym(S.St & U32, t2, (St.st(m), l2), e) : Tw.Done<c, w, m, S.Mk.mat.at(_, j, a, b), t1>; {\{Tw.Built.dead: w2 => m2 => e2 => ok2 => la => ol => el => Tw.Done.dead{w2, m2, e2, ok2, la, ol, el}; \{Tw.Built.yes: w2 => +m2 => +t => e2 => ok2 => +la => ol => \{Tw.Row: +mm => +ek => _ => _ => r2 => Tw.Done.yes{w2, m2, t, e2, ok2, la, ol, Mg.Is.bc{mm, j, a, b, A, B, (%Equal.sym(Nat, Mg.Knd(t), 11n, ek) : {Mg.Form(_) == 4n : Nat}; {==}), r2, Tw.up(c, w, m, w2, m2, la, a, A, p), Tw.up(c, w, m, w2, m2, la, b, B, q), h, (%Equal.sym(Nat, Mg.Knd(t), 11n, ek) : {t1 == Mg.Made2(St.Ctx.N(c), _, mm, j, A, B) : Bk.Term}; {==})}}; \{}}; \{}}} : @g2: Tw.Built<c, w, m, t3, 0, 11n, j, a, b, t1> -> Tw.Done<c, w, m, t3, t1>}(Tw.build(c, w, m, ok, 11n, 0, j, a, b, l2, t1, {==}, Tw.kind_ok(11n, {==}), (%K2.sub.zero(Mg.Term.loose(B)) : {U32.to_nat(l2) == Nat.max(Mg.Term.loose(A), _) : Nat}; nl), fl, Tw.older_or(j, U32.or(a, b), St.Ctx.checks(c), La.older_small(c, j, Mk.knows(c, w, m, ok), Ro.new_b(j, B.shape24(j, Ma.name_fits(c, w, m, ok, j, h), B.bits(j)))), Tw.older_or(a, b, St.Ctx.checks(c), oa, ob)), Ma.old_small(j, U32.or(a, b), Bool.and(Mg.Term.below(A, 0n), Mg.Term.below(B, 0n)), Ro.new_b(j, B.shape24(j, Ma.name_fits(c, w, m, ok, j, h), B.bits(j))), Tw.old_or(a, b, Mg.Term.below(A, 0n), Mg.Term.below(B, 0n), Uc.old(c, w, m, ok, a, A, p), Uc.old(c, w, m, ok, b, B, q))))))); \{}} : @l3: Sto.Loosed<m, t2, Nat.max(Mg.Term.loose(A), Nat.sub(Mg.Term.loose(B), 0n))> -> Tw.Done<c, w, m, S.Mk.mat.at(t2, j, a, b), t1>}(Sto.pair(m, a, b, 0n, {==}, Mg.Term.loose(A), Mg.Term.loose(B), Sto.weigh(c, w, m, ok, a, A, p), Sto.weigh(c, w, m, ok, b, B, q))))

# n successors of X, with the names of N
def Suced(+c: St.Ctx, n: U32, X: Bk.Term) -> Bk.Term:
  Mg.Sucs(U32.to_nat(n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), X)

def mk_suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +n: U32, +a: U32, +A: Bk.Term,
  hn: K2.Yes.of4(n), pa: St.Is(c, w, a, A), oa: St.Older(c, a)
) -> made(c, w, m, S.Mk.suc(St.st(m), n, a), Suced(c, n, A)):
  +p = pa
  done(c, w, m, S.Mk.suc(St.st(m), n, a), Suced(c, n, A), Tw.term_one(St.Ctx.N(c), Tw.names(c, w, m, ok), 14n, 0, n, A),
    Uc.suc(c, w, m, ok, n, a, A, hn, p, oa, Uc.old(c, w, m, ok, a, A, p)))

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
  Parted.no{q: U32, a: U32, b: U32, e: {r == S.Parts{St.st(m), q, a, b} : S.Parts}, h: K2.No(U32.is_lt(q, 3))}
  Parted.yes{
    -w2: Mg.Rows, m2: St.M, q: U32, a: U32, b: U32, A: Bk.Term, B: Bk.Term, e: {r == S.Parts{St.st(m2), q, a, b} : S.Parts},
    ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, hq: K2.Yes(U32.is_lt(q, 3)), pa: St.Is(c, w2, a, A), pb: St.Is(c, w2, b, B),
    ta: K2.Yes(Nat.is_le(Mg.Term.loose(A), Mg.Term.loose(X))), tb: K2.Yes(Nat.is_le(Mg.Term.loose(B), Mg.Term.loose(X))),
    h: St.May<m2, {X == Bk.Term.Tup{Mg.Quan.of(q), A, B} : Bk.Term}>}

def parts_tup(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, v: Mg.View2<St.Ctx.N(c), w, x, 13n, X>) -> Parted<c, w, m, S.Parts.tup(S.Row.view(St.st(m), x)), X>:
  match v:
    case Mg.View2{+mm, +a, +b, +cc, +A, +B, Mg.Rowed{in, _, _, _, _}, pa, pb, _, eq}:
      %Equal.sym(S.View, S.Row.view(St.st(m), x), St.View.st(m, mm, a, b, cc), La.view_in(c, w, m, ok, x, mm, a, b, cc, in)) : Parted<c, w, m, S.Parts.tup(_), X>
      %Equal.sym(Bk.Term, X, Mg.Tup.of(mm, A, B), eq) : Parted<c, w, m, S.Parts{St.st(m), S.Quan.of(mm), a, b}, _>
      By.bool.of(U32.is_lt(S.Quan.of(mm), 3), b3 => Parted<c, w, m, S.Parts{St.st(m), S.Quan.of(mm), a, b}, Mg.Tup.of(mm, A, B)>, +e => Parted.yes{w, m, S.Quan.of(mm), a, b, A, B, {==}, ok, later_refl(w, m), e, pa, pb, A1.max.l(Mg.Term.loose(A), Mg.Term.loose(B)), A1.max.r(Mg.Term.loose(A), Mg.Term.loose(B)), St.May.yes{Equal.cong(Bk.Quan, Bk.Term, q => Bk.Term.Tup{q, A, B}, Mg.Quan.of(mm), Mg.Quan.of(S.Quan.of(mm)), (%Equal.sym(U32, S.Quan.of(S.Quan.of(mm)), S.Quan.of(mm), Pr.quan_quan(mm)) : {Mg.Quan.up(U32.to_nat(S.Quan.of(mm))) == Mg.Quan.up(U32.to_nat(_)) : Bk.Quan}; {==}))}}, e => Parted.no{S.Quan.of(mm), a, b, {==}, e})

# the second part of a run: Y and ()
def suc_le(+u: Mg.Name, +Y: Bk.Term, -T1: Bk.Term, -T2: Bk.Term, p1: Made<T1, Y>, p2: Made<T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}>) -> K2.Yes(Nat.is_le(Mg.Term.loose(T2), Nat.max(Mg.Term.loose(Y), 0n))):
  match p1 p2:
    case _ Made.rfl{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Rfl{}, e) : K2.Yes(Nat.is_le(Mg.Term.loose(_), Nat.max(Mg.Term.loose(Y), 0n)))
      K2.le.of_zero(Nat.max(Mg.Term.loose(Y), 0n))
    case Made.rfl{e1} Made.is{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, e) : K2.Yes(Nat.is_le(Mg.Term.loose(_), Nat.max(Mg.Term.loose(Y), 0n)))
      %Equal.sym(Bk.Term, T1, Bk.Term.Rfl{}, e1) : K2.Yes(Nat.is_le(Nat.max(Mg.Term.loose(_), 0n), Nat.max(Mg.Term.loose(Y), 0n)))
      K2.le.of_zero(Nat.max(Mg.Term.loose(Y), 0n))
    case Made.is{e1} Made.is{e}:
      %Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, e) : K2.Yes(Nat.is_le(Mg.Term.loose(_), Nat.max(Mg.Term.loose(Y), 0n)))
      %Equal.sym(Bk.Term, T1, Y, e1) : K2.Yes(Nat.is_le(Nat.max(Mg.Term.loose(_), 0n), Nat.max(Mg.Term.loose(Y), 0n)))
      K2.le.refl(Nat.max(Mg.Term.loose(Y), 0n))

def suc_may(-m: St.M, -s: Mg.Name, -u: Mg.Name, -Y: Bk.Term, -T1: Bk.Term, -T2: Bk.Term, p: St.May<m, {T1 == Y : Bk.Term}>, q: St.May<m, {T2 == Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}} : Bk.Term}>) -> St.May<m, {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, T2} : Bk.Term}>:
  match p q:
    case St.May.dead{_} _:
      p
    case _ St.May.dead{_}:
      q
    case St.May.yes{x} St.May.yes{y}:
      St.May.yes{
        (%Equal.sym(Bk.Term, T2, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}}, y) : {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, _} : Bk.Term};
         %Equal.sym(Bk.Term, T1, Y, x) : {Mg.Suc(s, u, Y) == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{s}, Bk.Term.Tup{Bk.Quan.Q1{}, _, Bk.Term.Lab{u}}} : Bk.Term};
         {==})}

def parts_suc_b(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, la: St.Later<w, m, w1, m1>, +s: Mg.Name, +u: Mg.Name, es: {s == Mg.Names.get(St.Ctx.N(c), 5) : Mg.Name}, h5: K2.Yes(Mg.Names.has(St.Ctx.N(c), 5)), +Y: Bk.Term, -T1: Bk.Term,
  p1: Made<T1, Y>, q1: St.May<m1, {T1 == Y : Bk.Term}>, -r: S.St & U32, a: made(c, w1, m1, r, Bk.Term.Tup{Bk.Quan.Q1{}, T1, Bk.Term.Lab{u}})
) -> Parted<c, w, m, S.Parts.suc.b(r), Mg.Suc(s, u, Y)>:
  match a:
    case St.Ran{w2, +m2, +t, +T2, e, ok, +l2, pt, _, p2, q2}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : Parted<c, w, m, S.Parts.suc.b(_), Mg.Suc(s, u, Y)>
      Parted.yes{w2, m2, 1, S.Lab.succ(), t, Bk.Term.Lab{s}, T2, {==}, ok, later_trans(w, m, w1, m1, w2, m2, la, l2), {==},
        (%Equal.sym(Mg.Name, s, Mg.Names.get(St.Ctx.N(c), 5), es) : St.Is(c, w2, S.Lab.succ(), Bk.Term.Lab{_}); is_lab(c, w2, 5, h5, {==})), pt,
        K2.le.of_zero(Nat.max(Mg.Term.loose(Y), 0n)), suc_le(u, Y, T1, T2, p1, p2), suc_may(m2, s, u, Y, T1, T2, may_later(w1, m1, w2, m2, {T1 == Y : Bk.Term}, l2, q1), q2)}

def parts_suc_a(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, hc: Mk.Knows<St.Ctx.checks(c)>, +s: Mg.Name, +u: Mg.Name, es: {s == Mg.Names.get(St.Ctx.N(c), 5) : Mg.Name}, eu: {u == Mg.Names.get(St.Ctx.N(c), 4) : Mg.Name}, h5: K2.Yes(Mg.Names.has(St.Ctx.N(c), 5)), h4: K2.Yes(Mg.Names.has(St.Ctx.N(c), 4)), +Y: Bk.Term,
  -r: S.St & U32, a: made(c, w, m, r, Y)
) -> Parted<c, w, m, S.Parts.suc.a(r), Mg.Suc(s, u, Y)>:
  match a:
    case St.Ran{w1, +m1, +t, +T1, e, ok, la, pt, ol, p1, q1}:
      %Equal.sym(S.St & U32, r, (St.st(m1), t), e) : Parted<c, w, m, S.Parts.suc.a(_), Mg.Suc(s, u, Y)>
      parts_suc_b(c, w, m, w1, m1, la, s, u, es, h5, Y, T1, p1, q1, S.Mk.two(St.st(m1), 13, 1, t, S.Lab.unit(), 0),
        mk_two(c, w1, m1, ok, 13n, 1, t, S.Lab.unit(), T1, Bk.Term.Lab{u}, {==}, {==}, pt, (%Equal.sym(Mg.Name, u, Mg.Names.get(St.Ctx.N(c), 4), eu) : St.Is(c, w1, S.Lab.unit(), Bk.Term.Lab{_}); is_lab(c, w1, 4, h4, {==})),
          ol, La.older_small(c, S.Lab.unit(), hc, {==}), {==}))

def named(-N: Mg.Names, -k0: Mg.Name, -more: Mg.Names, +j: U32, eq: {N == Con{k0, K.append.of2(more)} : Mg.Names}, h: K2.Yes(Mg.Names.has(Con{k0, K.append.of2(more)}, j))) -> K2.Yes(Mg.Names.has(N, j)):
  %Equal.sym(Mg.Names, N, Con{k0, K.append.of2(more)}, eq) : K2.Yes(Mg.Names.has(_, j))
  h

def parts_suc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, n: Tw.Names<St.Ctx.N(c)>, v: Mg.View1b<St.Ctx.N(c), w, x, 14n, X>) -> Parted<c, w, m, S.Parts.suc(S.Row.view(St.st(m), x)), X>:
  match n v:
    case Tw.Names{+M, +eM} Mg.View1b{+mm, +a, +b, +cc, +A, Mg.Rowed{+in, _, _, _, _}, pb, +ko, eq}:
      -t3 = Mg.Names.get(St.Ctx.N(c), 4)
      -t2 = Mg.Names.get(St.Ctx.N(c), 5)
      -t1 = S.Mk.suc(St.st(m), U32.sub(a, 1), b)
      -t4 = S.Parts.suc.a(t1)
      +s = Mg.Names.get(M, 5)
      +u = Mg.Names.get(M, 4)
      +es = Equal.cong(Mg.Names, Mg.Name, z => Mg.Names.get(z, 5), M, St.Ctx.N(c), eM)
      +eu = Equal.cong(Mg.Names, Mg.Name, z => Mg.Names.get(z, 4), M, St.Ctx.N(c), eM)
      +nz = K2.t.l(a, ko)
      +Y = Mg.Sucs(U32.to_nat(U32.sub(a, 1)), s, u, A)
      %Equal.sym(S.View, S.Row.view(St.st(m), x), St.View.st(m, mm, a, b, cc), La.view_in(c, w, m, ok, x, mm, a, b, cc, in)) : Parted<c, w, m, S.Parts.suc(_), X>
      %Equal.sym(Bk.Term, X, Mg.Sucs(U32.to_nat(a), t2, t3, A), eq) : Parted<c, w, m, t4, _>
      %es : Parted<c, w, m, t4, Mg.Sucs(U32.to_nat(a), _, t3, A)>
      %eu : Parted<c, w, m, t4, Mg.Sucs(U32.to_nat(a), s, _, A)>
      %Equal.sym(Nat, U32.to_nat(a), 1n+U32.to_nat(U32.sub(a, 1)), Gr.pred(a, nz)) : Parted<c, w, m, t4, Mg.Sucs(_, s, u, A)>
      parts_suc_a(c, w, m, Mk.knows(c, w, m, ok), s, u, es, eu, {\{St.NamesOk: k0 => more => eq2 => _ => _ => named(St.Ctx.N(c), k0, more, 5, eq2, {==}); \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> K2.Yes(Mg.Names.has(St.Ctx.N(c), 5))}(La.names_ok(c, w, m, ok)), {\{St.NamesOk: k02 => more2 => eq3 => _ => _ => named(St.Ctx.N(c), k02, more2, 4, eq3, {==}); \{}} : @no3: St.NamesOk<St.Ctx.N(c)> -> K2.Yes(Mg.Names.has(St.Ctx.N(c), 4))}(La.names_ok(c, w, m, ok)), Y, t1,
        (%Equal.sym(Mg.Name, s, t2, es) : made(c, w, m, t1, Mg.Sucs(U32.to_nat(U32.sub(a, 1)), _, u, A));
         %Equal.sym(Mg.Name, u, t3, eu) : made(c, w, m, t1, Mg.Sucs(U32.to_nat(U32.sub(a, 1)), t2, _, A));
         mk_suc(c, w, m, ok, U32.sub(a, 1), b, A, (+p = U32.to_nat(U32.sub(a, 1)); %Equal.sym(Bool, U32.is_lt(U32.sub(a, 1), 2147483648), Nat.is_lt(p, U32.to_nat(2147483648)), Nat2.lt.to(U32.sub(a, 1), 2147483648)) : K2.Yes(_); K2.lt.pred(p, U32.to_nat(2147483648), (%Gr.pred(a, nz) : K2.Yes(Nat.is_lt(_, U32.to_nat(2147483648))); Q.lt.nat(a, 2147483648, K2.and.r(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), ko))))), pb,
           Pr.older_b(c, Mk.knows(c, w, m, ok), a, b, cc, Bool.or(Bool.not(U32.is_eq(U32.shrn(mm, 27n), 24)), S.Ref.is_closed(b)), La.part_ok(St.Ctx.checks(c), w, w, St.M.rows(m), Mg.Ent{Mg.Idx(x), mm, a, b, cc}, in, St.Mark(m), St.ok_rows(c, w, m, ok))))))

def parts(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), ox: St.Older(c, x)
) -> Parted<c, w, m, S.Parts.of(St.st(m), x), X>:
  {\{True: _ => eb2 => ed2 => parts_tup(c, w, m, ok, x, X, Mg.Is.view(St.Ctx.N(c), w, x, X, px, 13n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(x), 13, Q.eq.of(S.Ref.kind(x), 13, eb2)))); \{False: \{True: eb2 => ed2 => parts_suc(c, w, m, ok, x, X, Tw.names(c, w, m, ok), Mg.Is.view(St.Ctx.N(c), w, x, X, px, 14n, Equal.cong(U32, Nat, y => U32.to_nat(y), S.Ref.kind(x), 14, Q.eq.of(S.Ref.kind(x), 14, ed2)))); \{False: eb2 => ed2 => Parted.no{3, 0, 0, {==}, {==}}; \{}}}; \{}}} : @b2: Bool -> @d2: Bool -> @eb2: {S.Ref.is(x, S.K.TUP()) == b2 : Bool} -> @ed2: {S.Ref.is(x, S.K.SUC()) == d2 : Bool} -> Parted<c, w, m, S.Parts.go(Bool.pick(Nat, b2, 0n, Bool.pick(Nat, d2, 1n, 2n)), St.st(m), x), X>}(S.Ref.is(x, S.K.TUP()), S.Ref.is(x, S.K.SUC()), {==}, {==})

# Labels
# ------

# the enum x has the label of the name k, when the answer is True. hx: the number of a variable with a value can be
# one of an enum too, and its row is no list
def labels_has(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +k: U32, -ks: List<&2, Mg.Name>, px: St.Is(c, w, x, Bk.Term.Enu{ks}), hx: K2.Yes(S.Ref.is(x, S.K.ENU()))
) -> St.Said<c, w, m, S.Labels.has(St.st(m), x, k), K2.Yes(St.has.get(ks, c, k))>:
  La.has_go(S.Steps.of(x), c, w, m, ok, x, k, ks, La.labs_of(St.Ctx.N(c), w, x, ks, px, hx))

# k is the first label of a new list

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

# the variable of the level l with the value x
def mk_flt(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +l: U32, +a: U32, +A: Bk.Term,
  hl: K2.Yes(U32.is_lt(l, 16777216)), pa: St.Is(c, w, a, A), ta: Tight(A), ba: K2.Yes(Mg.Term.below(A, U32.to_nat(l))), oa: St.Older(c, a)
) -> made(c, w, m, S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0), A):
  +p = pa
  done(c, w, m, S.Mk(St.st(m), S.K.FLT(), 0, l, a, 0, 0), A, Tw.Term{A, {==}},
    Ma.flt(c, w, m, ok, l, a, A, Ro.new_b(l, Si.shape_lt(l, hl)), p, ta, ba, oa, Uc.old(c, w, m, ok, a, A, p)))

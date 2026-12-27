import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ./subst_parts.bend as Pa
import ./subst_bits.bend as Bi
import ./subst_look.bend as Lk
import ./kind_way.bend as KW

# A term of the parts that a map gave
# ===================================

def Checks(-c: St.Ctx) -> Data:
  {St.Ctx.checks(c) == True{} : Bool}

def old(-c: St.Ctx, hc: Checks(c), -t: U32) -> St.Older(c, t):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : {Bool.or(_, Bool.not(Mg.Ref.is_new(t))) == True{} : Bool}
  {==}

# x is what the map sb gives in m for X under d binders
type Part<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -x: U32, -sb: Pa.Sb, -d: Nat, -X: Bk.Term> is Data:
  Part{R: Bk.Term, pr: St.Is(c, w, x, R), sh: Pa.Shape<sb, d, X, R>, go: St.May<m, Pa.Good<sb, d, X, R>>}

type Mapped<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -sb: Pa.Sb, -d: Nat, -X: Bk.Term, -y: U32, -z: U32, -o: E.Out> is Data:
  Mapped{-w2: Mg.Rows, m2: St.M, x: U32, e: {o == E.Out{St.st(m2), x, y, z} : E.Out}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, pa: Part<c, w2, m2, x, sb, d, X>}

def part_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, -x: U32, -sb: Pa.Sb, -d: Nat, -X: Bk.Term, p: Part<c, w, m, x, sb, d, X>) -> Part<c, w2, m2, x, sb, d, X>:
  match p:
    case Part{+R, pr, sh, go}:
      Part{R, Sl.is_later(c, w, m, w2, m2, la, x, R, pr), sh, Sl.may_later(w, m, w2, m2, Pa.Good<sb, d, X, R>, la, go)}

def made_out(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +sb: Pa.Sb, +d: Nat, -X: Bk.Term, -R: Bk.Term, -r: S.St & U32, -y: U32, -z: U32,
  sh: Pa.Shape<sb, d, X, R>, go: St.May<m2, Pa.Good<sb, d, X, R>>, g: Sl.made(c, w2, m2, r, R)
) -> Mapped<c, w, m, sb, d, X, y, z, E.Out.of(r, y, z)>:
  match g:
    case St.Ran{w3, +m3, +t, +T, e, ok, +la2, pt, ol, p, q}:
      Mapped{w3, m3, t, Equal.cong(S.St & U32, E.Out, v => E.Out.of(v, y, z), r, (St.st(m3), t), e), ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2),
        Part{T, pt, Pa.shape_made(sb, d, X, R, T, sh, p), Pa.good_made(m3, sb, d, X, R, T, Sl.may_later(w2, m2, w3, m3, Pa.Good<sb, d, X, R>, la2, go), q)}}

def may_one(-m: St.M, -A: Data, -G: Data, f: A -> G, a: St.May<m, A>) -> St.May<m, G>:
  match a:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p}:
      St.May.yes{f(p)}

def may_two(-m: St.M, -A: Data, -B: Data, -G: Data, f: A -> B -> G, a: St.May<m, A>, b: St.May<m, B>) -> St.May<m, G>:
  match a b:
    case St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{p} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q}:
      St.May.yes{f(p, q)}

def may_three(-m: St.M, -A: Data, -B: Data, -C: Data, -G: Data, f: A -> B -> C -> G, a: St.May<m, A>, b: St.May<m, B>, c: St.May<m, C>) -> St.May<m, G>:
  match a b c:
    case St.May.dead{e} _ _:
      St.May.dead{e}
    case St.May.yes{p} St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q} St.May.yes{r}:
      St.May.yes{f(p, q, r)}

# The quantity alone counts in a mask
# -----------------------------------

def remask2(k: Nat, -N: Mg.Names, +q: U32, +m: U32, -a: U32, -b: U32, -R: Bk.Term, -S: Bk.Term, h: {S.Quan.of(q) == S.Quan.of(m) : U32}, f: {Nat.is_eq(k, 11n) == False{} : Bool}) -> {Mg.Made2(N, k, q, a, R, S) == Mg.Made2(N, k, m, b, R, S) : Bk.Term}:
  match k:
    case 0n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 1n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.App{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 2n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.App{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 3n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 4n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 5n:
      {==}
    case 6n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Let{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 7n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 8n:
      {==}
    case 9n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 10n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 11n:
      Tm.no({Mg.Made2(N, 11n, q, a, R, S) == Mg.Made2(N, 11n, m, b, R, S) : Bk.Term}, Equal.sym(Bool, True{}, False{}, f))
    case 12n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 13n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Tup{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 14n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 15n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 16n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 17n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.All{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 18n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 19n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 20n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 21n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 22n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 23n:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)
    case 24n+j:
      Equal.cong(U32, Bk.Term, x => Bk.Term.Sig{Mg.Quan.up(U32.to_nat(x)), R, S}, S.Quan.of(q), S.Quan.of(m), h)

# Two parts
# ---------

def two(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +k: Nat, +f: {Tm.Two(k) == True{} : Bool}, f11: {Nat.is_eq(k, 11n) == False{} : Bool}, +mm: U32, +a: U32, +q: U32, +x: U32,
  +hq: {S.Quan.of(q) == S.Quan.of(mm) : U32}, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +R: Bk.Term, +S: Bk.Term, -r: S.St & U32, -y: U32, -z: U32,
  sa: Pa.Shape<sb, d, A, R>, sd: Pa.Shape<sb, Nat.add(Sl.Dep(k), d), B, S>, ga: St.May<m2, Pa.Good<sb, d, A, R>>, gb: St.May<m2, Pa.Good<sb, Nat.add(Sl.Dep(k), d), B, S>>,
  g: Sl.made(c, w2, m2, r, Mg.Made2(St.Ctx.N(c), k, q, x, R, S))
) -> Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Out.of(r, y, z)>:
  +e = remask2(k, St.Ctx.N(c), q, mm, x, a, R, S, hq, f11)
  made_out(c, w, m, w2, m2, la, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), Mg.Made2(St.Ctx.N(c), k, mm, a, R, S), r, y, z,
    Pa.shape2(k, f, St.Ctx.N(c), mm, a, mm, a, sb, d, A, R, B, S, sa, sd),
    may_two(m2, Pa.Good<sb, d, A, R>, Pa.Good<sb, Nat.add(Sl.Dep(k), d), B, S>, Pa.Good<sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), Mg.Made2(St.Ctx.N(c), k, mm, a, R, S)>,
      p => q => Pa.good2(k, f, St.Ctx.N(c), mm, a, sb, d, A, R, B, S, p, q), ga, gb),
    (%e : Sl.made(c, w2, m2, r, _); g))

def join_two.at(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +xa: U32, +xb: U32, -y: U32, -z: U32, -o: U32, +R: Bk.Term, +S: Bk.Term, +pr: St.Is(c, w2, xa, R), +ps: St.Is(c, w2, xb, S), +sa: Pa.Shape<sb, d, A, R>, +sd: Pa.Shape<sb, d, B, S>, ga: St.May<m2, Pa.Good<sb, d, A, R>>, gb: St.May<m2, Pa.Good<sb, d, B, S>>) ->
  Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(k), mm, y, z)>:
  match k:
    case 0n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 0n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(0n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 1n:
      two(c, w, m, w2, m2, la, 1n, {==}, {==}, mm, a, S.Quan.of(mm), xa, Bi.quan_quan(mm), sb, d, A, B, R, S, S.Mk.app(St.st(m2), S.Quan.of(mm), xa, xb), y, z, sa, sd, ga, gb,
        Sl.mk_app(c, w2, m2, ok, S.Quan.of(mm), xa, xb, R, S, Bi.keep_quan(mm), pr, ps, old(c, hc, xa), old(c, hc, xb)))
    case 2n:
      two(c, w, m, w2, m2, la, 2n, {==}, {==}, mm, a, S.Quan.of(mm), xa, Bi.quan_quan(mm), sb, d, A, B, R, S, S.Mk.app(St.st(m2), S.Quan.of(mm), xa, xb), y, z, sa, sd, ga, gb,
        Sl.mk_app(c, w2, m2, ok, S.Quan.of(mm), xa, xb, R, S, Bi.keep_quan(mm), pr, ps, old(c, hc, xa), old(c, hc, xb)))
    case 3n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 3n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(3n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 4n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 4n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(4n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 5n:
      two(c, w, m, w2, m2, la, 5n, {==}, {==}, mm, a, S.Mask.keep(mm), xa, Bi.quan_keep(mm), sb, d, A, B, R, S, S.Mk.two(St.st(m2), 5, S.Mask.keep(mm), xa, xb, 0), y, z, sa, sd, ga, gb,
        Sl.mk_two(c, w2, m2, ok, 5n, S.Mask.keep(mm), xa, xb, R, S, {==}, Bi.keep_keep(mm), pr, ps, old(c, hc, xa), old(c, hc, xb), {==}))
    case 6n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 6n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(6n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 7n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 7n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(7n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 9n, 2n, f))
    case 8n:
      two(c, w, m, w2, m2, la, 8n, {==}, {==}, mm, a, S.Mask.keep(mm), xa, Bi.quan_keep(mm), sb, d, A, B, R, S, S.Mk.two(St.st(m2), 8, S.Mask.keep(mm), xa, xb, 0), y, z, sa, sd, ga, gb,
        Sl.mk_two(c, w2, m2, ok, 8n, S.Mask.keep(mm), xa, xb, R, S, {==}, Bi.keep_keep(mm), pr, ps, old(c, hc, xa), old(c, hc, xb), {==}))
    case 9n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 9n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(9n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 4n, 2n, f))
    case 10n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 10n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(10n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 5n, 2n, f))
    case 11n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(11n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 7n, 2n, f))
    case 12n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 12n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(12n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 13n:
      two(c, w, m, w2, m2, la, 13n, {==}, {==}, mm, a, S.Quan.of(mm), xa, Bi.quan_quan(mm), sb, d, A, B, R, S, S.Mk.tup(St.st(m2), S.Quan.of(mm), xa, xb), y, z, sa, sd, ga, gb,
        Sl.mk_tup(c, w2, m2, ok, S.Quan.of(mm), xa, xb, R, S, Bi.keep_quan(mm), pr, ps, old(c, hc, xa), old(c, hc, xb)))
    case 14n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 14n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(14n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 6n, 2n, f))
    case 15n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 15n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(15n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 16n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 16n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(16n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 17n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 17n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(17n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 18n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 18n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(18n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 3n, 2n, f))
    case 19n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 19n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(19n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 5n, 2n, f))
    case 20n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 20n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(20n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 21n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 21n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(21n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 8n, 2n, f))
    case 22n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 22n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(22n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 23n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 23n, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(23n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))
    case 24n+j:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 24n+j, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(24n+j), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 2n), 0n, 2n, f))

def join_two(-c: St.Ctx, hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, f: {KW.Shape.old(k) == 2n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +xa: U32, +xb: U32, -y: U32, -z: U32, -o: U32,
  pa: Part<c, w2, m2, xa, sb, d, A>, pb: Part<c, w2, m2, xb, sb, d, B>
) -> Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.two(E.Out{St.st(m2), xb, xa, o}, U.U(k), mm, y, z)>:
  match pa pb:
    case Part{+R, pr, sa, ga} Part{+S, ps, sd, gb}:
      join_two.at(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, B, xa, xb, y, z, o, R, S, pr, ps, sa, sd, ga, gb)

# The second part under a binder
# ------------------------------

def or_imp(n: Bool, b: Bool, s: Bool, h: {Bool.or(n, b) == True{} : Bool}, g: {Pa.Imp(b, s) == True{} : Bool}) -> {Bool.or(n, s) == True{} : Bool}:
  match n b:
    case True{} _:
      {==}
    case False{} True{}:
      Pa.imp_get(True{}, s, g, {==})
    case False{} False{}:
      Tm.no({s == True{} : Bool}, h)

# a variable that is not named still is not in the second part
def bind_ok(k: Nat, +mm: U32, -a: U32, -x: U32, +B: Bk.Term, +S: Bk.Term, +d: Nat, f: {KW.Shape.old(k) == 3n : Nat}, h: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, g: Pa.Keeps(1n+d, B, S)) -> {Mg.Row.ab.ok(k, S.Mask.keep(mm), x, S) == True{} : Bool}:
  match k:
    case 0n:
      Tm.no({Mg.Row.ab.ok(0n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 1n:
      Tm.no({Mg.Row.ab.ok(1n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 2n:
      Tm.no({Mg.Row.ab.ok(2n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 3n:
      Tm.no({Mg.Row.ab.ok(3n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 4n:
      Tm.no({Mg.Row.ab.ok(4n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 5n:
      Tm.no({Mg.Row.ab.ok(5n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 6n:
      {==}
    case 7n:
      Tm.no({Mg.Row.ab.ok(7n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 9n, 3n, f))
    case 8n:
      Tm.no({Mg.Row.ab.ok(8n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 9n:
      Tm.no({Mg.Row.ab.ok(9n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 4n, 3n, f))
    case 10n:
      Tm.no({Mg.Row.ab.ok(10n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 11n:
      Tm.no({Mg.Row.ab.ok(11n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 7n, 3n, f))
    case 12n:
      Tm.no({Mg.Row.ab.ok(12n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 13n:
      Tm.no({Mg.Row.ab.ok(13n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 14n:
      Tm.no({Mg.Row.ab.ok(14n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 6n, 3n, f))
    case 15n:
      Tm.no({Mg.Row.ab.ok(15n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 16n:
      Tm.no({Mg.Row.ab.ok(16n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 17n:
      %Equal.sym(Bool, S.Mask.named(S.Mask.keep(mm)), S.Mask.named(mm), Bi.named_keep(mm)) : {Bool.or(_, Mg.Term.lacks(S, 0n)) == True{} : Bool}
      or_imp(S.Mask.named(mm), Mg.Term.lacks(B, 0n), Mg.Term.lacks(S, 0n), h, Pa.keeps_get(1n+d, B, S, 0n, {==}, g))
    case 18n:
      %Equal.sym(Bool, S.Mask.named(S.Mask.keep(mm)), S.Mask.named(mm), Bi.named_keep(mm)) : {Bool.or(_, Mg.Term.lacks(S, 0n)) == True{} : Bool}
      or_imp(S.Mask.named(mm), Mg.Term.lacks(B, 0n), Mg.Term.lacks(S, 0n), h, Pa.keeps_get(1n+d, B, S, 0n, {==}, g))
    case 19n:
      Tm.no({Mg.Row.ab.ok(19n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 20n:
      Tm.no({Mg.Row.ab.ok(20n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 21n:
      Tm.no({Mg.Row.ab.ok(21n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 8n, 3n, f))
    case 22n:
      Tm.no({Mg.Row.ab.ok(22n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 23n:
      Tm.no({Mg.Row.ab.ok(23n, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 24n+j:
      Tm.no({Mg.Row.ab.ok(24n+j, S.Mask.keep(mm), x, S) == True{} : Bool}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))

def join_bind.at(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, +f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +xa: U32, +xb: U32, -y: U32, -z: U32, -o: U32,
  +R: Bk.Term, +S: Bk.Term, +h: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, +pr: St.Is(c, w2, xa, R), +ps: St.Is(c, w2, xb, S), +sa: Pa.Shape<sb, d, A, R>, +sd: Pa.Shape<sb, 1n+d, B, S>, ga: St.May<m2, Pa.Good<sb, d, A, R>>, gb: St.May<m2, Pa.Good<sb, 1n+d, B, S>>
) -> Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(k), mm, y, z)>:
  match k:
    case 0n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 0n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(0n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 1n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 1n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(1n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 2n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 2n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(2n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 3n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 3n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(3n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 4n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 4n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(4n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 5n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 5n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(5n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 6n:
      two(c, w, m, w2, m2, la, 6n, {==}, {==}, mm, a, S.Mask.keep(mm), xa, Bi.quan_keep(mm), sb, d, A, B, R, S, S.Mk.two(St.st(m2), 6, S.Mask.keep(mm), xa, xb, 1), y, z, sa, sd, ga, gb,
        Sl.mk_two(c, w2, m2, ok, 6n, S.Mask.keep(mm), xa, xb, R, S, {==}, Bi.keep_keep(mm), pr, ps, old(c, hc, xa), old(c, hc, xb),
          bind_ok(6n, mm, a, xa, B, S, d, f, h, Pa.ke_of(sb, 1n+d, B, S, sd))))
    case 7n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 7n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(7n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 9n, 3n, f))
    case 8n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 8n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(8n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 9n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 9n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(9n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 4n, 3n, f))
    case 10n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 10n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(10n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 11n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(11n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 7n, 3n, f))
    case 12n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 12n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(12n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 13n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 13n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(13n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 2n, 3n, f))
    case 14n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 14n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(14n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 6n, 3n, f))
    case 15n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 15n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(15n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 16n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 16n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(16n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 17n:
      two(c, w, m, w2, m2, la, 17n, {==}, {==}, mm, a, S.Mask.keep(mm), xa, Bi.quan_keep(mm), sb, d, A, B, R, S, S.Mk.two(St.st(m2), 17, S.Mask.keep(mm), xa, xb, 1), y, z, sa, sd, ga, gb,
        Sl.mk_two(c, w2, m2, ok, 17n, S.Mask.keep(mm), xa, xb, R, S, {==}, Bi.keep_keep(mm), pr, ps, old(c, hc, xa), old(c, hc, xb),
          bind_ok(17n, mm, a, xa, B, S, d, f, h, Pa.ke_of(sb, 1n+d, B, S, sd))))
    case 18n:
      two(c, w, m, w2, m2, la, 18n, {==}, {==}, mm, a, S.Mask.keep(mm), xa, Bi.quan_keep(mm), sb, d, A, B, R, S, S.Mk.two(St.st(m2), 18, S.Mask.keep(mm), xa, xb, 1), y, z, sa, sd, ga, gb,
        Sl.mk_two(c, w2, m2, ok, 18n, S.Mask.keep(mm), xa, xb, R, S, {==}, Bi.keep_keep(mm), pr, ps, old(c, hc, xa), old(c, hc, xb),
          bind_ok(18n, mm, a, xa, B, S, d, f, h, Pa.ke_of(sb, 1n+d, B, S, sd))))
    case 19n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 19n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(19n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 5n, 3n, f))
    case 20n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 20n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(20n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 21n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 21n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(21n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 8n, 3n, f))
    case 22n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 22n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(22n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 23n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 23n, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(23n), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))
    case 24n+j:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 24n+j, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(24n+j), mm, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 3n), 0n, 3n, f))

def join_bind(-c: St.Ctx, hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, f: {KW.Shape.old(k) == 3n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +xa: U32, +xb: U32, -y: U32, -z: U32, -o: U32,
  h: {Mg.Row.ab.ok(k, mm, a, B) == True{} : Bool}, pa: Part<c, w2, m2, xa, sb, d, A>, pb: Part<c, w2, m2, xb, sb, 1n+d, B>
) -> Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), k, mm, a, A, B), y, z, E.Join.bind(E.Out{St.st(m2), xb, xa, o}, U.U(k), mm, y, z)>:
  match pa pb:
    case Part{+R, pr, sa, ga} Part{+S, ps, sd, gb}:
      join_bind.at(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, B, xa, xb, y, z, o, R, S, h, pr, ps, sa, sd, ga, gb)

def join_mat(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +mm: U32, +a: U32, h: {Mg.Names.has(St.Ctx.N(c), a) == True{} : Bool}, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +xa: U32, +xb: U32, -y: U32, -z: U32, -o: U32,
  pa: Part<c, w2, m2, xa, sb, d, A>, pb: Part<c, w2, m2, xb, sb, d, B>
) -> Mapped<c, w, m, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), y, z, E.Join.mat(E.Out{St.st(m2), xb, xa, o}, a, y, z)>:
  match pa pb:
    case Part{+R, pr, +sa, ga} Part{+S, ps, +sd, gb}:
      made_out(c, w, m, w2, m2, la, sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), Mg.Made2(St.Ctx.N(c), 11n, mm, a, R, S), S.Mk.mat(St.st(m2), a, xa, xb), y, z,
        Pa.shape2(11n, {==}, St.Ctx.N(c), mm, a, mm, a, sb, d, A, R, B, S, sa, sd),
        may_two(m2, Pa.Good<sb, d, A, R>, Pa.Good<sb, d, B, S>, Pa.Good<sb, d, Mg.Made2(St.Ctx.N(c), 11n, mm, a, A, B), Mg.Made2(St.Ctx.N(c), 11n, mm, a, R, S)>,
          p => q => Pa.good2(11n, {==}, St.Ctx.N(c), mm, a, sb, d, A, R, B, S, p, q), ga, gb),
        Sl.mk_mat(c, w2, m2, ok, a, xa, xb, R, S, h, pr, ps, old(c, hc, xa), old(c, hc, xb)))

# One part
# --------

def one(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +la: St.Later<w, m, w2, m2>, +k: Nat, +f: {Tm.One(k) == True{} : Bool}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +R: Bk.Term, -r: S.St & U32, -y: U32, -z: U32,
  sa: Pa.Shape<sb, Nat.add(Sl.Dep(k), d), A, R>, ga: St.May<m2, Pa.Good<sb, Nat.add(Sl.Dep(k), d), A, R>>, g: Sl.made(c, w2, m2, r, Mg.Made1(St.Ctx.N(c), k, mm, a, R))
) -> Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Out.of(r, y, z)>:
  made_out(c, w, m, w2, m2, la, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), Mg.Made1(St.Ctx.N(c), k, mm, a, R), r, y, z,
    Pa.shape1(k, f, St.Ctx.N(c), mm, a, mm, a, sb, d, A, R, sa),
    may_one(m2, Pa.Good<sb, Nat.add(Sl.Dep(k), d), A, R>, Pa.Good<sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), Mg.Made1(St.Ctx.N(c), k, mm, a, R)>, p => Pa.good1(k, f, St.Ctx.N(c), mm, a, sb, d, A, R, p), ga), g)

def join_lam(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +xa: U32, -y: U32, -z: U32, -o1: U32, -o2: U32,
  pa: Part<c, w2, m2, xa, sb, 1n+d, A>
) -> Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(9n), S.Mask.keep(mm), 1, y, z)>:
  match pa:
    case Part{+R, pr, sa, ga}:
      one(c, w, m, w2, m2, la, 9n, {==}, mm, a, sb, d, A, R, S.Mk.one(St.st(m2), 9, S.Mask.keep(mm), xa, 1), y, z, sa, ga,
        (%Equal.cong(U32, Bk.Term, x => Bk.Term.Lam{Mg.Quan.up(U32.to_nat(x)), R}, S.Quan.of(S.Mask.keep(mm)), S.Quan.of(mm), Bi.quan_keep(mm)) : Sl.made(c, w2, m2, S.Mk.one(St.st(m2), 9, S.Mask.keep(mm), xa, 1), _);
         Sl.mk_one(c, w2, m2, ok, 9n, S.Mask.keep(mm), xa, R, {==}, Bi.keep_keep(mm), pr, old(c, hc, xa))))

def join_one.at(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, +f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +xa: U32, -y: U32, -z: U32, -o1: U32, -o2: U32,
  +R: Bk.Term, +pr: St.Is(c, w2, xa, R), +sa: Pa.Shape<sb, d, A, R>, ga: St.May<m2, Pa.Good<sb, d, A, R>>
) -> Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(k), 0, 0, y, z)>:
  match k:
    case 0n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 0n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(0n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 1n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 1n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(1n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 2n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 2n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(2n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 3n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 3n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(3n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 4n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 4n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(4n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 5n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 5n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(5n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 6n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 6n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(6n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 7n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 7n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(7n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 9n, 5n, f))
    case 8n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 8n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(8n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 9n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 9n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(9n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 4n, 5n, f))
    case 10n:
      one(c, w, m, w2, m2, la, 10n, {==}, mm, a, sb, d, A, R, S.Mk.one(St.st(m2), 10, 0, xa, 0), y, z, sa, ga, Sl.mk_one(c, w2, m2, ok, 10n, 0, xa, R, {==}, {==}, pr, old(c, hc, xa)))
    case 11n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 11n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(11n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 7n, 5n, f))
    case 12n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 12n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(12n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 13n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 13n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(13n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 2n, 5n, f))
    case 14n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(14n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 6n, 5n, f))
    case 15n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 15n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(15n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 16n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 16n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(16n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 17n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 17n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(17n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 18n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 18n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(18n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 3n, 5n, f))
    case 19n:
      one(c, w, m, w2, m2, la, 19n, {==}, mm, a, sb, d, A, R, S.Mk.one(St.st(m2), 19, 0, xa, 0), y, z, sa, ga, Sl.mk_one(c, w2, m2, ok, 19n, 0, xa, R, {==}, {==}, pr, old(c, hc, xa)))
    case 20n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 20n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(20n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 21n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 21n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(21n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 8n, 5n, f))
    case 22n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 22n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(22n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 23n:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 23n, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(23n), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))
    case 24n+j:
      Tm.no(Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 24n+j, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(24n+j), 0, 0, y, z)>, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 5n), 0n, 5n, f))

def join_one(-c: St.Ctx, hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, f: {KW.Shape.old(k) == 5n : Nat}, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +xa: U32, -y: U32, -z: U32, -o1: U32, -o2: U32,
  pa: Part<c, w2, m2, xa, sb, d, A>
) -> Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), k, mm, a, A), y, z, E.Join.one(E.Out{St.st(m2), xa, o1, o2}, U.U(k), 0, 0, y, z)>:
  match pa:
    case Part{+R, pr, sa, ga}:
      join_one.at(c, hc, w, m, w2, m2, la, ok, k, f, mm, a, sb, d, A, xa, y, z, o1, o2, R, pr, sa, ga)

def join_suc(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +mm: U32, +a: U32, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +h: {Mg.Row.b.ok(14n, a, A) == True{} : Bool}, +xa: U32, -y: U32, -z: U32, -o1: U32, -o2: U32,
  pa: Part<c, w2, m2, xa, sb, d, A>
) -> Mapped<c, w, m, sb, d, Mg.Made1(St.Ctx.N(c), 14n, mm, a, A), y, z, E.Join.suc(E.Out{St.st(m2), xa, o1, o2}, a, y, z)>:
  match pa:
    case Part{+R, pr, sa, ga}:
      -N = St.Ctx.N(c)
      +n = U32.to_nat(a)
      -s = Mg.Names.get(N, 5)
      -u = Mg.Names.get(N, 4)
      made_out(c, w, m, w2, m2, la, sb, d, Mg.Sucs(n, s, u, A), Mg.Sucs(n, s, u, R), S.Mk.suc(St.st(m2), a, xa), y, z,
        Pa.shape_sucs(n, sb, d, s, u, A, R, sa),
        may_one(m2, Pa.Good<sb, d, A, R>, Pa.Good<sb, d, Mg.Sucs(n, s, u, A), Mg.Sucs(n, s, u, R)>, p => Pa.good_sucs(n, sb, d, s, u, A, R, p), ga),
        Sl.mk_suc(c, w2, m2, ok, a, xa, R, K.and.r(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), h), pr, old(c, hc, xa)))

# Three parts
# -----------

def three(-c: St.Ctx, +hc: Checks(c), -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, +m2: St.M, +la: St.Later<w, m, w2, m2>, +ok: St.Ok<c, w2, m2>, +k: Nat, +f: {Tm.Three(k) == True{} : Bool}, +g: {Mg.Form(k) == 5n : Nat}, +sb: Pa.Sb, +d: Nat, +A: Bk.Term, +B: Bk.Term, +C: Bk.Term, +xa: U32, +xb: U32, +xc: U32, -y: U32, -z: U32,
  pa: Part<c, w2, m2, xa, sb, d, A>, pb: Part<c, w2, m2, xb, sb, Nat.add(Sl.Dep(k), d), B>, pc: Part<c, w2, m2, xc, sb, d, C>
) -> Mapped<c, w, m, sb, d, Mg.Made3(k, A, B, C), y, z, E.Join.three(E.Out{St.st(m2), xc, xb, xa}, U32.from_nat(k), U32.from_nat(Sl.Dep(k)), y, z)>:
  match pa pb pc:
    case Part{+R, pr, sa, ga} Part{+S, ps, sd, gb} Part{+V, pv, sv, gc}:
      made_out(c, w, m, w2, m2, la, sb, d, Mg.Made3(k, A, B, C), Mg.Made3(k, R, S, V), S.Mk.three(St.st(m2), U32.from_nat(k), xa, xb, xc, U32.from_nat(Sl.Dep(k))), y, z,
        Pa.shape3(k, f, sb, d, A, R, B, S, C, V, sa, sd, sv),
        may_three(m2, Pa.Good<sb, d, A, R>, Pa.Good<sb, Nat.add(Sl.Dep(k), d), B, S>, Pa.Good<sb, d, C, V>, Pa.Good<sb, d, Mg.Made3(k, A, B, C), Mg.Made3(k, R, S, V)>,
          p => q => r => Pa.good3(k, f, sb, d, A, R, B, S, C, V, p, q, r), ga, gb, gc),
        Sl.mk_three(c, w2, m2, ok, k, xa, xb, xc, R, S, V, g, pr, ps, pv, old(c, hc, xa), old(c, hc, xb), old(c, hc, xc)))

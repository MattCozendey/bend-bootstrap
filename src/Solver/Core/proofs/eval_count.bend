import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../../../Compiler/shared/wasm/frag.bend as Fg
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../../../Eval/impl.bend as Ev
import ../store.bend as S
import ../eval.bend as E
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./known_terms.bend as K
import ./state.bend as St
import ./store.bend as Sl
import ./store_suc.bend as Uc
import ./subst.bend as Su
import ./spine.bend as Sp
import ./eval_runs.bend as Rn
import ./eval_num.bend as Nu
import ./eval_nat.bend as Cn
import ./eval_store.bend as Es
import ./eval_job.bend as J
import ./eval_need.bend as Ne
import ./eval_rest.bend as Re
import ./eval_fast.bend as Fa

# The rule of U32.from_nat
# ========================

# The names
# ---------

type Labs<-N: Mg.Names> is Data:
  Labs{
    e4: {Mg.Names.get(N, 4) == Nu.Un() : Mg.Name}, h4: {Mg.Names.has(N, 4) == True{} : Bool},
    e16: {Mg.Names.get(N, 16) == K.Nm([85, 51, 50]) : Mg.Name}, h16: {Mg.Names.has(N, 16) == True{} : Bool},
    e17: {Mg.Names.get(N, 17) == Cn.Wc() : Mg.Name}, h17: {Mg.Names.has(N, 17) == True{} : Bool},
    e18: {Mg.Names.get(N, 18) == K.Nm([87, 78, 105, 108]) : Mg.Name}, h18: {Mg.Names.has(N, 18) == True{} : Bool},
    e19: {Mg.Names.get(N, 19) == Cn.Fal() : Mg.Name}, h19: {Mg.Names.has(N, 19) == True{} : Bool},
    e20: {Mg.Names.get(N, 20) == Cn.Tru() : Mg.Name}, h20: {Mg.Names.has(N, 20) == True{} : Bool},
    h13: {Mg.Names.has(N, 13) == True{} : Bool}, h14: {Mg.Names.has(N, 14) == True{} : Bool}, h15: {Mg.Names.has(N, 15) == True{} : Bool}}

def labs(-N: Mg.Names, no: St.NamesOk<N>) -> Labs<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Labs<_>
      Labs{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}

def lab_is(-c: St.Ctx, -w: Mg.Rows, +k: U32, -n: Mg.Name, e: {Mg.Names.get(St.Ctx.N(c), k) == n : Mg.Name}, h: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, h2: {U32.is_lt(k, 16777216) == True{} : Bool}) -> St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{n}):
  %e : St.Is(c, w, S.Ref.lab(k), Bk.Term.Lab{_})
  Sl.is_lab(c, w, k, h, h2)

# A pair whose parts are X and Y, while there are steps
# -----------------------------------------------------

def pair_same(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +A: Bk.Term, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term, -r: S.St & U32, qa: St.May<m, {A == X : Bk.Term}>, qb: St.May<m, {B == Y : Bk.Term}>, tt: Sl.Tight(K.Kt.pair(A, B)), g: Sl.made(c, w, m, r, K.Kt.pair(A, B))
) -> J.Gives(c, w, m, K.Kt.pair(X, Y), r):
  match g:
    case St.Ran{w2, m2, t, +Z, e, ok, +la, pt, ol, kd, qz}:
      St.Ran{w2, m2, t, Z, e, ok, la, pt, ol, Ne.made_tight(Z, K.Kt.pair(A, B), kd, tt),
        J.may_both(m2, {A == X : Bk.Term}, {Z == K.Kt.pair(A, Y) : Bk.Term}, {Z == K.Kt.pair(X, Y) : Bk.Term}, Sl.may_later(w, m, w2, m2, {A == X : Bk.Term}, la, qa),
          J.may_both(m2, {B == Y : Bk.Term}, {Z == K.Kt.pair(A, B) : Bk.Term}, {Z == K.Kt.pair(A, Y) : Bk.Term}, Sl.may_later(w, m, w2, m2, {B == Y : Bk.Term}, la, qb), qz,
            b => z => (%b : {Z == K.Kt.pair(A, _) : Bk.Term}; z)),
          a => z => (%a : {Z == K.Kt.pair(_, Y) : Bk.Term}; z))}

def pair(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +a: U32, +b: U32, +A: Bk.Term, +B: Bk.Term, +X: Bk.Term, +Y: Bk.Term,
  pa: St.Is(c, w, a, A), pb: St.Is(c, w, b, B), ta: Sl.Tight(A), tb: Sl.Tight(B), qa: St.May<m, {A == X : Bk.Term}>, qb: St.May<m, {B == Y : Bk.Term}>
) -> J.Gives(c, w, m, K.Kt.pair(X, Y), S.Mk.tup(St.st(m), 1, a, b)):
  pair_same(c, w, m, A, B, X, Y, S.Mk.tup(St.st(m), 1, a, b), qa, qb, Re.tight_two(Mg.Term.loose(A), Mg.Term.loose(B), ta, tb),
    Sl.mk_tup(c, w, m, ok, 1, a, b, A, B, {==}, pa, pb, J.older(c, a, hc), J.older(c, b, hc)))

def yes(-m: St.M, -A: Bk.Term) -> St.May<m, {A == A : Bk.Term}>:
  St.May.yes{{==}}

# The word of a number
# --------------------

type Bit<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -b: U32, -X: Bk.Term> is Data:
  Bit{B: Bk.Term, pb: St.Is(c, w, b, B), tb: Sl.Tight(B), qb: St.May<m, {B == X : Bk.Term}>}

def bit_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -b: U32, -X: Bk.Term, +la: St.Later<w, m, w2, m2>, x: Bit<c, w, m, b, X>) -> Bit<c, w2, m2, b, X>:
  match x:
    case Bit{B, pb, tb, qb}:
      Bit{B, Sl.is_later(c, w, m, w2, m2, la, b, B, pb), tb, Sl.may_later(w, m, w2, m2, {B == X : Bk.Term}, la, qb)}

def bit_pick(o: Bool, -c: St.Ctx, -w: Mg.Rows, -m: St.M, -f: U32, -t: U32, bf: Bit<c, w, m, f, K.Kt.bit(False{})>, bt: Bit<c, w, m, t, K.Kt.bit(True{})>) -> Bit<c, w, m, Bool.pick(U32, o, t, f), K.Kt.bit(o)>:
  match o:
    case True{}:
      bt
    case False{}:
      bf

def bits_con(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X), E.Bits.con(r)):
  match l g:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X), E.Bits.con(_))
      J.ran_later(c, w, m, w2, m2, S.Mk.tup(St.st(m2), 1, S.Lab.wcon(), t), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X) : Bk.Term}, la,
        pair(c, w2, m2, ok, hc, S.Lab.wcon(), t, Bk.Term.Lab{Cn.Wc()}, T, Bk.Term.Lab{Cn.Wc()}, X, lab_is(c, w2, 17, Cn.Wc(), e17, h17, {==}), pt, {==}, tt, yes(m2, Bk.Term.Lab{Cn.Wc()}), qt))

def bits_pair(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +b: U32, +B: Bk.Term, bb: Bit<c, w, m, b, B>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)), E.Bits.pair(r, b)):
  match bb g:
    case Bit{+BB, pb, tb, qb} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)), E.Bits.pair(_, b))
      J.ran_later(c, w, m, w2, m2, E.Bits.con(S.Mk.tup(St.st(m2), 1, b, t)), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)) : Bk.Term}, la,
        bits_con(c, w2, m2, hc, l, K.Kt.pair(B, X), S.Mk.tup(St.st(m2), 1, b, t),
          pair(c, w2, m2, ok, hc, b, t, BB, T, B, X, Sl.is_later(c, w, m, w2, m2, la, b, BB, pb), pt, tb, tt, Sl.may_later(w, m, w2, m2, {BB == B : Bk.Term}, la, qb), qt)))

def unit_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.unit(), K.Kt.end()):
  match l:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15}:
      lab_is(c, w, 4, Nu.Un(), e4, h4, {==})

def bits_bit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +b: U32, +B: Bk.Term, bb: Bit<c, w, m, b, B>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) ->
  J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))), E.Bits.bit(r, b)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))), E.Bits.bit(_, b))
      J.ran_later(c, w, m, w2, m2, E.Bits.pair(S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()), b), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))) : Bk.Term}, la,
        bits_pair(c, w2, m2, hc, l, b, B, bit_later(c, w, m, w2, m2, b, B, la, bb), K.Kt.pair(X, K.Kt.end()), S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()),
          pair(c, w2, m2, ok, hc, t, S.Lab.unit(), T, K.Kt.end(), X, K.Kt.end(), pt, unit_is(c, w2, l), tt, {==}, qt, yes(m2, K.Kt.end()))))

def one_eq(b: Bool) -> {U32.is_eq(Bool.to_u32(b), 1) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def low_bit(+n: Nat) -> {Fg.Bit(U.U(n)) == Q.odd(n) : Bool}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Fg.Bit(_) == Q.odd(n) : Bool}
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), N.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {Fg.Bit(U32{_}) == Q.odd(n) : Bool}
  {==}

def odd_bit(+n: Nat) -> {U32.is_eq(U32.and(U.U(n), 1), 1) == Q.odd(n) : Bool}:
  %Equal.sym(U32, U32.and(U.U(n), 1), Bool.to_u32(Fg.Bit(U.U(n))), Fg.and.one(U.U(n))) : {U32.is_eq(_, 1) == Q.odd(n) : Bool}
  %Equal.sym(Bool, Fg.Bit(U.U(n)), Q.odd(n), low_bit(n)) : {U32.is_eq(Bool.to_u32(_), 1) == Q.odd(n) : Bool}
  one_eq(Q.odd(n))

def wnil_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.wnil(), Bk.Term.Lab{K.Nm([87, 78, 105, 108])}):
  match l:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15}:
      lab_is(c, w, 18, K.Nm([87, 78, 105, 108]), e18, h18, {==})

def false_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.false(), Bk.Term.Lab{Cn.Fal()}):
  match l:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15}:
      lab_is(c, w, 19, Cn.Fal(), e19, h19, {==})

def true_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.true(), Bk.Term.Lab{Cn.Tru()}):
  match l:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15}:
      lab_is(c, w, 20, Cn.Tru(), e20, h20, {==})

def u32_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.u32(), Bk.Term.Lab{K.Nm([85, 51, 50])}):
  match l:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15}:
      lab_is(c, w, 16, K.Nm([85, 51, 50]), e16, h16, {==})

def bits_nil(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>) -> J.Gives(c, w, m, K.Kt.word(0n, 0n), S.Mk.tup(St.st(m), 1, S.Lab.wnil(), S.Lab.unit())):
  +W = {Bk.Term.Lab{K.Nm([87, 78, 105, 108])} : Bk.Term}
  pair(c, w, m, ok, hc, S.Lab.wnil(), S.Lab.unit(), W, K.Kt.end(), W, K.Kt.end(), wnil_is(c, w, l), unit_is(c, w, l), {==}, {==}, yes(m, W), yes(m, K.Kt.end()))

def bits_of(
  -c: St.Ctx, -w: Mg.Rows, n: Nat, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, +t: U32,
  +bf: Bit<c, w, m, f, K.Kt.bit(False{})>, +bt: Bit<c, w, m, t, K.Kt.bit(True{})>
) -> J.Gives(c, w, m, K.Kt.word(n, j), E.Bits.of(n, St.st(m), k, f, t)):
  match n:
    case 0n:
      bits_nil(c, w, m, ok, hc, l)
    case 1n++p:
      bits_bit(c, w, m, hc, l, Bool.pick(U32, U32.is_eq(U32.and(k, 1), 1), t, f), K.Kt.bit(Q.odd(j)),
        (%Equal.sym(U32, k, U.U(j), ek) : Bit<c, w, m, Bool.pick(U32, U32.is_eq(U32.and(_, 1), 1), t, f), K.Kt.bit(Q.odd(j))>;
         %Equal.sym(Bool, U32.is_eq(U32.and(U.U(j), 1), 1), Q.odd(j), odd_bit(j)) : Bit<c, w, m, Bool.pick(U32, _, t, f), K.Kt.bit(Q.odd(j))>;
         bit_pick(Q.odd(j), c, w, m, f, t, bf, bt)),
        K.Kt.word(p, Q.half(j)), E.Bits.of(p, St.st(m), U32.shr(k), f, t),
        bits_of(c, w, p, m, ok, hc, l, U32.shr(k), Q.half(j), (%Equal.sym(U32, k, U.U(j), ek) : {U32.shr(_) == U.U(Q.half(j)) : U32}; Ho.shr.half(j, hj)), Q.half.fits(j, 31n, hj), f, t, bf, bt))

def bit_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, +T: Bk.Term, -X: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T), qt: St.May<m, {T == X : Bk.Term}>) -> Bit<c, w, m, t, X>:
  Bit{T, pt, tt, qt}

def word_true(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, bf: Bit<c, w, m, f, K.Kt.bit(False{})>, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(True{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.true(r, k, f)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.true(_, k, f))
      J.ran_later(c, w, m, w2, m2, E.Bits.of(32n, St.st(m2), k, f, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(32n, j) : Bk.Term}, la,
        bits_of(c, w2, 32n, m2, ok, hc, l, k, j, ek, hj, f, t, bit_later(c, w, m, w2, m2, f, K.Kt.bit(False{}), la, bf), bit_of(c, w2, m2, t, T, K.Kt.bit(True{}), pt, tt, qt)))

def word_false(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(False{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.false(r, k)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.false(_, k))
      +L = {Bk.Term.Lab{Cn.Tru()} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, E.Word.true(S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()), k, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(32n, j) : Bk.Term}, la,
        word_true(c, w2, m2, hc, l, k, j, ek, hj, t, bit_of(c, w2, m2, t, T, K.Kt.bit(False{}), pt, tt, qt), S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()),
          pair(c, w2, m2, ok, hc, S.Lab.true(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), true_is(c, w2, l), unit_is(c, w2, l), {==}, {==}, yes(m2, L), yes(m2, K.Kt.end()))))

def Lit(X: Bk.Term) -> Bk.Term:
  K.Kt.pair(Bk.Term.Lab{K.Nm([85, 51, 50])}, X)

def word_lab(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, Lit(X), E.Word.lab(r)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Lit(X), E.Word.lab(_))
      +L = {Bk.Term.Lab{K.Nm([85, 51, 50])} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, S.Mk.tup(St.st(m2), 1, S.Lab.u32(), t), Y => Sl.Tight(Y), Y => {Y == Lit(X) : Bk.Term}, la,
        pair(c, w2, m2, ok, hc, S.Lab.u32(), t, L, T, L, X, u32_is(c, w2, l), pt, {==}, tt, yes(m2, L), qt))

def word_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, Lit(K.Kt.pair(X, K.Kt.end())), E.Word.end(r)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Lit(K.Kt.pair(X, K.Kt.end())), E.Word.end(_))
      J.ran_later(c, w, m, w2, m2, E.Word.lab(S.Mk.tup(St.st(m2), 1, t, S.Lab.unit())), Y => Sl.Tight(Y), Y => {Y == Lit(K.Kt.pair(X, K.Kt.end())) : Bk.Term}, la,
        word_lab(c, w2, m2, hc, l, K.Kt.pair(X, K.Kt.end()), S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()),
          pair(c, w2, m2, ok, hc, t, S.Lab.unit(), T, K.Kt.end(), X, K.Kt.end(), pt, unit_is(c, w2, l), tt, {==}, qt, yes(m2, K.Kt.end()))))

def word_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}) -> J.Gives(c, w, m, K.Kt.u32(j), E.Word.of(St.st(m), k)):
  +l = labs(St.Ctx.N(c), Es.ok_names(c, w, m, ok))
  +L = {Bk.Term.Lab{Cn.Fal()} : Bk.Term}
  word_end(c, w, m, hc, l, K.Kt.word(32n, j), E.Word.false(S.Mk.tup(St.st(m), 1, S.Lab.false(), S.Lab.unit()), k),
    word_false(c, w, m, hc, l, k, j, ek, hj, S.Mk.tup(St.st(m), 1, S.Lab.false(), S.Lab.unit()),
      pair(c, w, m, ok, hc, S.Lab.false(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), false_is(c, w, l), unit_is(c, w, l), {==}, {==}, yes(m, L), yes(m, K.Kt.end()))))

# The bodies are asked for: a good state is still there
# -----------------------------------------------------

type Asked<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: S.St & Bool, -P: Data> is Data:
  Asked{m2: St.M, b: Bool, e: {r == (St.st(m2), b) : S.St & Bool}, ok: St.Ok<c, w, m2>, la: St.Later<w, m, w, m2>, q: St.If<b, P>}

def Got.open(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, _, o}}:
      o
    case None{}:
      False{}

# the body of a def that has the flag, where no check opens it
def flagged(-c: St.Ctx, -w: Mg.Rows, -k: U32, -x: S.Def, -o: Bool, -n: Mg.Name, -T: Bk.Term, -u: Bk.Term, sh: {St.Shut(St.Ctx.N(c)) == True{} : Bool}, so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool},
  g: {Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)) == Some{Bk.Def{n, T, u, True{}}} : Maybe<Bk.Def>}, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>) -> {Es.Part(True{}, o, x) == 0 : U32}:
  match d:
    case St.DefOk.none{e}:
      %Equal.sym(S.Def, x, S.Def{0, 0, 0, 0}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      %Equal.sym(Bool, o, False{}, Es.shut_world(St.Ctx.N(c), o, sh, so)) : {Es.Part(True{}, _, S.Def{0, 0, 0, 0}) == 0 : U32}
      {==}
    case St.DefOk.out{kc, _, no}:
      Kt.ff({Es.Part(True{}, o, x) == 0 : U32}, Equal.cong(Maybe<Bk.Def>, Bool, m => Got.open(m), None{}, Some{Bk.Def{n, T, u, True{}}},
        Equal.trans(Maybe<Bk.Def>, None{}, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), Some{Bk.Def{n, T, u, True{}}}, Equal.sym(Maybe<Bk.Def>, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), None{}, no), g)))
    case St.DefOk.shut{sh2, i, t, b, f, e, j, T2, v, hk, nz, pl, gi, gb, gj, pt, ct, nt, op}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      Es.part_shut(St.Ctx.N(c), o, i, t, b, f, sh, so, op)
    case St.DefOk.some{i, t, b, f, e, j, T2, v, o2, hk, nz, pl, gi, gb, gj, pt, pb, ct, cv, nt, nb, op, ru}:
      %Equal.sym(S.Def, x, S.Def{i, t, b, f}, e) : {Es.Part(True{}, o, _) == 0 : U32}
      Es.part_shut(St.Ctx.N(c), o, i, t, b, f, sh, so, Equal.trans(Bool, U32.is_eq(U32.and(f, 1), 1), o2, True{}, op,
        (%gb : {Got.open(_) == True{} : Bool}; %Equal.sym(Maybe<Bk.Def>, Ev.Book.get(St.Ctx.ds(c), Mg.Names.get(St.Ctx.N(c), k)), Some{Bk.Def{n, T, u, True{}}}, g) : {Got.open(_) == True{} : Bool}; {==})))

# with its body, the def is the one that the rule rests on
def dep_has(-c: St.Ctx, -w: Mg.Rows, -k: U32, -x: S.Def, -o: Bool, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>,
  so: {Bool.and(St.Shut(St.Ctx.N(c)), o) == False{} : Bool}, d: St.DefOk<St.Ctx.N(c), St.Ctx.ds(c), w, k, x>) -> St.If<Bool.not(U32.is_zero(Es.Part(True{}, o, x))), Nu.Has<St.Ctx.ds(c), nm, B>>:
  match h:
    case St.Dep.is{n, T, o1, e}:
      St.If.yes{Nu.Has{n, T, o1, e}}
    case St.Dep.shut{sh, n, T, u, e}:
      St.If.no{(%Equal.sym(U32, Es.Part(True{}, o, x), 0, flagged(c, w, k, x, o, n, T, u, sh, so,
        (%Equal.sym(Mg.Name, Mg.Names.get(St.Ctx.N(c), k), nm, en) : {Ev.Book.get(St.Ctx.ds(c), _) == Some{Bk.Def{n, T, u, True{}}} : Maybe<Bk.Def>}; e), d)) : {Bool.not(U32.is_zero(_)) == False{} : Bool}; {==})}

def if_both(b: Bool, -d: Bool, -P: Data, -Q: Data, p: St.If<b, P>, q: St.If<d, Q>) -> St.If<Bool.and(b, d), Ar.Both<P, Q>>:
  match b p q:
    case False{} _ _:
      St.If.no{{==}}
    case True{} St.If.no{e} _:
      St.If.no{Kt.ft({d == False{} : Bool}, e)}
    case True{} _ St.If.no{e}:
      St.If.no{e}
    case True{} St.If.yes{p} St.If.yes{q}:
      St.If.yes{Ar.Both{p, q}}

def asked_got(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -k: U32, -r: E.Got, b: Bool, -P: Data, p: St.If<b, P>, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, v: Es.Viewed<c, w, m, k, True{}, r>)
  -> Asked<c, w, m, E.Asked.of(r, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  match v:
    case Es.Viewed{+x, d, m2, +o, e, so, ok, la}:
      +m2 = m2
      +b = b
      %Equal.sym(E.Got, r, E.Got{St.st(m2), Es.Part(True{}, o, x), Es.Rule(x)}, e) : Asked<c, w, m, E.Asked.of(_, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
      Asked{m2, Bool.and(b, Bool.not(U32.is_zero(Es.Part(True{}, o, x)))), {==}, ok, la, if_both(b, Bool.not(U32.is_zero(Es.Part(True{}, o, x))), P, Nu.Has<St.Ctx.ds(c), nm, B>, p, dep_has(c, w, k, x, o, nm, en, B, h, so, d))}

def asked(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +k: U32, b: Bool, -P: Data, p: St.If<b, P>, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool})
  -> Asked<c, w, m, E.Asked.of(E.Def.body(St.st(m), k), b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  +b = b
  %Es.ask_body(St.st(m), k) : Asked<c, w, m, E.Asked.of(_, b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
  asked_got(c, w, m, k, Es.Def.ask(St.st(m), k, 1, True{}), b, P, p, nm, en, B, h, Es.viewed(c, w, m, ok, k, 1, True{}, hk))

def asked_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -m1: St.M, -r: S.St & Bool, -P: Data, la: St.Later<w, m, w, m1>, a: Asked<c, w, m1, r, P>) -> Asked<c, w, m, r, P>:
  match a:
    case Asked{m2, b, e, ok, la2, q}:
      Asked{m2, b, e, ok, Sl.later_trans(w, m, w, m1, w, m2, la, la2), q}

def asked_next(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +k: U32, -P: Data, -nm: Mg.Name, en: {Mg.Names.get(St.Ctx.N(c), k) == nm : Mg.Name}, -B: Bk.Term, h: St.Dep<St.Ctx.N(c), St.Ctx.ds(c), nm, B>, hk: {Mg.Names.has(St.Ctx.N(c), k) == True{} : Bool}, -r: S.St & Bool, a: Asked<c, w, m, r, P>)
  -> Asked<c, w, m, E.Asked.next(r, k), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>:
  match a:
    case Asked{+m2, +b, e, ok, la, q}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : Asked<c, w, m, E.Asked.next(_, k), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>>
      asked_later(c, w, m, m2, E.Asked.of(E.Def.body(St.st(m2), k), b), Ar.Both<P, Nu.Has<St.Ctx.ds(c), nm, B>>, la, asked(c, w, m2, ok, k, b, P, q, nm, en, B, h, hk))

type Incs<-N: Mg.Names> is Data:
  Incs{e13: {Mg.Names.get(N, 13) == Cn.In() : Mg.Name}, e14: {Mg.Names.get(N, 14) == Cn.Wn() : Mg.Name}, e15: {Mg.Names.get(N, 15) == Cn.Ln() : Mg.Name}}

def incs(-N: Mg.Names, no: St.NamesOk<N>) -> Incs<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Incs<_>
      Incs{{==}, {==}, {==}}

# the three bodies are there
def Bodies3(-c: St.Ctx) -> Data:
  Ar.Both<Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Nu.Has<St.Ctx.ds(c), Cn.Ln(), K.Kt.u32(0n)>>

def asked_go(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, l: Labs<St.Ctx.N(c)>, i: Incs<St.Ctx.N(c)>, bs: J.Nats<c>) -> Asked<c, w, m, E.Asked.inc(St.st(m)), Bodies3(c)>:
  match l i bs:
    case Labs{e4, h4, e16, h16, e17, h17, e18, h18, e19, h19, e20, h20, h13, h14, h15} Incs{e13, e14, e15} J.Nats{hf, h1, h2, h3}:
      asked_next(c, w, m, 15, Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Cn.Ln(), e15, K.Kt.u32(0n), h3, h15, E.Asked.next(E.Asked.of(E.Def.body(St.st(m), 13), True{}), 14),
        asked_next(c, w, m, 14, Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Cn.Wn(), e14, K.Kt.step(), h2, h14, E.Asked.of(E.Def.body(St.st(m), 13), True{}),
          asked(c, w, m, ok, 13, True{}, Unit, St.If.yes{Unit{}}, Cn.In(), e13, K.Kt.inc(), h1, h13)))

def asked_inc(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, bs: J.Nats<c>) -> Asked<c, w, m, E.Asked.inc(St.st(m)), Bodies3(c)>:
  asked_go(c, w, m, ok, labs(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), incs(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), bs)

def bodies(-c: St.Ctx, bs: J.Nats<c>, h: Bodies3(c)) -> Cn.Bodies<St.Ctx.ds(c)>:
  match bs h:
    case J.Nats{hf, _, _, _} Ar.Both{Ar.Both{Ar.Both{_, h1}, h2}, h3}:
      Cn.Bodies{hf, h1, h2, h3}

# The word of a number keeps only its low 32 bits
# -----------------------------------------------

def Kw(n: Nat, x: Word(n)) -> Bk.Term:
  match n:
    case 0n:
      K.Kt.word(0n, 0n)
    case 1n+p:
      match x:
        case WCon{b, t}:
          K.Kt.pair(Bk.Term.Lab{K.Nm([87, 67, 111, 110])}, K.Kt.pair(K.Kt.bit(b), K.Kt.pair(Kw(p, t), K.Kt.end())))

def kw(n: Nat, +j: Nat) -> {K.Kt.word(n, j) == Kw(n, N.from(n, j)) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, j), WCon{Q.odd(j), N.from(p, Q.half(j))}, Q.from.half(j, p)) : {K.Kt.word(1n+p, j) == Kw(1n+p, _) : Bk.Term}
      %Equal.sym(Bk.Term, K.Kt.word(p, Q.half(j)), Kw(p, N.from(p, Q.half(j))), kw(p, Q.half(j))) : {K.Kt.pair(Bk.Term.Lab{K.Nm([87, 67, 111, 110])}, K.Kt.pair(K.Kt.bit(Q.odd(j)), K.Kt.pair(_, K.Kt.end()))) == Kw(1n+p, WCon{Q.odd(j), N.from(p, Q.half(j))}) : Bk.Term}
      {==}

def Wd32(u: U32) -> Word(32n):
  match u:
    case U32{x}:
      x

def same_u(+n: Nat, +k: U32, ek: {k == U32.from_nat(n) : U32}) -> {N.from(32n, U32.to_nat(k)) == N.from(32n, n) : Word(32n)}:
  +a = U32.to_nat(k)
  +e: {U32{N.from(32n, a)} == U32{N.from(32n, n)} : U32} = (%N.u32.from(a) : {_ == U32{N.from(32n, n)} : U32}; %N.u32.from(n) : {U32.from_nat(a) == _ : U32}; %Fa.u_at(k, a, {==}) : {_ == U32.from_nat(n) : U32}; ek)
  Equal.cong(U32, Word(32n), u => Wd32(u), U32{N.from(32n, a)}, U32{N.from(32n, n)}, e)

# the literal of k is the one of n
def u32_mod(+n: Nat, +k: U32, ek: {k == U32.from_nat(n) : U32}) -> {K.Kt.u32(U32.to_nat(k)) == K.Kt.u32(n) : Bk.Term}:
  +a = U32.to_nat(k)
  +L = {Bk.Term.Lab{K.Nm([85, 51, 50])} : Bk.Term}
  %Equal.sym(Bk.Term, K.Kt.word(32n, a), Kw(32n, N.from(32n, a)), kw(32n, a)) : {K.Kt.pair(L, K.Kt.pair(_, K.Kt.end())) == K.Kt.u32(n) : Bk.Term}
  %Equal.sym(Bk.Term, K.Kt.word(32n, n), Kw(32n, N.from(32n, n)), kw(32n, n)) : {K.Kt.pair(L, K.Kt.pair(Kw(32n, N.from(32n, a)), K.Kt.end())) == K.Kt.pair(L, K.Kt.pair(_, K.Kt.end())) : Bk.Term}
  %Equal.sym(Word(32n), N.from(32n, a), N.from(32n, n), same_u(n, k, ek)) : {K.Kt.pair(L, K.Kt.pair(Kw(32n, _), K.Kt.end())) == K.Kt.pair(L, K.Kt.pair(Kw(32n, N.from(32n, n)), K.Kt.end())) : Bk.Term}
  {==}

# The whole number
# ----------------

# Z comes to k successors of X, and X to V
def on_suced(-c: St.Ctx, f: Ne.Five<St.Ctx.N(c)>, -m: St.M, -Z: Bk.Term, +k: U32, +X: Bk.Term, +V: Bk.Term, a: St.May<m, J.Runs(c, Z, Sl.Suced(c, k, X))>, b: St.May<m, J.Runs(c, X, V)>) -> St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(k), V))>:
  J.may_run(c, m, Z, Nu.Sucs(U32.to_nat(k), X), Nu.Sucs(U32.to_nat(k), V), (%Ne.suced(c, f, k, X) : St.May<m, J.Runs(c, Z, _)>; a),
    J.may_map(m, J.Runs(c, X, V), J.Runs(c, Nu.Sucs(U32.to_nat(k), X), Nu.Sucs(U32.to_nat(k), V)), b, r => Nu.sucs_run(St.Ctx.ds(c), U32.to_nat(k), X, V, r)))

# Z comes to n successors of X, and X to V
def on_rest(-c: St.Ctx, -m: St.M, -Z: Bk.Term, +n: Nat, +X: Bk.Term, +V: Bk.Term, a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, X))>, b: St.May<m, J.Runs(c, X, V)>) -> St.May<m, J.Runs(c, Z, Nu.Sucs(n, V))>:
  J.may_run(c, m, Z, Nu.Sucs(n, X), Nu.Sucs(n, V), a, J.may_map(m, J.Runs(c, X, V), J.Runs(c, Nu.Sucs(n, X), Nu.Sucs(n, V)), b, r => Nu.sucs_run(St.Ctx.ds(c), n, X, V, r)))

def lit(
  -c: St.Ctx, -w: Mg.Rows, ok2: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, h3: St.If<ok2, Bodies3(c)>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, +ek: {k == U32.from_nat(n) : U32}, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Zero()))>
) -> J.Stepped<c, w, m, T0, E.Fast.word.of(ok2, St.st(m), t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match ok2 h3:
    case False{} _:
      Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), he, 6n, body, fa)
    case True{} St.If.no{e}:
      Kt.ft(J.Stepped<c, w, m, T0, E.Fast.word.of(True{}, St.st(m), t0, h, E.Args.arg{q, z, ys}, body, k)>, e)
    case True{} St.If.yes{h3}:
      +j = U32.to_nat(k)
      Fa.at_let(c, w, m, T0, t0, ys, YS, Fa.whole_is(c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), he), ps, K.Kt.u32(n),
        Fa.on_one(c, m, T0, q, Bk.Term.Ref{Cn.Fn()}, Z, Nu.Sucs(n, Nu.Zero()), YS, K.Kt.u32(n),
          (%eH : St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, YS), _))>; Fa.whole_run(c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), he)), qz, Cn.nat(St.Ctx.ds(c), n, bodies(c, bs, h3), Mg.Quan.of(q))),
        E.Word.of(St.st(m), k), (%u32_mod(n, k, ek) : J.Gives(c, w, m, _, E.Word.of(St.st(m), k)); word_of(c, w, m, ok, hc, k, j, Fa.u_at(k, j, {==}), Fa.fits_at(k, j, {==}))))

def whole(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Zero()))>, -r: S.St & Bool, a: Asked<c, w, m, r, Bodies3(c)>
) -> J.Stepped<c, w, m, T0, E.Fast.word(r, t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match a:
    case Asked{+m2, +b, e, ok, +la, h3}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, T0, E.Fast.word(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      J.stepped_later(c, w, m, w, m2, T0, E.Fast.word.of(b, St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k), la,
        lit(c, w, b, m2, ok, hc, T0, t0, h, q, z, ys, H, Z, YS, J.here_later(c, w, m, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), body, Fa.fast_later(c, w, m, w, m2, la, h, 6n, body, H, fa), eH, bs, h3,
          Sp.args_later(c, w, m, w, m2, la, True{}, ys, YS, ps), k, n, ek, Sl.may_later(w, m, w, m2, J.Runs(c, Z, Nu.Sucs(n, Nu.Zero())), la, qz)))

# More successors
# ---------------

def sum_run(-c: St.Ctx, +f: Ne.Five<St.Ctx.N(c)>, -m: St.M, -Z: Bk.Term, +k: U32, +n: U32, +V: Bk.Term, +VV: Bk.Term, +p: Nat, en: {U32.to_nat(n) == 1n+p : Nat}, eV: {VV == Nu.Sucs(1n+p, V) : Bk.Term}, es: {U32.to_nat(U32.add(k, n)) == Nat.add(U32.to_nat(k), U32.to_nat(n)) : Nat},
  a: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(k), VV))>) -> St.May<m, J.Runs(c, Z, Sl.Suced(c, U32.add(k, n), V))>:
  %Equal.sym(Bk.Term, Sl.Suced(c, U32.add(k, n), V), Nu.Sucs(U32.to_nat(U32.add(k, n)), V), Ne.suced(c, f, U32.add(k, n), V)) : St.May<m, J.Runs(c, Z, _)>
  %Equal.sym(Nat, U32.to_nat(U32.add(k, n)), Nat.add(U32.to_nat(k), U32.to_nat(n)), es) : St.May<m, J.Runs(c, Z, Nu.Sucs(_, V))>
  %Nu.sucs_add(U32.to_nat(k), U32.to_nat(n), V) : St.May<m, J.Runs(c, Z, _)>
  %Equal.sym(Nat, U32.to_nat(n), 1n+p, en) : St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(k), Nu.Sucs(_, V)))>
  %eV : St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(k), _))>
  a

def sum_nat(-c: St.Ctx, -m: St.M, -Z: Bk.Term, +n: Nat, +d: U32, +V: Bk.Term, +VV: Bk.Term, +p: Nat, en: {U32.to_nat(d) == 1n+p : Nat}, eV: {VV == Nu.Sucs(1n+p, V) : Bk.Term},
  a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>) -> St.May<m, J.Runs(c, Z, Nu.Sucs(Nat.add(n, U32.to_nat(d)), V))>:
  %Nu.sucs_add(n, U32.to_nat(d), V) : St.May<m, J.Runs(c, Z, _)>
  %Equal.sym(Nat, U32.to_nat(d), 1n+p, en) : St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Sucs(_, V)))>
  %eV : St.May<m, J.Runs(c, Z, Nu.Sucs(n, _))>
  a

# k + d is n + d modulo 2^32
def sum_u(+k: U32, +n: Nat, +d: U32, ek: {k == U32.from_nat(n) : U32}) -> {U32.add(k, d) == U32.from_nat(Nat.add(n, U32.to_nat(d))) : U32}:
  %Equal.sym(U32, k, U32.from_nat(n), ek) : {U32.add(_, d) == U32.from_nat(Nat.add(n, U32.to_nat(d))) : U32}
  %Equal.sym(U32, d, U.U(U32.to_nat(d)), Fa.u_at(d, U32.to_nat(d), {==})) : {U32.add(U32.from_nat(n), _) == U32.from_nat(Nat.add(n, U32.to_nat(d))) : U32}
  U.add(n, U32.to_nat(d))

def joined(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, +VV: Bk.Term, a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>, +d: U32, +vv: U32, +V: Bk.Term, su: Fa.Above<c, w, VV, d, vv, V>
) -> J.Stepped<c, w, m, T0, E.Job.count{St.st(m), t0, h, E.Args.arg{q, z, ys}, body, U32.add(k, d), vv}>:
  match su:
    case Fa.Above{+p, en, ln, nz, eV, pv, tv}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.count{t0, h, body, U32.add(k, d), vv, H, q, z, ys, Z, V, YS, {==}, he, fa, eH, bs, ps, pv, tv,
        Nat.add(n, U32.to_nat(d)), sum_u(k, n, d, ek), sum_nat(c, m, Z, n, d, V, VV, p, en, eV, a)}}

def suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, +v: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>, rd: Fa.Rowd<c, w, m, v, VV>
) -> J.Stepped<c, w, m, T0, E.Fast.count.suc(S.Row.view(St.st(m), v), t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match rd:
    case Fa.Rowd{mm, +d, +vv, cc, +V, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), S.View{St.st(m), mm, d, vv, cc}, ev) : J.Stepped<c, w, m, T0, E.Fast.count.suc(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      joined(c, w, m, ok, T0, t0, h, q, z, ys, H, Z, YS, he, body, fa, eH, bs, ps, k, n, ek, VV, a, d, vv, V, su)

def count(
  -c: St.Ctx, -w: Mg.Rows, b0: Bool, b1: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, +bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, +v: U32, +VV: Bk.Term, +pv: St.Is(c, w, v, VV), tv: Sl.Tight(VV), a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>, e0: {U32.is_eq(v, S.ZERO()) == b0 : Bool}, e1: {S.Ref.is(v, S.K.SUC()) == b1 : Bool}
) -> J.Stepped<c, w, m, T0, E.Fast.count(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, b1, 1n, 2n)), St.st(m), v, t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match b0 b1:
    case True{} _:
      +eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e0)) : St.Is(c, w, _, Nu.Zero()); Fa.zero_is(c, w, m, ok, ba)))
      whole(c, w, m, hc, T0, t0, h, q, z, ys, H, Z, YS, he, body, fa, eH, bs, ps, k, n, ek, (%eZ : St.May<m, J.Runs(c, Z, Nu.Sucs(n, _))>; a), E.Asked.inc(St.st(m)), asked_inc(c, w, m, ok, bs))
    case False{} True{}:
      suc(c, w, m, ok, T0, t0, h, q, z, ys, H, Z, YS, he, body, fa, eH, bs, ps, k, n, ek, v, VV, a, Fa.rowd(c, w, m, ok, v, VV, pv, tv, e1))
    case False{} False{}:
      Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), he, 6n, body, fa)

# The weak head of the rest is there
# ----------------------------------

def after_count(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +rr: U32, +X: Bk.Term, +n: Nat, ek: {k == U32.from_nat(n) : U32}, rz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, X))>, -r: S.St & U32, g: J.Got(c, w, m, X, r)
) -> J.Stepped<c, w, m, T0, E.After.count(r, t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match g:
    case St.Ran{w2, +m2, +v, +VV, e, +ok, +la, +pv, ol, +tv, +qv}:
      %Equal.sym(S.St & U32, r, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.count(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.count((St.st(m2), v), t0, h, E.Args.arg{q, z, ys}, body, k), la,
        count(c, w2, U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), m2, ok, hc, ba, T0, t0, h, q, z, ys, H, Z, YS, J.here_later(c, w, m, w2, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), body,
          Fa.fast_later(c, w, m, w2, m2, la, h, 6n, body, H, fa), eH, bs, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), k, n, ek, v, VV, pv, tv,
          on_rest(c, m2, Z, n, X, VV, Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n, X)), la, rz), qv), {==}, {==}))

# The rule of Word.from_nat of Shared
# ===================================

# The names of Word.inc and Word.zero
type WIncs<-N: Mg.Names> is Data:
  WIncs{e14: {Mg.Names.get(N, 14) == Cn.Wn() : Mg.Name}, h14: {Mg.Names.has(N, 14) == True{} : Bool}, e21: {Mg.Names.get(N, 21) == Cn.Zn() : Mg.Name}, h21: {Mg.Names.has(N, 21) == True{} : Bool}}

def wincs(-N: Mg.Names, no: St.NamesOk<N>) -> WIncs<N>:
  match no:
    case St.NamesOk{k0, more, eq, df, so}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : WIncs<_>
      WIncs{{==}, {==}, {==}, {==}}

# the two bodies are there
def Bodies2(-c: St.Ctx) -> Data:
  Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Nu.Has<St.Ctx.ds(c), Cn.Zn(), K.Kt.wzero()>>

def asked_wgo(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, i: WIncs<St.Ctx.N(c)>, bs: J.WNats<c>) -> Asked<c, w, m, E.Asked.wnat(St.st(m)), Bodies2(c)>:
  match i bs:
    case WIncs{e14, h14, e21, h21} J.WNats{hf, h1, h2}:
      asked_next(c, w, m, 21, Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Cn.Zn(), e21, K.Kt.wzero(), h2, h21, E.Asked.of(E.Def.body(St.st(m), 14), True{}),
        asked(c, w, m, ok, 14, True{}, Unit, St.If.yes{Unit{}}, Cn.Wn(), e14, K.Kt.step(), h1, h14))

def asked_wnat(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, bs: J.WNats<c>) -> Asked<c, w, m, E.Asked.wnat(St.st(m)), Bodies2(c)>:
  asked_wgo(c, w, m, ok, wincs(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), bs)

def wbodies(-c: St.Ctx, bs: J.WNats<c>, h: Bodies2(c)) -> Cn.WBodies<St.Ctx.ds(c)>:
  match bs h:
    case J.WNats{hf, _, _} Ar.Both{Ar.Both{_, hw}, hz}:
      Cn.WBodies{hf, hw, hz}

# The word of n bits
# ------------------

def wd_true(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +n: Nat, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, bf: Bit<c, w, m, f, K.Kt.bit(False{})>, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(True{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.true(r, n, k, f)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.true(_, n, k, f))
      J.ran_later(c, w, m, w2, m2, E.Bits.of(n, St.st(m2), k, f, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(n, j) : Bk.Term}, la,
        bits_of(c, w2, n, m2, ok, hc, l, k, j, ek, hj, f, t, bit_later(c, w, m, w2, m2, f, K.Kt.bit(False{}), la, bf), bit_of(c, w2, m2, t, T, K.Kt.bit(True{}), pt, tt, qt)))

def wd_false(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +n: Nat, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(False{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.false(r, n, k)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, ol, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.false(_, n, k))
      +L = {Bk.Term.Lab{Cn.Tru()} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, E.Wd.true(S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()), n, k, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(n, j) : Bk.Term}, la,
        wd_true(c, w2, m2, hc, l, n, k, j, ek, hj, t, bit_of(c, w2, m2, t, T, K.Kt.bit(False{}), pt, tt, qt), S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()),
          pair(c, w2, m2, ok, hc, S.Lab.true(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), true_is(c, w2, l), unit_is(c, w2, l), {==}, {==}, yes(m2, L), yes(m2, K.Kt.end()))))

def wd_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +n: Nat, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}) -> J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.of(St.st(m), n, k)):
  +l = labs(St.Ctx.N(c), Es.ok_names(c, w, m, ok))
  +L = {Bk.Term.Lab{Cn.Fal()} : Bk.Term}
  wd_false(c, w, m, hc, l, n, k, j, ek, hj, S.Mk.tup(St.st(m), 1, S.Lab.false(), S.Lab.unit()),
    pair(c, w, m, ok, hc, S.Lab.false(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), false_is(c, w, l), unit_is(c, w, l), {==}, {==}, yes(m, L), yes(m, K.Kt.end())))

# The whole number
# ----------------

def wlit(
  -c: St.Ctx, -w: Mg.Rows, ok2: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, h3: St.If<ok2, Bodies2(c)>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>, +k: U32, qy: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), Nu.Zero()))>
) -> J.Stepped<c, w, m, T0, E.Wd.end.of(ok2, St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match ok2 h3:
    case False{} _:
      Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he, 7n, body, fa)
    case True{} St.If.no{e}:
      Kt.ft(J.Stepped<c, w, m, T0, E.Wd.end.of(True{}, St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>, e)
    case True{} St.If.yes{h3}:
      +j = U32.to_nat(k)
      +n = U32.to_nat(wd)
      Fa.at_let(c, w, m, T0, t0, ys, YS, Fa.whole_is(c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he), ps, K.Kt.word(n, j),
        Fa.on_both(c, m, T0, q, q2, Bk.Term.Ref{Cn.Wf()}, Z, Nu.Sucs(n, Nu.Zero()), Y, Nu.Sucs(j, Nu.Zero()), YS, K.Kt.word(n, j),
          (%eH : St.May<m, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, YS)), _))>; Fa.whole_run(c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he)), qz, qy,
          Cn.wnat_go(St.Ctx.ds(c), j, wbodies(c, bs, h3), n, Mg.Quan.of(q), Mg.Quan.of(q2))),
        E.Wd.of(St.st(m), n, k), wd_of(c, w, m, ok, hc, n, k, j, Fa.u_at(k, j, {==}), Fa.fits_at(k, j, {==})))

def wwhole(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>, +k: U32, qy: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), Nu.Zero()))>, -r: S.St & Bool, a: Asked<c, w, m, r, Bodies2(c)>
) -> J.Stepped<c, w, m, T0, E.Wd.end(r, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match a:
    case Asked{+m2, +b, e, ok, +la, h3}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, T0, E.Wd.end(_, t0, h, xs, body, wd, k)>
      J.stepped_later(c, w, m, w, m2, T0, E.Wd.end.of(b, St.st(m2), t0, h, xs, body, wd, k), la,
        wlit(c, w, b, m2, ok, hc, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, J.here_later(c, w, m, w, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he), body, Fa.fast_later(c, w, m, w, m2, la, h, 7n, body, H, fa), eH, bs, h3,
          Sp.args_later(c, w, m, w, m2, la, True{}, ys, YS, ps), wd, Sl.may_later(w, m, w, m2, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero())), la, qz), k, Sl.may_later(w, m, w, m2, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), Nu.Zero())), la, qy)))

# More successors
# ---------------

def wjoined(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, +n: U32, +vv: U32, +V: Bk.Term, +p: Nat, en: {U32.to_nat(n) == 1n+p : Nat}, eV: {VV == Nu.Sucs(1n+p, V) : Bk.Term}, pv: St.Is(c, w, vv, V), tv: Sl.Tight(V), jo: Uc.Joined<k, n>
) -> J.Stepped<c, w, m, T0, E.Job.wcount{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, U32.add(k, n), vv}>:
  match jo:
    case Uc.Joined{es, l}:
      J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.wcount{t0, h, body, wd, U32.add(k, n), vv, H, q, z, q2, y, ys, Z, Y, V, YS, {==}, he, fa, eH, bs, ps, pv, tv, qz,
        sum_run(c, Ne.five(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), m, Y, k, n, V, VV, p, en, eV, es, a)}}

def wmore(
  -c: St.Ctx, -w: Mg.Rows, b: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, +fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, +n: U32, +vv: U32, +V: Bk.Term, su: Fa.Above<c, w, VV, n, vv, V>, +eb: {U32.is_lt(U32.or(k, n), 536870912) == b : Bool}
) -> J.Stepped<c, w, m, T0, E.Wd.more(b, St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, U32.add(k, n), vv)>:
  match b su:
    case False{} _:
      Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he, 7n, body, fa)
    case True{} Fa.Above{+p, en, ln, nz, eV, pv, tv}:
      wjoined(c, w, m, ok, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, bs, ps, wd, qz, k, VV, a, n, vv, V, p, en, eV, pv, tv, Uc.joined(k, n, eb))

def wsuc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +v: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, rd: Fa.Rowd<c, w, m, v, VV>
) -> J.Stepped<c, w, m, T0, E.Wd.suc(S.Row.view(St.st(m), v), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match rd:
    case Fa.Rowd{mm, +n, +vv, cc, +V, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), S.View{St.st(m), mm, n, vv, cc}, ev) : J.Stepped<c, w, m, T0, E.Wd.suc(_, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>
      wmore(c, w, U32.is_lt(U32.or(k, n), 536870912), m, ok, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, bs, ps, wd, qz, k, VV, a, n, vv, V, su, {==})

def wcount(
  -c: St.Ctx, -w: Mg.Rows, b0: Bool, b1: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, +bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +v: U32, +VV: Bk.Term, +pv: St.Is(c, w, v, VV), tv: Sl.Tight(VV), a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, e0: {U32.is_eq(v, S.ZERO()) == b0 : Bool}, e1: {S.Ref.is(v, S.K.SUC()) == b1 : Bool}
) -> J.Stepped<c, w, m, T0, E.Wd.count(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, b1, 1n, 2n)), St.st(m), v, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match b0 b1:
    case True{} _:
      +eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e0)) : St.Is(c, w, _, Nu.Zero()); Fa.zero_is(c, w, m, ok, ba)))
      wwhole(c, w, m, hc, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, bs, ps, wd, qz, k, (%eZ : St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), _))>; a), E.Asked.wnat(St.st(m)), asked_wnat(c, w, m, ok, bs))
    case False{} True{}:
      wsuc(c, w, m, ok, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, he, body, fa, eH, bs, ps, wd, qz, k, v, VV, a, Fa.rowd(c, w, m, ok, v, VV, pv, tv, e1))
    case False{} False{}:
      Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he, 7n, body, fa)

def after_wcount(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, +k: U32, +rr: U32, +X: Bk.Term, rz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>, ry: St.May<m, J.Runs(c, Y, Sl.Suced(c, k, X))>, -r: S.St & U32, g: J.Got(c, w, m, X, r)
) -> J.Stepped<c, w, m, T0, E.After.wcount(r, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match g:
    case St.Ran{w2, +m2, +v, +VV, e, +ok, +la, +pv, ol, +tv, +qv}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}
      %Equal.sym(S.St & U32, r, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.wcount(_, t0, h, xs, body, wd, k)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.wcount((St.st(m2), v), t0, h, xs, body, wd, k), la,
        wcount(c, w2, U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), m2, ok, hc, ba, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he), body,
          Fa.fast_later(c, w, m, w2, m2, la, h, 7n, body, H, fa), eH, bs, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), wd, Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero())), la, rz), k, v, VV, pv, tv,
          on_suced(c, Ne.five(St.Ctx.N(c), Es.ok_names(c, w2, m2, ok)), m2, Y, k, X, VV, Sl.may_later(w, m, w2, m2, J.Runs(c, Y, Sl.Suced(c, k, X)), la, ry), qv), {==}, {==}))

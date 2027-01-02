import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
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
import ./eval_ask.bend as As
import ./eval_pair.bend as Pr
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/split.bend as By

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
    case St.NamesOk{k0, more, eq, _, _}:
      %Equal.sym(Mg.Names, N, Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Labs<_>
      Labs{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}}

# The word of a number
# --------------------

type Bit<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -b: U32, -X: Bk.Term> is Data:
  Bit{B: Bk.Term, pb: St.Is(c, w, b, B), tb: Sl.Tight(B), qb: St.May<m, {B == X : Bk.Term}>}

def bit_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -b: U32, -X: Bk.Term, +la: St.Later<w, m, w2, m2>, x: Bit<c, w, m, b, X>) -> Bit<c, w2, m2, b, X>:
  match x:
    case Bit{B, pb, tb, qb}:
      Bit{B, Sl.is_later(c, w, m, w2, m2, la, b, B, pb), tb, Sl.may_later(w, m, w2, m2, {B == X : Bk.Term}, la, qb)}

def bits_con(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X), E.Bits.con(r)):
  match l g:
    case Labs{_, _, _, _, e17, h17, _, _, _, _, _, _, _, _, _} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X), E.Bits.con(_))
      J.ran_later(c, w, m, w2, m2, S.Mk.tup(St.st(m2), 1, S.Lab.wcon(), t), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, X) : Bk.Term}, la,
        Pr.pair(c, w2, m2, ok, hc, S.Lab.wcon(), t, Bk.Term.Lab{Cn.Wc()}, T, Bk.Term.Lab{Cn.Wc()}, X, Pr.lab_is(c, w2, 17, Cn.Wc(), e17, h17, {==}), pt, {==}, tt, Pr.yes(m2, Bk.Term.Lab{Cn.Wc()}), qt))

def bits_pair(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +b: U32, +B: Bk.Term, bb: Bit<c, w, m, b, B>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)), E.Bits.pair(r, b)):
  match bb g:
    case Bit{+BB, pb, tb, qb} St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)), E.Bits.pair(_, b))
      J.ran_later(c, w, m, w2, m2, E.Bits.con(S.Mk.tup(St.st(m2), 1, b, t)), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, X)) : Bk.Term}, la,
        bits_con(c, w2, m2, hc, l, K.Kt.pair(B, X), S.Mk.tup(St.st(m2), 1, b, t),
          Pr.pair(c, w2, m2, ok, hc, b, t, BB, T, B, X, Sl.is_later(c, w, m, w2, m2, la, b, BB, pb), pt, tb, tt, Sl.may_later(w, m, w2, m2, {BB == B : Bk.Term}, la, qb), qt)))

def unit_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.unit(), K.Kt.end()):
  match l:
    case Labs{e4, h4, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Pr.lab_is(c, w, 4, Nu.Un(), e4, h4, {==})

def bits_bit(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +b: U32, +B: Bk.Term, bb: Bit<c, w, m, b, B>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) ->
  J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))), E.Bits.bit(r, b)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))), E.Bits.bit(_, b))
      J.ran_later(c, w, m, w2, m2, E.Bits.pair(S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()), b), Y => Sl.Tight(Y), Y => {Y == K.Kt.pair(Bk.Term.Lab{Cn.Wc()}, K.Kt.pair(B, K.Kt.pair(X, K.Kt.end()))) : Bk.Term}, la,
        bits_pair(c, w2, m2, hc, l, b, B, bit_later(c, w, m, w2, m2, b, B, la, bb), K.Kt.pair(X, K.Kt.end()), S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()),
          Pr.pair(c, w2, m2, ok, hc, t, S.Lab.unit(), T, K.Kt.end(), X, K.Kt.end(), pt, unit_is(c, w2, l), tt, {==}, qt, Pr.yes(m2, K.Kt.end()))))

def false_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.false(), Bk.Term.Lab{Cn.Fal()}):
  match l:
    case Labs{_, _, _, _, _, _, _, _, e19, h19, _, _, _, _, _}:
      Pr.lab_is(c, w, 19, Cn.Fal(), e19, h19, {==})

def true_is(-c: St.Ctx, -w: Mg.Rows, l: Labs<St.Ctx.N(c)>) -> St.Is(c, w, S.Lab.true(), Bk.Term.Lab{Cn.Tru()}):
  match l:
    case Labs{_, _, _, _, _, _, _, _, _, _, e20, h20, _, _, _}:
      Pr.lab_is(c, w, 20, Cn.Tru(), e20, h20, {==})

def bits_of(
  -c: St.Ctx, -w: Mg.Rows, n: Nat, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, +t: U32,
  +bf: Bit<c, w, m, f, K.Kt.bit(False{})>, +bt: Bit<c, w, m, t, K.Kt.bit(True{})>
) -> J.Gives(c, w, m, K.Kt.word(n, j), E.Bits.of(n, St.st(m), k, f, t)):
  match n:
    case 0n:
      +W = {Bk.Term.Lab{K.Nm([87, 78, 105, 108])} : Bk.Term}
      Pr.pair(c, w, m, ok, hc, S.Lab.wnil(), S.Lab.unit(), W, K.Kt.end(), W, K.Kt.end(), {\{Labs: _ => _ => _ => _ => _ => _ => e18 => h18 => _ => _ => _ => _ => _ => _ => _ => Pr.lab_is(c, w, 18, K.Nm([87, 78, 105, 108]), e18, h18, {==}); \{}} : @l2: Labs<St.Ctx.N(c)> -> St.Is(c, w, S.Lab.wnil(), Bk.Term.Lab{K.Nm([87, 78, 105, 108])})}(l), unit_is(c, w, l), {==}, {==}, Pr.yes(m, W), Pr.yes(m, K.Kt.end()))
    case 1n++p:
      bits_bit(c, w, m, hc, l, Bool.pick(U32, U32.is_eq(U32.and(k, 1), 1), t, f), K.Kt.bit(Q.odd(j)),
        (%Equal.sym(U32, k, U.U(j), ek) : Bit<c, w, m, Bool.pick(U32, U32.is_eq(U32.and(_, 1), 1), t, f), K.Kt.bit(Q.odd(j))>;
         %Equal.sym(Bool, U32.is_eq(U32.and(U.U(j), 1), 1), Q.odd(j), (%Equal.sym(U32, U32.and(U.U(j), 1), Bool.to_u32(U321.Bit(U.U(j))), U321.and.one(U.U(j))) : {U32.is_eq(_, 1) == Q.odd(j) : Bool}; %Equal.sym(Bool, U321.Bit(U.U(j)), Q.odd(j), (%Equal.sym(U32, U.U(j), U32{N.from(32n, j)}, N.u32.from(j)) : {U321.Bit(_) == Q.odd(j) : Bool}; %Equal.sym(Word(32n), N.from(32n, j), WCon{Q.odd(j), N.from(31n, Q.half(j))}, Q.from.half(j, 31n)) : {U321.Bit(U32{_}) == Q.odd(j) : Bool}; {==})) : {U32.is_eq(Bool.to_u32(_), 1) == Q.odd(j) : Bool}; By.bool(Q.odd(j), b => {U32.is_eq(Bool.to_u32(b), 1) == b : Bool}, {==}, {==}))) : Bit<c, w, m, Bool.pick(U32, _, t, f), K.Kt.bit(Q.odd(j))>;
         By.bool(Q.odd(j), o => Bit<c, w, m, Bool.pick(U32, o, t, f), K.Kt.bit(o)>, bt, bf)),
        K.Kt.word(p, Q.half(j)), E.Bits.of(p, St.st(m), U32.shr(k), f, t),
        bits_of(c, w, p, m, ok, hc, l, U32.shr(k), Q.half(j), (%Equal.sym(U32, k, U.U(j), ek) : {U32.shr(_) == U.U(Q.half(j)) : U32}; U321.shr.half(j, hj)), Q.half.fits(j, 31n, hj), f, t, bf, bt))

def bit_of(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -t: U32, +T: Bk.Term, -X: Bk.Term, pt: St.Is(c, w, t, T), tt: Sl.Tight(T), qt: St.May<m, {T == X : Bk.Term}>) -> Bit<c, w, m, t, X>:
  Bit{T, pt, tt, qt}

def word_true(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, bf: Bit<c, w, m, f, K.Kt.bit(False{})>, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(True{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.true(r, k, f)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.true(_, k, f))
      J.ran_later(c, w, m, w2, m2, E.Bits.of(32n, St.st(m2), k, f, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(32n, j) : Bk.Term}, la,
        bits_of(c, w2, 32n, m2, ok, hc, l, k, j, ek, hj, f, t, bit_later(c, w, m, w2, m2, f, K.Kt.bit(False{}), la, bf), bit_of(c, w2, m2, t, T, K.Kt.bit(True{}), pt, tt, qt)))

def word_false(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(False{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.false(r, k)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(32n, j), E.Word.false(_, k))
      +L = {Bk.Term.Lab{Cn.Tru()} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, E.Word.true(S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()), k, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(32n, j) : Bk.Term}, la,
        word_true(c, w2, m2, hc, l, k, j, ek, hj, t, bit_of(c, w2, m2, t, T, K.Kt.bit(False{}), pt, tt, qt), S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()),
          Pr.pair(c, w2, m2, ok, hc, S.Lab.true(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), true_is(c, w2, l), unit_is(c, w2, l), {==}, {==}, Pr.yes(m2, L), Pr.yes(m2, K.Kt.end()))))

def Lit(X: Bk.Term) -> Bk.Term:
  K.Kt.pair(Bk.Term.Lab{K.Nm([85, 51, 50])}, X)

def word_lab(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, Lit(X), E.Word.lab(r)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Lit(X), E.Word.lab(_))
      +L = {Bk.Term.Lab{K.Nm([85, 51, 50])} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, S.Mk.tup(St.st(m2), 1, S.Lab.u32(), t), Y => Sl.Tight(Y), Y => {Y == Lit(X) : Bk.Term}, la,
        Pr.pair(c, w2, m2, ok, hc, S.Lab.u32(), t, L, T, L, X, {\{Labs: _ => _ => e16 => h16 => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => Pr.lab_is(c, w2, 16, K.Nm([85, 51, 50]), e16, h16, {==}); \{}} : @l2: Labs<St.Ctx.N(c)> -> St.Is(c, w2, S.Lab.u32(), Bk.Term.Lab{K.Nm([85, 51, 50])})}(l), pt, {==}, tt, Pr.yes(m2, L), qt))

def word_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +X: Bk.Term, -r: S.St & U32, g: J.Gives(c, w, m, X, r)) -> J.Gives(c, w, m, Lit(K.Kt.pair(X, K.Kt.end())), E.Word.end(r)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, Lit(K.Kt.pair(X, K.Kt.end())), E.Word.end(_))
      J.ran_later(c, w, m, w2, m2, E.Word.lab(S.Mk.tup(St.st(m2), 1, t, S.Lab.unit())), Y => Sl.Tight(Y), Y => {Y == Lit(K.Kt.pair(X, K.Kt.end())) : Bk.Term}, la,
        word_lab(c, w2, m2, hc, l, K.Kt.pair(X, K.Kt.end()), S.Mk.tup(St.st(m2), 1, t, S.Lab.unit()),
          Pr.pair(c, w2, m2, ok, hc, t, S.Lab.unit(), T, K.Kt.end(), X, K.Kt.end(), pt, unit_is(c, w2, l), tt, {==}, qt, Pr.yes(m2, K.Kt.end()))))

# The bodies it asks for
# ----------------------

type Incs<-N: Mg.Names> is Data:
  Incs{e13: {Mg.Names.get(N, 13) == Cn.In() : Mg.Name}, e14: {Mg.Names.get(N, 14) == Cn.Wn() : Mg.Name}, e15: {Mg.Names.get(N, 15) == Cn.Ln() : Mg.Name}}

# the three bodies are there
def Bodies3(-c: St.Ctx) -> Data:
  Ar.Both<Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Nu.Has<St.Ctx.ds(c), Cn.Ln(), K.Kt.u32(0n)>>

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

def same_u(+n: Nat, +k: U32, ek: {k == U32.from_nat(n) : U32}) -> {N.from(32n, U32.to_nat(k)) == N.from(32n, n) : Word(32n)}:
  +a = U32.to_nat(k)
  +e: {U32{N.from(32n, a)} == U32{N.from(32n, n)} : U32} = (%N.u32.from(a) : {_ == U32{N.from(32n, n)} : U32}; %N.u32.from(n) : {U32.from_nat(a) == _ : U32}; %Fa.u_at(k, a, {==}) : {_ == U32.from_nat(n) : U32}; ek)
  Equal.cong(U32, Word(32n), u => {\{U32: x => x; \{}} : @u2: U32 -> Word(32n)}(u), U32{N.from(32n, a)}, U32{N.from(32n, n)}, e)

def whole(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Zero()))>, -r: S.St & Bool, a: As.Asked<c, w, m, r, Bodies3(c)>
) -> J.Stepped<c, w, m, T0, E.Fast.word(r, t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match a:
    case As.Asked{+m2, +b, e, +ok, +la, h3}:
      %Equal.sym(S.St & Bool, r, (St.st(m2), b), e) : J.Stepped<c, w, m, T0, E.Fast.word(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      J.stepped_later(c, w, m, w, m2, T0, E.Fast.word.of(b, St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k), la,
        {\{False: _ => Fa.none(c, w, m2, ok, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), J.here_later(c, w, m, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), 6n, body, Fa.fast_later(c, w, m, w, m2, la, h, 6n, body, H, fa)); \{True: \{St.If.no: e2 => Kt.ft(J.Stepped<c, w, m2, T0, E.Fast.word.of(True{}, St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k)>, e2); \{St.If.yes: h33 => (+j = U32.to_nat(k); Fa.at_let(c, w, m2, T0, t0, ys, YS, Fa.whole_is(c, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), J.here_later(c, w, m, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he)), Sp.args_later(c, w, m, w, m2, la, True{}, ys, YS, ps), K.Kt.u32(n), Fa.on_one(c, m2, T0, q, Bk.Term.Ref{Cn.Fn()}, Z, Nu.Sucs(n, Nu.Zero()), YS, K.Kt.u32(n), (%eH : St.May<m2, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, YS), _))>; Fa.whole_run(c, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), J.here_later(c, w, m, w, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he))), Sl.may_later(w, m, w, m2, J.Runs(c, Z, Nu.Sucs(n, Nu.Zero())), la, qz), Cn.nat(St.Ctx.ds(c), n, {\{J.Nats: hf => _ => _ => _ => \{Ar.Both: \{Ar.Both: \{Ar.Both: _ => h1 => h2 => h32 => Cn.Bodies{hf, h1, h2, h32}; \{}}; \{}}; \{}}; \{}} : @bs2: J.Nats<c> -> @h4: Bodies3(c) -> Cn.Bodies<St.Ctx.ds(c)>}(bs, h33), Mg.Quan.of(q))), E.Word.of(St.st(m2), k), (%{(+a2 = U32.to_nat(k); +L = {Bk.Term.Lab{K.Nm([85, 51, 50])} : Bk.Term}; %Equal.sym(Bk.Term, K.Kt.word(32n, a2), Kw(32n, N.from(32n, a2)), kw(32n, a2)) : {K.Kt.pair(L, K.Kt.pair(_, K.Kt.end())) == K.Kt.u32(n) : Bk.Term}; %Equal.sym(Bk.Term, K.Kt.word(32n, n), Kw(32n, N.from(32n, n)), kw(32n, n)) : {K.Kt.pair(L, K.Kt.pair(Kw(32n, N.from(32n, a2)), K.Kt.end())) == K.Kt.pair(L, K.Kt.pair(_, K.Kt.end())) : Bk.Term}; %Equal.sym(Word(32n), N.from(32n, a2), N.from(32n, n), same_u(n, k, ek)) : {K.Kt.pair(L, K.Kt.pair(Kw(32n, _), K.Kt.end())) == K.Kt.pair(L, K.Kt.pair(Kw(32n, N.from(32n, n)), K.Kt.end())) : Bk.Term}; {==}) : {K.Kt.u32(U32.to_nat(k)) == K.Kt.u32(n) : Bk.Term}} : J.Gives(c, w, m2, _, E.Word.of(St.st(m2), k)); (+l = labs(St.Ctx.N(c), Es.ok_names(c, w, m2, ok)); +L = {Bk.Term.Lab{Cn.Fal()} : Bk.Term}; word_end(c, w, m2, hc, l, K.Kt.word(32n, j), E.Word.false(S.Mk.tup(St.st(m2), 1, S.Lab.false(), S.Lab.unit()), k), word_false(c, w, m2, hc, l, k, j, Fa.u_at(k, j, {==}), Fa.fits_at(k, j, {==}), S.Mk.tup(St.st(m2), 1, S.Lab.false(), S.Lab.unit()), Pr.pair(c, w, m2, ok, hc, S.Lab.false(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), false_is(c, w, l), unit_is(c, w, l), {==}, {==}, Pr.yes(m2, L), Pr.yes(m2, K.Kt.end())))))))); \{}}}; \{}}} : @ok22: Bool -> @h34: St.If<ok22, Bodies3(c)> -> J.Stepped<c, w, m2, T0, E.Fast.word.of(ok22, St.st(m2), t0, h, E.Args.arg{q, z, ys}, body, k)>}(b, h3))

def suc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +n: Nat, ek: {k == U32.from_nat(n) : U32}, +v: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Z, Nu.Sucs(n, VV))>, rd: Fa.Rowd<c, w, m, v, VV>
) -> J.Stepped<c, w, m, T0, E.Fast.count.suc(S.Row.view(St.st(m), v), t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match rd:
    case Fa.Rowd{mm, +d, +vv, cc, +V, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), S.View{St.st(m), mm, d, vv, cc}, ev) : J.Stepped<c, w, m, T0, E.Fast.count.suc(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      {\{Fa.Above: +p => en => _ => _ => eV => pv => tv => J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.count{t0, h, body, U32.add(k, d), vv, H, q, z, ys, Z, V, YS, {==}, he, fa, eH, bs, ps, pv, tv, Nat.add(n, U32.to_nat(d)), (%Equal.sym(U32, k, U32.from_nat(n), ek) : {U32.add(_, d) == U32.from_nat(Nat.add(n, U32.to_nat(d))) : U32}; %Equal.sym(U32, d, U.U(U32.to_nat(d)), Fa.u_at(d, U32.to_nat(d), {==})) : {U32.add(U32.from_nat(n), _) == U32.from_nat(Nat.add(n, U32.to_nat(d))) : U32}; U.add(n, U32.to_nat(d))), (%Nu.sucs_add(n, U32.to_nat(d), V) : St.May<m, J.Runs(c, Z, _)>; %Equal.sym(Nat, U32.to_nat(d), 1n+p, en) : St.May<m, J.Runs(c, Z, Nu.Sucs(n, Nu.Sucs(_, V)))>; %eV : St.May<m, J.Runs(c, Z, Nu.Sucs(n, _))>; a)}}; \{}} : @su2: Fa.Above<c, w, VV, d, vv, V> -> J.Stepped<c, w, m, T0, E.Job.count{St.st(m), t0, h, E.Args.arg{q, z, ys}, body, U32.add(k, d), vv}>}(su)

# The weak head of the rest is there
# ----------------------------------

def after_count(
  -c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +YS: List<&2, Sp.Call>,
  he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS)>, +body: U32, fa: J.Fast<c, w, h, 6n, body, H>, eH: {H == Bk.Term.Ref{Cn.Fn()} : Bk.Term}, +bs: J.Nats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +k: U32, +rr: U32, +X: Bk.Term, +n: Nat, ek: {k == U32.from_nat(n) : U32}, rz: St.May<m, J.Runs(c, Z, Nu.Sucs(n, X))>, -r: S.St & U32, g: J.Got(c, w, m, X, r)
) -> J.Stepped<c, w, m, T0, E.After.count(r, t0, h, E.Args.arg{q, z, ys}, body, k)>:
  match g:
    case St.Ran{w2, +m2, +v, +VV, e, +ok, +la, +pv, _, +tv, +qv}:
      %Equal.sym(S.St & U32, r, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.count(_, t0, h, E.Args.arg{q, z, ys}, body, k)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.count((St.st(m2), v), t0, h, E.Args.arg{q, z, ys}, body, k), la,
        {\{True: _ => e02 => e12 => (+eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w2, m2, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e02)) : St.Is(c, w2, _, Nu.Zero()); Fa.zero_is(c, w2, m2, ok, ba))); whole(c, w2, m2, hc, T0, t0, h, q, z, ys, H, Z, YS, J.here_later(c, w, m, w2, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), body, Fa.fast_later(c, w, m, w2, m2, la, h, 6n, body, H, fa), eH, bs, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), k, n, ek, (%eZ : St.May<m2, J.Runs(c, Z, Nu.Sucs(n, _))>; J.may_run(c, m2, Z, Nu.Sucs(n, X), Nu.Sucs(n, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n, X)), la, rz), J.may_map(m2, J.Runs(c, X, VV), J.Runs(c, Nu.Sucs(n, X), Nu.Sucs(n, VV)), qv, r2 => Nu.sucs_run(St.Ctx.ds(c), n, X, VV, r2)))), E.Asked.inc(St.st(m2)), {\{Labs: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => h13 => h14 => h15 => \{Incs: e13 => e14 => e15 => \{J.Nats: _ => h1 => h2 => h3 => As.asked_next(c, w2, m2, 15, Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Cn.Ln(), e15, K.Kt.u32(0n), h3, h15, E.Asked.next(E.Asked.of(E.Def.body(St.st(m2), 13), True{}), 14), As.asked_next(c, w2, m2, 14, Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.In(), K.Kt.inc()>>, Cn.Wn(), e14, K.Kt.step(), h2, h14, E.Asked.of(E.Def.body(St.st(m2), 13), True{}), As.asked(c, w2, m2, ok, 13, True{}, Unit, St.If.yes{Unit{}}, Cn.In(), e13, K.Kt.inc(), h1, h13))); \{}}; \{}}; \{}} : @l2: Labs<St.Ctx.N(c)> -> @i2: Incs<St.Ctx.N(c)> -> @bs2: J.Nats<c> -> As.Asked<c, w2, m2, E.Asked.inc(St.st(m2)), Bodies3(c)>}(labs(St.Ctx.N(c), Es.ok_names(c, w2, m2, ok)), {\{St.NamesOk: k0 => more => eq => _ => _ => (%Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : Incs<_>; Incs{{==}, {==}, {==}}); \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> Incs<St.Ctx.N(c)>}(Es.ok_names(c, w2, m2, ok)), bs))); \{False: \{True: e02 => e12 => suc(c, w2, m2, ok, T0, t0, h, q, z, ys, H, Z, YS, J.here_later(c, w, m, w2, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), body, Fa.fast_later(c, w, m, w2, m2, la, h, 6n, body, H, fa), eH, bs, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), k, n, ek, v, VV, J.may_run(c, m2, Z, Nu.Sucs(n, X), Nu.Sucs(n, VV), Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(n, X)), la, rz), J.may_map(m2, J.Runs(c, X, VV), J.Runs(c, Nu.Sucs(n, X), Nu.Sucs(n, VV)), qv, r2 => Nu.sucs_run(St.Ctx.ds(c), n, X, VV, r2))), Fa.rowd(c, w2, m2, ok, v, VV, pv, tv, e12)); \{False: e02 => e12 => Fa.none(c, w2, m2, ok, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), J.here_later(c, w, m, w2, m2, T0, t0, h, E.Args.arg{q, z, ys}, H, J.Con1(q, Z, YS), la, he), 6n, body, Fa.fast_later(c, w, m, w2, m2, la, h, 6n, body, H, fa)); \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @e02: {U32.is_eq(v, S.ZERO()) == b02 : Bool} -> @e12: {S.Ref.is(v, S.K.SUC()) == b12 : Bool} -> J.Stepped<c, w2, m2, T0, E.Fast.count(Bool.pick(Nat, b02, 0n, Bool.pick(Nat, b12, 1n, 2n)), St.st(m2), v, t0, h, E.Args.arg{q, z, ys}, body, k)>}(U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), {==}, {==}))

# The rule of Word.from_nat of Shared
# ===================================

# The names of Word.inc and Word.zero
type WIncs<-N: Mg.Names> is Data:
  WIncs{e14: {Mg.Names.get(N, 14) == Cn.Wn() : Mg.Name}, h14: {Mg.Names.has(N, 14) == True{} : Bool}, e21: {Mg.Names.get(N, 21) == Cn.Zn() : Mg.Name}, h21: {Mg.Names.has(N, 21) == True{} : Bool}}

# the two bodies are there
def Bodies2(-c: St.Ctx) -> Data:
  Ar.Both<Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Nu.Has<St.Ctx.ds(c), Cn.Zn(), K.Kt.wzero()>>

# The word of n bits
# ------------------

def wd_true(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +n: Nat, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, +f: U32, bf: Bit<c, w, m, f, K.Kt.bit(False{})>, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(True{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.true(r, n, k, f)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.true(_, n, k, f))
      J.ran_later(c, w, m, w2, m2, E.Bits.of(n, St.st(m2), k, f, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(n, j) : Bk.Term}, la,
        bits_of(c, w2, n, m2, ok, hc, l, k, j, ek, hj, f, t, bit_later(c, w, m, w2, m2, f, K.Kt.bit(False{}), la, bf), bit_of(c, w2, m2, t, T, K.Kt.bit(True{}), pt, tt, qt)))

def wd_false(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), +l: Labs<St.Ctx.N(c)>, +n: Nat, +k: U32, +j: Nat, +ek: {k == U.U(j) : U32}, +hj: {N.fits(32n, j) == True{} : Bool}, -r: S.St & U32, g: J.Gives(c, w, m, K.Kt.bit(False{}), r)) ->
  J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.false(r, n, k)):
  match g:
    case St.Ran{w2, +m2, +t, +T, e, +ok, +la, pt, _, tt, qt}:
      %Equal.sym(S.St & U32, r, (St.st(m2), t), e) : J.Gives(c, w, m, K.Kt.word(n, j), E.Wd.false(_, n, k))
      +L = {Bk.Term.Lab{Cn.Tru()} : Bk.Term}
      J.ran_later(c, w, m, w2, m2, E.Wd.true(S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()), n, k, t), Y => Sl.Tight(Y), Y => {Y == K.Kt.word(n, j) : Bk.Term}, la,
        wd_true(c, w2, m2, hc, l, n, k, j, ek, hj, t, bit_of(c, w2, m2, t, T, K.Kt.bit(False{}), pt, tt, qt), S.Mk.tup(St.st(m2), 1, S.Lab.true(), S.Lab.unit()),
          Pr.pair(c, w2, m2, ok, hc, S.Lab.true(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), true_is(c, w2, l), unit_is(c, w2, l), {==}, {==}, Pr.yes(m2, L), Pr.yes(m2, K.Kt.end()))))

def wsuc(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, +fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +v: U32, +VV: Bk.Term, a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, rd: Fa.Rowd<c, w, m, v, VV>
) -> J.Stepped<c, w, m, T0, E.Wd.suc(S.Row.view(St.st(m), v), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match rd:
    case Fa.Rowd{mm, +n, +vv, cc, +V, ev, su}:
      %Equal.sym(S.View, S.Row.view(St.st(m), v), S.View{St.st(m), mm, n, vv, cc}, ev) : J.Stepped<c, w, m, T0, E.Wd.suc(_, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>
      {\{False: _ => +eb2 => Fa.none(c, w, m, ok, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), he, 7n, body, fa); \{True: \{Fa.Above: +p => en => _ => _ => eV => pv => tv => +eb2 => {\{Uc.Joined: es => _ => J.Stepped{w, m, ok, Sl.later_refl(w, m), J.Jobs.wcount{t0, h, body, wd, U32.add(k, n), vv, H, q, z, q2, y, ys, Z, Y, V, YS, {==}, he, fa, eH, bs, ps, pv, tv, qz, (%Equal.sym(Bk.Term, Sl.Suced(c, U32.add(k, n), V), Nu.Sucs(U32.to_nat(U32.add(k, n)), V), Ne.suced(c, Ne.five(St.Ctx.N(c), Es.ok_names(c, w, m, ok)), U32.add(k, n), V)) : St.May<m, J.Runs(c, Y, _)>; %Equal.sym(Nat, U32.to_nat(U32.add(k, n)), Nat.add(U32.to_nat(k), U32.to_nat(n)), es) : St.May<m, J.Runs(c, Y, Nu.Sucs(_, V))>; %Nu.sucs_add(U32.to_nat(k), U32.to_nat(n), V) : St.May<m, J.Runs(c, Y, _)>; %Equal.sym(Nat, U32.to_nat(n), 1n+p, en) : St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), Nu.Sucs(_, V)))>; %eV : St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), _))>; a)}}; \{}} : @jo2: Uc.Joined<k, n> -> J.Stepped<c, w, m, T0, E.Job.wcount{St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, U32.add(k, n), vv}>}(Uc.joined(k, n, eb2)); \{}}; \{}}} : @b2: Bool -> @su2: Fa.Above<c, w, VV, n, vv, V> -> @+eb2: {U32.is_lt(U32.or(k, n), 536870912) == b2 : Bool} -> J.Stepped<c, w, m, T0, E.Wd.more(b2, St.st(m), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, U32.add(k, n), vv)>}(U32.is_lt(U32.or(k, n), 536870912), su, {==})

def wcount(
  -c: St.Ctx, -w: Mg.Rows, b0: Bool, b1: Bool, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), ba: Sl.Base<c>, +T0: Bk.Term, +t0: U32, +h: U32, +q: U32, +z: U32, +q2: U32, +y: U32, +ys: E.Args, +H: Bk.Term, +Z: Bk.Term, +Y: Bk.Term, +YS: List<&2, Sp.Call>,
  +he: J.Here<c, w, m, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS))>, +body: U32, fa: J.Fast<c, w, h, 7n, body, H>, eH: {H == Bk.Term.Ref{Cn.Wf()} : Bk.Term}, +bs: J.WNats<c>, ps: Sp.Args.Is(c, w, ys, YS),
  +wd: U32, qz: St.May<m, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero()))>,
  +k: U32, +v: U32, +VV: Bk.Term, +pv: St.Is(c, w, v, VV), tv: Sl.Tight(VV), a: St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), VV))>, e0: {U32.is_eq(v, S.ZERO()) == b0 : Bool}, e1: {S.Ref.is(v, S.K.SUC()) == b1 : Bool}
) -> J.Stepped<c, w, m, T0, E.Wd.count(Bool.pick(Nat, b0, 0n, Bool.pick(Nat, b1, 1n, 2n)), St.st(m), v, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>:
  match b0 b1:
    case True{} _:
      +eZ: {VV == Nu.Zero() : Bk.Term} = Sl.is_one(c, w, m, ok, v, VV, Nu.Zero(), pv, (%Equal.sym(U32, v, S.ZERO(), Q.eq.of(v, S.ZERO(), e0)) : St.Is(c, w, _, Nu.Zero()); Fa.zero_is(c, w, m, ok, ba)))
      {\{As.Asked: +m2 => +b => e => +ok2 => +la => h3 => (+xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}; %Equal.sym(S.St & Bool, E.Asked.wnat(St.st(m)), (St.st(m2), b), e) : J.Stepped<c, w, m, T0, E.Wd.end(_, t0, h, xs, body, wd, k)>; J.stepped_later(c, w, m, w, m2, T0, E.Wd.end.of(b, St.st(m2), t0, h, xs, body, wd, k), la, {\{False: _ => Fa.none(c, w, m2, ok2, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), J.here_later(c, w, m, w, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he), 7n, body, Fa.fast_later(c, w, m, w, m2, la, h, 7n, body, H, fa)); \{True: \{St.If.no: e2 => Kt.ft(J.Stepped<c, w, m2, T0, E.Wd.end.of(True{}, St.st(m2), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>, e2); \{St.If.yes: h32 => (+j = U32.to_nat(k); +n = U32.to_nat(wd); Fa.at_let(c, w, m2, T0, t0, ys, YS, Fa.whole_is(c, w, m2, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), J.here_later(c, w, m, w, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he)), Sp.args_later(c, w, m, w, m2, la, True{}, ys, YS, ps), K.Kt.word(n, j), Fa.on_both(c, m2, T0, q, q2, Bk.Term.Ref{Cn.Wf()}, Z, Nu.Sucs(n, Nu.Zero()), Y, Nu.Sucs(j, Nu.Zero()), YS, K.Kt.word(n, j), (%eH : St.May<m2, J.Runs(c, T0, Sp.Calls(J.Con1(q, Z, J.Con1(q2, Y, YS)), _))>; Fa.whole_run(c, w, m2, T0, t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), J.here_later(c, w, m, w, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he))), Sl.may_later(w, m, w, m2, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero())), la, qz), Sl.may_later(w, m, w, m2, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), Nu.Zero())), la, (%eZ : St.May<m, J.Runs(c, Y, Nu.Sucs(U32.to_nat(k), _))>; a)), Cn.wnat_go(St.Ctx.ds(c), j, {\{J.WNats: hf => _ => _ => \{Ar.Both: \{Ar.Both: _ => hw => hz => Cn.WBodies{hf, hw, hz}; \{}}; \{}}; \{}} : @bs22: J.WNats<c> -> @h22: Bodies2(c) -> Cn.WBodies<St.Ctx.ds(c)>}(bs, h32), n, Mg.Quan.of(q), Mg.Quan.of(q2))), E.Wd.of(St.st(m2), n, k), (+l = labs(St.Ctx.N(c), Es.ok_names(c, w, m2, ok2)); +L = {Bk.Term.Lab{Cn.Fal()} : Bk.Term}; wd_false(c, w, m2, hc, l, n, k, j, Fa.u_at(k, j, {==}), Fa.fits_at(k, j, {==}), S.Mk.tup(St.st(m2), 1, S.Lab.false(), S.Lab.unit()), Pr.pair(c, w, m2, ok2, hc, S.Lab.false(), S.Lab.unit(), L, K.Kt.end(), L, K.Kt.end(), false_is(c, w, l), unit_is(c, w, l), {==}, {==}, Pr.yes(m2, L), Pr.yes(m2, K.Kt.end())))))); \{}}}; \{}}} : @ok22: Bool -> @h33: St.If<ok22, Bodies2(c)> -> J.Stepped<c, w, m2, T0, E.Wd.end.of(ok22, St.st(m2), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>}(b, h3))); \{}} : @a2: As.Asked<c, w, m, E.Asked.wnat(St.st(m)), Bodies2(c)> -> J.Stepped<c, w, m, T0, E.Wd.end(E.Asked.wnat(St.st(m)), t0, h, E.Args.arg{q, z, E.Args.arg{q2, y, ys}}, body, wd, k)>}({\{WIncs: e14 => h14 => e21 => h21 => \{J.WNats: _ => h1 => h2 => As.asked_next(c, w, m, 21, Ar.Both<Unit, Nu.Has<St.Ctx.ds(c), Cn.Wn(), K.Kt.step()>>, Cn.Zn(), e21, K.Kt.wzero(), h2, h21, E.Asked.of(E.Def.body(St.st(m), 14), True{}), As.asked(c, w, m, ok, 14, True{}, Unit, St.If.yes{Unit{}}, Cn.Wn(), e14, K.Kt.step(), h1, h14)); \{}}; \{}} : @i2: WIncs<St.Ctx.N(c)> -> @bs2: J.WNats<c> -> As.Asked<c, w, m, E.Asked.wnat(St.st(m)), Bodies2(c)>}({\{St.NamesOk: k0 => more => eq => _ => _ => (%Equal.sym(Mg.Names, St.Ctx.N(c), Con{k0, List.append(&2, Mg.Name, K.Kt.names(), more)}, eq) : WIncs<_>; WIncs{{==}, {==}, {==}, {==}}); \{}} : @no2: St.NamesOk<St.Ctx.N(c)> -> WIncs<St.Ctx.N(c)>}(Es.ok_names(c, w, m, ok)), bs))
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
    case St.Ran{w2, +m2, +v, +VV, e, +ok, +la, +pv, _, +tv, +qv}:
      +xs = {E.Args.arg{q, z, E.Args.arg{q2, y, ys}} : E.Args}
      %Equal.sym(S.St & U32, r, (St.st(m2), v), e) : J.Stepped<c, w, m, T0, E.After.wcount(_, t0, h, xs, body, wd, k)>
      J.stepped_later(c, w, m, w2, m2, T0, E.After.wcount((St.st(m2), v), t0, h, xs, body, wd, k), la,
        wcount(c, w2, U32.is_eq(v, S.ZERO()), S.Ref.is(v, S.K.SUC()), m2, ok, hc, ba, T0, t0, h, q, z, q2, y, ys, H, Z, Y, YS, J.here_later(c, w, m, w2, m2, T0, t0, h, xs, H, J.Con1(q, Z, J.Con1(q2, Y, YS)), la, he), body,
          Fa.fast_later(c, w, m, w2, m2, la, h, 7n, body, H, fa), eH, bs, Sp.args_later(c, w, m, w2, m2, la, True{}, ys, YS, ps), wd, Sl.may_later(w, m, w2, m2, J.Runs(c, Z, Nu.Sucs(U32.to_nat(wd), Nu.Zero())), la, rz), k, v, VV, pv, tv,
          J.may_run(c, m2, Y, Nu.Sucs(U32.to_nat(k), X), Nu.Sucs(U32.to_nat(k), VV), (%Ne.suced(c, Ne.five(St.Ctx.N(c), Es.ok_names(c, w2, m2, ok)), k, X) : St.May<m2, J.Runs(c, Y, _)>; Sl.may_later(w, m, w2, m2, J.Runs(c, Y, Sl.Suced(c, k, X)), la, ry)), J.may_map(m2, J.Runs(c, X, VV), J.Runs(c, Nu.Sucs(U32.to_nat(k), X), Nu.Sucs(U32.to_nat(k), VV)), qv, r2 => Nu.sucs_run(St.Ctx.ds(c), U32.to_nat(k), X, VV, r2))), {==}, {==}))

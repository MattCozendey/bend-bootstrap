# compiler: fills of sem_expr's se.op.emit_prim1, se.op.emit_prim2, se.op.lab, se.op.expr_fold
# ===========================================================================================

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../need_big.bend as N
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/shared.bend as K
import ../Machine/logic/spec.bend as Lg
import ../Machine/logic/impl.bend as LgP
import ../Machine/header/spec.bend as Hs
import ../Machine/canon/spec.bend as C
import ../Machine/canon/impl.bend as CP
import ../Machine/am/spec.bend as A
import ../Machine/am/impl.bend as AP
import ../Machine/heap/spec.bend as Hp
import ../Machine/heap/count.bend as HpC
import ../Machine/heap/view.bend as HpV
import ../Machine/image/spec.bend as I
import ../Machine/image/impl.bend as IP
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ./impl.bend as Cg
import ./spec.bend as CS
import ./sem_spec.bend as SS
import ./sem_image.bend as Img
import ../Machine/routines/prims.bend as RP
import ../Cir/simulation_numbers.bend as Z
import ./sem_expr.bend as SE

# (a local def, so that chkdefs finds this file's law fills)
def ops3.file() -> Unit:
  Unit{}

# =============================================================================
# Section 1: SS.V.tm helpers (keep, tag, fuel of leaf cells) and image roots
# =============================================================================

def ops3.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def ops3.keep_ok(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  Pair({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})):
  match zero r:
    case False{} Some{+u}:
      K.bool.case(SS.V.chk(x, meta, m, c, d, u),
        Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})),
        ht =>
          +es = {(%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) :
            {Some{u} == Some{t} : Maybe<&2, Bk.Term>}}
          +ut = HpV.view.maybe.inj(Bk.Term, u, t, es)
          Tuple{{==}, Tuple{es, (%ut : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; ht)}},
        hf =>
          HpV.view.maybe.absurd(Bk.Term,
            Pair({False{} == False{} : Bool}, Pair({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t,
            (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case False{} None{}:
      HpV.view.maybe.absurd(Bk.Term,
        Pair({False{} == False{} : Bool}, Pair({None{} == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t, e)
    case True{} _:
      HpV.view.maybe.absurd(Bk.Term,
        Pair({True{} == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool})), t, e)

def ops3.keep_build(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  Pair.fst({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
      ops3.keep_ok(zero, r, x, meta, m, c, d, t, e)))

def ops3.keep_chk(+zero: Bool, +r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.keep(zero, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  Pair.snd({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool},
    Pair.snd({zero == False{} : Bool}, Pair({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
      ops3.keep_ok(zero, r, x, meta, m, c, d, t, e)))

# the tag law of SS.V.tm (as Hp.view.tag)
def ops3.tm_tag(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.V.tag(t) : U32}:
  match g:
    case 0n:
      HpV.view.maybe.absurd(Bk.Term, {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.V.tag(t) : U32}, t, e)
    case 1n:
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{})
      +eb = ops3.keep_build(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
      HpV.view.build.tag(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => None{}, e3 => None{}, tg => d1 => d2 => fn => None{},
        tg => d1 => d2 => fn => res => er =>
          HpV.view.maybe.absurd(Bk.Term, (&a:Bk.Term -> &b:Bk.Term -> {fn(a, b) == Some{res} : Maybe<&2, Bk.Term>}), res, er),
        t, {==}, eb)
    case 2n+f2:
      +p = Hp.Fd(3n, m, c)
      +rb = Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn))
      +eb = ops3.keep_build(U32.is_zero(c), rb, x, meta, m, c, d, t, e)
      HpV.view.build.tag(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e2 => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e2),
        e3 => SS.V.tm(1n+f2, x, meta, m, p, e3),
        tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn),
        tg => d1 => d2 => fn => res => er =>
          HpV.view.aux.pair(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1), SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), fn, res, er),
        t, {==}, eb)

# a cell whose tag T builds without its parts (Lab, compact word/u32/nat) reads the same at any fuel >= 1
def ops3.tm_fuel_eq(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +T: U32,
  +et: {Hp.Tg(m, c) == T : U32},
  hb: @f: Nat -> {Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(3n, m, c), e3),
      tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
        SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)) ==
    Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) :
    Maybe<&2, Bk.Term>}) ->
  {SS.V.tm(1n+g, x, meta, m, c, d) == SS.V.tm(1n, x, meta, m, c, d) : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      %Equal.sym(U32, Hp.Tg(m, c), T, et) :
        {SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(3n, m, c), e3),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
            SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, meta, m, c, d) ==
         SS.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => SS.V.keep(U32.is_zero(c), z, x, meta, m, c, d),
        Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e2 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(2n, m, c), e2), e3 => SS.V.tm(1n+f, x, meta, m, Hp.Fd(3n, m, c), e3),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, SS.V.tm(f, x, meta, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1),
            SS.V.tm(f, x, meta, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)),
        Hp.V.build(U32.to_nat(T), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        hb(f))

def ops3.or_elim(a: Bool, -b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  l: @+ha: {a == True{} : Bool} -> G, r: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def ops3.pos_k(+n: Nat, h: N.Le(1n, n), -G: Type, k: @+p: Nat -> @+e: {n == 1n+p : Nat} -> G) -> G:
  match n:
    case 0n:
      Empty.absurd(G, h)
    case 1n+p:
      k(p, {==})

def ops3.fix_imgok(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) -> {SS.ImgOK(x, meta, Lg.St.cells(st)) == True{} : Bool}:
  +f1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +f6 = U32.is_le(Lg.St.next(st), 268435456)
  +f7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +f8 = U32.is_zero(Lg.St.outn(st))
  +f9 = Hp.V.no_out(Lg.St.out(st))
  +f10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +g9 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, h)
  +g8 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9, g9)
  +g7 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8, g8)
  +g6 = K.bool.and_l(f1 && f2 && f3 && f4 && f5 && f6, f7, g7)
  +g5 = K.bool.and_l(f1 && f2 && f3 && f4 && f5, f6, g6)
  +g4 = K.bool.and_l(f1 && f2 && f3 && f4, f5, g5)
  +g3 = K.bool.and_l(f1 && f2 && f3, f4, g4)
  +g2 = K.bool.and_l(f1 && f2, f3, g3)
  K.bool.and_l(f1, f2, g2)

def ops3.imgok_307(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) -> {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = SS.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = SS.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.I.book())
  K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, h))))

def ops3.imgok_fixed(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) -> {SS.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, m) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = SS.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = SS.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.I.book())
  K.bool.and_r(a1, a2, K.bool.and_l(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, h))))

def ops3.imgok_bytes(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) -> {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool}:
  +a1 = U32.is_le(307, Hp.Cx.im(x))
  +a2 = SS.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, meta, m)
  +a3 = Hp.ImgOK.bytes(256n, 0, m)
  +a4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +a5 = SS.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, meta, m, Mc.I.book())
  K.bool.and_r(a1 && a2, a3, K.bool.and_l(a1 && a2 && a3, a4, K.bool.and_l(a1 && a2 && a3 && a4, a5, h)))

def ops3.in_nz_le(+x: Hp.Cx, +c: U32, +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  ops3.or_elim(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, hin,
    +hlow => (
      +h1 = Z.le.of(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +h2 = Z.le.of(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, h1))
      +hle = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 282n, U32.to_nat(Hp.Cx.im(x)), h2,
        N.le_trans(282n, 307n, U32.to_nat(Hp.Cx.im(x)), N.toLe(282n, 307n, {==}), h307_n)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle)),
    +hhi => (
      +h1 = Z.le.of(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +hle = K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi)
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, N.le_trans(1n, 308n, U32.to_nat(c), N.toLe(1n, 308n, {==}), h1)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle)))

# the conjuncts of SS.V.chk
def ops3.chk_nb(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) -> {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool}:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +c4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +c5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +c6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +c7 = Hp.V.fv.ok(m, c)
  +c8 = Hp.V.st.ok(m, c)
  +g7 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h)
  +g6 = K.bool.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, g7)
  +g5 = K.bool.and_l(c1 && c2 && c3 && c4 && c5, c6, g6)
  +g4 = K.bool.and_l(c1 && c2 && c3 && c4, c5, g5)
  +g3 = K.bool.and_l(c1 && c2 && c3, c4, g4)
  +g2 = K.bool.and_l(c1 && c2, c3, g3)
  K.bool.and_l(c1, c2, g2)

def ops3.chk_st(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  +c1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +c2 = Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +c3 = Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})
  +c4 = Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())
  +c5 = Hp.V.q.ok(Hp.Qn(m, c), t)
  +c6 = SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +c7 = Hp.V.fv.ok(m, c)
  +c8 = Hp.V.st.ok(m, c)
  K.bool.and_r(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h)

# the mask of a non-BUILD cell is its tag's
def ops3.mask_nb(+m: Cr.Cir.Cells, +c: U32, +hnb: {Bool.not(Hp.Fl(m, c, Mc.F.build())) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
    +ht => K.bool.ff({Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}, (%ht : {Bool.not(_) == True{} : Bool}; hnb)),
    +hf => (%Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hf) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
        Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}; {==}))

# a cell of mask 0 holds only itself
def ops3.cells_leaf(+p: Nat, +m: Cr.Cir.Cells, +c: U32, +hmk: {Hp.V.mask(m, c) == 0 : U32}) ->
  {Hp.V.cells(1n+p, m, c) == [c] : List<&2, U32>}:
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(p, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(_, 2), Hp.V.cells(p, m, Hp.Fd(3n, m, c)), []))} == [c] : List<&2, U32>}
  {==}

# a leaf image cell (tag != 0, mask 0) that reads the same at fuel 1, next and im is a static root
def ops3.leaf_root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term,
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, t) == True{} : Bool},
  +hnx: {SS.V.tm(U32.to_nat(Lg.St.next(st)), x, meta, Lg.St.cells(st), c, 0n) == SS.V.tm(1n, x, meta, Lg.St.cells(st), c, 0n) : Maybe<&2, Bk.Term>},
  +him: {SS.V.tm(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, 0n) == SS.V.tm(1n, x, meta, Lg.St.cells(st), c, 0n) : Maybe<&2, Bk.Term>},
  +htz: {U32.is_zero(Hp.Tg(Lg.St.cells(st), c)) == False{} : Bool},
  +hmk: {Hs.Tbl.mask(Hp.Tg(Lg.St.cells(st), c)) == 0 : U32}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, t) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +nnx = U32.to_nat(Lg.St.next(st))
  +hs12 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +hwi = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), hs12)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), hs12)
  +e1 = Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(nnx, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), SS.V.tm(nim, x, meta, m, c, 0n),
    hnx, Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(nim, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), him))
  +hvis_nx : {Hp.V.is(SS.V.tm(nnx, x, meta, m, c, 0n), t) == True{} : Bool} =
    (%Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(nnx, x, meta, m, c, 0n), SS.V.tm(nim, x, meta, m, c, 0n), e1) : {Hp.V.is(_, t) == True{} : Bool}; hvis)
  +e1s = Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(1n, x, meta, m, c, 0n), SS.V.tm(nim, x, meta, m, c, 0n), Some{t},
    Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(nim, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), him),
    ops3.v_is_some(SS.V.tm(nim, x, meta, m, c, 0n), t, hvis))
  +hchk = ops3.keep_chk(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, 0n, t, e1s)
  +hmask = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 0, ops3.mask_nb(m, c, ops3.chk_nb(x, meta, m, c, 0n, t, hchk)), hmk)
  +hfp = SE.se.mk.fix_parts(x, meta, nregs, st, hfix)
  +h307 = ops3.imgok_307(x, meta, m, ops3.fix_imgok(x, meta, nregs, st, hfix))
  +h307n = Z.le.of(307, Hp.Cx.im(x), h307)
  ops3.pos_k(nnx, SE.se.mk.next_pos(x, st, hfp),
    {Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, 0n, t) && Hp.V.all.in(Hp.V.cells(nnx, m, c), x, st, L) == True{} : Bool},
    +p => +ep =>
    ops3.pos_k(nim, N.le_trans(1n, 307n, nim, N.toLe(1n, 307n, {==}), h307n),
      {Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, 0n, t) && Hp.V.all.in(Hp.V.cells(nnx, m, c), x, st, L) == True{} : Bool},
      +q => +eq => (
      +hrc : {Hp.V.rc(nnx, m, c, 0n) == True{} : Bool} =
        (%Equal.sym(Nat, nnx, 1n+p, ep) : {Hp.V.rc(_, m, c, 0n) == True{} : Bool}; SE.se.mk.v_rc_leaf(p, m, c, 0n, htz, hmask))
      +ecn : {Hp.V.cells(nnx, m, c) == [c] : List<&2, U32>} =
        (%Equal.sym(Nat, nnx, 1n+p, ep) : {Hp.V.cells(_, m, c) == [c] : List<&2, U32>}; ops3.cells_leaf(p, m, c, hmask))
      +eci : {Hp.V.cells(nim, m, c) == [c] : List<&2, U32>} =
        (%Equal.sym(Nat, nim, 1n+q, eq) : {Hp.V.cells(_, m, c) == [c] : List<&2, U32>}; ops3.cells_leaf(q, m, c, hmask))
      +hwi1 : {Hp.ImgOK.within([c], x) == True{} : Bool} = (%eci : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi)
      +hin = K.bool.and_l(Hp.ImgOK.in(x, c), True{}, hwi1)
      +hnzle = ops3.in_nz_le(x, c, h307, hin)
      +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()), hnzle, hst)
      +hall1 : {Hp.V.all.in([c], x, st, L) == True{} : Bool} =
        K.bool.and_i(Hp.V.in(x, st, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), himg), {==})
      +hall : {Hp.V.all.in(Hp.V.cells(nnx, m, c), x, st, L) == True{} : Bool} =
        (%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, m, c), [c], ecn) : {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hall1)
      K.bool.and_i(Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, 0n, t), Hp.V.all.in(Hp.V.cells(nnx, m, c), x, st, L),
        K.bool.and_i(Hp.V.img(x, m, c), SS.V.held.at(x, meta, st, c, 0n, t), himg,
          K.bool.and_i(Hp.V.is(SS.V.tm(nnx, x, meta, m, c, 0n), t), Hp.V.rc(nnx, m, c, 0n), hvis_nx, hrc)),
        hall))))

# Section 2: the fixed image cells

def ops3.pre0(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())

def ops3.pre1(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre0(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())

def ops3.pre2(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre1(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())

def ops3.pre3(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre2(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())

def ops3.pre4(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre3(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())

def ops3.pre5(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre4(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())

def ops3.pre6(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre5(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())

def ops3.pre7(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre6(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))

def ops3.pre8(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre7(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))

def ops3.pre9(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre8(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))

def ops3.pre10(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre9(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())

def ops3.pre11(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre10(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())

def ops3.pre12(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre11(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())

def ops3.pre13(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre12(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())

def ops3.pre14(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre13(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())

def ops3.pre15(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre14(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())

def ops3.pre16(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre15(g, x, meta, m) && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())

def ops3.pre17(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre16(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))

def ops3.pre18(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre17(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))

def ops3.pre19(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre18(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))

def ops3.pre20(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre19(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))

def ops3.pre21(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre20(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))

def ops3.pre22(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre21(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))

def ops3.pre23(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre22(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))

def ops3.pre24(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre23(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))

def ops3.pre25(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  ops3.pre24(g, x, meta, m) && SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()})

def ops3.fx0(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  +h4 = K.bool.and_l(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)
  +h3 = K.bool.and_l(ops3.pre3(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h4)
  +h2 = K.bool.and_l(ops3.pre2(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h3)
  +h1 = K.bool.and_l(ops3.pre1(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h2)
  +h0 = K.bool.and_l(ops3.pre0(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h1)
  h0

def ops3.fx1(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  +h4 = K.bool.and_l(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)
  +h3 = K.bool.and_l(ops3.pre3(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h4)
  +h2 = K.bool.and_l(ops3.pre2(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h3)
  +h1 = K.bool.and_l(ops3.pre1(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h2)
  K.bool.and_r(ops3.pre0(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h1)

def ops3.fx2(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  +h4 = K.bool.and_l(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)
  +h3 = K.bool.and_l(ops3.pre3(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h4)
  +h2 = K.bool.and_l(ops3.pre2(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h3)
  K.bool.and_r(ops3.pre1(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h2)

def ops3.fx3(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  +h4 = K.bool.and_l(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)
  +h3 = K.bool.and_l(ops3.pre3(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h4)
  K.bool.and_r(ops3.pre2(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h3)

def ops3.fx4(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  +h4 = K.bool.and_l(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)
  K.bool.and_r(ops3.pre3(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h4)

def ops3.fx5(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  +h5 = K.bool.and_l(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)
  K.bool.and_r(ops3.pre4(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h5)

def ops3.fx6(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  +h6 = K.bool.and_l(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)
  K.bool.and_r(ops3.pre5(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h6)

def ops3.fx7(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  +h7 = K.bool.and_l(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)
  K.bool.and_r(ops3.pre6(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h7)

def ops3.fx8(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  +h8 = K.bool.and_l(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)
  K.bool.and_r(ops3.pre7(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h8)

def ops3.fx9(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  +h9 = K.bool.and_l(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)
  K.bool.and_r(ops3.pre8(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h9)

def ops3.fx10(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  +h10 = K.bool.and_l(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)
  K.bool.and_r(ops3.pre9(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h10)

def ops3.fx11(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  +h11 = K.bool.and_l(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)
  K.bool.and_r(ops3.pre10(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h11)

def ops3.fx12(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  +h12 = K.bool.and_l(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)
  K.bool.and_r(ops3.pre11(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h12)

def ops3.fx13(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  +h13 = K.bool.and_l(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)
  K.bool.and_r(ops3.pre12(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h13)

def ops3.fx14(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  +h14 = K.bool.and_l(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)
  K.bool.and_r(ops3.pre13(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h14)

def ops3.fx15(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  +h15 = K.bool.and_l(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)
  K.bool.and_r(ops3.pre14(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h15)

def ops3.fx16(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  +h16 = K.bool.and_l(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)
  K.bool.and_r(ops3.pre15(g, x, meta, m), SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h16)

def ops3.fx17(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  +h17 = K.bool.and_l(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)
  K.bool.and_r(ops3.pre16(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h17)

def ops3.fx18(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  +h18 = K.bool.and_l(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)
  K.bool.and_r(ops3.pre17(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h18)

def ops3.fx19(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  +h19 = K.bool.and_l(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)
  K.bool.and_r(ops3.pre18(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h19)

def ops3.fx20(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  +h20 = K.bool.and_l(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)
  K.bool.and_r(ops3.pre19(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h20)

def ops3.fx21(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  +h21 = K.bool.and_l(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)
  K.bool.and_r(ops3.pre20(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h21)

def ops3.fx22(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  +h22 = K.bool.and_l(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)
  K.bool.and_r(ops3.pre21(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h22)

def ops3.fx23(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +h23 = K.bool.and_l(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)
  K.bool.and_r(ops3.pre22(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h23)

def ops3.fx24(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])) == True{} : Bool}:
  +h24 = K.bool.and_l(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  K.bool.and_r(ops3.pre23(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h24)

def ops3.fx25(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +hf: {ops3.pre25(g, x, meta, m) == True{} : Bool}) -> {SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}) == True{} : Bool}:
  K.bool.and_r(ops3.pre24(g, x, meta, m), SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)

def ops3.fixed_lab.go(n: Nat, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +id: U32,
  +he: {U32.to_nat(id) == n : Nat}, hle: N.Le(n, 16n),
  +hf: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  &k:List<&2, Word(8n)> -> {SS.ImgOK.lab(g, x, meta, m, id, k) == True{} : Bool}:
  match n:
    case 0n:
      +eid = HpV.view.u32.to_nat_inj(id, 0, he)
      (Pg.Program.name.unit(), (%Equal.sym(U32, id, 0, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.unit()) == True{} : Bool}; ops3.fx0(g, x, meta, m, hf)))
    case 1n:
      +eid = HpV.view.u32.to_nat_inj(id, 1, he)
      (Pg.Program.name.nil(), (%Equal.sym(U32, id, 1, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.nil()) == True{} : Bool}; ops3.fx1(g, x, meta, m, hf)))
    case 2n:
      +eid = HpV.view.u32.to_nat_inj(id, 2, he)
      (Pg.Program.name.con(), (%Equal.sym(U32, id, 2, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.con()) == True{} : Bool}; ops3.fx2(g, x, meta, m, hf)))
    case 3n:
      +eid = HpV.view.u32.to_nat_inj(id, 3, he)
      (Pg.Program.name.wnil(), (%Equal.sym(U32, id, 3, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.wnil()) == True{} : Bool}; ops3.fx3(g, x, meta, m, hf)))
    case 4n:
      +eid = HpV.view.u32.to_nat_inj(id, 4, he)
      (Pg.Program.name.wcon(), (%Equal.sym(U32, id, 4, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.wcon()) == True{} : Bool}; ops3.fx4(g, x, meta, m, hf)))
    case 5n:
      +eid = HpV.view.u32.to_nat_inj(id, 5, he)
      (Pg.Program.name.true(), (%Equal.sym(U32, id, 5, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.true()) == True{} : Bool}; ops3.fx5(g, x, meta, m, hf)))
    case 6n:
      +eid = HpV.view.u32.to_nat_inj(id, 6, he)
      (Pg.Program.name.false(), (%Equal.sym(U32, id, 6, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.false()) == True{} : Bool}; ops3.fx6(g, x, meta, m, hf)))
    case 7n:
      +eid = HpV.view.u32.to_nat_inj(id, 7, he)
      (El.Quan.name(Bk.Quan.Q0{}), (%Equal.sym(U32, id, 7, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool}; ops3.fx7(g, x, meta, m, hf)))
    case 8n:
      +eid = HpV.view.u32.to_nat_inj(id, 8, he)
      (El.Quan.name(Bk.Quan.Q1{}), (%Equal.sym(U32, id, 8, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool}; ops3.fx8(g, x, meta, m, hf)))
    case 9n:
      +eid = HpV.view.u32.to_nat_inj(id, 9, he)
      (El.Quan.name(Bk.Quan.Q2{}), (%Equal.sym(U32, id, 9, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool}; ops3.fx9(g, x, meta, m, hf)))
    case 10n:
      +eid = HpV.view.u32.to_nat_inj(id, 10, he)
      (Pg.Program.name.main(), (%Equal.sym(U32, id, 10, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.main()) == True{} : Bool}; ops3.fx10(g, x, meta, m, hf)))
    case 11n:
      +eid = HpV.view.u32.to_nat_inj(id, 11, he)
      (Mc.Img.name.u32(), (%Equal.sym(U32, id, 11, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.u32()) == True{} : Bool}; ops3.fx11(g, x, meta, m, hf)))
    case 12n:
      +eid = HpV.view.u32.to_nat_inj(id, 12, he)
      (Mc.Img.name.zero(), (%Equal.sym(U32, id, 12, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.zero()) == True{} : Bool}; ops3.fx12(g, x, meta, m, hf)))
    case 13n:
      +eid = HpV.view.u32.to_nat_inj(id, 13, he)
      (Mc.Img.name.succ(), (%Equal.sym(U32, id, 13, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.succ()) == True{} : Bool}; ops3.fx13(g, x, meta, m, hf)))
    case 14n:
      +eid = HpV.view.u32.to_nat_inj(id, 14, he)
      (Mc.Img.name.lt(), (%Equal.sym(U32, id, 14, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.lt()) == True{} : Bool}; ops3.fx14(g, x, meta, m, hf)))
    case 15n:
      +eid = HpV.view.u32.to_nat_inj(id, 15, he)
      (Mc.Img.name.eq(), (%Equal.sym(U32, id, 15, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.eq()) == True{} : Bool}; ops3.fx15(g, x, meta, m, hf)))
    case 16n:
      +eid = HpV.view.u32.to_nat_inj(id, 16, he)
      (Mc.Img.name.gt(), (%Equal.sym(U32, id, 16, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.gt()) == True{} : Bool}; ops3.fx16(g, x, meta, m, hf)))
    case 17n+p:
      Empty.absurd(&k:List<&2, Word(8n)> -> {SS.ImgOK.lab(g, x, meta, m, id, k) == True{} : Bool}, hle)

# an id <= 16 names a fixed label cell of the image
def ops3.fixed_lab(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +id: U32,
  +hle: {U32.is_le(id, 16) == True{} : Bool},
  +hf: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  &k:List<&2, Word(8n)> -> {SS.ImgOK.lab(g, x, meta, m, id, k) == True{} : Bool}:
  ops3.fixed_lab.go(U32.to_nat(id), g, x, meta, m, id, {==}, Z.le.of(id, 16, hle), hf)

def SE.se.op.lab(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hnm, hctx, tb, hmem, hmk, hroom, mp, rm, hic):
  ?TODO

def SE.se.op.expr_fold(x, meta, extra, nregs, ctx, nr, dst, e, env_ts, f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hfold, tb, hmem, hmk, hroom, mp, rm, hic):
  ?TODO

def SE.se.op.emit_prim1(x, meta, extra, nregs, ctx, nr, dst, r0, hk, pid, v0, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv0, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hdo, hroom, mp, rm, hic):
  ?TODO

def SE.se.op.emit_prim2(x, meta, extra, nregs, ctx, nr, dst, r0, r1, hk, pid, v0, v1, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hdo, hroom, mp, rm, hic):
  ?TODO

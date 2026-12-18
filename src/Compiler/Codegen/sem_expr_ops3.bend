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
import ./sem_vm.bend as VM
import ../Machine/header/impl.bend as HsP
import ./sem_tree_bail.bend as STB
import ./sem_tree_makeapp.bend as SMA
import ./sem_img_root.bend as SIR
import ./sem_eprim1.bend as EP1
import ./sem_eprim2.bend as EP2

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
  +hf: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool},
  -G: Type, kont: @+k: List<&2, Word(8n)> -> @+hlab: {SS.ImgOK.lab(g, x, meta, m, id, k) == True{} : Bool} -> G) -> G:
  match n:
    case 0n:
      +eid = HpV.view.u32.to_nat_inj(id, 0, he)
      kont(Pg.Program.name.unit(), (%Equal.sym(U32, id, 0, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.unit()) == True{} : Bool}; ops3.fx0(g, x, meta, m, hf)))
    case 1n:
      +eid = HpV.view.u32.to_nat_inj(id, 1, he)
      kont(Pg.Program.name.nil(), (%Equal.sym(U32, id, 1, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.nil()) == True{} : Bool}; ops3.fx1(g, x, meta, m, hf)))
    case 2n:
      +eid = HpV.view.u32.to_nat_inj(id, 2, he)
      kont(Pg.Program.name.con(), (%Equal.sym(U32, id, 2, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.con()) == True{} : Bool}; ops3.fx2(g, x, meta, m, hf)))
    case 3n:
      +eid = HpV.view.u32.to_nat_inj(id, 3, he)
      kont(Pg.Program.name.wnil(), (%Equal.sym(U32, id, 3, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.wnil()) == True{} : Bool}; ops3.fx3(g, x, meta, m, hf)))
    case 4n:
      +eid = HpV.view.u32.to_nat_inj(id, 4, he)
      kont(Pg.Program.name.wcon(), (%Equal.sym(U32, id, 4, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.wcon()) == True{} : Bool}; ops3.fx4(g, x, meta, m, hf)))
    case 5n:
      +eid = HpV.view.u32.to_nat_inj(id, 5, he)
      kont(Pg.Program.name.true(), (%Equal.sym(U32, id, 5, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.true()) == True{} : Bool}; ops3.fx5(g, x, meta, m, hf)))
    case 6n:
      +eid = HpV.view.u32.to_nat_inj(id, 6, he)
      kont(Pg.Program.name.false(), (%Equal.sym(U32, id, 6, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.false()) == True{} : Bool}; ops3.fx6(g, x, meta, m, hf)))
    case 7n:
      +eid = HpV.view.u32.to_nat_inj(id, 7, he)
      kont(El.Quan.name(Bk.Quan.Q0{}), (%Equal.sym(U32, id, 7, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool}; ops3.fx7(g, x, meta, m, hf)))
    case 8n:
      +eid = HpV.view.u32.to_nat_inj(id, 8, he)
      kont(El.Quan.name(Bk.Quan.Q1{}), (%Equal.sym(U32, id, 8, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool}; ops3.fx8(g, x, meta, m, hf)))
    case 9n:
      +eid = HpV.view.u32.to_nat_inj(id, 9, he)
      kont(El.Quan.name(Bk.Quan.Q2{}), (%Equal.sym(U32, id, 9, eid) : {SS.ImgOK.lab(g, x, meta, m, _, El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool}; ops3.fx9(g, x, meta, m, hf)))
    case 10n:
      +eid = HpV.view.u32.to_nat_inj(id, 10, he)
      kont(Pg.Program.name.main(), (%Equal.sym(U32, id, 10, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Pg.Program.name.main()) == True{} : Bool}; ops3.fx10(g, x, meta, m, hf)))
    case 11n:
      +eid = HpV.view.u32.to_nat_inj(id, 11, he)
      kont(Mc.Img.name.u32(), (%Equal.sym(U32, id, 11, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.u32()) == True{} : Bool}; ops3.fx11(g, x, meta, m, hf)))
    case 12n:
      +eid = HpV.view.u32.to_nat_inj(id, 12, he)
      kont(Mc.Img.name.zero(), (%Equal.sym(U32, id, 12, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.zero()) == True{} : Bool}; ops3.fx12(g, x, meta, m, hf)))
    case 13n:
      +eid = HpV.view.u32.to_nat_inj(id, 13, he)
      kont(Mc.Img.name.succ(), (%Equal.sym(U32, id, 13, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.succ()) == True{} : Bool}; ops3.fx13(g, x, meta, m, hf)))
    case 14n:
      +eid = HpV.view.u32.to_nat_inj(id, 14, he)
      kont(Mc.Img.name.lt(), (%Equal.sym(U32, id, 14, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.lt()) == True{} : Bool}; ops3.fx14(g, x, meta, m, hf)))
    case 15n:
      +eid = HpV.view.u32.to_nat_inj(id, 15, he)
      kont(Mc.Img.name.eq(), (%Equal.sym(U32, id, 15, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.eq()) == True{} : Bool}; ops3.fx15(g, x, meta, m, hf)))
    case 16n:
      +eid = HpV.view.u32.to_nat_inj(id, 16, he)
      kont(Mc.Img.name.gt(), (%Equal.sym(U32, id, 16, eid) : {SS.ImgOK.lab(g, x, meta, m, _, Mc.Img.name.gt()) == True{} : Bool}; ops3.fx16(g, x, meta, m, hf)))
    case 17n+p:
      Empty.absurd(G, hle)

# an id <= 16 names a fixed label cell of the image
def ops3.fixed_lab(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +id: U32,
  +hle: {U32.is_le(id, 16) == True{} : Bool},
  +hf: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool},
  -G: Type, kont: @+k: List<&2, Word(8n)> -> @+hlab: {SS.ImgOK.lab(g, x, meta, m, id, k) == True{} : Bool} -> G) -> G:
  ops3.fixed_lab.go(U32.to_nat(id), g, x, meta, m, id, {==}, Z.le.of(id, 16, hle), hf, G, kont)

# Section 3: the label cells of the image

def ops3.lab_name(r: Maybe<&2, Bk.Term>) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case Some{t}:
      match t:
        case Bk.Term.Lab{k}:
          Some{k}
        case _:
          None{}
    case None{}:
      None{}

# the name under a Lab view
def ops3.lab_inv(n: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +e: {Hp.V.lab(n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {n == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case Some{+j}:
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, z => ops3.lab_name(z), Some{Bk.Term.Lab{j}}, Some{Bk.Term.Lab{k}}, e)
    case None{}:
      HpV.view.maybe.absurd(Bk.Term, {None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>}, Bk.Term.Lab{k}, e)

# an image cell that views as a Lab has tag 13
def ops3.tag13(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +g: Nat,
  +e: {SS.V.tm(g, x, meta, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {Hp.Tg(m, c) == 13 : U32}:
  +tg = Hp.Tg(m, c)
  +et = ops3.tm_tag(g, x, meta, m, c, 0n, Bk.Term.Lab{k}, e)
  K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {tg == 13 : U32},
    +ht => (
      +e10 : {10 == 13 : U32} = (%ht : {Bool.pick(U32, _, 10, tg) == 13 : U32}; et)
      K.bool.ff({tg == 13 : U32}, (%e10 : {U32.is_eq(10, _) == True{} : Bool}; {==}))),
    +hf => (%hf : {Bool.pick(U32, _, 10, tg) == 13 : U32}; et))

# a tag-13 cell reads the same at every positive fuel
def ops3.fuel13(+n: Nat, hn: N.Le(1n, n), +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32,
  +et: {Hp.Tg(m, c) == 13 : U32}) ->
  {SS.V.tm(n, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>}:
  ops3.pos_k(n, hn, {SS.V.tm(n, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>},
    +p => +ep => (%Equal.sym(Nat, n, 1n+p, ep) : {SS.V.tm(_, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>};
      ops3.tm_fuel_eq(p, x, meta, m, c, 0n, 13, et, f => {==})))

# the <= 16 branch of se.op.lab: the label is a fixed image cell
def ops3.lab.lo2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +lk: List<&2, Word(8n)>, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {Cg.Cg.ctx.ids(ctx) == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +k: List<&2, Word(8n)>,
  +hlab: {SS.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), k) == True{} : Bool},
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))), st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)):
  +m = Lg.St.cells(st)
  +ks = Hp.Cx.ks(x)
  +id = Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)
  +c = Mc.I.lab(id)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +nnx = U32.to_nat(Lg.St.next(st))
  +hfx = ops3.imgok_fixed(x, meta, m, ops3.fix_imgok(x, meta, nregs, st, hfix))
  +hfd = SE.se.u32_eq_ok(Hp.Fd(2n, m, c), id,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, c), id), SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{k}), hlab))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, c), id), SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{k}), hlab)
  +hs12 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}),
    Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}), hs12)
  +eim = ops3.v_is_some(SS.V.tm(nim, x, meta, m, c, 0n), Bk.Term.Lab{k}, hvis)
  +et = ops3.tag13(x, meta, m, c, k, nim, eim)
  +fp = SE.se.mk.fix_parts(x, meta, nregs, st, hfix)
  +h307n = Z.le.of(307, Hp.Cx.im(x), ops3.imgok_307(x, meta, m, ops3.fix_imgok(x, meta, nregs, st, hfix)))
  +hnx = ops3.fuel13(nnx, SE.se.mk.next_pos(x, st, fp), x, meta, m, c, et)
  +him = ops3.fuel13(nim, N.le_trans(1n, 307n, nim, N.toLe(1n, 307n, {==}), h307n), x, meta, m, c, et)
  +e1 = Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(1n, x, meta, m, c, 0n), SS.V.tm(nim, x, meta, m, c, 0n), Some{Bk.Term.Lab{k}},
    Equal.sym(Maybe<&2, Bk.Term>, SS.V.tm(nim, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), him), eim)
  +eb = ops3.keep_build(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg => d1 => d2 => kk => None{}), x, meta, m, c, 0n, Bk.Term.Lab{k}, e1)
  +eb13 : {Hp.V.lab(Hp.V.name(ks, Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>} =
    (%et : {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => kk => None{}) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; eb)
  +enm = ops3.lab_inv(Hp.V.name(ks, Hp.Fd(2n, m, c)), k, eb13)
  +enm2 : {Hp.V.name(ks, id) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} =
    (%hfd : {Hp.V.name(ks, _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; enm)
  +lid = Mc.Img.id(ks, lk, 0)
  +hl1 = K.bool.and_l(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  +hl2 = K.bool.and_r(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  +hl1c : {U32.is_eq(id, lid) == True{} : Bool} =
    (%Equal.sym(Mc.Img.Trie, Cg.Cg.ctx.ids(ctx), Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), hids) :
      {U32.is_eq(Mc.Img.trie.find(_, lk), lid) == True{} : Bool}; hl1)
  +eid = SE.se.u32_eq_ok(id, lid, hl1c)
  +hl2c : {SE.MaybeNameEq(Hp.V.name(ks, id), lk) == True{} : Bool} =
    (%Equal.sym(U32, id, lid, eid) : {SE.MaybeNameEq(Hp.V.name(ks, _), lk) == True{} : Bool}; hl2)
  +hl2k : {Sd.Name.is_eq(k, lk) == True{} : Bool} =
    (%enm2 : {SE.MaybeNameEq(_, lk) == True{} : Bool}; hl2c)
  +ekl = CP.canon.name.is_eq.ok(k, lk, hl2k)
  +hat2 : {SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{lk}) == True{} : Bool} =
    (%ekl : {SS.ImgOK.at(nim, x, meta, m, c, Bk.Term.Lab{_}) == True{} : Bool}; hat)
  +htz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, c), 13, et) : {U32.is_zero(_) == False{} : Bool}; {==})
  +hmk : {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32} =
    (%Equal.sym(U32, Hp.Tg(m, c), 13, et) : {Hs.Tbl.mask(_) == 0 : U32}; {==})
  +hroot = ops3.leaf_root(x, meta, nregs, st, L, c, Bk.Term.Lab{lk}, hfix, hat2, hnx, him, htz, hmk)
  +himg = K.bool.and_i(Hp.V.img(x, m, c) && SS.V.held.at(x, meta, st, c, 0n, Bk.Term.Lab{lk}) &&
    Hp.V.all.in(Hp.V.cells(nnx, m, c), x, st, L), El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{lk}, False{}), hroot, {==})
  SE.se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, c, Bk.Term.Lab{lk}, Bk.Term.Lab{lk}, loop_in, st, L, es, os,
    p_args, rs_caller, sp, fs, bd, hpre, hdst, himg, SE.se.steps0.refl(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd, tb), hmem)

def ops3.lab.lo(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +lk: List<&2, Word(8n)>, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {Cg.Cg.ctx.ids(ctx) == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +hle: {U32.is_le(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk), 16) == True{} : Bool},
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))), st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)):
  +m = Lg.St.cells(st)
  +ks = Hp.Cx.ks(x)
  +id = Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)
  +c = Mc.I.lab(id)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +nnx = U32.to_nat(Lg.St.next(st))
  +hfx = ops3.imgok_fixed(x, meta, m, ops3.fix_imgok(x, meta, nregs, st, hfix))
  ops3.fixed_lab(nim, x, meta, m, id, hle, hfx,
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(Cg.Cg.ctx.ids(ctx), lk)))), st,
      st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)),
    +k => +hlab => ops3.lab.lo2(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpre, hdst, hnm, hids, tb, hmem, k, hlab, hfix))

def ops3.node_lab.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +lk: List<&2, Word(8n)>,
  +hname: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, n)) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>},
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == 525 : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Bk.Term.Lab{lk}) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, n)), Some{lk}, hname) :
        {Hp.V.keep(False{}, Hp.V.lab(_), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Lab{lk}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Lab{lk}}, None{}) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, n)), Some{lk}, hname) :
        {Hp.V.keep(False{}, Hp.V.lab(_), x, m, n, 0n) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Lab{lk}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Lab{lk}}, None{}) == Some{Bk.Term.Lab{lk}} : Maybe<&2, Bk.Term>}
      {==}

def ops3.node_lab(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +lk: List<&2, Word(8n)>, +id: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{525, 1, id, 0} : Cr.Cir.Cell},
  +hid: {U32.is_eq(id, Mc.Img.id(Hp.Cx.ks(x), lk, 0)) == True{} : Bool},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), id) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {R.Node.ok(x, st2, n, [], Bk.Term.Lab{lk}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +epred = SE.se.mk.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{525, 1, id, 0}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{525, 1, id, 0}, hc)
  +hleaf : {U32.is_eq(Hp.Fd(2n, m, n), Mc.Img.id(Hp.Cx.ks(x), lk, 0)) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(2n, m, n), id, h2) : {U32.is_eq(_, Mc.Img.id(Hp.Cx.ks(x), lk, 0)) == True{} : Bool}; hid)
  +hname : {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, n)) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>} =
    (%Equal.sym(U32, Hp.Fd(2n, m, n), id, h2) : {Hp.V.name(Hp.Cx.ks(x), _) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}; hnm)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(Bk.Term.Lab{lk})) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{lk}, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), Bk.Term.Lab{lk}) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, Bk.Term.Lab{lk}) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(U32.is_eq(Hp.Fd(2n, m, n), Mc.Img.id(Hp.Cx.ks(x), lk, 0)) && Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n),
      K.bool.and_i(U32.is_eq(Hp.Fd(2n, m, n), Mc.Img.id(Hp.Cx.ks(x), lk, 0)), Hp.V.fv.ok(m, n), hleaf, hfv), hst)) : {Hp.V.chk(x, m, n, 0n, Bk.Term.Lab{lk}) == True{} : Bool}}
  +htm = ops3.node_lab.tm(p, x, m, n, lk, hname, hn0, h0, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 525, h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), Bk.Term.Lab{lk}) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Lab{lk}), Hp.V.rc(1n+p, m, n, 0n),
      SE.se.mk.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Lab{lk}, htm), SE.se.mk.v_rc_leaf(p, m, n, 0n, htg0, hmk))) :
    {Hp.V.held.at(x, st2, n, 0n, Bk.Term.Lab{lk}) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, Bk.Term.Lab{lk}), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)


# a name that MaybeNameEq accepts is that name
def ops3.mne(n: Maybe<&2, List<&2, Word(8n)>>, +lk: List<&2, Word(8n)>,
  +h: {SE.MaybeNameEq(n, lk) == True{} : Bool}) -> {n == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}:
  match n:
    case Some{+j}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, j, lk, CP.canon.name.is_eq.ok(j, lk, h))
    case None{}:
      K.bool.ff({None{} == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}, h)

# LabOk, read through the ids trie of the context
def ops3.lab_id(+x: Hp.Cx, +ids: Mc.Img.Trie, +lk: List<&2, Word(8n)>,
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}) ->
  {U32.is_eq(Mc.Img.trie.find(ids, lk), Mc.Img.id(Hp.Cx.ks(x), lk, 0)) == True{} : Bool}:
  +ks = Hp.Cx.ks(x)
  +lid = Mc.Img.id(ks, lk, 0)
  +hl1 = K.bool.and_l(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  (%Equal.sym(Mc.Img.Trie, ids, Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), hids) :
    {U32.is_eq(Mc.Img.trie.find(_, lk), lid) == True{} : Bool}; hl1)

def ops3.lab_name_ok(+x: Hp.Cx, +ids: Mc.Img.Trie, +lk: List<&2, Word(8n)>,
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {ids == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie}) ->
  {Hp.V.name(Hp.Cx.ks(x), Mc.Img.trie.find(ids, lk)) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}:
  +ks = Hp.Cx.ks(x)
  +id = Mc.Img.trie.find(ids, lk)
  +lid = Mc.Img.id(ks, lk, 0)
  +hl2 = K.bool.and_r(U32.is_eq(Mc.Img.trie.find(Mc.Img.ids(ks, 0, Mc.Img.Trie.none{}), lk), lid),
    SE.MaybeNameEq(Hp.V.name(ks, lid), lk), hnm)
  +eid = SE.se.u32_eq_ok(id, lid, ops3.lab_id(x, ids, lk, hnm, hids))
  ops3.mne(Hp.V.name(ks, id), lk,
    (%Equal.sym(U32, id, lid, eid) : {SE.MaybeNameEq(Hp.V.name(ks, _), lk) == True{} : Bool}; hl2))

# the > 16 branch of se.op.lab: a new Lab cell
def ops3.lab.hi(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat, +lk: List<&2, Word(8n)>, +id: U32, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd), hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hid: {U32.is_eq(id, Mc.Img.id(Hp.Cx.ks(x), lk, 0)) == True{} : Bool},
  +hnm: {Hp.V.name(Hp.Cx.ks(x), id) == Some{lk} : Maybe<&2, List<&2, Word(8n)>>}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(id), Mc.M.c(0)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{525, 1, id, 0}
  +A = R.Alloc.cell(st)
  +fp = SE.se.mk.fix_parts(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, RR, sp, fs, hh))
  +hcnt = SE.se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A, 525, 1, id, 0,
    RP.pr.cells_get_set_same(Lg.St.cells(st), A, cell), {==})
  +hnd = ops3.node_lab(x, R.Make.st(st, 0n, cell), A, lk, id, SE.se.mk.alloc_nz(x, st, fp), SE.se.mk.next_make_pos(x, st, 0n, cell, fp),
    SE.se.mk.cell_at(st, 0n, cell), hid, hnm)
  SE.se.mk.exec(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
    [], Mc.M.c(525), Mc.M.c(id), Mc.M.c(0), 525, id, 0, Bk.Term.Lab{lk}, Bk.Term.Lab{lk},
    hmk, hroom, hne, hz, {==}, SE.se.steps0.refl(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd, tb), hh, {==}, {==}, {==}, {==}, {==},
    mp, rm, hic, hdst,
    K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A), R.Node.ok(x, R.Make.st(st, 0n, cell), A, [], Bk.Term.Lab{lk}),
      hcnt, hnd))

# se.op.lab on a context taken apart
def ops3.lab.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +k0: List<&2, Word(8n)>, +k1: U32, +k2: U32, +ar: Nat, +qm: U32, +k5: Mc.Img.Trie, +k6: Mc.Img.Trie, +k7: Mc.Img.Trie,
  +k8: Mc.Img.Trie, +k9: Mc.Img.Trie, +k10: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +lk: List<&2, Word(8n)>, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool},
  +hnm: {SE.LabOk(Hp.Cx.ks(x), lk) == True{} : Bool},
  +hids: {k5 == Mc.Img.ids(Hp.Cx.ks(x), 0, Mc.Img.Trie.none{}) : Mc.Img.Trie},
  tb: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_le(Mc.Img.trie.find(k5, lk), 16),
      Mc.M.set(dst, Mc.M.c(Mc.I.lab(Mc.Img.trie.find(k5, lk)))),
      Mc.M.make(dst, Mc.M.c(525), Mc.M.c(Mc.Img.trie.find(k5, lk)), Mc.M.c(0))),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)):
  +cx : Cg.Cg.Ctx = Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}
  +id = Mc.Img.trie.find(k5, lk)
  +B = U32.is_le(id, 16)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  SE.se.pre.k(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
    hpre, hdst,
    SS.Exec(x, bd, R.Funcs(extra),
      Bool.pick(Cr.Cir.Stmt, B, Mc.M.set(dst, Mc.M.c(Mc.I.lab(id))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(id), Mc.M.c(0))),
      st, st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)),
    +hz => +hh => +hne => K.bool.case(B,
      @tb2: SS.TermBound(Hp.Cx.ds(x), Bk.Term.Lab{lk}, bd) -> @hmk2: SE.MakeSS(extra) -> @hroom2: SE.BdRoom(x, 1n, L, bd) ->
      SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, B, Mc.M.set(dst, Mc.M.c(Mc.I.lab(id))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(id), Mc.M.c(0))),
        st, st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2)),
      +ht => tb2 => hmk2 => hroom2 => (%Equal.sym(Bool, B, True{}, ht) :
        SS.Exec(x, bd, R.Funcs(extra),
          Bool.pick(Cr.Cir.Stmt, _, Mc.M.set(dst, Mc.M.c(Mc.I.lab(id))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(id), Mc.M.c(0))),
          st, st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2));
        ops3.lab.lo(x, meta, extra, nregs, cx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
          hpre, hdst, hnm, hids, tb2, hmem, ht, SE.se.mk.room(x, meta, nregs, st, L, RR, sp, fs, hh))),
      +hf => tb2 => hmk2 => hroom2 => (%Equal.sym(Bool, B, False{}, hf) :
        SS.Exec(x, bd, R.Funcs(extra),
          Bool.pick(Cr.Cir.Stmt, _, Mc.M.set(dst, Mc.M.c(Mc.I.lab(id))), Mc.M.make(dst, Mc.M.c(525), Mc.M.c(id), Mc.M.c(0))),
          st, st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in, st, os, p_args, rs_caller, sp, fs, Bk.Term.Lab{lk}, bd, st2));
        ops3.lab.hi(x, meta, extra, nregs, k0, ar, nr, dst, lk, id, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
          tb2, hmk2, hroom2, hz, hh, hne, mp, rm, hic,
          SE.se.rfl.dst_lt(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hpre, hdst),
          ops3.lab_id(x, k5, lk, hnm, hids), ops3.lab_name_ok(x, k5, lk, hnm, hids))))(tb, hmk, hroom))

def SE.se.op.lab(x, meta, extra, nregs, ctx, nr, dst, lk, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hnm, hctx, tb, hmem, hmk, hroom, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      match hctx:
        case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hids, _}}}}}:
          ops3.lab.go(x, meta, extra, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, lk, loop_in, st, L, es, os,
            p_args, rs_caller, sp, fs, bd, hpre, hdst, hnm, hids, tb, hmem, hmk, hroom, mp, rm, hic)

# Section 4: folded literals (se.op.expr_fold)

# a closed value is its own substitution
def ops3.subst_cv(+t: Bk.Term, +e: List<&2, Bk.Term>, +d: Nat, +h: {Cg.Cg.is_closed_val(t) == True{} : Bool}) ->
  {El.Term.subst(t, e, d) == t : Bk.Term}:
  match t:
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Tup{q, +a, +b}:
      match q:
        case Bk.Quan.Q0{}:
          K.bool.ff({El.Term.subst(Bk.Term.Tup{Bk.Quan.Q0{}, a, b}, e, d) == Bk.Term.Tup{Bk.Quan.Q0{}, a, b} : Bk.Term}, h)
        case Bk.Quan.Q1{}:
          +ha = ops3.subst_cv(a, e, d, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = ops3.subst_cv(b, e, d, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q1{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q1{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q1{}, a, v}, El.Term.subst(b, e, d), b, hb)
        case Bk.Quan.Q2{}:
          +ha = ops3.subst_cv(a, e, d, K.bool.and_l(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          +hb = ops3.subst_cv(b, e, d, K.bool.and_r(Cg.Cg.is_closed_val(a), Cg.Cg.is_closed_val(b), h))
          %Equal.sym(Bk.Term, El.Term.subst(a, e, d), a, ha) : {Bk.Term.Tup{Bk.Quan.Q2{}, _, El.Term.subst(b, e, d)} == Bk.Term.Tup{Bk.Quan.Q2{}, a, b} : Bk.Term}
          Equal.cong(Bk.Term, Bk.Term, v => Bk.Term.Tup{Bk.Quan.Q2{}, a, v}, El.Term.subst(b, e, d), b, hb)
    case Bk.Term.Var{i}:
      K.bool.ff({El.Term.subst(Bk.Term.Var{i}, e, d) == Bk.Term.Var{i} : Bk.Term}, h)
    case Bk.Term.Ref{k}:
      {==}
    case Bk.Term.Ann{x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Ann{x, y}, e, d) == Bk.Term.Ann{x, y} : Bk.Term}, h)
    case Bk.Term.Let{q, v, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Let{q, v, f}, e, d) == Bk.Term.Let{q, v, f} : Bk.Term}, h)
    case Bk.Term.Typ{x}:
      K.bool.ff({El.Term.subst(Bk.Term.Typ{x}, e, d) == Bk.Term.Typ{x} : Bk.Term}, h)
    case Bk.Term.Min{x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Min{x, y}, e, d) == Bk.Term.Min{x, y} : Bk.Term}, h)
    case Bk.Term.All{q, x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.All{q, x, y}, e, d) == Bk.Term.All{q, x, y} : Bk.Term}, h)
    case Bk.Term.Lam{q, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Lam{q, f}, e, d) == Bk.Term.Lam{q, f} : Bk.Term}, h)
    case Bk.Term.App{q, f, x}:
      K.bool.ff({El.Term.subst(Bk.Term.App{q, f, x}, e, d) == Bk.Term.App{q, f, x} : Bk.Term}, h)
    case Bk.Term.Sig{q, x, y}:
      K.bool.ff({El.Term.subst(Bk.Term.Sig{q, x, y}, e, d) == Bk.Term.Sig{q, x, y} : Bk.Term}, h)
    case Bk.Term.Prj{x}:
      K.bool.ff({El.Term.subst(Bk.Term.Prj{x}, e, d) == Bk.Term.Prj{x} : Bk.Term}, h)
    case Bk.Term.Mat{k, g, m}:
      K.bool.ff({El.Term.subst(Bk.Term.Mat{k, g, m}, e, d) == Bk.Term.Mat{k, g, m} : Bk.Term}, h)
    case Bk.Term.Efq{}:
      K.bool.ff({El.Term.subst(Bk.Term.Efq{}, e, d) == Bk.Term.Efq{} : Bk.Term}, h)
    case Bk.Term.Eql{x, y, z}:
      K.bool.ff({El.Term.subst(Bk.Term.Eql{x, y, z}, e, d) == Bk.Term.Eql{x, y, z} : Bk.Term}, h)
    case Bk.Term.Rwt{e0, p, f}:
      K.bool.ff({El.Term.subst(Bk.Term.Rwt{e0, p, f}, e, d) == Bk.Term.Rwt{e0, p, f} : Bk.Term}, h)

def ops3.cv_bit(b: Bool) -> {Cg.Cg.is_closed_val(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ops3.cv_word(n: Nat, +v: U32) -> {Cg.Cg.is_closed_val(Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = U32.is_ne(U32.and(v, 1), 0)
      K.bool.and_i(Cg.Cg.is_closed_val(Pg.Program.bit(b)), Cg.Cg.is_closed_val(Hp.V.word(p, U32.shrn(v, 1n))) && True{},
        ops3.cv_bit(b), K.bool.and_i(Cg.Cg.is_closed_val(Hp.V.word(p, U32.shrn(v, 1n))), True{}, ops3.cv_word(p, U32.shrn(v, 1n)), {==}))

def ops3.cv_u32(+v: U32) -> {Cg.Cg.is_closed_val(Hp.V.u32(v)) == True{} : Bool}:
  K.bool.and_i(Cg.Cg.is_closed_val(Hp.V.word(32n, v)), True{}, ops3.cv_word(32n, v), {==})

def ops3.cv_nat(n: Nat) -> {Cg.Cg.is_closed_val(Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.bool.and_i(Cg.Cg.is_closed_val(Hp.V.nat(p)), True{}, ops3.cv_nat(p), {==})

# a closed value under the env is reached in no step
def ops3.steps_cv(+ds: List<&2, Bk.Def>, +e: Bk.Term, +env: List<&2, Bk.Term>, +t: Bk.Term, +bd: SS.Bound,
  tb: SS.TermBound(ds, El.Term.subst(e, env, 0n), bd),
  +et: {t == e : Bk.Term},
  +hcv: {Cg.Cg.is_closed_val(t) == True{} : Bool}) -> SS.Steps0B(ds, El.Term.subst(e, env, 0n), t, bd):
  +es : {El.Term.subst(e, env, 0n) == t : Bk.Term} =
    (%et : {El.Term.subst(_, env, 0n) == t : Bk.Term}; ops3.subst_cv(t, env, 0n, hcv))
  %Equal.sym(Bk.Term, El.Term.subst(e, env, 0n), t, es) : SS.Steps0B(ds, _, t, bd)
  SE.se.steps0.refl(ds, t, bd, (%es : SS.TermBound(ds, _, bd); tb))

# a new leaf cell that reads as t at fuel 1 is a node of t
def ops3.node_leaf(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +t: Bk.Term,
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +htg0: {U32.is_zero(Hp.Tg(Lg.St.cells(st2), n)) == False{} : Bool},
  +hmk: {Hp.V.mask(Lg.St.cells(st2), n) == 0 : U32},
  +htm: {Hp.V.tm(1n, x, Lg.St.cells(st2), n, 0n) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {R.Node.ok(x, st2, n, [], t) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +nn = U32.to_nat(Lg.St.next(st2))
  +epred = SE.se.mk.nat_pred_succ(nn, hnpos)
  +p = Nat.sub(nn, 1n)
  +htmn = IP.st.vtm.raise(1n, nn, x, m, n, 0n, t, hnpos, htm)
  +hrc : {Hp.V.rc(nn, m, n, 0n) == True{} : Bool} =
    (%epred : {Hp.V.rc(_, m, n, 0n) == True{} : Bool}; SE.se.mk.v_rc_leaf(p, m, n, 0n, htg0, hmk))
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)),
    K.bool.and_i(Hp.V.is(Hp.V.tm(nn, x, m, n, 0n), t), Hp.V.rc(nn, m, n, 0n),
      SE.se.mk.v_is_of(Hp.V.tm(nn, x, m, n, 0n), t, htmn), hrc),
    hptrs)

# a new folded-literal cell {H, 1, a, b} of tag tg (q 1, DATA|VALUE, no fv)
def ops3.node_lit(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +tg: U32, +a: U32, +b: U32, +t: Bk.Term,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.Img.header(tg, 1, 768, 0), 1, a, b} : Cr.Cir.Cell},
  +hfits: {Hs.Hd.fits(tg, 1, 768, 0) == True{} : Bool},
  +htz: {U32.is_zero(tg) == False{} : Bool},
  +hncon: {U32.is_eq(tg, Mc.T.con()) == False{} : Bool},
  +hm0: {Hs.Tbl.mask(tg) == 0 : U32},
  +hdat: {El.Term.is_data(t) == True{} : Bool},
  +hval: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  +hqk: {Hp.V.q.ok(1, t) == True{} : Bool},
  +hlf: {Hp.V.leaf.ok(x, True{}, a, b, 0n, t) == True{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(tg), x, Lg.St.cells(st2), n, 0n, Hp.V.quan(1), e => None{}, e => None{},
    tg0 => d1 => d2 => k0 => None{}) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {R.Node.ok(x, st2, n, [], t) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +H = Mc.Img.header(tg, 1, 768, 0)
  +e0 = IP.st.fd0(m, n, H, 1, a, b, hc)
  +e2 = IP.st.fd2(m, n, H, 1, a, b, hc)
  +e3 = IP.st.fd3(m, n, H, 1, a, b, hc)
  +etg = IP.st.tg_of(m, n, tg, 1, 768, 0, e0, hfits)
  +eqn = IP.st.qn_of(m, n, tg, 1, 768, 0, e0, hfits)
  +efv = IP.st.fv_of(m, n, tg, 1, 768, 0, e0, hfits)
  +hnb = IP.st.fl_of(m, n, tg, 1, 768, 0, 4096, e0, hfits, {==})
  +hdt = Equal.trans(Bool, Hp.Fl(m, n, 512), True{}, El.Term.is_data(t), IP.st.fl_of(m, n, tg, 1, 768, 0, 512, e0, hfits, {==}),
    Equal.sym(Bool, El.Term.is_data(t), True{}, hdat))
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, n, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hval)
  +hcv = IP.st.ncon(m, n, tg, etg, hncon)
  +hqk2 = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, n), t), Hp.V.q.ok(1, t), True{},
    Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, n), 1, eqn), hqk)
  +emk = IP.st.mask_of(m, n, tg, etg, hnb)
  +hmk = Equal.trans(U32, Hp.V.mask(m, n), Hs.Tbl.mask(tg), 0, emk, hm0)
  +hfv = IP.st.fvok.nz(m, n, tg, 0, etg, htz, efv, IP.st.fvkids.m0(m, n, tg, etg, hm0))
  +hst = IP.st.stok.nz(m, n, tg, etg, htz, IP.st.ptrs.m0(m, n, hmk))
  +hlf2 : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fv(m, n), 0, efv) : {Hp.V.leaf.ok(x, U32.is_zero(_), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) == True{} : Bool}
     %Equal.sym(U32, Hp.Fd(2n, m, n), a, e2) : {Hp.V.leaf.ok(x, True{}, _, Hp.Fd(3n, m, n), 0n, t) == True{} : Bool}
     %Equal.sym(U32, Hp.Fd(3n, m, n), b, e3) : {Hp.V.leaf.ok(x, True{}, a, _, 0n, t) == True{} : Bool}
     hlf)
  +hchk = IP.st.vchk.mk(x, m, n, 0n, t, hnb, hdt, hvl, hcv, hqk2, hlf2, hfv, hst)
  +eqv = Equal.cong(U32, Bk.Quan, q => Hp.V.quan(q), Hp.Qn(m, n), 1, eqn)
  +htm = IP.st.vtm.mk1(x, m, n, 0n, t, hn0, IP.st.build.tg1(x, m, n, 0n, tg, Hp.V.quan(1), t, etg, eqv, eb), hchk)
  +htg0 : {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool} =
    (%Equal.sym(U32, Hp.Tg(m, n), tg, etg) : {U32.is_zero(_) == False{} : Bool}; htz)
  ops3.node_leaf(x, st2, n, t, hnpos, htg0, hmk, htm)

def ops3.node_u32(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{852, 1, v, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.u32(v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +e2 = IP.st.fd2(m, n, 852, 1, v, 0, hc)
  ops3.node_lit(x, st2, n, 20, v, 0, Hp.V.u32(v), hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vu32.data(v), IP.st.vu32.vals(Hp.Cx.ds(x), v), {==}, {==},
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.u32(z)}, Hp.Fd(2n, m, n), v, e2))

def ops3.node_nat(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{853, 1, k, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +e2 = IP.st.fd2(m, n, 853, 1, k, 0, hc)
  ops3.node_lit(x, st2, n, 21, k, 0, Hp.V.nat(U32.to_nat(k)), hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vnat.data(U32.to_nat(k)), IP.st.vnat.vals(Hp.Cx.ds(x), U32.to_nat(k)), IP.st.vnat.qok(U32.to_nat(k)),
    IP.st.vnat.leaf(x, True{}, k, 0, 0n, U32.to_nat(k)),
    Equal.cong(U32, Maybe<&2, Bk.Term>, z => Some{Hp.V.nat(U32.to_nat(z))}, Hp.Fd(2n, m, n), k, e2))

def ops3.node_word(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +w: U32, +v: U32,
  +hok: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{851, 1, w, v} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.word(U32.to_nat(w), v)
  +e2 = IP.st.fd2(m, n, 851, 1, w, v, hc)
  +e3 = IP.st.fd3(m, n, 851, 1, w, v, hc)
  +eb : {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, n), Hp.Fd(3n, m, n)),
      Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, n)), Hp.Fd(3n, m, n))}, None{}) == Some{t} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(U32, Hp.Fd(2n, m, n), w, e2) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(U32, Hp.Fd(3n, m, n), v, e3) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hok) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     {==})
  ops3.node_lit(x, st2, n, 19, w, v, t, hn0, hnpos, hc, {==}, {==}, {==}, {==},
    IP.st.vword.data(U32.to_nat(w), v), IP.st.vword.vals(Hp.Cx.ds(x), U32.to_nat(w), v), IP.st.vword.qok(U32.to_nat(w), v),
    IP.st.vword.leaf(x, True{}, w, v, 0n, U32.to_nat(w), v), eb)

# the make branch of se.op.expr_fold: a new folded-literal cell {H, 1, a, b} reading as t == e
def ops3.fold.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +self_k: List<&2, Word(8n)>,
  +ar: Nat, +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +e: Bk.Term, +env: List<&2, Bk.Term>, +H: U32, +a: U32, +b: U32, +t: Bk.Term,
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd),
  +et: {t == e : Bk.Term},
  +hcv: {Cg.Cg.is_closed_val(t) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +hdst: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hcnt: {U32.is_lt(U32.and(H, 63), 25) && Bool.not(U32.is_ne(U32.and(H, Mc.F.static()), 0)) &&
    Bool.not(U32.is_ne(U32.and(H, Mc.F.build()), 0)) == True{} : Bool},
  +htr: {U32.is_eq(U32.and(H, 63), Mc.T.ref()) == False{} : Bool},
  +htf: {U32.is_eq(U32.and(H, 63), Mc.K.free()) == False{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool},
  nd: @+hn0: {U32.is_zero(R.Alloc.cell(st)) == False{} : Bool} ->
    @+hnpos: N.Le(1n, U32.to_nat(Lg.St.next(R.Make.st(st, 0n, Cr.Cir.Cell{H, 1, a, b})))) ->
    @+hc: {Cr.Cir.Cells.get(Lg.St.cells(R.Make.st(st, 0n, Cr.Cir.Cell{H, 1, a, b})), R.Alloc.cell(st)) == Cr.Cir.Cell{H, 1, a, b} : Cr.Cir.Cell} ->
    {R.Node.ok(x, R.Make.st(st, 0n, Cr.Cir.Cell{H, 1, a, b}), R.Alloc.cell(st), [], t) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.make(dst, Mc.M.c(H), Mc.M.c(a), Mc.M.c(b)), st,
    st2 => SS.NonTailPost(x, meta, nregs, self_k, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)):
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{H, 1, a, b}
  +A = R.Alloc.cell(st)
  +fp = SE.se.mk.fix_parts(x, meta, nregs, st, SE.se.mk.room(x, meta, nregs, st, L, RR, sp, fs, hh))
  +hcn = SE.se.mk.counted_of(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A, H, 1, a, b,
    RP.pr.cells_get_set_same(Lg.St.cells(st), A, cell), hcnt)
  +hnd = nd(SE.se.mk.alloc_nz(x, st, fp), SE.se.mk.next_make_pos(x, st, 0n, cell, fp), SE.se.mk.cell_at(st, 0n, cell))
  SE.se.mk.exec(x, meta, extra, nregs, self_k, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd,
    [], Mc.M.c(H), Mc.M.c(a), Mc.M.c(b), H, a, b, t, El.Term.subst(e, env, 0n),
    hmk, hroom, hne, hz, hvt, ops3.steps_cv(Hp.Cx.ds(x), e, env, t, bd, tb, et, hcv), hh, {==}, {==}, {==}, htr, htf,
    mp, rm, hic, hdst,
    K.bool.and_i(Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), A, cell), A), R.Node.ok(x, R.Make.st(st, 0n, cell), A, [], t),
      hcn, hnd))

# an image cell that reads as the closed value v is a static root (as sx2.img.root, sem_expr_main2)
def ops3.img.root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +c: U32, +v: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, []) == True{} : Bool},
  +hat: {SS.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), c, v) == True{} : Bool},
  +hcl: {SIR.sir.Closed(v) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  SIR.sir.img.root(x, meta, nregs, st, L, rs, sp, fs, c, v, hh, hat, hcl)

# Section 5: the byte cache cells

def ops3.b.wcmp_zero_zero(n: Nat) -> {Word.cmp(n, Word.zero(n), Word.zero(n)) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, ops3.b.wcmp_zero_zero(p)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}


def ops3.b.wshr_pad_zero_inv(+p: Nat, +w: Word(p), +h: {Word.shr.pad(p, w) == Word.zero(1n+p) : Word(1n+p)}) -> {w == Word.zero(p) : Word(p)}:
  match p:
    case 0n: match w: case WNil{}: {==}
    case 1n+q: match w:
      case WCon{+b, +wt}:
        +eb = Equal.cong(Word(2n+q), Bool, z => HsP.mask.whead(1n+q, z), WCon{b, Word.shr.pad(q, wt)}, WCon{False{}, Word.zero(1n+q)}, h)
        +et = Equal.cong(Word(2n+q), Word(1n+q), z => HsP.mask.wtail(1n+q, z), WCon{b, Word.shr.pad(q, wt)}, WCon{False{}, Word.zero(1n+q)}, h)
        %Equal.sym(Bool, b, False{}, eb) : {WCon{_, wt} == WCon{False{}, Word.zero(q)} : Word(1n+q)}
        Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, wt, Word.zero(q), ops3.b.wshr_pad_zero_inv(q, wt, et))


def ops3.b.wshrn_zero_lt_pow2(+n: Nat, +k: Nat, +a: Word(n), +hk: {Nat.is_lt(k, n) == True{} : Bool},
  +hz: {HsP.mask.wshrn(n, a, k) == Word.zero(n) : Word(n)}) ->
  {Word.cmp(n, a, HsP.mask.wshln(n, HsP.mask.wone(n), k)) == LT{} : Cmp}:
  match n:
    case 0n:
      match k:
        case 0n: K.bool.ff({Word.cmp(0n, a, HsP.mask.wshln(0n, HsP.mask.wone(0n), 0n)) == LT{} : Cmp}, hk)
        case 1n+kk: K.bool.ff({Word.cmp(0n, a, HsP.mask.wshln(0n, HsP.mask.wone(0n), 1n+kk)) == LT{} : Cmp}, hk)
    case 1n+p:
      match k:
        case 0n:
          %Equal.sym(Word(1n+p), a, Word.zero(1n+p), hz) : {Word.cmp(1n+p, _, HsP.mask.wone(1n+p)) == LT{} : Cmp}
          %Equal.sym(Cmp, Word.cmp(p, Word.zero(p), Word.zero(p)), EQ{}, ops3.b.wcmp_zero_zero(p)) : {Word.cmp.fin(False{}, True{}, _) == LT{} : Cmp}
          {==}
        case 1n+(+kp):
          match a:
            case WCon{+ab, +at}:
              +e1 = Equal.trans(Word(1n+p), Word.shr.pad(p, HsP.mask.wshrn(p, at, kp)), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp),
                Word.zero(1n+p),
                Equal.sym(Word(1n+p), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp), Word.shr.pad(p, HsP.mask.wshrn(p, at, kp)),
                  HsP.mask.wshrn_pad(p, at, kp)),
                Equal.trans(Word(1n+p), HsP.mask.wshrn(1n+p, Word.shr.pad(p, at), kp), Word.shr(1n+p, HsP.mask.wshrn(1n+p, WCon{ab, at}, kp)),
                  Word.zero(1n+p), HsP.mask.wshrn_shr(1n+p, WCon{ab, at}, kp), hz))
              +ih = ops3.b.wshrn_zero_lt_pow2(p, kp, at, hk, ops3.b.wshr_pad_zero_inv(p, HsP.mask.wshrn(p, at, kp), e1))
              %Equal.sym(Word(1n+p), HsP.mask.wshln(1n+p, HsP.mask.wone(1n+p), 1n+kp), WCon{False{}, HsP.mask.wshln(p, HsP.mask.wone(p), kp)}, HsP.mask.wpow2_step(p, kp)) :
                {Word.cmp(1n+p, WCon{ab, at}, _) == LT{} : Cmp}
              %Equal.sym(Cmp, Word.cmp(p, at, HsP.mask.wshln(p, HsP.mask.wone(p), kp)), LT{}, ih) :
                {Word.cmp.fin(ab, False{}, _) == LT{} : Cmp}
              {==}


def ops3.b.u32_bits(x: U32) -> Word(32n):
  match x:
    case U32{w}: w


def ops3.b.u32_lt_pow2_of_shrn_zero(+u: U32, +k: Nat, +hk: {Nat.is_lt(k, 32n) == True{} : Bool},
  +hz: {U32.shrn(u, k) == 0 : U32}) -> {U32.is_lt(u, U32.shln(1, k)) == True{} : Bool}:
  match u:
    case U32{+aw}:
      +ewz = Equal.cong(U32, Word(32n), ops3.b.u32_bits, U32{HsP.mask.wshrn(32n, aw, k)}, 0,
        Equal.trans(U32, U32{HsP.mask.wshrn(32n, aw, k)}, U32.shrn(U32{aw}, k), 0,
          Equal.sym(U32, U32.shrn(U32{aw}, k), U32{HsP.mask.wshrn(32n, aw, k)}, HsP.mask.wshrn.u32(aw, k)), hz))
      +ecmp = ops3.b.wshrn_zero_lt_pow2(32n, k, aw, hk, ewz)
      %Equal.sym(U32, U32.shln(1, k), U32{HsP.mask.wshln(32n, HsP.mask.wone(32n), k)}, HsP.mask.wshln.u32(k)) :
        {Cmp.is_lt(U32.cmp(U32{aw}, _)) == True{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, aw, HsP.mask.wshln(32n, HsP.mask.wone(32n), k)), LT{}, ecmp)


def ops3.sschk.mk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnb: {Hp.Fl(m, c, 4096) == False{} : Bool},
  +hdt: {Hp.Fl(m, c, 512) == El.Term.is_data(t) : Bool},
  +hvl: {Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool},
  +hcv: {Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256)) == True{} : Bool},
  +hqk: {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool},
  +hlf: {SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool},
  +hfv: {Hp.V.fv.ok(m, c) == True{} : Bool},
  +hst: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}:
  +p1 = K.bool.not_f(Hp.Fl(m, c, 4096), hnb)
  +p2 = Equal.trans(Bool, Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)), Hp.V.beq(El.Term.is_data(t), El.Term.is_data(t)), True{},
    Equal.cong(Bool, Bool, b => Hp.V.beq(b, El.Term.is_data(t)), Hp.Fl(m, c, 512), El.Term.is_data(t), hdt),
    IP.img.bool.beq_refl(El.Term.is_data(t)))
  +a4 = IP.img.bool.and4_i(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t)),
    Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256)), p1, p2, hvl, hcv)
  IP.img.bool.and5_i(
    Bool.and(Bool.and(Bool.and(Bool.not(Hp.Fl(m, c, 4096)), Hp.V.beq(Hp.Fl(m, c, 512), El.Term.is_data(t))),
      Bool.or(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}))),
      Bool.or(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Hp.Fl(m, c, 256))),
    Hp.V.q.ok(Hp.Qn(m, c), t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c),
    a4, hqk, hlf, hfv, hst)


def ops3.sstm.mk1(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +eb: {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>},
  +hchk: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) -> {SS.V.tm(1n, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  %Equal.sym(Bool, U32.is_zero(c), False{}, hnz) :
    {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Maybe<&2, Bk.Term>,
    Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
      e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
    Some{t}, eb) :
    {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  Equal.cong(Bool, Maybe<&2, Bk.Term>, b => Bool.pick(Maybe<&2, Bk.Term>, b, Some{t}, None{}),
    SS.V.chk(x, meta, m, c, d, t), True{}, hchk)


def ops3.v_lt256(+v: U32, +hok: {Hp.V.word.ok(8, v) == True{} : Bool}) -> N.Le(1n+U32.to_nat(v), 256n):
  +hz = SE.se.u32_eq_ok(U32.shrn(v, 8n), 0, K.bool.and_r(U32.is_le(8, 32), U32.is_zero(U32.shrn(v, 8n)), hok))
  Z.lt.of(v, 256, ops3.b.u32_lt_pow2_of_shrn_zero(v, 8n, {==}, hz))

def ops3.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = ops3.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hl = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        IP.img.u32.inc_nat(U32.from_nat(p), b, hl),
        Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def ops3.u32_add_nat(+a: U32, +b: U32, +bnd: U32, h: N.Le(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(bnd))) ->
  {U32.to_nat(U32.add(a, b)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  +e1 = Equal.trans(U32, U32.add(a, b), U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))),
    U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))),
    Equal.trans(U32, U32.add(a, b), U32.add(U32.from_nat(U32.to_nat(a)), b),
      U32.add(U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b))),
      Equal.cong(U32, U32, z => U32.add(z, b), a, U32.from_nat(U32.to_nat(a)), Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a))),
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(U32.to_nat(a)), z), b, U32.from_nat(U32.to_nat(b)), Equal.sym(U32, U32.from_nat(U32.to_nat(b)), b, Z.from.to(b)))),
    Z.add.from(U32.to_nat(a), U32.to_nat(b)))
  Equal.trans(Nat, U32.to_nat(U32.add(a, b)), U32.to_nat(U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b)))),
    Nat.add(U32.to_nat(a), U32.to_nat(b)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(a, b), U32.from_nat(Nat.add(U32.to_nat(a), U32.to_nat(b))), e1),
    ops3.from_nat_to_nat(Nat.add(U32.to_nat(a), U32.to_nat(b)), bnd, h))

def ops3.BytesAt(+m: Cr.Cir.Cells, +u: U32) -> Bool:
  U32.is_eq(Hp.Fd(0n, m, U32.add(Mc.I.cache(), u)), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, U32.add(Mc.I.cache(), u)), 8) &&
    U32.is_eq(Hp.Fd(3n, m, U32.add(Mc.I.cache(), u)), u)

# the k-th cell of the byte cache table
def ops3.bytes_at.go(n: Nat, k: Nat, +i: U32, +m: Cr.Cir.Cells, +u: U32,
  +hb: {Hp.ImgOK.bytes.go(n, i, m) == True{} : Bool},
  hkn: N.Le(1n+k, n),
  +he: {U32.to_nat(u) == Nat.add(k, U32.to_nat(i)) : Nat},
  +hov: N.Le(Nat.add(k, U32.to_nat(i)), 255n)) -> {ops3.BytesAt(m, u) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({ops3.BytesAt(m, u) == True{} : Bool}, hkn)
    case 1n+j:
      match k:
        case 0n:
          +c = U32.add(Mc.I.cache(), i)
          +A = U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), i)
          +eu = IP.img.u32.to_nat_inj(u, i, he)
          %Equal.sym(U32, u, i, eu) : {ops3.BytesAt(m, _) == True{} : Bool}
          K.bool.and_l(A, Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb)
        case 1n+(+kp):
          +c = U32.add(Mc.I.cache(), i)
          +A = U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), i)
          +ni = U32.to_nat(i)
          +hA = N.le_add_l(kp, ni)
          +hC : N.Le(ni, 254n) = N.le_trans(ni, Nat.add(kp, ni), 254n, hA, hov)
          +hD : N.Le(1n+ni, 256n) = N.le_trans(1n+ni, 255n, 256n, hC, Unit{})
          +ei = IP.img.u32.inc_nat(i, 256, hD)
          +E : {1n+Nat.add(kp, ni) == Nat.add(kp, U32.to_nat(U32.inc(i))) : Nat} =
            Equal.trans(Nat, 1n+Nat.add(kp, ni), Nat.add(kp, 1n+ni), Nat.add(kp, U32.to_nat(U32.inc(i))),
              Equal.sym(Nat, Nat.add(kp, 1n+ni), 1n+Nat.add(kp, ni), N.add_succ_r(kp, ni)),
              Equal.cong(Nat, Nat, z => Nat.add(kp, z), 1n+ni, U32.to_nat(U32.inc(i)), Equal.sym(Nat, U32.to_nat(U32.inc(i)), 1n+ni, ei)))
          ops3.bytes_at.go(j, kp, U32.inc(i), m, u, K.bool.and_r(A, Hp.ImgOK.bytes.go(j, U32.inc(i), m), hb), hkn,
            Equal.trans(Nat, U32.to_nat(u), 1n+Nat.add(kp, ni), Nat.add(kp, U32.to_nat(U32.inc(i))), he, E),
            (%E : N.Le(_, 255n); hov))

def ops3.bytes_at(n: Nat, k: Nat, +i: U32, +m: Cr.Cir.Cells, +u: U32,
  +hb: {Hp.ImgOK.bytes(n, i, m) == True{} : Bool},
  hkn: N.Le(1n+k, n),
  +he: {U32.to_nat(u) == Nat.add(k, U32.to_nat(i)) : Nat},
  +hov: N.Le(Nat.add(k, U32.to_nat(i)), 255n)) -> {ops3.BytesAt(m, u) == True{} : Bool}:
  ops3.bytes_at.go(n, k, i, m, u, (%Hp.ImgOK.bytes.eq(n, i, m) : {_ == True{} : Bool}; hb), hkn, he, hov)

def ops3.fuel19(+n: Nat, hn: N.Le(1n, n), +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32,
  +et: {Hp.Tg(m, c) == 19 : U32}) ->
  {SS.V.tm(n, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>}:
  ops3.pos_k(n, hn, {SS.V.tm(n, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>},
    +p => +ep => (%Equal.sym(Nat, n, 1n+p, ep) : {SS.V.tm(_, x, meta, m, c, 0n) == SS.V.tm(1n, x, meta, m, c, 0n) : Maybe<&2, Bk.Term>};
      ops3.tm_fuel_eq(p, x, meta, m, c, 0n, 19, et, f => {==})))

def ops3.cache_root(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +v: U32,
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool},
  +hok: {Hp.V.word.ok(8, v) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st), U32.add(Mc.I.cache(), v)) && SS.V.held.at(x, meta, st, U32.add(Mc.I.cache(), v), 0n, Hp.V.word(8n, v)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), U32.add(Mc.I.cache(), v)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +c = U32.add(Mc.I.cache(), v)
  +t = Hp.V.word(8n, v)
  +nim = U32.to_nat(Hp.Cx.im(x))
  +nnx = U32.to_nat(Lg.St.next(st))
  +himgok = ops3.fix_imgok(x, meta, nregs, st, hfix)
  +hlt = ops3.v_lt256(v, hok)
  +hov : N.Le(Nat.add(U32.to_nat(v), 0n), 255n) =
    (%Equal.sym(Nat, Nat.add(U32.to_nat(v), 0n), U32.to_nat(v), N.add_zero(U32.to_nat(v))) : N.Le(_, 255n); hlt)
  +hba = ops3.bytes_at(256n, U32.to_nat(v), 0, m, v, ops3.imgok_bytes(x, meta, m, himgok), hlt,
    Equal.sym(Nat, Nat.add(U32.to_nat(v), 0n), U32.to_nat(v), N.add_zero(U32.to_nat(v))), hov)
  +F0 = U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static())
  +F2 = U32.is_eq(Hp.Fd(2n, m, c), 8)
  +F3 = U32.is_eq(Hp.Fd(3n, m, c), v)
  +h02 = K.bool.and_l(F0 && F2, F3, hba)
  +e0 = SE.se.u32_eq_ok(Hp.Fd(0n, m, c), 1875, K.bool.and_l(F0, F2, h02))
  +e2 = SE.se.u32_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(F0, F2, h02))
  +e3 = SE.se.u32_eq_ok(Hp.Fd(3n, m, c), v, K.bool.and_r(F0 && F2, F3, hba))
  +etg = IP.st.tg_of(m, c, 19, 1, 1792, 0, e0, {==})
  +eqn = IP.st.qn_of(m, c, 19, 1, 1792, 0, e0, {==})
  +efv = IP.st.fv_of(m, c, 19, 1, 1792, 0, e0, {==})
  +hstat = IP.st.fl_of(m, c, 19, 1, 1792, 0, 1024, e0, {==}, {==})
  +hnb = IP.st.fl_of(m, c, 19, 1, 1792, 0, 4096, e0, {==}, {==})
  +hdt = Equal.trans(Bool, Hp.Fl(m, c, 512), True{}, El.Term.is_data(t), IP.st.fl_of(m, c, 19, 1, 1792, 0, 512, e0, {==}, {==}),
    Equal.sym(Bool, El.Term.is_data(t), True{}, IP.st.vword.data(8n, v)))
  +hvl = K.bool.or_r(Bool.not(Hp.Fl(m, c, 256)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), IP.st.vword.vals(Hp.Cx.ds(x), 8n, v))
  +hcv = IP.st.ncon(m, c, 19, etg, {==})
  +hqk = Equal.trans(Bool, Hp.V.q.ok(Hp.Qn(m, c), t), Hp.V.q.ok(1, t), True{},
    Equal.cong(U32, Bool, q => Hp.V.q.ok(q, t), Hp.Qn(m, c), 1, eqn), IP.st.vword.qok(8n, v))
  +emk = IP.st.mask_of(m, c, 19, etg, hnb)
  +hmask = Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(19), 0, emk, {==})
  +hfv = IP.st.fvok.nz(m, c, 19, 0, etg, {==}, efv, IP.st.fvkids.m0(m, c, 19, etg, {==}))
  +hst = IP.st.stok.nz(m, c, 19, etg, {==}, IP.st.ptrs.m0(m, c, hmask))
  +hchk = ops3.sschk.mk(x, meta, m, c, 0n, t, hnb, hdt, hvl, hcv, hqk, {==}, hfv, hst)
  +eqv = Equal.cong(U32, Bk.Quan, q => Hp.V.quan(q), Hp.Qn(m, c), 1, eqn)
  +eb : {Hp.V.build(19n, x, m, c, 0n, Hp.V.quan(1), e => None{}, e => None{}, tg0 => d1 => d2 => k0 => None{}) == Some{t} : Maybe<&2, Bk.Term>} =
    (%Equal.sym(U32, Hp.Fd(2n, m, c), 8, e2) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(U32, Hp.Fd(3n, m, c), v, e3) :
      {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(8, _), Some{Hp.V.word(8n, _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     %Equal.sym(Bool, Hp.V.word.ok(8, v), True{}, hok) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
     {==})
  +ec : {U32.to_nat(c) == Nat.add(27n, U32.to_nat(v)) : Nat} =
    ops3.u32_add_nat(Mc.I.cache(), v, 283, N.le_trans(Nat.add(27n, U32.to_nat(v)), 282n, 283n, hlt, Unit{}))
  +hc1 : N.Le(1n, U32.to_nat(c)) = (%Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(v)), ec) : N.Le(1n, _); Unit{})
  +hc2 : N.Le(U32.to_nat(c), 282n) = (%Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(v)), ec) : N.Le(_, 282n); hlt)
  +htm1 = ops3.sstm.mk1(x, meta, m, c, 0n, t, IP.st.nz.to(c, hc1), IP.st.build.tg1(x, m, c, 0n, 19, Hp.V.quan(1), t, etg, eqv, eb), hchk)
  +h307n = Z.le.of(307, Hp.Cx.im(x), ops3.imgok_307(x, meta, m, himgok))
  +fp = SE.se.mk.fix_parts(x, meta, nregs, st, hfix)
  +hnx = ops3.fuel19(nnx, SE.se.mk.next_pos(x, st, fp), x, meta, m, c, etg)
  +him = ops3.fuel19(nim, N.le_trans(1n, 307n, nim, N.toLe(1n, 307n, {==}), h307n), x, meta, m, c, etg)
  +hin : {Hp.ImgOK.in(x, c) == True{} : Bool} =
    K.bool.or_l(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
      K.bool.and_i(U32.is_le(1, c), U32.is_le(c, 282), Z.le.to(1, c, hc1), Z.le.to(c, 282, hc2)))
  +hwi : {Hp.ImgOK.within(Hp.V.cells(nim, m, c), x) == True{} : Bool} =
    ops3.pos_k(nim, N.le_trans(1n, 307n, nim, N.toLe(1n, 307n, {==}), h307n), {Hp.ImgOK.within(Hp.V.cells(nim, m, c), x) == True{} : Bool},
      +q => +eq => (%Equal.sym(Nat, nim, 1n+q, eq) : {Hp.ImgOK.within(Hp.V.cells(_, m, c), x) == True{} : Bool};
        (%Equal.sym(List<&2, U32>, Hp.V.cells(1n+q, m, c), [c], ops3.cells_leaf(q, m, c, hmask)) : {Hp.ImgOK.within(_, x) == True{} : Bool};
          K.bool.and_i(Hp.ImgOK.in(x, c), True{}, hin, {==}))))
  +hvis = SE.se.mk.v_is_of(SS.V.tm(nim, x, meta, m, c, 0n), t,
    Equal.trans(Maybe<&2, Bk.Term>, SS.V.tm(nim, x, meta, m, c, 0n), SS.V.tm(1n, x, meta, m, c, 0n), Some{t}, him, htm1))
  +hat = K.bool.and_i(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x),
    K.bool.and_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(nim, x, meta, m, c, 0n), t), hstat, hvis), hwi)
  +htz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} = (%Equal.sym(U32, Hp.Tg(m, c), 19, etg) : {U32.is_zero(_) == False{} : Bool}; {==})
  +hmk : {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32} = (%Equal.sym(U32, Hp.Tg(m, c), 19, etg) : {Hs.Tbl.mask(_) == 0 : U32}; {==})
  ops3.leaf_root(x, meta, nregs, st, L, c, t, hfix, hat, hnx, him, htz, hmk)

# a static branch of se.op.expr_fold: the image cell c reads as v == e
def ops3.fold.static(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +c: U32, +e: Bk.Term, +env: List<&2, Bk.Term>, +v: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State,
  +L: List<&2, U32>, +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, ctx, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(Cg.Cg.ctx.arity(ctx), nr, dst, es, os) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  +et: {v == e : Bk.Term},
  +hcv: {Cg.Cg.is_closed_val(v) == True{} : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), v, False{}) == True{} : Bool},
  +hroot: {Hp.V.img(x, Lg.St.cells(st), c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.set(dst, Mc.M.c(c)), st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)):
  +M = Lg.St.cells(st)
  +himg = K.bool.and_i(Hp.V.img(x, M, c) && SS.V.held.at(x, meta, st, c, 0n, v) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), M, c), x, st, L), El.Eval.vals(Hp.Cx.ds(x), v, False{}), hroot, hvt)
  SE.se.op.static_root(x, meta, extra, nregs, ctx, nr, dst, c, El.Term.subst(e, env, 0n), v, loop_in, st, L, es, os,
    p_args, rs_caller, sp, fs, bd, hpre, hdst, himg, ops3.steps_cv(Hp.Cx.ds(x), e, env, v, bd, tb, et, hcv), hmem)

# se.op.expr_fold, by the kind of the folded literal
def ops3.fold.cases(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +k0: List<&2, Word(8n)>, +k1: U32, +k2: U32, +ar: Nat, +qm: U32, +k5: Mc.Img.Trie, +k6: Mc.Img.Trie, +k7: Mc.Img.Trie,
  +k8: Mc.Img.Trie, +k9: Mc.Img.Trie, +k10: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +e: Bk.Term, +env: List<&2, Bk.Term>, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  fr: IP.st.FoldRes<e, Cr.Cir.Cell{f0, f1, f2, f3}>,
  +hz: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar))) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, []) == True{} : Bool},
  +hne: {Nat.is_eq(dst, ar) == False{} : Bool},
  +hdl: {Nat.is_lt(dst, Lg.St.nregs(st)) == True{} : Bool},
  +hfix: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
      Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
          Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
          Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)):
  match fr:
    case IP.st.FoldRes.u32{+v, +ecell, +et}:
      +e0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1876, 0, v, 0}, ecell)
      +e2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1876, 0, v, 0}, ecell)
      +e3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1876, 0, v, 0}, ecell)
      %Equal.sym(U32, f0, 1876, e0) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1877) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(_, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f2, v, e2) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1877) && U32.is_eq(_, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1875) && U32.is_eq(_, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1875) && U32.is_eq(_, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1876, 1024)), Mc.M.c(_), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f3, 0, e3) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1877) && U32.is_eq(v, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1875) && U32.is_eq(v, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1876, 1875) && U32.is_eq(v, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), _))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1876, 1024)), Mc.M.c(v), Mc.M.c(_))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      ops3.fold.mk(x, meta, extra, nregs, k0, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, e, env, 852, v, 0, Hp.V.u32(v), tb, et, ops3.cv_u32(v), hmk, hroom, hz, hh, hne, mp, rm, hic, hdl,
        {==}, {==}, {==}, IP.st.vu32.vals(Hp.Cx.ds(x), v),
        +a => +b => +c => ops3.node_u32(x, R.Make.st(st, 0n, Cr.Cir.Cell{852, 1, v, 0}), R.Alloc.cell(st), v, a, b, c))
    case IP.st.FoldRes.nat{+n, +ecell, +et}:
      +e0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1877, 0, n, 0}, ecell)
      +e2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1877, 0, n, 0}, ecell)
      +e3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1877, 0, n, 0}, ecell)
      %Equal.sym(U32, f0, 1877, e0) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1877) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(_, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f2, n, e2) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1877) && U32.is_eq(_, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(_, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(_, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1877, 1024)), Mc.M.c(_), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f3, 0, e3) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1877) && U32.is_eq(n, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), _))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1877, 1024)), Mc.M.c(n), Mc.M.c(_))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      K.bool.case(U32.is_eq(n, 0),
        @tb2: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd) -> @hmk2: SE.MakeSS(extra) -> @hroom2: SE.BdRoom(x, 1n, L, bd) ->
          SS.Exec(x, bd, R.Funcs(extra),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1877) && U32.is_eq(n, 0),
              Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 0),
                Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 8),
                  Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), 0))),
                  Mc.M.make(dst, Mc.M.c(U32.sub(1877, 1024)), Mc.M.c(n), Mc.M.c(0))))),
            st,
            st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
              st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)),
        +hn0 => tb2 => hmk2 => hroom2 => (
          +en = SE.se.u32_eq_ok(n, 0, hn0)
          +et0 : {Hp.V.nat(0n) == e : Bk.Term} = (%en : {Hp.V.nat(U32.to_nat(_)) == e : Bk.Term}; et)
          %Equal.sym(Bool, U32.is_eq(n, 0), True{}, hn0) :
            SS.Exec(x, bd, R.Funcs(extra),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1877) && _,
                Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 0),
                  Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 8),
                    Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), 0))),
                    Mc.M.make(dst, Mc.M.c(U32.sub(1877, 1024)), Mc.M.c(n), Mc.M.c(0))))),
              st,
              st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
          ops3.fold.static(x, meta, extra, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, dst, Mc.I.zero(), e, env, Hp.V.nat(0n), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
            hpre, hdst, tb2, hmem, et0, {==}, {==},
            ops3.img.root(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, Mc.I.zero(), Hp.V.nat(0n), hh,
              ops3.fx21(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), ops3.imgok_fixed(x, meta, Lg.St.cells(st), ops3.fix_imgok(x, meta, nregs, st, hfix))), {==}))),
        +hn1 => tb2 => hmk2 => hroom2 => (
          %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hn1) :
            SS.Exec(x, bd, R.Funcs(extra),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1877) && _,
                Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 0),
                  Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1877, 1875) && U32.is_eq(n, 8),
                    Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), 0))),
                    Mc.M.make(dst, Mc.M.c(U32.sub(1877, 1024)), Mc.M.c(n), Mc.M.c(0))))),
              st,
              st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
          ops3.fold.mk(x, meta, extra, nregs, k0, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, e, env, 853, n, 0, Hp.V.nat(U32.to_nat(n)), tb2, et, ops3.cv_nat(U32.to_nat(n)), hmk2, hroom2,
            hz, hh, hne, mp, rm, hic, hdl, {==}, {==}, {==}, IP.st.vnat.vals(Hp.Cx.ds(x), U32.to_nat(n)),
            +a => +b => +c => ops3.node_nat(x, R.Make.st(st, 0n, Cr.Cir.Cell{853, 1, n, 0}), R.Alloc.cell(st), n, a, b, c))))(tb, hmk, hroom)
    case IP.st.FoldRes.word{+w, +v, +ecell, +hok, +et}:
      +e0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1875, 0, w, v}, ecell)
      +e2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1875, 0, w, v}, ecell)
      +e3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cell{f0, f1, f2, f3}, Cr.Cir.Cell{1875, 0, w, v}, ecell)
      %Equal.sym(U32, f0, 1875, e0) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1877) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(_, 1875) && U32.is_eq(f2, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(_, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f2, w, e2) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(_, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(_, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(_, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(_), Mc.M.c(f3))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      %Equal.sym(U32, f3, v, e3) : SS.Exec(x, bd, R.Funcs(extra),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 0),
            Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 8),
              Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), _))),
              Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(_))))),
        st,
        st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
          st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
      K.bool.case(U32.is_eq(w, 0),
        @tb2: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd) -> @hmk2: SE.MakeSS(extra) -> @hroom2: SE.BdRoom(x, 1n, L, bd) ->
          SS.Exec(x, bd, R.Funcs(extra),
            Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
              Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 0),
                Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 8),
                  Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                  Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
            st,
            st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
              st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)),
        +hw0 => tb2 => hmk2 => hroom2 => (
          +ew = SE.se.u32_eq_ok(w, 0, hw0)
          +et0 : {Pg.Program.word(0n, WNil{}) == e : Bk.Term} = (%ew : {Hp.V.word(U32.to_nat(_), v) == e : Bk.Term}; et)
          %Equal.sym(Bool, U32.is_eq(w, 0), True{}, hw0) :
            SS.Exec(x, bd, R.Funcs(extra),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
                Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && _,
                  Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 8),
                    Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                    Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
              st,
              st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
          ops3.fold.static(x, meta, extra, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, dst, Mc.I.wnil(), e, env, Pg.Program.word(0n, WNil{}), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
            hpre, hdst, tb2, hmem, et0, {==}, {==},
            ops3.img.root(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), hh,
              ops3.fx20(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(st), ops3.imgok_fixed(x, meta, Lg.St.cells(st), ops3.fix_imgok(x, meta, nregs, st, hfix))), {==}))),
        +hw1 => tb2 => hmk2 => hroom2 => (
          %Equal.sym(Bool, U32.is_eq(w, 0), False{}, hw1) :
            SS.Exec(x, bd, R.Funcs(extra),
              Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
                Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && _,
                  Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 8),
                    Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                    Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
              st,
              st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
          K.bool.case(U32.is_eq(w, 8),
            @tb2: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd) -> @hmk2: SE.MakeSS(extra) -> @hroom2: SE.BdRoom(x, 1n, L, bd) ->
          SS.Exec(x, bd, R.Funcs(extra),
                Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
                  Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                  Bool.pick(Cr.Cir.Stmt, False{},
                    Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                    Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && U32.is_eq(w, 8),
                      Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                      Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
                st,
                st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                  st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)),
            +hw8 => tb3 => hmk3 => hroom3 => (
              +ew = SE.se.u32_eq_ok(w, 8, hw8)
              +et8 : {Hp.V.word(8n, v) == e : Bk.Term} = (%ew : {Hp.V.word(U32.to_nat(_), v) == e : Bk.Term}; et)
              +hok8 : {Hp.V.word.ok(8, v) == True{} : Bool} = (%ew : {Hp.V.word.ok(_, v) == True{} : Bool}; hok)
              %Equal.sym(Bool, U32.is_eq(w, 8), True{}, hw8) :
                SS.Exec(x, bd, R.Funcs(extra),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
                    Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                    Bool.pick(Cr.Cir.Stmt, False{},
                      Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                      Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && _,
                        Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                        Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
                  st,
                  st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                    st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
              ops3.fold.static(x, meta, extra, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, dst, U32.add(Mc.I.cache(), v), e, env, Hp.V.word(8n, v), loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
                hpre, hdst, tb3, hmem, et8, ops3.cv_word(8n, v), IP.st.vword.vals(Hp.Cx.ds(x), 8n, v),
                ops3.cache_root(x, meta, nregs, st, L, v, hfix, hok8))),
            +hw9 => tb3 => hmk3 => hroom3 => (
              %Equal.sym(Bool, U32.is_eq(w, 8), False{}, hw9) :
                SS.Exec(x, bd, R.Funcs(extra),
                  Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1877) && U32.is_eq(w, 0),
                    Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
                    Bool.pick(Cr.Cir.Stmt, False{},
                      Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
                      Bool.pick(Cr.Cir.Stmt, U32.is_eq(1875, 1875) && _,
                        Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), v))),
                        Mc.M.make(dst, Mc.M.c(U32.sub(1875, 1024)), Mc.M.c(w), Mc.M.c(v))))),
                  st,
                  st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
                    st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2))
              ops3.fold.mk(x, meta, extra, nregs, k0, ar, nr, dst, loop_in, st, L, os, p_args, rs_caller, sp, fs, bd, e, env, 851, w, v, Hp.V.word(U32.to_nat(w), v), tb3, et, ops3.cv_word(U32.to_nat(w), v), hmk3, hroom3,
                hz, hh, hne, mp, rm, hic, hdl, {==}, {==}, {==}, IP.st.vword.vals(Hp.Cx.ds(x), U32.to_nat(w), v),
                +a => +b => +c => ops3.node_word(x, R.Make.st(st, 0n, Cr.Cir.Cell{851, 1, w, v}), R.Alloc.cell(st), w, v, hok, a, b, c))))(tb2, hmk2, hroom2)))(tb, hmk, hroom)

def ops3.fold.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +k0: List<&2, Word(8n)>, +k1: U32, +k2: U32, +ar: Nat, +qm: U32, +k5: Mc.Img.Trie, +k6: Mc.Img.Trie, +k7: Mc.Img.Trie,
  +k8: Mc.Img.Trie, +k9: Mc.Img.Trie, +k10: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +e: Bk.Term, +env: List<&2, Bk.Term>, +f0: U32, +f1: U32, +f2: U32, +f3: U32,
  +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +es: List<&2, SS.EnvItem>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +hpre: {SE.ExprPre(x, meta, nregs, Cg.Cg.Ctx{k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10}, nr, loop_in, st, L, es, os, p_args, rs_caller, sp, fs) == True{} : Bool},
  +hdst: {SE.DstFresh(ar, nr, dst, es, os) == True{} : Bool},
  tb: SS.TermBound(Hp.Cx.ds(x), El.Term.subst(e, env, 0n), bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hmk: SE.MakeSS(extra), hroom: SE.BdRoom(x, 1n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  fr: IP.st.FoldRes<e, Cr.Cir.Cell{f0, f1, f2, f3}>) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
      Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
          Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
          Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
    st,
    st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)):
  SE.se.pre.k(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs,
    hpre, hdst,
    SS.Exec(x, bd, R.Funcs(extra),
      Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1877) && U32.is_eq(f2, 0),
        Mc.M.set(dst, Mc.M.c(Mc.I.zero())),
        Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 0),
          Mc.M.set(dst, Mc.M.c(Mc.I.wnil())),
          Bool.pick(Cr.Cir.Stmt, U32.is_eq(f0, 1875) && U32.is_eq(f2, 8),
            Mc.M.set(dst, Mc.M.c(U32.add(Mc.I.cache(), f3))),
            Mc.M.make(dst, Mc.M.c(U32.sub(f0, 1024)), Mc.M.c(f2), Mc.M.c(f3))))),
      st,
      st2 => SS.NonTailPost(x, meta, nregs, k0, ar, nr, dst, False{}, loop_in,
        st, os, p_args, rs_caller, sp, fs, El.Term.subst(e, env, 0n), bd, st2)),
    +hz => +hh => +hne => ops3.fold.cases(x, meta, extra, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, e, env,
      f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpre, hdst, tb, hmem, hmk, hroom, mp, rm, hic, fr,
      hz, hh, hne,
      SE.se.rfl.dst_lt(x, meta, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, hpre, hdst),
      SE.se.mk.room(x, meta, nregs, st, L, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)), sp, fs, hh)))

def SE.se.op.expr_fold(x, meta, extra, nregs, ctx, nr, dst, e, env_ts, f0, f1, f2, f3, loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd,
  hpre, hdst, hfold, tb, hmem, hmk, hroom, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+k0, +k1, +k2, +ar, +qm, +k5, +k6, +k7, +k8, +k9, +k10}:
      ops3.fold.go(x, meta, extra, nregs, k0, k1, k2, ar, qm, k5, k6, k7, k8, k9, k10, nr, dst, e, env_ts, f0, f1, f2, f3,
        loop_in, st, L, es, os, p_args, rs_caller, sp, fs, bd, hpre, hdst, tb, hmem, hmk, hroom, mp, rm, hic,
        IP.st.fold.ok(e, Cr.Cir.Cell{f0, f1, f2, f3}, hfold))

# Section 6: the bail of an inline prim (dec the args, then Cg.bail), read as NonTailPost

def ops3.root_ss() -> STB.stb.RootSS():
  x => meta => nregs => st => L => rs => sp => fs => c => k => +hh => +hat =>
    ops3.img.root(x, meta, nregs, st, L, rs, sp, fs, c, Bk.Term.Ref{k}, hh, hat, {==})

def ops3.bdroom_mono(+x: Hp.Cx, +n: Nat, +L: List<&2, U32>, +L2: List<&2, U32>, bd: SS.Bound,
  hr: SE.BdRoom(x, n, L, bd),
  +hle: {Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)) == True{} : Bool}) -> SE.BdRoom(x, n, L2, bd):
  match bd:
    case SS.Bound.any{}:
      Unit{}
    case SS.Bound.fin{_, _, +cap}:
      SE.se.nat_le_trans(Nat.add(n, List.length(&2, U32, L2)), Nat.add(n, List.length(&2, U32, L)), cap,
        SE.se.nat_le_add_both(n, n, List.length(&2, U32, L2), List.length(&2, U32, L), SE.se.nat_le_refl(n), hle), hr)

# one dec of a root at the head, keeping the room
def ops3.dec1.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +s1: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +n: Nat,
  +hsa0: {SS.SameFixed(st0, st) && I.ImgOK.agree(x, Lg.St.cells(st0), Lg.St.cells(st)) == True{} : Bool},
  +hmem0: {SS.MemOk(x, st0, st, L, bd) == True{} : Bool},
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  hroom: SE.BdRoom(x, n, L, bd),
  q1: SE.se.DecPost(x, meta, nregs, st, L, rs, sp, fs, s1),
  -G: Type,
  k: @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s1, L2, bd) -> @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} ->
    @hroom2:SE.BdRoom(x, n, L2, bd) -> G) -> G:
  (+L2, (+hdb, +hregs1)) = q1
  +hshr = SE.se.decb.shrunk(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  +hle = K.bool.and_r(R.Live.sub(L2, L), Nat.is_le(List.length(&2, U32, L2), List.length(&2, U32, L)), hshr)
  hroom2 = ops3.bdroom_mono(x, n, L, L2, bd, hroom, hle)
  +hcg = SE.se.decb.cgh(x, meta, nregs, st, s1, L, L2, rs, sp, fs, hdb)
  hacc2 = SE.se.dec_acc.step(x, meta, nregs, st0, st, s1, L, L2, rs, sp, fs, bd, (hsa0, hmem0), hdb)
  +hreg2 = Equal.trans(List<&2, U32>, Lg.St.regs(s1), Lg.St.regs(st), Lg.St.regs(st0), hregs1, hreg)
  k(L2, hcg, hacc2, hreg2, hroom2)

def ops3.dec1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +st0: Cr.Cir.State, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound, +n: Nat, +r: Nat, +t: Bk.Term,
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st0, r), 0n, t}, rs}, sp, fs, []) == True{} : Bool},
  hacc: SE.se.DecAcc(x, meta, st0, st, L, bd),
  +hreg: {Lg.St.regs(st) == Lg.St.regs(st0) : List<&2, U32>},
  +hlt: {Nat.is_lt(r, Lg.St.nregs(st0)) == True{} : Bool},
  hroom: SE.BdRoom(x, n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm0: VM.RefMetaOk(x, meta, Lg.St.cells(st0)),
  +hic0: {Hp.ImgOK.cg(x, Lg.St.cells(st0)) == True{} : Bool},
  -kit: STB.stb.Kit<extra>,
  -Q: Cr.Cir.State -> Type,
  k: @+s1:Cr.Cir.State -> @+L2:List<&2, U32> -> @+hcg:{SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, []) == True{} : Bool} ->
    @hacc2:SE.se.DecAcc(x, meta, st0, s1, L2, bd) -> @+hreg2:{Lg.St.regs(s1) == Lg.St.regs(st0) : List<&2, U32>} ->
    @hroom2:SE.BdRoom(x, n, L2, bd) -> Q(s1)) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.dec(r), st, Q):
  (+hsa0, +hmem0) = hacc
  +hr = SE.se.da.reg(st, st0, r, hreg, hlt)
  SE.se.dec.exec(x, meta, extra, nregs, st, L, rs, sp, fs, r, Lg.St.reg(st0, r), 0n, t, bd, hh, hr, mp,
    SE.se.g.rm(x, meta, st0, st, rm0, hsa0), SE.se.g.ic(x, meta, st0, st, rm0, hic0, hsa0), STB.stb.kdec(extra, kit), Q,
    +s1 => q1 => ops3.dec1.k(x, meta, extra, nregs, st0, st, s1, L, rs, sp, fs, bd, n, hsa0, hmem0, hreg, hroom, q1, Q(s1),
      +L2 => +hcg => hacc2 => +hreg2 => hroom2 => k(s1, L2, hcg, hacc2, hreg2, hroom2)))

# code 2 (loop_in): Cg.bail rebuilds CallTerm(sk, p_args) (loopq's Q2 loop register)
def ops3.bail_post.code2.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  +L2: List<&2, U32>, +u: Bk.Term,
  hab: {U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
      SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, []) &&
      SS.MemOk(x, s, st2, L2, bd) == True{} : Bool} & {loop_in && C.Term.is_eq(u, SS.CallTerm(sk, p_args)) == True{} : Bool}) ->
  SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  (+ha, +hb) = hab
  +cz = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
  +ct = SS.CallTerm(sk, p_args)
  +cgu = SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [])
  +cgt = SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, ct}, rs_caller}, sp, fs, [])
  +mm = SS.MemOk(x, s, st2, L2, bd)
  +p1 = K.bool.and_l(cz && cgu, mm, ha)
  +hmm = K.bool.and_r(cz && cgu, mm, ha)
  +hcz = K.bool.and_l(cz, cgu, p1)
  +hcg = K.bool.and_r(cz, cgu, p1)
  +hli = K.bool.and_l(loop_in, C.Term.is_eq(u, ct), hb)
  +heq = C.term.is_eq_ok(u, ct, K.bool.and_r(loop_in, C.Term.is_eq(u, ct), hb))
  +hcg2 : {cgt == True{} : Bool} =
    (%heq : {SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, _}, rs_caller}, sp, fs, []) == True{} : Bool}; hcg)
  +hm2 = SE.se.op.mem_ok_trans(x, st, s, st2, L1, L2, bd, hm1, hmm)
  res : SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2) =
    (L2, K.bool.and_i(True{} && loop_in && cz && cgt, SS.MemOk(x, st, st2, L2, bd),
      K.bool.and_i(True{} && loop_in && cz, cgt, K.bool.and_i(True{} && loop_in, cz, K.bool.and_i(True{}, loop_in, {==}, hli), hcz), hcg2), hm2))
  res

def ops3.bail_post.code2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  h: STB.stb.Post.of(2n, x, meta, nregs, sk, ar, qm, loop_in, s, p_args, rs_caller, sp, fs, bd, st2)) ->
  SS.NonTailPost.of(2n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  (+L2, p1) = h
  (+u, p2) = p1
  (+hb, +hl) = p2
  +CT = SS.CallTerm(sk, p_args)
  +cz = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
  +cgu = SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, u}, rs_caller}, sp, fs, [])
  +mm = SS.MemOk(x, s, st2, L2, bd)
  +p3 = K.bool.and_l(cz && cgu, mm, hb)
  +hmm = K.bool.and_r(cz && cgu, mm, hb)
  +hcz = K.bool.and_l(cz, cgu, p3)
  +hcg = K.bool.and_r(cz, cgu, p3)
  +hli = K.bool.and_l(loop_in, C.Term.is_eq(u, CT), hl)
  +heq = K.bool.and_r(loop_in, C.Term.is_eq(u, CT), hl)
  +eu : {u == CT : Bk.Term} = C.term.is_eq_ok(u, CT, heq)
  +cg2 = SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, CT}, rs_caller}, sp, fs, [])
  +hcg2 : {cg2 == True{} : Bool} =
    (%eu : {SS.CgH(x, meta, nregs, st2, L2, Con{Hp.Rt{Lg.St.reg(st2, Cg.Cg.r.res(ar)), 0n, _}, rs_caller}, sp, fs, []) == True{} : Bool}; hcg)
  +hm2 = SE.se.op.mem_ok_trans(x, st, s, st2, L1, L2, bd, hm1, hmm)
  (L2, K.bool.and_i(True{} && loop_in && cz && cg2, SS.MemOk(x, st, st2, L2, bd),
    K.bool.and_i(True{} && loop_in && cz, cg2, K.bool.and_i(True{} && loop_in, cz, K.bool.and_i(True{}, loop_in, {==}, hli), hcz), hcg2), hm2))

def ops3.sig_elim(-A: Type, -B: A -> Type, -G: Type, p: &a:A -> B(a), k: @a:A -> B(a) -> G) -> G:
  (a, b) = p
  k(a, b)

def ops3.bail_post.code4.k(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  +L2: List<&2, U32>,
  +hb: {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
    SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller), sp, fs, []) &&
    SS.MemOk(x, s, st2, L2, bd) == True{} : Bool}) ->
  SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  +cz = U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar)))
  +nl = Bool.not(loop_in)
  +cgs = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller), sp, fs, [])
  +mm = SS.MemOk(x, s, st2, L2, bd)
  +p1 = K.bool.and_l(nl && cz && cgs, mm, hb)
  +hmm = K.bool.and_r(nl && cz && cgs, mm, hb)
  +p2 = K.bool.and_l(nl && cz, cgs, p1)
  +hcg = K.bool.and_r(nl && cz, cgs, p1)
  +hnl = K.bool.and_l(nl, cz, p2)
  +hcz = K.bool.and_r(nl, cz, p2)
  +ep = hpr
  +hcg2 : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, []) == True{} : Bool} =
    (%ep : {SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, _, rs_caller), sp, fs, []) == True{} : Bool}; hcg)
  +hm2 = SE.se.op.mem_ok_trans(x, st, s, st2, L1, L2, bd, hm1, hmm)
  +cg2 = SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller), sp, fs, [])
  res : SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2) =
    (L2, K.bool.and_i(True{} && nl && cz && cg2, SS.MemOk(x, st, st2, L2, bd),
      K.bool.and_i(True{} && nl && cz, cg2, K.bool.and_i(True{} && nl, cz, K.bool.and_i(True{}, nl, {==}, hnl), hcz), hcg2), hm2))
  res

def ops3.bail_post.code4(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  h: STB.stb.Post.of(4n, x, meta, nregs, sk, ar, qm, loop_in, s, p_args, rs_caller, sp, fs, bd, st2)) ->
  SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  ops3.sig_elim(List<&2, U32>,
    L2 => {Bool.not(loop_in) && U32.is_zero(Lg.St.reg(st2, Cg.Cg.r.cont(ar))) &&
      SS.CgH(x, meta, nregs, st2, L2, List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller), sp, fs, []) &&
      SS.MemOk(x, s, st2, L2, bd) == True{} : Bool},
    SS.NonTailPost.of(4n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2),
    h, +L2 => +hb => ops3.bail_post.code4.k(x, meta, nregs, sk, ar, qm, nr, dst, loop_in, st, s, L1, os, p_args, rs_caller,
      sp, fs, target, bd, st2, hpr, hm1, L2, hb))

# stb.Post from the state s after the decs, read as NonTailPost from st
def ops3.bail_post.of(code_n: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  h: STB.stb.Post.of(code_n, x, meta, nregs, sk, ar, qm, loop_in, s, p_args, rs_caller, sp, fs, bd, st2)) ->
  SS.NonTailPost.of(code_n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  match code_n:
    case 0n:
      Empty.absurd(SS.NonTailPost.of(0n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), h)
    case 1n:
      Empty.absurd(SS.NonTailPost.of(1n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), h)
    case 2n:
      ops3.bail_post.code2(x, meta, nregs, sk, ar, qm, nr, dst, loop_in, st, s, L1, os, p_args, rs_caller, sp, fs, target, bd, st2,
        hpr, hm1, h)
    case 3n:
      Empty.absurd(SS.NonTailPost.of(3n, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), h)
    case 4n:
      ops3.bail_post.code4(x, meta, nregs, sk, ar, qm, nr, dst, loop_in, st, s, L1, os, p_args, rs_caller, sp, fs, target, bd, st2,
        hpr, hm1, h)
    case 5n+c:
      Empty.absurd(SS.NonTailPost.of(5n+c, x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2), h)

def ops3.bail_post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +sk: List<&2, Word(8n)>, +ar: Nat, +qm: U32,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound, +st2: Cr.Cir.State,
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hsa: {SS.SameFixed(st, s) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)) == True{} : Bool},
  +hm1: {SS.MemOk(x, st, s, L1, bd) == True{} : Bool},
  h: STB.stb.Post(x, meta, nregs, sk, ar, qm, loop_in, s, p_args, rs_caller, sp, fs, bd, st2)) ->
  SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2):
  (+hf, ho) = h
  +sf1 = K.bool.and_l(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +ag1 = K.bool.and_r(SS.SameFixed(st, s), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s)), hsa)
  +sf2 = K.bool.and_l(SS.SameFixed(s, st2), I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(st2)), hf)
  +ag2 = K.bool.and_r(SS.SameFixed(s, st2), I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(st2)), hf)
  (K.bool.and_i(SS.SameFixed(st, st2), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)),
    SE.se.same_fixed.trans(st, s, st2, sf1, sf2),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s), Lg.St.cells(st2), ag1, ag2)),
   ops3.bail_post.of(U32.to_nat(Lg.St.reg(st2, Cg.Cg.r.st(ar))), x, meta, nregs, sk, ar, qm, nr, dst, loop_in, st, s, L1,
     os, p_args, rs_caller, sp, fs, target, bd, st2, hpr, hm1, ho))

def ops3.ctx_rc(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +m: Cr.Cir.Cells, ctx: Cg.Cg.Ctx,
  h: SS.CtxOk(x, meta, extra, m, ctx)) -> SS.RefCellsOk(x, meta, m, Cg.Cg.ctx.ref_cells(ctx)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +s2, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (_, p1) = h
      (_, p2) = p1
      (_, p3) = p2
      (_, p4) = p3
      (_, p5) = p4
      (_, p6) = p5
      (r, _) = p6
      r

# Cg.bail then nop, from the state s after the decs (DecAcc from st), read as NonTailPost from st
def ops3.bail.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +loop_in: Bool, +st: Cr.Cir.State, +s: Cr.Cir.State, +L1: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  hacc: SE.se.DecAcc(x, meta, st, s, L1, bd),
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hor: {SS.OwnItems.rts(s, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr: {SS.ParamRts.go(s, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp: {Lg.St.reg(s, Cg.Cg.r.loop(ar)) == Lg.St.reg(st, Cg.Cg.r.loop(ar)) : U32},
  +hh: {SS.CgH(x, meta, nregs, s, L1,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}),
  -kit: STB.stb.Kit<extra>,
  hroom: SE.BdRoom(x, ar, L1, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Cr.Cir.Stmt.seq{Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, SS.OwnItems.regs(os)), Mc.M.do([])}, s,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  (+hsa, +hm1) = hacc
  +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  +F = R.Funcs(extra)
  +sb : Cr.Cir.Stmt = Cg.Cg.bail(c0, SS.OwnItems.regs(os))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +eo = Equal.sym(List<&2, Hp.Rt>, SS.OwnItems.rts(s, os), SS.OwnItems.rts(st, os), hor)
  +ep = Equal.sym(List<&2, Hp.Rt>, SS.ParamRts.go(s, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), hpr)
  +hh1 : {SS.CgH(x, meta, nregs, s, L1,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool} =
    (%ep : {SS.CgH(x, meta, nregs, s, L1,
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, _, rs_caller)), sp, fs, []) == True{} : Bool}; hh)
  +hh2 : {SS.CgH(x, meta, nregs, s, L1,
    List.append(&2, Hp.Rt, SS.OwnItems.rts(s, os), List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller)),
    sp, fs, []) == True{} : Bool} =
    (%eo : {SS.CgH(x, meta, nregs, s, L1,
      List.append(&2, Hp.Rt, _, List.append(&2, Hp.Rt, SS.ParamRts(s, p_args), rs_caller)), sp, fs, []) == True{} : Bool}; hh1)
  +er = Equal.sym(U32, Lg.St.reg(s, Cg.Cg.r.loop(ar)), Lg.St.reg(st, Cg.Cg.r.loop(ar)),
    hlp)
  +hloop2 : {SS.LoopOk(loop_in, Lg.St.reg(s, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool} =
    (%er : {SS.LoopOk(loop_in, _, p_args) == True{} : Bool}; hloop)
  +hag = SE.se.g.agree(x, st, s, hsa)
  hctx2 = SE.se.op.ctx_ok_frame(x, meta, extra, Lg.St.cells(st), Lg.St.cells(s), c0,
    SE.se.hic.im307(x, meta, Lg.St.cells(st), rm), hag, hctx)
  hrc = ops3.ctx_rc(x, meta, extra, Lg.St.cells(s), c0, hctx2)
  ex = STB.stb.bail(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg,
    nregs, SS.OwnItems.regs(os), loop_in, s, L1, os, p_args, rs_caller, sp, fs, bd,
    {==}, har, SE.se.nat_le_refl(nregs), hloop2, hlr, hpo, hos, hh2, SE.se.mem_ok_self(x, st, s, L1, bd, hm1),
    mp, SE.se.g.rm(x, meta, st, s, rm, hsa), SE.se.g.ic(x, meta, st, s, rm, hic, hsa), hrc, hroom, kit, ops3.root_ss())
  ex2 = SE.se.exec.wk(x, bd, F, sb, s,
    st2 => STB.stb.Post(x, meta, nregs, sk, ar, qm, loop_in, s, p_args, rs_caller, sp, fs, bd, st2),
    st2 => SS.Exec(x, bd, F, Mc.M.do([]), st2, Qn),
    +st2 => h => SE.se.exec.nop(x, bd, F, st2, Qn,
      ops3.bail_post(x, meta, nregs, sk, ar, qm, nr, dst, loop_in, st, s, L1, os, p_args, rs_caller, sp, fs, target, bd, st2,
        hpr, hsa, hm1, h)),
    ex)
  SE.se.exec.seq(x, bd, F, sb, Mc.M.do([]), s, Qn, ex2)

# the bail path of emit_prim1: Mc.M.do([dec(r0), Cg.bail(ctx, owned)]), from the law's premises
def ops3.pbail1.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}),
  -kit: STB.stb.Kit<extra>,
  hroom: SE.BdRoom(x, ar, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, SS.OwnItems.regs(os))]), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  +F = R.Funcs(extra)
  +RR : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, RR}, sp, fs, hh)
  +hlt = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(st), hr0, hn)
  ex = ops3.dec1(x, meta, extra, nregs, st, st, L, RR, sp, fs, bd, ar, r0, v0, hh,
    SE.se.dec_acc.refl(x, meta, st, L, bd, hmem), {==}, hlt, hroom, mp, rm, hic, kit,
    s1 => SS.Exec(x, bd, F, Mc.M.do([Cg.Cg.bail(c0, SS.OwnItems.regs(os))]), s1, Qn),
    +s1 => +L2 => +hcg => hacc2 => +hreg2 => hroom2 =>
      ops3.bail.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, loop_in,
        st, s1, L2, os, p_args, rs_caller, sp, fs, target, bd, hacc2, hloop, hlr, hpo, hos, har, SE.se.own_rts.regs_eq(os, st, s1, hreg2), SE.se.prts.regs_eq(p_args, 0n, st, s1, hreg2),
        SE.se.rv.reg_of_regs(s1, st, Cg.Cg.r.loop(ar), hreg2), hcg, hctx, kit,
        hroom2, mp, rm, hic))
  SE.se.exec.seq(x, bd, F, Mc.M.dec(r0), Mc.M.do([Cg.Cg.bail(c0, SS.OwnItems.regs(os))]), st, Qn, ex)

# the bail path of emit_prim2: Mc.M.do([dec(r0), dec(r1), Cg.bail(ctx, owned)])
def ops3.pbail2.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}),
  -kit: STB.stb.Kit<extra>,
  hroom: SE.BdRoom(x, ar, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, SS.OwnItems.regs(os))]), st,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  +F = R.Funcs(extra)
  +RR : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +R1 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1}, RR}
  +sb : Cr.Cir.Stmt = Cg.Cg.bail(c0, SS.OwnItems.regs(os))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, R1}, sp, fs, hh)
  +hlt0 = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(st), hr0, hn)
  +hlt1 = SE.se.nat_lt_via(r1, nregs, Lg.St.nregs(st), hr1, hn)
  ex = ops3.dec1(x, meta, extra, nregs, st, st, L, R1, sp, fs, bd, ar, r0, v0, hh,
    SE.se.dec_acc.refl(x, meta, st, L, bd, hmem), {==}, hlt0, hroom, mp, rm, hic, kit,
    s1 => SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r1), sb]), s1, Qn),
    +s1 => +L2 => +hcg => hacc2 => +hreg2 => hroom2 =>
      SE.se.exec.seq(x, bd, F, Mc.M.dec(r1), Mc.M.do([sb]), s1, Qn,
        ops3.dec1(x, meta, extra, nregs, st, s1, L2, RR, sp, fs, bd, ar, r1, v1, hcg, hacc2, hreg2, hlt1, hroom2, mp, rm, hic, kit,
          s2 => SS.Exec(x, bd, F, Mc.M.do([sb]), s2, Qn),
          +s2 => +L3 => +hcg3 => hacc3 => +hreg3 => hroom3 =>
            ops3.bail.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, loop_in,
              st, s2, L3, os, p_args, rs_caller, sp, fs, target, bd, hacc3, hloop, hlr, hpo, hos, har, SE.se.own_rts.regs_eq(os, st, s2, hreg3), SE.se.prts.regs_eq(p_args, 0n, st, s2, hreg3),
        SE.se.rv.reg_of_regs(s2, st, Cg.Cg.r.loop(ar), hreg3), hcg3, hctx, kit,
              hroom3, mp, rm, hic))))
  SE.se.exec.seq(x, bd, F, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1), sb]), st, Qn, ex)

# the bail paths in the laws' own premises (ctx not yet split)
def ops3.pbail1(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a3 = SS.LoopRefOk(loop_in, c0)
      +g12 = K.bool.and_l(a1 && a2, a3, h0)
      +hlr = K.bool.and_r(a1 && a2, a3, h0)
      +hloop = K.bool.and_r(a1, a2, g12)
      +b1 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +b2 = SS.OwnedOk(ar, nregs, os)
      +b3 = Nat.is_le(Cg.Cg.r.first(ar), nregs)
      +g = K.bool.and_l(b1 && b2, b3, hpar)
      +har = K.bool.and_r(b1 && b2, b3, hpar)
      +hpo = K.bool.and_l(b1, b2, g)
      +hos = K.bool.and_r(b1, b2, g)
      kit : STB.stb.Kit<extra> = STB.stb.Kit{hdec, SMA.sma.make_app(extra)}
      ops3.pbail1.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, r0, v0, loop_in,
        st, L, os, p_args, rs_caller, sp, fs, target, bd, hloop, hlr, hpo, hos, har, hr0, hh, hmem, hctx, kit, hroom, mp, rm, hic)

def ops3.pbail2(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), st,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a3 = SS.LoopRefOk(loop_in, c0)
      +g12 = K.bool.and_l(a1 && a2, a3, h0)
      +hlr = K.bool.and_r(a1 && a2, a3, h0)
      +hloop = K.bool.and_r(a1, a2, g12)
      +b1 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +b2 = SS.OwnedOk(ar, nregs, os)
      +b3 = Nat.is_le(Cg.Cg.r.first(ar), nregs)
      +g = K.bool.and_l(b1 && b2, b3, hpar)
      +har = K.bool.and_r(b1 && b2, b3, hpar)
      +hpo = K.bool.and_l(b1, b2, g)
      +hos = K.bool.and_r(b1, b2, g)
      kit : STB.stb.Kit<extra> = STB.stb.Kit{hdec, SMA.sma.make_app(extra)}
      ops3.pbail2.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, r0, r1, v0, v1,
        loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, hloop, hlr, hpo, hos, har, hr0, hr1, hh, hmem, hctx, kit,
        hroom, mp, rm, hic)

# the bail paths from a state s0 after some scratch sets (DecAcc from st)
# DecAcc from st to s0, then from s0 to s1, is DecAcc from st to s1
def ops3.dacc_trans(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +s0: Cr.Cir.State, +s1: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +bd: SS.Bound,
  +hsa0: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm0: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  h12: SE.se.DecAcc(x, meta, s0, s1, L2, bd)) -> SE.se.DecAcc(x, meta, st, s1, L2, bd):
  (+hsa1, +hm1) = h12
  +f0 = K.bool.and_l(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hsa0)
  +a0 = K.bool.and_r(SS.SameFixed(st, s0), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)), hsa0)
  +f1 = K.bool.and_l(SS.SameFixed(s0, s1), I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(s1)), hsa1)
  +a1 = K.bool.and_r(SS.SameFixed(s0, s1), I.ImgOK.agree(x, Lg.St.cells(s0), Lg.St.cells(s1)), hsa1)
  (K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)),
    SE.se.same_fixed.trans(st, s0, s1, f0, f1),
    SE.se.op.img_agree_trans(x, Lg.St.cells(st), Lg.St.cells(s0), Lg.St.cells(s1), a0, a1)),
   SE.se.op.mem_ok_trans(x, st, s0, s1, L, L2, bd, hm0, hm1))


def ops3.pbail1.at.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +s0: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s0, L,
    Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hsa0: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm0: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  +hor0: {SS.OwnItems.rts(s0, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr0: {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp0: {Lg.St.reg(s0, Cg.Cg.r.loop(ar)) == Lg.St.reg(st, Cg.Cg.r.loop(ar)) : U32},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}),
  -kit: STB.stb.Kit<extra>,
  hroom: SE.BdRoom(x, ar, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, SS.OwnItems.regs(os))]), s0,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  +rm0 = SE.se.g.rm(x, meta, st, s0, rm, hsa0)
  +hic0 = SE.se.g.ic(x, meta, st, s0, rm, hic, hsa0)
  +F = R.Funcs(extra)
  +RR : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, s0, L, Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0}, RR}, sp, fs, hh)
  +hlt = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(s0), hr0, hn)
  ex = ops3.dec1(x, meta, extra, nregs, s0, s0, L, RR, sp, fs, bd, ar, r0, v0, hh,
    SE.se.dec_acc.refl(x, meta, s0, L, bd, SE.se.mem_ok_self(x, st, s0, L, bd, hm0)), {==}, hlt, hroom, mp, rm0, hic0, kit,
    s1 => SS.Exec(x, bd, F, Mc.M.do([Cg.Cg.bail(c0, SS.OwnItems.regs(os))]), s1, Qn),
    +s1 => +L2 => +hcg => hacc2 => +hreg2 => hroom2 =>
      ops3.bail.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, loop_in,
        st, s1, L2, os, p_args, rs_caller, sp, fs, target, bd, ops3.dacc_trans(x, meta, st, s0, s1, L, L2, bd, hsa0, hm0, hacc2), hloop, hlr, hpo, hos, har, Equal.trans(List<&2, Hp.Rt>, SS.OwnItems.rts(s1, os), SS.OwnItems.rts(s0, os), SS.OwnItems.rts(st, os), SE.se.own_rts.regs_eq(os, s0, s1, hreg2), hor0),
        Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s1, p_args, 0n), SS.ParamRts.go(s0, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), SE.se.prts.regs_eq(p_args, 0n, s0, s1, hreg2), hpr0),
        Equal.trans(U32, Lg.St.reg(s1, Cg.Cg.r.loop(ar)), Lg.St.reg(s0, Cg.Cg.r.loop(ar)), Lg.St.reg(st, Cg.Cg.r.loop(ar)), SE.se.rv.reg_of_regs(s1, s0, Cg.Cg.r.loop(ar), hreg2), hlp0), hcg, hctx, kit,
        hroom2, mp, rm, hic))
  SE.se.exec.seq(x, bd, F, Mc.M.dec(r0), Mc.M.do([Cg.Cg.bail(c0, SS.OwnItems.regs(os))]), s0, Qn, ex)

# the bail path of emit_prim2: Mc.M.do([dec(r0), dec(r1), Cg.bail(ctx, owned)])
def ops3.pbail1.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +s0: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s0, L,
    Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hsa0: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm0: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  +hor0: {SS.OwnItems.rts(s0, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr0: {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp0: {Lg.St.reg(s0, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) : U32},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), s0,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a3 = SS.LoopRefOk(loop_in, c0)
      +g12 = K.bool.and_l(a1 && a2, a3, h0)
      +hlr = K.bool.and_r(a1 && a2, a3, h0)
      +hloop = K.bool.and_r(a1, a2, g12)
      +b1 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +b2 = SS.OwnedOk(ar, nregs, os)
      +b3 = Nat.is_le(Cg.Cg.r.first(ar), nregs)
      +g = K.bool.and_l(b1 && b2, b3, hpar)
      +har = K.bool.and_r(b1 && b2, b3, hpar)
      +hpo = K.bool.and_l(b1, b2, g)
      +hos = K.bool.and_r(b1, b2, g)
      kit : STB.stb.Kit<extra> = STB.stb.Kit{hdec, SMA.sma.make_app(extra)}
      ops3.pbail1.at.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, r0, v0, loop_in,
        st, s0, L, os, p_args, rs_caller, sp, fs, target, bd, hloop, hlr, hpo, hos, har, hr0, hh, hsa0, hm0, hor0, hpr0, hlp0, hctx, kit, hroom, mp, rm, hic)

def ops3.pbail2.at.go(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat,
  +sk: List<&2, Word(8n)>, +sat: U32, +smeta: U32, +ar: Nat, +qm: U32,
  +ids: Mc.Img.Trie, +refs: Mc.Img.Trie, +rc: Mc.Img.Trie, +cmeta: Mc.Img.Trie, +consts: Mc.Img.Trie, +cg: Mc.Img.Trie,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +s0: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +hloop: {SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args) == True{} : Bool},
  +hlr: {SS.LoopRefOk(loop_in, Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}) == True{} : Bool},
  +hpo: {SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) == True{} : Bool},
  +hos: {SS.OwnedOk(ar, nregs, os) == True{} : Bool},
  +har: {Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s0, L,
    Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s0, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hsa0: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm0: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  +hor0: {SS.OwnItems.rts(s0, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr0: {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp0: {Lg.St.reg(s0, Cg.Cg.r.loop(ar)) == Lg.St.reg(st, Cg.Cg.r.loop(ar)) : U32},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}),
  -kit: STB.stb.Kit<extra>,
  hroom: SE.BdRoom(x, ar, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra),
    Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}, SS.OwnItems.regs(os))]), s0,
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
  +rm0 = SE.se.g.rm(x, meta, st, s0, rm, hsa0)
  +hic0 = SE.se.g.ic(x, meta, st, s0, rm, hic, hsa0)
  +F = R.Funcs(extra)
  +RR : List<&2, Hp.Rt> =
    List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +R1 : List<&2, Hp.Rt> = Con{Hp.Rt{Lg.St.reg(s0, r1), 0n, v1}, RR}
  +sb : Cr.Cir.Stmt = Cg.Cg.bail(c0, SS.OwnItems.regs(os))
  Qn : Cr.Cir.State -> Type =
    st2 => SS.NonTailPost(x, meta, nregs, sk, ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)
  +hn = SE.se.op.cgh_nregs(x, meta, nregs, s0, L, Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0}, R1}, sp, fs, hh)
  +hlt0 = SE.se.nat_lt_via(r0, nregs, Lg.St.nregs(s0), hr0, hn)
  +hlt1 = SE.se.nat_lt_via(r1, nregs, Lg.St.nregs(s0), hr1, hn)
  ex = ops3.dec1(x, meta, extra, nregs, s0, s0, L, R1, sp, fs, bd, ar, r0, v0, hh,
    SE.se.dec_acc.refl(x, meta, s0, L, bd, SE.se.mem_ok_self(x, st, s0, L, bd, hm0)), {==}, hlt0, hroom, mp, rm0, hic0, kit,
    s1 => SS.Exec(x, bd, F, Mc.M.do([Mc.M.dec(r1), sb]), s1, Qn),
    +s1 => +L2 => +hcg => hacc2 => +hreg2 => hroom2 =>
      SE.se.exec.seq(x, bd, F, Mc.M.dec(r1), Mc.M.do([sb]), s1, Qn,
        ops3.dec1(x, meta, extra, nregs, s0, s1, L2, RR, sp, fs, bd, ar, r1, v1, hcg, hacc2, hreg2, hlt1, hroom2, mp, rm0, hic0, kit,
          s2 => SS.Exec(x, bd, F, Mc.M.do([sb]), s2, Qn),
          +s2 => +L3 => +hcg3 => hacc3 => +hreg3 => hroom3 =>
            ops3.bail.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, loop_in,
              st, s2, L3, os, p_args, rs_caller, sp, fs, target, bd, ops3.dacc_trans(x, meta, st, s0, s2, L, L3, bd, hsa0, hm0, hacc3), hloop, hlr, hpo, hos, har, Equal.trans(List<&2, Hp.Rt>, SS.OwnItems.rts(s2, os), SS.OwnItems.rts(s0, os), SS.OwnItems.rts(st, os), SE.se.own_rts.regs_eq(os, s0, s2, hreg3), hor0),
        Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s2, p_args, 0n), SS.ParamRts.go(s0, p_args, 0n), SS.ParamRts.go(st, p_args, 0n), SE.se.prts.regs_eq(p_args, 0n, s0, s2, hreg3), hpr0),
        Equal.trans(U32, Lg.St.reg(s2, Cg.Cg.r.loop(ar)), Lg.St.reg(s0, Cg.Cg.r.loop(ar)), Lg.St.reg(st, Cg.Cg.r.loop(ar)), SE.se.rv.reg_of_regs(s2, s0, Cg.Cg.r.loop(ar), hreg3), hlp0), hcg3, hctx, kit,
              hroom3, mp, rm, hic))))
  SE.se.exec.seq(x, bd, F, Mc.M.dec(r0), Mc.M.do([Mc.M.dec(r1), sb]), s0, Qn, ex)

# the bail paths in the laws' own premises (ctx not yet split)
def ops3.pbail2.at(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +s0: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s0, L,
    Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s0, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hsa0: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm0: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  +hor0: {SS.OwnItems.rts(s0, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr0: {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp0: {Lg.St.reg(s0, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) == Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))) : U32},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), s0,
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a3 = SS.LoopRefOk(loop_in, c0)
      +g12 = K.bool.and_l(a1 && a2, a3, h0)
      +hlr = K.bool.and_r(a1 && a2, a3, h0)
      +hloop = K.bool.and_r(a1, a2, g12)
      +b1 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args)
      +b2 = SS.OwnedOk(ar, nregs, os)
      +b3 = Nat.is_le(Cg.Cg.r.first(ar), nregs)
      +g = K.bool.and_l(b1 && b2, b3, hpar)
      +har = K.bool.and_r(b1 && b2, b3, hpar)
      +hpo = K.bool.and_l(b1, b2, g)
      +hos = K.bool.and_r(b1, b2, g)
      kit : STB.stb.Kit<extra> = STB.stb.Kit{hdec, SMA.sma.make_app(extra)}
      ops3.pbail2.at.go(x, meta, extra, nregs, sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg, nr, dst, r0, r1, v0, v1,
        loop_in, st, s0, L, os, p_args, rs_caller, sp, fs, target, bd, hloop, hlr, hpo, hos, har, hr0, hr1, hh, hsa0, hm0, hor0, hpr0, hlp0, hctx, kit,
        hroom, mp, rm, hic)

# the bails after scratch writes (ta, tb, tc): the facts of pbail1.at/pbail2.at, kept through each write
def ops3.scr.step(+x: Hp.Cx, +nregs: Nat, +ar: Nat, +st: Cr.Cir.State, +s0: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +bd: SS.Bound, +r: Nat, +v: U32,
  +hlo: {Nat.is_lt(r, Cg.Cg.r.first(ar)) == True{} : Bool},
  +hge: {Nat.is_le(ar, r) == True{} : Bool},
  +hnl: {Nat.is_eq(r, Cg.Cg.r.loop(ar)) == False{} : Bool},
  +epar: {List.length(&2, El.Arg, p_args) == ar : Nat},
  +hin: {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs) == True{} : Bool},
  +hsa: {SS.SameFixed(st, s0) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s0)) == True{} : Bool},
  +hm: {SS.MemOk(x, st, s0, L, bd) == True{} : Bool},
  +hor: {SS.OwnItems.rts(s0, os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>},
  +hpr: {SS.ParamRts.go(s0, p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>},
  +hlp: {Lg.St.reg(s0, Cg.Cg.r.loop(ar)) == Lg.St.reg(st, Cg.Cg.r.loop(ar)) : U32},
  -G: Type,
  k: @+hsa1:{SS.SameFixed(st, Lg.St.set(s0, r, v)) && I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(Lg.St.set(s0, r, v))) == True{} : Bool} ->
    @+hm1:{SS.MemOk(x, st, Lg.St.set(s0, r, v), L, bd) == True{} : Bool} ->
    @+hor1:{SS.OwnItems.rts(Lg.St.set(s0, r, v), os) == SS.OwnItems.rts(st, os) : List<&2, Hp.Rt>} ->
    @+hpr1:{SS.ParamRts.go(Lg.St.set(s0, r, v), p_args, 0n) == SS.ParamRts.go(st, p_args, 0n) : List<&2, Hp.Rt>} ->
    @+hlp1:{Lg.St.reg(Lg.St.set(s0, r, v), Cg.Cg.r.loop(ar)) == Lg.St.reg(st, Cg.Cg.r.loop(ar)) : U32} -> G) -> G:
  +m = Lg.St.cells(st)
  +s1 = Lg.St.set(s0, r, v)
  +hsf0 = K.bool.and_l(SS.SameFixed(st, s0), I.ImgOK.agree(x, m, Lg.St.cells(s0)), hsa)
  +hag0 = K.bool.and_r(SS.SameFixed(st, s0), I.ImgOK.agree(x, m, Lg.St.cells(s0)), hsa)
  +hle : {Nat.is_le(Nat.add(0n, List.length(&2, El.Arg, p_args)), r) == True{} : Bool} =
    (%Equal.sym(Nat, List.length(&2, El.Arg, p_args), ar, epar) : {Nat.is_le(_, r) == True{} : Bool}; hge)
  k(K.bool.and_i(SS.SameFixed(st, s1), I.ImgOK.agree(x, m, Lg.St.cells(s1)),
      SE.se.tr.same_fixed_set_r(st, s0, r, v, hsf0), SE.se.tr.img_agree_set_r(x, m, s0, r, v, hag0)),
    SE.se.tr.memok_set_r(x, st, s0, r, v, L, bd, hm),
    Equal.trans(List<&2, Hp.Rt>, SS.OwnItems.rts(s1, os), SS.OwnItems.rts(s0, os), SS.OwnItems.rts(st, os),
      SE.se.own_rts.set_miss(os, Cg.Cg.r.first(ar), r, v, s0, nregs, hlo, hin), hor),
    Equal.trans(List<&2, Hp.Rt>, SS.ParamRts.go(s1, p_args, 0n), SS.ParamRts.go(s0, p_args, 0n), SS.ParamRts.go(st, p_args, 0n),
      SE.se.prts.set_miss(p_args, 0n, r, v, s0, hle), hpr),
    Equal.trans(U32, Lg.St.reg(s1, Cg.Cg.r.loop(ar)), Lg.St.reg(s0, Cg.Cg.r.loop(ar)), Lg.St.reg(st, Cg.Cg.r.loop(ar)),
      EP1.ep1.reg_set_u(s0, r, v, Cg.Cg.r.loop(ar), hnl), hlp))

def ops3.scr.ne1(a: Nat) -> {Nat.is_eq(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ops3.scr.ne1(p)

def ops3.scr.ne2(a: Nat) -> {Nat.is_eq(2n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ops3.scr.ne2(p)

def ops3.scr.ne3(a: Nat) -> {Nat.is_eq(3n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      ops3.scr.ne3(p)

# OwnedOk's range and ParamsOk's length, from the law's premise
def ops3.scr.hin(+ds: List<&2, Bk.Def>, +ar: Nat, +qm: U32, +nregs: Nat, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +hpar: {SS.ParamsOk(ds, ar, qm, p_args) && SS.OwnedOk(ar, nregs, os) && Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}) ->
  {SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs) == True{} : Bool}:
  +b12 = SS.ParamsOk(ds, ar, qm, p_args) && SS.OwnedOk(ar, nregs, os)
  +hos = K.bool.and_r(SS.ParamsOk(ds, ar, qm, p_args), SS.OwnedOk(ar, nregs, os), K.bool.and_l(b12, Nat.is_le(Cg.Cg.r.first(ar), nregs), hpar))
  K.bool.and_r(SS.RegsNodup(SS.OwnItems.regs(os)), SS.RegsInRange(SS.OwnItems.regs(os), Cg.Cg.r.first(ar), nregs), hos)

def ops3.scr.epar(+ds: List<&2, Bk.Def>, +ar: Nat, +qm: U32, +nregs: Nat, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>,
  +hpar: {SS.ParamsOk(ds, ar, qm, p_args) && SS.OwnedOk(ar, nregs, os) && Nat.is_le(Cg.Cg.r.first(ar), nregs) == True{} : Bool}) ->
  {List.length(&2, El.Arg, p_args) == ar : Nat}:
  +b12 = SS.ParamsOk(ds, ar, qm, p_args) && SS.OwnedOk(ar, nregs, os)
  +hpo = K.bool.and_l(SS.ParamsOk(ds, ar, qm, p_args), SS.OwnedOk(ar, nregs, os), K.bool.and_l(b12, Nat.is_le(Cg.Cg.r.first(ar), nregs), hpar))
  K.nat.is_eq_ok(List.length(&2, El.Arg, p_args), ar,
    K.bool.and_l(Nat.is_eq(List.length(&2, El.Arg, p_args), ar), SS.ArgsMatchMask(ds, p_args, qm, 0n), hpo))

# the bail of emit_prim1 after a write of ta (pid 11)
def ops3.bail.ta(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +h4: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +v: U32) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(st, Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), v),
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ar = Cg.Cg.ctx.arity(ctx)
  +ta = Cg.Cg.r.ta(ar)
  +s0 = Lg.St.set(st, ta, v)
  +m = Lg.St.cells(st)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +hlo = SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar))
  +htr = SE.se.nat_ne_of_lt(ta, r0, SE.se.nat_lt_via(ta, 7n+ar, r0, hlo, h4))
  +hh0r = SE.se.tr.cgh_set(x, meta, nregs, st, ta, v, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, RR}, sp, fs, [], hh)
  +e0 = EP1.ep1.reg_set_u(st, ta, v, r0, htr)
  +hh0 : {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{Lg.St.reg(s0, r0), 0n, v0}, RR}, sp, fs, []) == True{} : Bool} =
    (%Equal.sym(U32, Lg.St.reg(s0, r0), Lg.St.reg(st, r0), e0) : {SS.CgH(x, meta, nregs, s0, L, Con{Hp.Rt{_, 0n, v0}, RR}, sp, fs, []) == True{} : Bool}; hh0r)
  +qm = SE.se.ctx.qmask(ctx)
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, m, m), SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, m))
  ops3.scr.step(x, nregs, ar, st, st, L, os, p_args, bd, ta, v, hlo, SE.se.nat_le_add_l(4n, ar), ops3.scr.ne1(3n+ar),
    ops3.scr.epar(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar), ops3.scr.hin(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar),
    hsa, hmem, {==}, {==}, {==},
    SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), s0,
      st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), ar, nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa0 => +hm0 => +hor0 => +hpr0 => +hlp0 =>
      ops3.pbail1.at(x, meta, extra, nregs, ctx, nr, dst, r0, v0, loop_in, st, s0, L, os, p_args, rs_caller, sp, fs, target, bd,
        h0, hpar, hr0, hh0, hsa0, hm0, hor0, hpr0, hlp0, hctx, hdec, hroom, mp, rm, hic))

# the bails of ep1.go: at st, or after a write of ta
def ops3.bail1.any(w: Maybe<&2, U32>, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +v0: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +h4: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), EP1.ep1.bst(st, Cg.Cg.ctx.arity(ctx), w),
    st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in,
      st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match w:
    case None{}:
      ops3.pbail1(x, meta, extra, nregs, ctx, nr, dst, r0, v0, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
        h0, hpar, hr0, hh, hmem, hctx, hdec, hroom, mp, rm, hic)
    case Some{v}:
      ops3.bail.ta(x, meta, extra, nregs, ctx, nr, dst, r0, v0, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
        h0, hpar, hr0, h4, hh, hmem, hctx, hdec, hroom, mp, rm, hic, v)

# a scratch write keeps the CgH of the two arg roots
def ops3.scr.cgh2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>,
  +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +RR: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hn0: {Nat.is_eq(r, r0) == False{} : Bool}, +hn1: {Nat.is_eq(r, r1) == False{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, s, L, Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}) -> {SS.CgH(x, meta, nregs, Lg.St.set(s, r, v), L, Con{Hp.Rt{Lg.St.reg(Lg.St.set(s, r, v), r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(Lg.St.set(s, r, v), r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool}:
  +s1 = Lg.St.set(s, r, v)
  +hc = SE.se.tr.cgh_set(x, meta, nregs, s, r, v, L, Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(s, r1), 0n, v1}, RR}}, sp, fs, [], hh)
  +e0 = SE.se.tr.st_set_reg_miss(s, r, r0, v, hn0)
  +e1 = SE.se.tr.st_set_reg_miss(s, r, r1, v, hn1)
  (%Equal.sym(U32, Lg.St.reg(s1, r0), Lg.St.reg(s, r0), e0) :
      {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{_, 0n, v0}, Con{Hp.Rt{Lg.St.reg(s1, r1), 0n, v1}, RR}}, sp, fs, []) == True{} : Bool};
   %Equal.sym(U32, Lg.St.reg(s1, r1), Lg.St.reg(s, r1), e1) :
      {SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{Lg.St.reg(s, r0), 0n, v0}, Con{Hp.Rt{_, 0n, v1}, RR}}, sp, fs, []) == True{} : Bool};
   hc)

# the first-register bounds of r0 and r1, from the law's register premise
def ops3.scr.hf(+fa: Nat, +dst: Nat, +nr: Nat, +nregs: Nat, +r0: Nat, +r1: Nat,
  +hregs: {Nat.is_le(fa, dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(fa, r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(fa, r1) && Nat.is_lt(r1, nregs) && Bool.not(Nat.is_eq(dst, r1)) == True{} : Bool}) ->
  {Nat.is_le(fa, r0) == True{} : Bool} & {Nat.is_le(fa, r1) == True{} : Bool}:
  +c4 = Nat.is_le(fa, dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(fa, r0)
  +c7 = c4 && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) && Nat.is_le(fa, r1)
  +h8 = K.bool.and_l(c7 && Nat.is_lt(r1, nregs), Bool.not(Nat.is_eq(dst, r1)), hregs)
  +h7 = K.bool.and_l(c7, Nat.is_lt(r1, nregs), h8)
  +h6 = K.bool.and_l(c4 && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)), Nat.is_le(fa, r1), h7)
  +h5 = K.bool.and_l(c4 && Nat.is_lt(r0, nregs), Bool.not(Nat.is_eq(dst, r0)), h6)
  +h4 = K.bool.and_l(c4, Nat.is_lt(r0, nregs), h5)
  (K.bool.and_r(Nat.is_le(fa, dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs), Nat.is_le(fa, r0), h4),
    K.bool.and_r(c4 && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)), Nat.is_le(fa, r1), h7))

# the bail of emit_prim2 after writes of ta, tb
def ops3.bail.tab(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hf0: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) == True{} : Bool},
  +hf1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +a: U32, +b: U32) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), a), Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)), b), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ar = Cg.Cg.ctx.arity(ctx)
  +m = Lg.St.cells(st)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +qm = SE.se.ctx.qmask(ctx)
  +epar = ops3.scr.epar(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar)
  +hin = ops3.scr.hin(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar)
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, m, m), SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, m))
  +hlo0 = SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar))
  +hn0a = SE.se.nat_ne_of_lt(Cg.Cg.r.ta(ar), r0, SE.se.nat_lt_via(Cg.Cg.r.ta(ar), 7n+ar, r0, hlo0, hf0))
  +hn0b = SE.se.nat_ne_of_lt(Cg.Cg.r.ta(ar), r1, SE.se.nat_lt_via(Cg.Cg.r.ta(ar), 7n+ar, r1, hlo0, hf1))
  +hh1 = ops3.scr.cgh2(x, meta, nregs, st, Cg.Cg.r.ta(ar), a, L, r0, r1, v0, v1, RR, sp, fs, hn0a, hn0b, hh)
  +hlo1 = SE.se.nat_lt_of_succ_le(5n+ar, 7n+ar, SE.se.nat_le_add_l(1n, 6n+ar))
  +hn1a = SE.se.nat_ne_of_lt(Cg.Cg.r.tb(ar), r0, SE.se.nat_lt_via(Cg.Cg.r.tb(ar), 7n+ar, r0, hlo1, hf0))
  +hn1b = SE.se.nat_ne_of_lt(Cg.Cg.r.tb(ar), r1, SE.se.nat_lt_via(Cg.Cg.r.tb(ar), 7n+ar, r1, hlo1, hf1))
  +hh2 = ops3.scr.cgh2(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b, L, r0, r1, v0, v1, RR, sp, fs, hn1a, hn1b, hh1)
  ops3.scr.step(x, nregs, ar, st, st, L, os, p_args, bd, Cg.Cg.r.ta(ar), a, hlo0, SE.se.nat_le_add_l(4n, ar), ops3.scr.ne1(3n+ar), epar, hin,
    hsa, hmem, {==}, {==}, {==}, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa1 => +hm1 => +hor1 => +hpr1 => +hlp1 =>
    ops3.scr.step(x, nregs, ar, st, Lg.St.set(st, Cg.Cg.r.ta(ar), a), L, os, p_args, bd, Cg.Cg.r.tb(ar), b, hlo1, SE.se.nat_le_add_l(5n, ar), ops3.scr.ne2(3n+ar), epar, hin,
    hsa1, hm1, hor1, hpr1, hlp1, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa2 => +hm2 => +hor2 => +hpr2 => +hlp2 =>
    ops3.pbail2.at(x, meta, extra, nregs, ctx, nr, dst, r0, r1, v0, v1, loop_in, st, Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), L, os, p_args, rs_caller, sp, fs, target, bd,
    h0, hpar, hr0, hr1, hh2, hsa2, hm2, hor2, hpr2, hlp2, hctx, hdec, hroom, mp, rm, hic)))

# the bail of emit_prim2 after writes of ta, tb, tc
def ops3.bail.tabc(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hf0: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) == True{} : Bool},
  +hf1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool},
  +a: U32, +b: U32, +c: U32) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(Cg.Cg.ctx.arity(ctx)), a), Cg.Cg.r.tb(Cg.Cg.ctx.arity(ctx)), b), Cg.Cg.r.tc(Cg.Cg.ctx.arity(ctx)), c), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  +ar = Cg.Cg.ctx.arity(ctx)
  +m = Lg.St.cells(st)
  +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
  +qm = SE.se.ctx.qmask(ctx)
  +epar = ops3.scr.epar(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar)
  +hin = ops3.scr.hin(Hp.Cx.ds(x), ar, qm, nregs, os, p_args, hpar)
  +hsa = K.bool.and_i(SS.SameFixed(st, st), I.ImgOK.agree(x, m, m), SE.se.same_fixed.refl(st), SE.se.op.img_agree_refl(x, m))
  +hlo0 = SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar))
  +hn0a = SE.se.nat_ne_of_lt(Cg.Cg.r.ta(ar), r0, SE.se.nat_lt_via(Cg.Cg.r.ta(ar), 7n+ar, r0, hlo0, hf0))
  +hn0b = SE.se.nat_ne_of_lt(Cg.Cg.r.ta(ar), r1, SE.se.nat_lt_via(Cg.Cg.r.ta(ar), 7n+ar, r1, hlo0, hf1))
  +hh1 = ops3.scr.cgh2(x, meta, nregs, st, Cg.Cg.r.ta(ar), a, L, r0, r1, v0, v1, RR, sp, fs, hn0a, hn0b, hh)
  +hlo1 = SE.se.nat_lt_of_succ_le(5n+ar, 7n+ar, SE.se.nat_le_add_l(1n, 6n+ar))
  +hn1a = SE.se.nat_ne_of_lt(Cg.Cg.r.tb(ar), r0, SE.se.nat_lt_via(Cg.Cg.r.tb(ar), 7n+ar, r0, hlo1, hf0))
  +hn1b = SE.se.nat_ne_of_lt(Cg.Cg.r.tb(ar), r1, SE.se.nat_lt_via(Cg.Cg.r.tb(ar), 7n+ar, r1, hlo1, hf1))
  +hh2 = ops3.scr.cgh2(x, meta, nregs, Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b, L, r0, r1, v0, v1, RR, sp, fs, hn1a, hn1b, hh1)
  +hlo2 = SE.se.nat_lt_of_succ_le(6n+ar, 7n+ar, SE.se.nat_le_add_l(0n, 7n+ar))
  +hn2a = SE.se.nat_ne_of_lt(Cg.Cg.r.tc(ar), r0, SE.se.nat_lt_via(Cg.Cg.r.tc(ar), 7n+ar, r0, hlo2, hf0))
  +hn2b = SE.se.nat_ne_of_lt(Cg.Cg.r.tc(ar), r1, SE.se.nat_lt_via(Cg.Cg.r.tc(ar), 7n+ar, r1, hlo2, hf1))
  +hh3 = ops3.scr.cgh2(x, meta, nregs, Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c, L, r0, r1, v0, v1, RR, sp, fs, hn2a, hn2b, hh2)
  ops3.scr.step(x, nregs, ar, st, st, L, os, p_args, bd, Cg.Cg.r.ta(ar), a, hlo0, SE.se.nat_le_add_l(4n, ar), ops3.scr.ne1(3n+ar), epar, hin,
    hsa, hmem, {==}, {==}, {==}, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa1 => +hm1 => +hor1 => +hpr1 => +hlp1 =>
    ops3.scr.step(x, nregs, ar, st, Lg.St.set(st, Cg.Cg.r.ta(ar), a), L, os, p_args, bd, Cg.Cg.r.tb(ar), b, hlo1, SE.se.nat_le_add_l(5n, ar), ops3.scr.ne2(3n+ar), epar, hin,
    hsa1, hm1, hor1, hpr1, hlp1, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa2 => +hm2 => +hor2 => +hpr2 => +hlp2 =>
    ops3.scr.step(x, nregs, ar, st, Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), L, os, p_args, bd, Cg.Cg.r.tc(ar), c, hlo2, SE.se.nat_le_add_l(6n, ar), ops3.scr.ne3(3n+ar), epar, hin,
    hsa2, hm2, hor2, hpr2, hlp2, SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)),
    +hsa3 => +hm3 => +hor3 => +hpr3 => +hlp3 =>
    ops3.pbail2.at(x, meta, extra, nregs, ctx, nr, dst, r0, r1, v0, v1, loop_in, st, Lg.St.set(Lg.St.set(Lg.St.set(st, Cg.Cg.r.ta(ar), a), Cg.Cg.r.tb(ar), b), Cg.Cg.r.tc(ar), c), L, os, p_args, rs_caller, sp, fs, target, bd,
    h0, hpar, hr0, hr1, hh3, hsa3, hm3, hor3, hpr3, hlp3, hctx, hdec, hroom, mp, rm, hic))))

# the bails of ep2.go: at st, or after scratch writes
def ops3.bail2.any(w: EP2.ep2.BW, +x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx,
  +nr: Nat, +dst: Nat, +r0: Nat, +r1: Nat, +v0: Bk.Term, +v1: Bk.Term, +loop_in: Bool, +st: Cr.Cir.State, +L: List<&2, U32>,
  +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +target: Bk.Term, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hr0: {Nat.is_lt(r0, nregs) == True{} : Bool},
  +hr1: {Nat.is_lt(r1, nregs) == True{} : Bool},
  +hf0: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) == True{} : Bool},
  +hf1: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r1) == True{} : Bool},
  +hh: {SS.CgH(x, meta, nregs, st, L,
    Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, Con{Hp.Rt{Lg.St.reg(st, r1), 0n, v1},
      List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}},
    sp, fs, []) == True{} : Bool},
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(ctx, SS.OwnItems.regs(os))]), EP2.ep2.bst(st, Cg.Cg.ctx.arity(ctx), w), st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match w:
    case EP2.ep2.BW.at{}:
      ops3.pbail2(x, meta, extra, nregs, ctx, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs,
        target, bd, h0, hpar, hr0, hr1, hh, hmem, hctx, hdec, hroom, mp, rm, hic)
    case EP2.ep2.BW.ab{a, b}:
      ops3.bail.tab(x, meta, extra, nregs, ctx, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, h0, hpar, hr0, hr1, hf0, hf1, hh, hmem, hctx, hdec, hroom, mp, rm, hic, a, b)
    case EP2.ep2.BW.abc{a, b, c}:
      ops3.bail.tabc(x, meta, extra, nregs, ctx, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd, h0, hpar, hr0, hr1, hf0, hf1, hh, hmem, hctx, hdec, hroom, mp, rm, hic, a, b, c)

# the static image roots of ep2.go (EP2.ep2.Img)
def ops3.img.any(i: EP2.ep2.SI, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +s: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>,
  +hh: {SS.CgH(x, meta, nregs, s, L, rs, sp, fs, []) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(s), EP2.ep2.SI.c(i)) && SS.V.held.at(x, meta, s, EP2.ep2.SI.c(i), 0n, EP2.ep2.SI.v(i)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), Lg.St.cells(s), EP2.ep2.SI.c(i)), x, s, L) == True{} : Bool}:
  match i:
    case EP2.ep2.SI.t{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.true(), Pg.Program.bit(True{}), hh,
        ops3.fx18(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})
    case EP2.ep2.SI.f{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}), hh,
        ops3.fx19(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})
    case EP2.ep2.SI.z{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.zero(), Hp.V.nat(0n), hh,
        ops3.fx21(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})
    case EP2.ep2.SI.lt{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), hh,
        ops3.fx22(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})
    case EP2.ep2.SI.eq{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), hh,
        ops3.fx23(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})
    case EP2.ep2.SI.gt{}:
      ops3.img.root(x, meta, nregs, s, L, rs, sp, fs, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), hh,
        ops3.fx24(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
          ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L, rs, sp, fs, hh)))), {==})

# emit_prim1: the prim id split and the success paths are in sem_eprim1 (ep1.go); the bail is ops3.pbail1

# emit_prim1: the prim id split and the success paths are in sem_eprim1 (ep1.go); the bail is ops3.pbail1
def ops3.ep1.fill(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat,
  +r0: Nat, +hk: List<&2, Word(8n)>, +pid: U32, +v0: Bk.Term, +target: Bk.Term, +loop_in: Bool, +s_prim: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), pid, r0, dst) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid),
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) == True{} : Bool},
  hmk: SE.MakeSS(extra),
  hdec: SE.DecSS(extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  hroom1: SE.BdRoom(x, 1n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +RR = List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))
      +cr = Lg.St.reg(st, r0)
      +NS = Lg.St.nregs(st)
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +a3 = SS.LoopRefOk(loop_in, c0)
      +hz = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, a3, h0))
      +q1 = Nat.is_le(Cg.Cg.r.first(ar), dst)
      +q2 = Nat.is_lt(dst, nr)
      +q3 = Nat.is_le(nr, nregs)
      +q4 = Nat.is_le(Cg.Cg.r.first(ar), r0)
      +q5 = Nat.is_lt(r0, nregs)
      +q6 = Bool.not(Nat.is_eq(dst, r0))
      +g5 = K.bool.and_l(q1 && q2 && q3 && q4 && q5, q6, hregs)
      +h6 = K.bool.and_r(q1 && q2 && q3 && q4 && q5, q6, hregs)
      +g4 = K.bool.and_l(q1 && q2 && q3 && q4, q5, g5)
      +h5 = K.bool.and_r(q1 && q2 && q3 && q4, q5, g5)
      +g3 = K.bool.and_l(q1 && q2 && q3, q4, g4)
      +h4 = K.bool.and_r(q1 && q2 && q3, q4, g4)
      +g2 = K.bool.and_l(q1 && q2, q3, g3)
      +h3 = K.bool.and_r(q1 && q2, q3, g3)
      +h1 = K.bool.and_l(q1, q2, g2)
      +h2 = K.bool.and_r(q1, q2, g2)
      +hnregs = SE.se.op.cgh_nregs(x, meta, nregs, st, L, Con{Hp.Rt{cr, 0n, v0}, RR}, sp, fs, hh)
      +hr0NS = SE.se.nat_lt_via(r0, nregs, NS, h5, hnregs)
      +ern = Lg.reg.some(st, r0, hr0NS)
      +hdst = SE.se.nat_lt_via(dst, nregs, NS, SE.se.nat_lt_via(dst, nr, nregs, h2, h3), hnregs)
      +h47 = SE.se.nat_lt_of_succ_le(4n+ar, 7n+ar, SE.se.nat_le_add_l(2n, 5n+ar))
      +htar0 = SE.se.nat_lt_via(4n+ar, 7n+ar, r0, h47, h4)
      +htr = SE.se.nat_ne_of_lt(4n+ar, r0, htar0)
      +hta = SE.se.nat_lt_via(4n+ar, r0, NS, htar0, SE.se.nat_le_of_lt(r0, NS, hr0NS))
      +hne : {Nat.is_eq(dst, ar) == False{} : Bool} =
        K.bool.case(Nat.is_eq(dst, ar), {Nat.is_eq(dst, ar) == False{} : Bool},
          +eq => K.bool.ff({Nat.is_eq(dst, ar) == False{} : Bool},
            SE.se.nat_lt_irrefl_of(ar, 7n+ar, SE.se.nat_lt_add7(ar),
              (%K.nat.is_eq_ok(dst, ar, eq) : {Nat.is_le(7n+ar, _) == True{} : Bool}; h1))),
          +hf => hf)
      +hdr = K.bool.not_t(Nat.is_eq(dst, r0), h6)
      +hi = EP1.ep1.kid(x, meta, nregs, st, L, cr, v0, RR, sp, fs, hh)
      +htm = EP1.ep1.view(x, meta, nregs, st, L, cr, v0, RR, sp, fs, mp, hic, hh)
      +hrts = EP1.ep1.rts_tail(x, meta, st, cr, 0n, v0, RR, SE.se.cgh.rts(x, meta, nregs, st, L, Con{Hp.Rt{cr, 0n, v0}, RR}, sp, fs, [], hh))
      +BAIL = Mc.M.do([Mc.M.dec(r0), Cg.Cg.bail(c0, SS.OwnItems.regs(os))])
      EP1.ep1.go(U32.to_nat(pid), x, meta, extra, nregs, sk, ar, nr, dst, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd,
        L, r0, cr, v0, hk, BAIL, hh, ern, hi, htm, hmem, hz, hta, htr, hdst, hnregs, rm, hic, hst, tb, hrts, hne, hdr,
        hroom1, hmk, mp,
        +s => +L1 => +rs => +hh1 => ops3.img.root(x, meta, nregs, s, L1, rs, sp, fs, Mc.I.true(), Pg.Program.bit(True{}), hh1,
          ops3.fx18(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
            ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L1, rs, sp, fs, hh1)))), {==}),
        +s => +L1 => +rs => +hh1 => ops3.img.root(x, meta, nregs, s, L1, rs, sp, fs, Mc.I.false(), Pg.Program.bit(False{}), hh1,
          ops3.fx19(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
            ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L1, rs, sp, fs, hh1)))), {==}),
        +s => +L1 => +rs => +hh1 => ops3.img.root(x, meta, nregs, s, L1, rs, sp, fs, Mc.I.zero(), Hp.V.nat(0n), hh1,
          ops3.fx21(U32.to_nat(Hp.Cx.im(x)), x, meta, Lg.St.cells(s), ops3.imgok_fixed(x, meta, Lg.St.cells(s),
            ops3.fix_imgok(x, meta, nregs, s, EP1.ep1.cgh_fix(x, meta, nregs, s, L1, rs, sp, fs, hh1)))), {==}),
        +s => +L1 => +v => +hf => +ho => ops3.cache_root(x, meta, nregs, s, L1, v, hf, ho),
        s_prim, hep, hp, hdec,
        +w => d => ops3.bail1.any(w, x, meta, extra, nregs, c0, nr, dst, r0, v0, loop_in, st, L, os, p_args, rs_caller, sp, fs, target, bd,
          h0, hpar, h5, h4, hh, hmem, hctx, d, hroom, mp, rm, hic))

def ops3.ep1.fill.do(+x: Hp.Cx, +meta: Mc.Img.Trie, +extra: List<&2, Cr.Cir.Func>, +nregs: Nat, +ctx: Cg.Cg.Ctx, +nr: Nat, +dst: Nat,
  +r0: Nat, +hk: List<&2, Word(8n)>, +pid: U32, +v0: Bk.Term, +target: Bk.Term, +loop_in: Bool, +s_prim: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +L: List<&2, U32>, +os: List<&2, SS.OwnItem>, +p_args: List<&2, El.Arg>, +rs_caller: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +bd: SS.Bound,
  +h0: {U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(Cg.Cg.ctx.arity(ctx)))) &&
    SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(Cg.Cg.ctx.arity(ctx))), p_args) &&
    SS.LoopRefOk(loop_in, ctx) == True{} : Bool},
  +hep: {Cg.Cg.emit_prim1(ctx, SS.OwnItems.regs(os), pid, r0, dst) == Some{s_prim} : Maybe<&2, Cr.Cir.Stmt>},
  hp: Pr.PrimOk(Hp.Cx.ds(x), hk, pid),
  +hh: {SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{Lg.St.reg(st, r0), 0n, v0}, List.append(&2, Hp.Rt, SS.OwnItems.rts(st, os), List.append(&2, Hp.Rt, SS.ParamRts(st, p_args), rs_caller))}, sp, fs, []) == True{} : Bool},
  hst: Or(SS.Steps0B(Hp.Cx.ds(x), target, SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]), bd),
    SS.Eval.stuck(Hp.Cx.ds(x), target) & SS.Eval.stuck(Hp.Cx.ds(x), SS.CallTerm(hk, [El.Arg{Bk.Quan.Q1{}, v0}]))),
  tb: SS.TermBound(Hp.Cx.ds(x), target, bd),
  +hmem: {SS.MemOk(x, st, st, L, bd) == True{} : Bool},
  hctx: SS.CtxOk(x, meta, extra, Lg.St.cells(st), ctx),
  +hpar: {SS.ParamsOk(Hp.Cx.ds(x), Cg.Cg.ctx.arity(ctx), SE.se.ctx.qmask(ctx), p_args) && SS.OwnedOk(Cg.Cg.ctx.arity(ctx), nregs, os) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), nregs) == True{} : Bool},
  +hregs: {Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), dst) && Nat.is_lt(dst, nr) && Nat.is_le(nr, nregs) && Nat.is_le(Cg.Cg.r.first(Cg.Cg.ctx.arity(ctx)), r0) && Nat.is_lt(r0, nregs) && Bool.not(Nat.is_eq(dst, r0)) == True{} : Bool},
  hmk: SE.MakeSS(extra),
  hdo: SE.DecSSs(1n+List.length(&2, SS.OwnItem, os), extra),
  hroom: SE.BdRoom(x, Cg.Cg.ctx.arity(ctx), L, bd),
  hroom1: SE.BdRoom(x, 1n, L, bd),
  +mp: VM.MetaPrimOk(x, meta),
  +rm: VM.RefMetaOk(x, meta, Lg.St.cells(st)),
  +hic: {Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool}) ->
  SS.Exec(x, bd, R.Funcs(extra), s_prim, st, st2 => SS.NonTailPost(x, meta, nregs, SE.se.ctx.self_k(ctx), Cg.Cg.ctx.arity(ctx), nr, dst, True{}, loop_in, st, os, p_args, rs_caller, sp, fs, target, bd, st2)):
  (hd1, _) = hdo
  ops3.ep1.fill(x, meta, extra, nregs, ctx, nr, dst, r0, hk, pid, v0, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
    h0, hep, hp, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hd1, hroom, hroom1, mp, rm, hic)

def SE.se.op.emit_prim1(x, meta, extra, nregs, ctx, nr, dst, r0, hk, pid, v0, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv0, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hdo, hroom, hroom1, mp, rm, hic):
  ops3.ep1.fill.do(x, meta, extra, nregs, ctx, nr, dst, r0, hk, pid, v0, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
    h0, hep, hp, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hdo, hroom, hroom1, mp, rm, hic)

def SE.se.op.emit_prim2(x, meta, extra, nregs, ctx, nr, dst, r0, r1, hk, pid, v0, v1, target, loop_in, s_prim, st, L, os, p_args, rs_caller, sp, fs, bd,
  h0, hep, hp, hv, hh, hst, tb, hmem, hctx, hpar, hregs, hmk, hdo, hroom, hroom1, mp, rm, hic):
  match ctx:
    case Cg.Cg.Ctx{+sk, +sat, +smeta, +ar, +qm, +ids, +refs, +rc, +cmeta, +consts, +cg}:
      (hd1, (hd2, _)) = hdo
      +c0 : Cg.Cg.Ctx = Cg.Cg.Ctx{sk, sat, smeta, ar, qm, ids, refs, rc, cmeta, consts, cg}
      +a1 = U32.is_zero(Lg.St.reg(st, Cg.Cg.r.st(ar)))
      +a2 = SS.LoopOk(loop_in, Lg.St.reg(st, Cg.Cg.r.loop(ar)), p_args)
      +hz = K.bool.and_l(a1, a2, K.bool.and_l(a1 && a2, SS.LoopRefOk(loop_in, c0), h0))
      +b12 = SS.ParamsOk(Hp.Cx.ds(x), ar, qm, p_args) && SS.OwnedOk(ar, nregs, os)
      +hfn = K.bool.and_r(b12, Nat.is_le(Cg.Cg.r.first(ar), nregs), hpar)
      +hr0 = Pair.fst({Nat.is_lt(r0, nregs) == True{} : Bool}, {Nat.is_lt(r1, nregs) == True{} : Bool},
        EP2.ep2.hr(Cg.Cg.r.first(ar), dst, nr, nregs, r0, r1, hregs))
      +hr1 = Pair.snd({Nat.is_lt(r0, nregs) == True{} : Bool}, {Nat.is_lt(r1, nregs) == True{} : Bool},
        EP2.ep2.hr(Cg.Cg.r.first(ar), dst, nr, nregs, r0, r1, hregs))
      +hf0 = Pair.fst({Nat.is_le(Cg.Cg.r.first(ar), r0) == True{} : Bool}, {Nat.is_le(Cg.Cg.r.first(ar), r1) == True{} : Bool},
        ops3.scr.hf(Cg.Cg.r.first(ar), dst, nr, nregs, r0, r1, hregs))
      +hf1 = Pair.snd({Nat.is_le(Cg.Cg.r.first(ar), r0) == True{} : Bool}, {Nat.is_le(Cg.Cg.r.first(ar), r1) == True{} : Bool},
        ops3.scr.hf(Cg.Cg.r.first(ar), dst, nr, nregs, r0, r1, hregs))
      kit : STB.stb.Kit<extra> = STB.stb.Kit{hd2, SMA.sma.make_app(extra)}
      EP2.ep2.go(U32.to_nat(U32.sub(pid, 12)), x, meta, extra, nregs, sk, ar, nr, dst, r0, r1, v0, v1, loop_in, st, L,
        os, p_args, rs_caller, sp, fs, target, bd, hk, pid, s_prim,
        Mc.M.do([Mc.M.dec(r0), Mc.M.dec(r1), Cg.Cg.bail(c0, SS.OwnItems.regs(os))]), {==}, hp, hep, hv, hz, hh, hmem, hfn,
        hregs, hmk, hroom1, kit, mp, rm, hic,
        +i => +s => +L1 => +rs => +hh1 => ops3.img.any(i, x, meta, nregs, s, L1, rs, sp, fs, hh1),
        +w => ops3.bail2.any(w, x, meta, extra, nregs, c0, nr, dst, r0, r1, v0, v1, loop_in, st, L, os, p_args, rs_caller, sp, fs,
          target, bd, h0, hpar, hr0, hr1, hf0, hf1, hh, hmem, hctx, hd1, hroom, mp, rm, hic), hst, tb)

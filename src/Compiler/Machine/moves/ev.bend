# compiler: layer B7, the proofs of the moves of mode 0 (M.ev) but the call
# =========================================================================
#
# One def per law mv.ev.* of moves/spec.bend but mv.ev.ref (moves/call.bend):
# a run of M.ev from a state that MInv finds, by Tot combinators and the
# routine laws (inc, dec, push, one, copy, release_arg), the rewrite kit and
# the heap's frame laws.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../Cir/impl.bend as Cr
import ../impl.bend as Mc
import ../../need_big.bend as N
import ../../Cir/simulation_memory_bytes.bend as SB
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ../routines/spec.bend as R
import ../memory/spec.bend as Me
import ./spec.bend as Mv
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
# import ../heap/view.bend as HpV
# import ../heap/count.bend as HpC
# import ../image/impl.bend as IP
# import ../routines/prims.bend as RP
# import ../routines/nth.bend as RN
# import ../routines/dec.bend as RD
# import ../routines/copy.bend as RC
# import ../routines/walk.bend as RW
# import ../routines/out.bend as RO
# import ../routines/input.bend as RI
# import ../memory/impl.bend as MeP

# TEMP_STUBS_START
def Hp.agree.refl(cs, m): ?TODO
def Hp.agree.store1(cs, m, o, v): ?TODO
def Hp.h.live(x, st, L, rs, fs, chs, h): ?TODO
def Hp.h.rts_swap(x, st, L, pre, a, b, rs, fs, chs, h): ?TODO
def Hp.h.set(x, st, L, rs, fs, chs, r, v, h, hr): ?TODO
def Hp.view.chk(g, x, m, c, d, t, e): ?TODO
def Hp.view.frame(g, x, m, m2, c, d, a): ?TODO
def Hp.view.kid(g, x, m, c, d, k, t, e, hk): ?TODO
def Hp.view.more(g, h, x, m, c, d, t, e): ?TODO
def Hp.view.rc_frame(g, m, m2, c, d, a): ?TODO
def Hp.view.rc_more(g, h, m, c, d, r): ?TODO
def Hp.view.tag(g, x, m, c, d, t, e): ?TODO
def I.img.table(x, m, t, h, ht): ?TODO
def R.copy.spec(x, st, L, rs, fs, chs, wt, c, t, ce, es, hs, hc, he, hb): ?TODO
def R.dec.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hw): ?TODO
def R.inc.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb): ?TODO
def R.one.spec(x, st, L, rs, fs, chs, r, c, t, hs, hr, hw): ?TODO
def R.push.spec(x, st, L, rs, fs, chs, fr, h, a, b, ca, cb, hs, he): ?TODO
def R.release_arg.spec(x, st, L, rs, fs, chs, a, c, ag, as, hs, hr, hw): ?TODO
def Me.live.le(x, st, s, iv): ?TODO
# TEMP_STUBS_END

# Section 1: Basic Bool, Nat, U32, Maybe helpers
# ----------------------------------------------

def ev.fromT(b: Bool, t: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, t)

def ev.or_elim(a: Bool, -b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def ev.beq_ok(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def ev.not_or_u32(a: Bool, b: Bool) ->
  {U32.is_zero(U32.or(Bool.to_u32(a), Bool.to_u32(b))) == Bool.not(Bool.or(a, b)) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def ev.zero_ne0_b(b: Bool) -> {U32.is_zero(Bool.to_u32(Bool.not(b))) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.zero_ne0(+c: U32) -> {U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))) == U32.is_zero(c) : Bool}:
  ev.zero_ne0_b(U32.is_eq(c, 0))

def ev.zero_not_flag_b(b: Bool) -> {U32.is_zero(Bool.to_u32(U32.is_zero(Bool.to_u32(b)))) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ev.mb_eq(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def ev.word_cmp_refl(+n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, ev.word_cmp_refl(p, at)) :
            {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, +at}:
          %Equal.sym(Cmp, Word.cmp(p, at, at), EQ{}, ev.word_cmp_refl(p, at)) :
            {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def ev.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, ev.word_cmp_refl(32n, w))

def ev.mb_of_some(+r: Maybe<&2, U32>, +v: U32, +e: {r == Some{v} : Maybe<&2, U32>}) ->
  {I.Mb.is(r, v) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, r, Some{v}, e) : {I.Mb.is(_, v) == True{} : Bool}
  ev.u32_eq_refl(v)

def ev.reg_val(+st: Cr.Cir.State, +r: Nat, +v: U32, +e: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), Some{v}, e) : {Maybe.default(&2, U32, _, 0) == v : U32}
  {==}

def ev.v_is(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def ev.v_is_of_some(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def ev.tm_none_abs(-t: Bk.Term, -G: Type, +e: {None{} == Some{t} : Maybe<&2, Bk.Term>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(Bk.Term, _); Unit{}))

def ev.out_nd_T(o: Cr.Cir.Out) -> Type:
  match o:
    case Cr.Cir.Out.not_done{}:
      Empty
    case _:
      Unit

def ev.next_ne_nd(+st: Cr.Cir.State, -G: Type, +e: {Cr.Cir.Out.next{st} == Cr.Cir.Out.not_done{} : Cr.Cir.Out}) -> G:
  Empty.absurd(G, (%e : ev.out_nd_T(_); Unit{}))

# Nat order, max, sub, and U32 le transitivity
# --------------------------------------------

def ev.le_refl(+a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  ev.fromT(Nat.is_le(a, a), N.le_refl(a))

def ev.le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  ev.fromT(Nat.is_le(a, c), N.le_trans(a, b, c, N.toLe(a, b, h1), N.toLe(b, c, h2)))

def ev.max_l(+a: Nat, +b: Nat) -> N.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_zero(Nat.max(0n, b))
    case 1n+p 0n:
      N.le_refl(1n+p)
    case 1n+p 1n+q:
      ev.max_l(p, q)

def ev.max_r(+a: Nat, +b: Nat) -> N.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      N.le_refl(b)
    case 1n+p 0n:
      N.le_zero(1n+p)
    case 1n+p 1n+q:
      ev.max_r(p, q)

def ev.max_le(+a: Nat, +b: Nat, +c: Nat, ha: N.Le(a, c), hb: N.Le(b, c)) -> N.Le(Nat.max(a, b), c):
  match a b c:
    case 0n _ _:
      hb
    case 1n+p 0n _:
      ha
    case 1n+p 1n+q 0n:
      Empty.absurd(N.Le(Nat.max(1n+p, 1n+q), 0n), ha)
    case 1n+p 1n+q 1n+r:
      ev.max_le(p, q, r, ha, hb)

def ev.max_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: N.Le(a, c), h2: N.Le(b, d)) ->
  N.Le(Nat.max(a, b), Nat.max(c, d)):
  ev.max_le(a, b, Nat.max(c, d), N.le_trans(a, c, Nat.max(c, d), h1, ev.max_l(c, d)),
    N.le_trans(b, d, Nat.max(c, d), h2, ev.max_r(c, d)))

def ev.sub_mono(+a: Nat, +b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.sub(a, c), Nat.sub(b, c)):
  match a b c:
    case 0n _ _:
      N.le_zero(Nat.sub(b, c))
    case 1n+p 0n _:
      Empty.absurd(N.Le(Nat.sub(1n+p, c), Nat.sub(0n, c)), h)
    case 1n+p 1n+q 0n:
      h
    case 1n+p 1n+q 1n+r:
      ev.sub_mono(p, q, r, h)

def ev.max_zero_r(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ev.sub_max(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.sub(Nat.max(a, b), c) == Nat.max(Nat.sub(a, c), Nat.sub(b, c)) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+p 0n _:
      Equal.sym(Nat, Nat.max(Nat.sub(1n+p, c), 0n), Nat.sub(1n+p, c), ev.max_zero_r(Nat.sub(1n+p, c)))
    case 1n+p 1n+q 0n:
      {==}
    case 1n+p 1n+q 1n+r:
      ev.sub_max(p, q, r)

def ev.sub_add_cancel(+a: Nat, +b: Nat) -> {Nat.sub(Nat.add(a, b), a) == b : Nat}:
  match a:
    case 0n:
      match b:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      ev.sub_add_cancel(p, b)

def ev.add_one_r(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a,
    N.add_succ_r(a, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, N.add_zero(a)))

def ev.cmp_le_of_nat(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), le: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, h, le)))

def ev.u32_le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  +l1 = N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), N.toT(U32.is_le(a, b), h1))
  +l2 = N.rel_le(U32.cmp(b, c), U32.to_nat(b), U32.to_nat(c), N.U32.rel(b, c), N.toT(U32.is_le(b, c), h2))
  ev.cmp_le_of_nat(U32.cmp(a, c), U32.to_nat(a), U32.to_nat(c), N.U32.rel(a, c), N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), l1, l2))

# Section 2: Same and Regs.kept helpers
# -------------------------------------

def ev.same_of_kept(+st: Cr.Cir.State, +st2: Cr.Cir.State, +L: List<&2, U32>, +ws: List<&2, Nat>,
  +hk: {R.Kept(st, st2, L, ws) == True{} : Bool}) -> {R.Same(st, st2, ws) == True{} : Bool}:
  K.bool.and_r(Hp.Agree(L, Lg.St.cells(st), Lg.St.cells(st2)), R.Same(st, st2, ws), hk)

def ev.same_regs(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) == True{} : Bool}:
  +s6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +s5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), s6)
  +s4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), s5)
  +s3 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), s4)
  +s2 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)),
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), s3)
  K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n), U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)), s2)

def ev.same_first(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}) -> {Lg.St.first(st2) == Lg.St.first(st) : U32}:
  +s6 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)) && U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)),
    Sd.Name.is_eq(Lg.St.out(st2), Lg.St.out(st)), hs)
  +s5 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)) &&
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), U32.is_eq(Lg.St.outn(st2), Lg.St.outn(st)), s6)
  +s4 = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)) && U32.is_eq(Lg.St.first(st2), Lg.St.first(st)),
    U32.is_eq(Lg.St.image(st2), Lg.St.image(st)), s5)
  SB.U32.eq(Lg.St.first(st2), Lg.St.first(st),
    K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
      Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), s4))

def ev.regs_kept_get(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, k: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool},
  +hn: {K.Has(ws, Nat.add(i, k)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, k) == List.get(&2, U32, rs, k) : Maybe<&2, U32>}:
  match rs rs2 k:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, k) == List.get(&2, U32, Nil{}, k) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, k) == List.get(&2, U32, rs, k) : Maybe<&2, U32>}, hk)
    case Con{+x, +xr} Con{+y, +yr} 0n:
      +hd = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hni = {(%N.add_zero(i) : {K.Has(ws, _) == False{} : Bool}; hn) : {K.Has(ws, i) == False{} : Bool}}
      +eqxy = {(%hni : {Bool.or(_, U32.is_eq(x, y)) == True{} : Bool}; hd) :
        {U32.is_eq(x, y) == True{} : Bool}}
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, SB.U32.eq(x, y, eqxy)))
    case Con{+x, +xr} Con{+y, +yr} 1n+(+p):
      +tl = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hnp = {(%N.add_succ_r(i, p) : {K.Has(ws, _) == False{} : Bool}; hn) :
        {K.Has(ws, 1n+Nat.add(i, p)) == False{} : Bool}}
      ev.regs_kept_get(xr, yr, ws, 1n+i, p, tl, hnp)

def ev.reg_is_list_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.same_reg(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}, +hn: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), List.get(&2, U32, Lg.St.regs(st2), r), Lg.Reg(st, r),
    ev.reg_is_list_get(st2, r),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), r), List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r),
      ev.regs_kept_get(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, r, ev.same_regs(st, st2, ws, hs), hn),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), ev.reg_is_list_get(st, r))))

# Section 3: State, St.set, and Cir.eval helpers
# ----------------------------------------------

def ev.set_first(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_image(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_stat(st: Cr.Cir.State, +r: Nat, +v: U32) -> {R.Stat(Lg.St.set(st, r, v)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_mem(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Me.Mem.cells(Lg.St.set(st, r, v)) == Me.Mem.cells(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_is_cell(st: Cr.Cir.State, +r: Nat, +v: U32, +i: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), i) == Lg.St.is_cell(st, i) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_v_at(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32, +d: Nat) ->
  {Hp.V.at(x, Lg.St.set(st, r, v), c, d) == Hp.V.at(x, st, c, d) : Maybe<&2, Bk.Term>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_v_in(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, +c: U32) ->
  {Hp.V.in(x, Lg.St.set(st, r, v), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_v_held(+x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term) ->
  {Hp.V.Held(x, Lg.St.set(st, r, v), L, c, d, t) == Hp.V.Held(x, st, L, c, d, t) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.set_all_in(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>) ->
  {Hp.V.all.in(cs, x, Lg.St.set(st, r, v), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %ev.set_v_in(x, st, r, v, L, c) : {Hp.V.in(x, Lg.St.set(st, r, v), L, c) && Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L) ==
        _ && Hp.V.all.in(rest, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.in(x, Lg.St.set(st, r, v), L, c) && z,
        Hp.V.all.in(rest, x, Lg.St.set(st, r, v), L), Hp.V.all.in(rest, x, st, L),
        ev.set_all_in(rest, x, st, r, v, L))

def ev.eval_op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32, +vb: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{vb} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{vb}, hb) :
    {Cr.Cir.eval.op(o, Some{va}, _) == Some{Wa.Wasm.op(o, va, vb)} : Maybe<&2, U32>}
  {==}

def ev.eval_eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +va: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{va} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{va}, ha) :
    {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(va))} : Maybe<&2, U32>}
  {==}

def ev.eval_field(+k: Nat, +e: Cr.Cir.Expr, st: Cr.Cir.State, +i: U32,
  +he: {Cr.Cir.eval(e, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, e), st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+regs, +cells, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(e, s0), Some{i}, he) :
        {Cr.Cir.eval.field(k, _, s0) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def ev.eval_tag(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(Mc.M.g(r)), st) == Some{Hp.Tg(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  ev.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), c), 63,
    ev.eval_field(0n, Mc.M.g(r), st, c, hr, hc), {==})

def ev.eval_q(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(Mc.M.g(r)), st) == Some{Hp.Qn(Lg.St.cells(st), c)} : Maybe<&2, U32>}:
  +ef0 = ev.eval_field(0n, Mc.M.g(r), st, c, hr, hc)
  +eshr = ev.eval_op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), c), 6, ef0, {==})
  ev.eval_op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(6)), Mc.M.c(3), st,
    U32.shrn(Hp.Fd(0n, Lg.St.cells(st), c), 6n), 3, eshr, {==})

def ev.eval_flag(+r: Nat, +fl: U32, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(Mc.M.g(r), fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, fl))} : Maybe<&2, U32>}:
  +ef0 = ev.eval_field(0n, Mc.M.g(r), st, c, hr, hc)
  +eand = ev.eval_op(Wa.Wasm.Op.and{}, Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), c), fl, ef0, {==})
  ev.eval_op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, Mc.M.g(r)), Mc.M.c(fl)), Mc.M.c(0), st,
    U32.and(Hp.Fd(0n, Lg.St.cells(st), c), fl), 0, eand, {==})

# Section 4: Heap invariant, view, and child extraction
# -----------------------------------------------------

def ev.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h3)
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h2)

def ev.h_part(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Part(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), ev.h_room(x, st, L, rs, fs, chs, hh))

def ev.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), ev.h_room(x, st, L, rs, fs, chs, hh))

def ev.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)

def ev.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)

def ev.h_drop_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +c0: U32, +hh: {Hp.H(x, st, L, rs, fs, [Hp.Ch{c0, []}]) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}:
  +base = Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st)
  +h6 = K.bool.and_l(base && Hp.Chs([Hp.Ch{c0, []}], x, st), Hp.Cov(x, st, L, rs, fs, [Hp.Ch{c0, []}]), hh)
  +hcov = K.bool.and_r(base && Hp.Chs([Hp.Ch{c0, []}], x, st), Hp.Cov(x, st, L, rs, fs, [Hp.Ch{c0, []}]), hh)
  +h5 = K.bool.and_l(base, Hp.Chs([Hp.Ch{c0, []}], x, st), h6)
  K.bool.and_i(base && Hp.Chs([], x, st), Hp.Cov(x, st, L, rs, fs, []),
    K.bool.and_i(base, Hp.Chs([], x, st), h5, {==}), hcov)

def ev.fix_prefix7(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  +p7 = Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +h9 = K.bool.and_l(p7 && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) ||
      Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +h8 = K.bool.and_l(p7 && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), h9)
  K.bool.and_l(p7, U32.is_zero(Lg.St.outn(st)), h8)

def ev.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  +p6 = Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364)
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(p6, Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), ev.fix_prefix7(x, st, hf)))

def ev.fix_prefix3(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  +p3 = Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +h6 = K.bool.and_l(p3 && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) &&
    U32.is_le(Lg.St.next(st), 214748364), Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), ev.fix_prefix7(x, st, hf))
  +h5 = K.bool.and_l(p3 && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)),
    U32.is_le(Lg.St.next(st), 214748364), h6)
  +h4 = K.bool.and_l(p3 && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), h5)
  K.bool.and_l(p3, U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), h4)

def ev.fix_imgok(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  +h2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), ev.fix_prefix3(x, st, hf))
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h2)

def ev.fix_im(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  +h2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), ev.fix_prefix3(x, st, hf))
  SB.U32.eq(Hp.Cx.im(x), Lg.St.image(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), h2))

def ev.fix_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), ev.fix_prefix3(x, st, hf)))

def ev.imgok_290(+x: Hp.Cx, +m: Cr.Cir.Cells, +hi: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(290, Hp.Cx.im(x)) == True{} : Bool}:
  +h3 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), hi)
  +h2 = K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h3)
  K.bool.and_l(U32.is_le(290, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), h2)

def ev.rts_head(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>,
  +hr: {Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}) ->
  {(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, d, t) == True{} : Bool}:
  K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) && Hp.V.held.at(x, st, c, d, t),
    Hp.Rts(rest, x, st), hr)

def ev.rts_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>,
  +hr: {Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h1 = ev.rts_head(x, st, c, d, t, rest, hr)
  +h2 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t), h1)
  K.bool.and_r(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c),
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), h2)

def ev.rts_held_at(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>,
  +hr: {Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}) -> {Hp.V.held.at(x, st, c, d, t) == True{} : Bool}:
  K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) &&
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), Hp.V.held.at(x, st, c, d, t),
    ev.rts_head(x, st, c, d, t, rest, hr))

def ev.rts_at(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>,
  +hr: {Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}) ->
  {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  ev.v_is(Hp.V.at(x, st, c, d), t,
    K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d),
      ev.rts_held_at(x, st, c, d, t, rest, hr)))

def ev.rts_rc(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term, +rest: List<&2, Hp.Rt>,
  +hr: {Hp.Rts(Con{Hp.Rt{c, d, t}, rest}, x, st) == True{} : Bool}) ->
  {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) == True{} : Bool}:
  K.bool.and_r(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d),
    ev.rts_held_at(x, st, c, d, t, rest, hr))

# List membership helpers for V.all.own and V.all.in
# --------------------------------------------------

def ev.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) -> {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st),
        K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        ev.all_own_app_l(rest, ys, x, st,
          K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def ev.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +c: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, c) == True{} : Bool}) ->
  {Hp.V.own(x, st, c) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, c) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = K.bool.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = K.bool.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      ev.or_elim(U32.is_eq(a, c), K.Mem(rest, c), {Hp.V.own(x, st, c) == True{} : Bool}, hm,
        heq => (%SB.U32.eq(a, c, heq) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        hrem => ev.all_own_mem(rest, x, st, c, hr, hrem))

def ev.part_all_own_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.all.own(L, x, st) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h2 = K.bool.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      ev.all_own_app_l(L, F, x, st, K.bool.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h2))

def ev.in_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +c: U32, +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hi: {Hp.V.in(x, st, L, c) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +hfix = ev.h_fix(x, st, L, rs, fs, chs, hh)
  +hpart = ev.h_part(x, st, L, rs, fs, chs, hh)
  +eim = ev.fix_im(x, st, hfix)
  +efi = ev.fix_fi(x, st, hfix)
  ev.or_elim(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), {Lg.St.is_cell(st, c) == True{} : Bool}, hi,
    hmem => (
      +hown = ev.all_own_mem(L, x, st, c, ev.part_all_own_of(Hp.V.free(st), x, st, L, hpart), hmem)
      +hown2 = {(%efi : {U32.is_le(_, c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}; hown) :
        {U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)) == True{} : Bool}}
      K.bool.or_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hown2)),
    himg => (
      +hb = K.bool.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)),
        Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), himg)
      +hb2 = {(%eim : {Bool.not(U32.is_zero(c)) && U32.is_le(c, _) == True{} : Bool}; hb) :
        {Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)) == True{} : Bool}}
      K.bool.or_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Lg.St.image(st)),
        U32.is_le(Lg.St.first(st), c) && U32.is_lt(c, Lg.St.next(st)), hb2)))

def ev.all_in_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h),
        ev.all_in_app_l(rest, ys, x, st, L,
          K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)))

def ev.all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      ev.all_in_app_r(rest, ys, x, st, L,
        K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def ev.cov_root_cells(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  +hcov = ev.h_cov(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, hh)
  +h2 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)) &&
    Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  +hall = K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs)),
    Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, d, t}, rs}, fs, chs), x, st, L), h2)
  +hrts = ev.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rs}, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, hall)
  ev.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st), x, st, L, hrts)

def ev.v_in_of_tm(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      ev.tm_none_abs(t, {Hp.V.in(x, st, L, c) == True{} : Bool}, etm)
    case 1n+(+f):
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x, st, L), hall)

def ev.chk_not_build(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, etm)
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = p1 && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = p2 && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}))
  +p4 = p3 && Hp.V.q.ok(Hp.Qn(m, c), t)
  +p5 = p4 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +p6 = p5 && Hp.V.fv.ok(m, c)
  +h6 = K.bool.and_l(p6, Hp.V.st.ok(m, c), hchk)
  +h5 = K.bool.and_l(p5, Hp.V.fv.ok(m, c), h6)
  +h4 = K.bool.and_l(p4, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h5)
  +h3 = K.bool.and_l(p3, Hp.V.q.ok(Hp.Qn(m, c), t), h4)
  +h2 = K.bool.and_l(p2, Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), h3)
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()), K.bool.and_l(p1, Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2))

def ev.chk_q_ok(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  +hchk = Hp.view.chk(g, x, m, c, d, t, etm)
  +p3 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}))
  +p4 = p3 && Hp.V.q.ok(Hp.Qn(m, c), t)
  +p5 = p4 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t)
  +p6 = p5 && Hp.V.fv.ok(m, c)
  +h6 = K.bool.and_l(p6, Hp.V.st.ok(m, c), hchk)
  +h5 = K.bool.and_l(p5, Hp.V.fv.ok(m, c), h6)
  +h4 = K.bool.and_l(p4, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), h5)
  K.bool.and_r(p3, Hp.V.q.ok(Hp.Qn(m, c), t), h4)

def ev.v_mask_eq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.V.tag(t)) : U32}:
  +hnb = ev.chk_not_build(g, x, m, c, d, t, etm)
  +etg = Hp.view.tag(g, x, m, c, d, t, etm)
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))),
      Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.V.tag(t)) : U32}
  Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), Hp.V.tag(t), etg)

def ev.all_in_vapp_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  +h1 = {(%hb :
    {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h) :
    {Hp.V.all.in(List.append(&2, U32, xs, rest), x, st, L) == True{} : Bool}}
  ev.all_in_app_l(xs, rest, x, st, L, h1)

def ev.all_in_vapp_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(Hp.V.app(b, xs, rest), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(rest, x, st, L) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.all.in(rest, x, st, L) == True{} : Bool},
    ht => (%ht :
      {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h),
    hf => ev.all_in_app_r(xs, rest, x, st, L,
      (%hf :
        {Hp.V.all.in(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), x, st, L) == True{} : Bool}; h)))

def ev.kid_cells_in_k(k: Nat, +f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +mk: U32,
  +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +htl: {Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(2n, Lg.St.cells(st), c)),
    Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(3n, Lg.St.cells(st), c)),
      Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(4n, Lg.St.cells(st), c)), []))), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(0n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 1n:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(1n, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 2n:
      +m = Lg.St.cells(st)
      ev.all_in_vapp_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), x, st, L, hk, htl)
    case 3n:
      +m = Lg.St.cells(st)
      +hr1 = ev.all_in_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), x, st, L, htl)
      ev.all_in_vapp_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), x, st, L, hk, hr1)
    case 4n:
      +m = Lg.St.cells(st)
      +hr1 = ev.all_in_vapp_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), x, st, L, htl)
      +hr2 = ev.all_in_vapp_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), x, st, L, hr1)
      ev.all_in_vapp_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], x, st, L, hk, hr2)
    case 5n+p:
      K.bool.tf({Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(5n+p, Lg.St.cells(st), c)), x, st, L) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))

def ev.kid_cells_in(+k: Nat, +f: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +mk: U32,
  +emk: {Hp.V.mask(Lg.St.cells(st), c) == mk : U32},
  +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(1n+f, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(f, Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +h0 = {(%emk : {Hp.V.all.in(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
    Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
      Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, x, st, L) == True{} : Bool}; hall) :
    {Hp.V.all.in(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, x, st, L) == True{} : Bool}}
  +htl = K.bool.and_r(Hp.V.in(x, st, L, c),
    Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
      Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), x, st, L), h0)
  ev.kid_cells_in_k(k, f, x, st, L, c, mk, hk, htl)

def ev.kid2_some(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}) ->
  &tk:Bk.Term -> {Hp.V.kid(t, 2n) == Some{tk} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ref{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ann{+a, _}:
      (a, {==})
    case Bk.Term.Let{_, +a, _}:
      (a, {==})
    case Bk.Term.Typ{+a}:
      (a, {==})
    case Bk.Term.Min{+a, _}:
      (a, {==})
    case Bk.Term.All{_, +a, _}:
      (a, {==})
    case Bk.Term.Lam{_, +a}:
      (a, {==})
    case Bk.Term.App{_, +a, _}:
      (a, {==})
    case Bk.Term.Sig{_, +a, _}:
      (a, {==})
    case Bk.Term.Tup{_, +a, _}:
      (a, {==})
    case Bk.Term.Prj{+a}:
      (a, {==})
    case Bk.Term.Enu{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lab{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Mat{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Efq{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Eql{+a, _, _}:
      (a, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Rwt{+a, _, _}:
      (a, {==})

def ev.kid3_some(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool}) ->
  &tk:Bk.Term -> {Hp.V.kid(t, 3n) == Some{tk} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ref{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ann{_, +b}:
      (b, {==})
    case Bk.Term.Let{_, _, +b}:
      (b, {==})
    case Bk.Term.Typ{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Min{_, +b}:
      (b, {==})
    case Bk.Term.All{_, _, +b}:
      (b, {==})
    case Bk.Term.Lam{_, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.App{_, _, +b}:
      (b, {==})
    case Bk.Term.Sig{_, _, +b}:
      (b, {==})
    case Bk.Term.Tup{_, _, +b}:
      (b, {==})
    case Bk.Term.Prj{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Enu{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lab{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Mat{_, +b, _}:
      (b, {==})
    case Bk.Term.Efq{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Eql{_, +b, _}:
      (b, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Rwt{_, +b, _}:
      (b, {==})

def ev.kid4_some(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == False{} : Bool}) ->
  &tk:Bk.Term -> {Hp.V.kid(t, 4n) == Some{tk} : Maybe<&2, Bk.Term>}:
  match t:
    case Bk.Term.Var{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ref{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Ann{_, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Let{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Typ{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Min{_, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.All{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lam{_, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.App{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Sig{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Tup{_, _, _}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Prj{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Enu{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Lab{_}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Mat{_, _, +c}:
      (c, {==})
    case Bk.Term.Efq{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Eql{_, _, +c}:
      (c, {==})
    case Bk.Term.Rfl{}:
      K.bool.tf(&tk:Bk.Term -> {None{} == Some{tk} : Maybe<&2, Bk.Term>}, hk)
    case Bk.Term.Rwt{_, _, +c}:
      (c, {==})

def ev.vapp_cong(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +r1: List<&2, U32>, +r2: List<&2, U32>,
  hx: @+hb: {U32.is_zero(b) == False{} : Bool} -> {xs1 == xs2 : List<&2, U32>},
  +hr: {r1 == r2 : List<&2, U32>}) -> {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs1, r1) == Hp.V.app(b, xs2, r2) : List<&2, U32>},
    ht => (%Equal.sym(Bool, U32.is_zero(b), True{}, ht) :
      {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) ==
        Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>}; hr),
    hf => (%Equal.sym(Bool, U32.is_zero(b), False{}, hf) :
      {Bool.pick(List<&2, U32>, _, r1, List.append(&2, U32, xs1, r1)) ==
        Bool.pick(List<&2, U32>, _, r2, List.append(&2, U32, xs2, r2)) : List<&2, U32>};
      %hx(hf) : {List.append(&2, U32, xs1, r1) == List.append(&2, U32, _, r2) : List<&2, U32>};
      %hr : {List.append(&2, U32, xs1, r1) == List.append(&2, U32, xs1, _) : List<&2, U32>}; {==}))

def ev.cells_more_kid(p: &tk:Bk.Term -> {Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>},
  +f: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +k: Nat,
  +etm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hb_m: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  rec: @+tk: Bk.Term -> {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{tk} : Maybe<&2, Bk.Term>} ->
    {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(k, m, c)) == Hp.V.cells(f, m, Hp.Fd(k, m, c)) : List<&2, U32>}) ->
  {Hp.V.cells(Nat.add(f, h), m, Hp.Fd(k, m, c)) == Hp.V.cells(f, m, Hp.Fd(k, m, c)) : List<&2, U32>}:
  match p:
    case Tuple{+tk, +ek}:
      rec(tk, Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
        Hp.V.kid(t, k), Some{tk}, Hp.view.kid(f, x, m, c, d, k, t, etm, hb_m), ek))

def ev.cells_more(g: Nat, +h: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.cells(Nat.add(g, h), m, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      ev.tm_none_abs(t, {Hp.V.cells(Nat.add(0n, h), m, c) == Hp.V.cells(0n, m, c) : List<&2, U32>}, etm)
    case 1n+(+f):
      +mk = Hp.V.mask(m, c)
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, etm)
      +emk = ev.v_mask_eq(1n+f, x, m, c, d, t, etm)
      +emk_t = Equal.trans(U32, mk, Hs.Tbl.mask(Hp.V.tag(t)), Hs.Tbl.mask(Hp.Tg(m, c)), emk,
        Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.V.tag(t), Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)))
      +e4 = ev.vapp_cong(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], [],
        hb => (
          +hb_t = {(%emk : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == False{} : Bool}}
          +hb_m = {(%emk_t : {U32.is_zero(U32.and(_, 4)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4)) == False{} : Bool}}
          ev.cells_more_kid(ev.kid4_some(t, hb_t), f, h, x, m, c, d, t, 4n, etm, hb_m,
            +tk => et => ev.cells_more(f, h, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), tk, et))), {==})
      +e3 = ev.vapp_cong(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
        hb => (
          +hb_t = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool}}
          +hb_m = {(%emk_t : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
          ev.cells_more_kid(ev.kid3_some(t, hb_t), f, h, x, m, c, d, t, 3n, etm, hb_m,
            +tk => et => ev.cells_more(f, h, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, et))), e4)
      +e2 = ev.vapp_cong(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), [])),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
          Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
        hb => (
          +hb_t = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}}
          +hb_m = {(%emk_t : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hb) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
          ev.cells_more_kid(ev.kid2_some(t, hb_t), f, h, x, m, c, d, t, 2n, etm, hb_m,
            +tk => et => ev.cells_more(f, h, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, et))), e3)
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(Nat.add(f, h), m, Hp.Fd(4n, m, c)), []))),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), e2)

def ev.rc_kid_elim(+b: U32, +r: Bool, +hb: {U32.is_zero(b) == False{} : Bool},
  +h: {Hp.V.rc.kid(b, r) == True{} : Bool}) -> {r == True{} : Bool}:
  %hb : {Bool.or(_, r) == True{} : Bool}
  h

def ev.kid_rc_step_k(k: Nat, +f: Nat, +m: Cr.Cir.Cells, +c: U32, +tg: U32, +mk: U32,
  +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +h2: {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
    Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n))) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(k, m, c), Hs.Tbl.bind(tg, k)) == True{} : Bool}:
  match k:
    case 0n:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(0n, m, c), Hs.Tbl.bind(tg, 0n)) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 1n:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(1n, m, c), Hs.Tbl.bind(tg, 1n)) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))
    case 2n:
      +c2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n)))
      +c3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n)))
      +c4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))
      ev.rc_kid_elim(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n)), hk,
        K.bool.and_l(c2, c3, K.bool.and_l(c2 && c3, c4, h2)))
    case 3n:
      +c2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n)))
      +c3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n)))
      +c4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))
      ev.rc_kid_elim(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n)), hk,
        K.bool.and_r(c2, c3, K.bool.and_l(c2 && c3, c4, h2)))
    case 4n:
      +c2 = Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n)))
      +c3 = Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n)))
      +c4 = Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))
      ev.rc_kid_elim(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)), hk,
        K.bool.and_r(c2 && c3, c4, h2))
    case 5n+p:
      K.bool.tf({Hp.V.rc(f, m, Hp.Fd(5n+p, m, c), Hs.Tbl.bind(tg, 5n+p)) == True{} : Bool},
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 0)), False{},
          Equal.cong(U32, Bool, z => U32.is_zero(z), 0, U32.and(mk, 0), Equal.sym(U32, U32.and(mk, 0), 0, Hs.mask.and_zero(mk))), hk))

def ev.kid_rc_step(+k: Nat, +f: Nat, +m: Cr.Cir.Cells, +c: U32, +tg: U32, +mk: U32,
  +etg: {Hp.Tg(m, c) == tg : U32}, +emk: {Hp.V.mask(m, c) == mk : U32},
  +hnz: {U32.is_zero(tg) == False{} : Bool}, +hk: {U32.is_zero(U32.and(mk, Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+f, m, c, 0n) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(k, m, c), Hs.Tbl.bind(tg, k)) == True{} : Bool}:
  +h0 = {(%etg : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(_, 2n))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(_, 3n))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(_, 4n)))) == True{} : Bool}; hrc) :
    {Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))) == True{} : Bool}}
  +h1 = {(%emk : {Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
    Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
      Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))) == True{} : Bool}; h0) :
    {Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
        Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
        Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))) == True{} : Bool}}
  +h2 = {(%hnz :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
      Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
        Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
        Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n)))) == True{} : Bool}; h1) :
    {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Hs.Tbl.bind(tg, 2n))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Hs.Tbl.bind(tg, 3n))) &&
      Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Hs.Tbl.bind(tg, 4n))) == True{} : Bool}}
  ev.kid_rc_step_k(k, f, m, c, tg, mk, hk, h2)

# Extract Held + rc + V.all.in(V.cells) for field k of a root c holding t at depth 0
def ev.kid_held_go(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +k: Nat, +tk: Bk.Term,
  +eg: {U32.to_nat(Lg.St.next(st)) == g : Nat},
  +etm: {Hp.V.tm(g, x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hall: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  +ekid: {Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k), tk) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  match g:
    case 0n:
      ev.tm_none_abs(t, {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k), tk) &&
        Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k)) &&
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}, etm)
    case 1n+(+f):
      +m = Lg.St.cells(st)
      +tg = Hp.V.tag(t)
      +mk = Hs.Tbl.mask(tg)
      +dk = Hs.Tbl.bind(tg, k)
      +ck = Hp.Fd(k, m, c)
      +etg = Hp.view.tag(1n+f, x, m, c, 0n, t, etm)
      +emk = ev.v_mask_eq(1n+f, x, m, c, 0n, t, etm)
      +hk_m = {(%Equal.sym(U32, Hp.Tg(m, c), tg, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool}}
      +evk0 = Hp.view.kid(f, x, m, c, 0n, k, t, etm, hk_m)
      +evk1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, ck, dk),
        Hp.V.tm(f, x, m, ck, Hs.Tbl.bind(Hp.Tg(m, c), k)), Some{tk},
        Equal.cong(U32, Maybe<&2, Bk.Term>, z => Hp.V.tm(f, x, m, ck, Hs.Tbl.bind(z, k)), tg, Hp.Tg(m, c), Equal.sym(U32, Hp.Tg(m, c), tg, etg)),
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, ck, Hs.Tbl.bind(Hp.Tg(m, c), k)), Hp.V.kid(t, k), Some{tk}, evk0, ekid))
      +hcin = ev.kid_cells_in(k, f, x, st, L, c, mk, emk, hk, hall)
      +hin = ev.v_in_of_tm(f, x, st, L, ck, dk, tk, evk1, hcin)
      +ef1 = Equal.trans(Nat, Nat.add(f, 1n), 1n+f, U32.to_nat(Lg.St.next(st)), ev.add_one_r(f),
        Equal.sym(Nat, U32.to_nat(Lg.St.next(st)), 1n+f, eg))
      +evk_full = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, m, ck, dk),
        Hp.V.tm(Nat.add(f, 1n), x, m, ck, dk), Some{tk},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, ck, dk), U32.to_nat(Lg.St.next(st)), Nat.add(f, 1n),
          Equal.sym(Nat, Nat.add(f, 1n), U32.to_nat(Lg.St.next(st)), ef1)),
        Hp.view.more(f, 1n, x, m, ck, dk, tk, evk1))
      +hrc_f = ev.kid_rc_step(k, f, m, c, tg, mk, etg, emk, hnz, hk, hrc)
      +hrc_full = {(%ef1 : {Hp.V.rc(_, m, ck, dk) == True{} : Bool}; Hp.view.rc_more(f, 1n, m, ck, dk, hrc_f)) :
        {Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, ck, dk) == True{} : Bool}}
      +ecells_more = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ck),
        Hp.V.cells(Nat.add(f, 1n), m, ck), Hp.V.cells(f, m, ck),
        Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m, ck), U32.to_nat(Lg.St.next(st)), Nat.add(f, 1n),
          Equal.sym(Nat, Nat.add(f, 1n), U32.to_nat(Lg.St.next(st)), ef1)),
        ev.cells_more(f, 1n, x, m, ck, dk, tk, evk1))
      +hcin_full = {(%Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ck), Hp.V.cells(f, m, ck), ecells_more) :
        {Hp.V.all.in(_, x, st, L) == True{} : Bool}; hcin) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ck), x, st, L) == True{} : Bool}}
      K.bool.and_i(Hp.V.Held(x, st, L, ck, dk, tk) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, ck, dk),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, ck), x, st, L),
        K.bool.and_i(Hp.V.Held(x, st, L, ck, dk, tk), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, ck, dk),
          K.bool.and_i(Hp.V.in(x, st, L, ck), Hp.V.is(Hp.V.at(x, st, ck, dk), tk), hin, ev.v_is_of_some(Hp.V.at(x, st, ck, dk), tk, evk_full)),
          hrc_full),
        hcin_full)

def ev.kid_held(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +k: Nat, +tk: Bk.Term,
  +hh: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool},
  +ekid: {Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.Held(x, st, L, Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k), tk) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c), Hs.Tbl.bind(Hp.V.tag(t), k)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Hp.Fd(k, Lg.St.cells(st), c)), x, st, L) == True{} : Bool}:
  +hrts = ev.h_rts(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hh)
  ev.kid_held_go(U32.to_nat(Lg.St.next(st)), x, st, L, c, t, k, tk, {==},
    ev.rts_at(x, st, c, 0n, t, rs, hrts),
    ev.rts_rc(x, st, c, 0n, t, rs, hrts),
    ev.cov_root_cells(x, st, L, c, 0n, t, rs, fs, chs, hh), hnz, hk, ekid)

# Section 5: Term tags, table entry 4, and quantities
# ---------------------------------------------------

def ev.tag_lt19(t: Bk.Term) -> {U32.is_lt(Hp.V.tag(t), 19) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def ev.tbl_cell_nz(t: Bk.Term) -> {Bool.not(U32.is_zero(U32.add(Mc.I.table(), Hp.V.tag(t)))) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def ev.tbl_cell_le290(t: Bk.Term) -> {U32.is_le(U32.add(Mc.I.table(), Hp.V.tag(t)), 290) == True{} : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def ev.tbl_former_eq(t: Bk.Term) -> {Hs.Tbl.former(Hp.V.tag(t)) == A.AM.former(t) : Bool}:
  match t:
    case Bk.Term.Var{_}:
      {==}
    case Bk.Term.Ref{_}:
      {==}
    case Bk.Term.Ann{_, _}:
      {==}
    case Bk.Term.Let{_, _, _}:
      {==}
    case Bk.Term.Typ{_}:
      {==}
    case Bk.Term.Min{_, _}:
      {==}
    case Bk.Term.All{_, _, _}:
      {==}
    case Bk.Term.Lam{_, _}:
      {==}
    case Bk.Term.App{_, _, _}:
      {==}
    case Bk.Term.Sig{_, _, _}:
      {==}
    case Bk.Term.Tup{_, _, _}:
      {==}
    case Bk.Term.Prj{_}:
      {==}
    case Bk.Term.Enu{_}:
      {==}
    case Bk.Term.Lab{_}:
      {==}
    case Bk.Term.Mat{_, _, _}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{_, _, _}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{_, _, _}:
      {==}

def ev.quan_live_ne0(q: Bk.Quan) -> {U32.is_ne(Mc.Img.quan(q), 0) == El.Quan.live(q) : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def ev.entry4_eq(+x: Hp.Cx, +m: Cr.Cir.Cells, +t: Bk.Term, +himg: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_ne(Hp.Fd(4n, m, U32.add(Mc.I.table(), Hp.V.tag(t))), 0) == A.AM.former(t) : Bool}:
  +tg = Hp.V.tag(t)
  +ct = U32.add(Mc.I.table(), tg)
  +htbl = I.img.table(x, m, tg, himg, ev.tag_lt19(t))
  +p4 = U32.is_eq(Hp.Fd(2n, m, ct), Hs.Tbl.mask(tg)) &&
    Nat.is_eq(U32.to_nat(U32.and(Hp.Fd(3n, m, ct), 3)), Hs.Tbl.bind(tg, 2n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, ct), 2n), 3)), Hs.Tbl.bind(tg, 3n)) &&
    Nat.is_eq(U32.to_nat(U32.and(U32.shrn(Hp.Fd(3n, m, ct), 4n), 3)), Hs.Tbl.bind(tg, 4n))
  +hbeq = K.bool.and_r(p4, Hp.V.beq(U32.is_ne(Hp.Fd(4n, m, ct), 0), Hs.Tbl.former(tg)), htbl)
  Equal.trans(Bool, U32.is_ne(Hp.Fd(4n, m, ct), 0), Hs.Tbl.former(tg), A.AM.former(t),
    ev.beq_ok(U32.is_ne(Hp.Fd(4n, m, ct), 0), Hs.Tbl.former(tg), hbeq), ev.tbl_former_eq(t))

def ev.tbl_is_cell(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +hfix: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.is_cell(st, U32.add(Mc.I.table(), Hp.V.tag(t))) == True{} : Bool}:
  +ct = U32.add(Mc.I.table(), Hp.V.tag(t))
  +h290 = ev.imgok_290(x, Lg.St.cells(st), ev.fix_imgok(x, st, hfix))
  +hle = ev.u32_le_trans(ct, 290, Hp.Cx.im(x), ev.tbl_cell_le290(t), h290)
  +hle2 = {(%ev.fix_im(x, st, hfix) : {U32.is_le(ct, _) == True{} : Bool}; hle) :
    {U32.is_le(ct, Lg.St.image(st)) == True{} : Bool}}
  K.bool.or_l(Bool.not(U32.is_zero(ct)) && U32.is_le(ct, Lg.St.image(st)),
    U32.is_le(Lg.St.first(st), ct) && U32.is_lt(ct, Lg.St.next(st)),
    K.bool.and_i(Bool.not(U32.is_zero(ct)), U32.is_le(ct, Lg.St.image(st)), ev.tbl_cell_nz(t), hle2))

# Section 6: Exact M.inc helper (preserves all cell fields 0, 2, 3, 4 everywhere)
# -------------------------------------------------------------------------------

def ev.inc_st(+st: Cr.Cir.State, +c: U32) -> Cr.Cir.State:
  Bool.pick(Cr.Cir.State, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), st,
    Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))

def ev.exec_inc_inner_b(fl: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +enot2: {Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st) == Some{Bool.to_u32(U32.is_zero(Bool.to_u32(fl)))} : Maybe<&2, U32>}) ->
  {Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st) ==
    Cr.Cir.Out.next{Bool.pick(Cr.Cir.State, fl, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))} : Cr.Cir.Out}:
  match fl:
    case True{}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st), Some{0}, enot2) :
        {Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
          u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{st} : Cr.Cir.Out}
      {==}
    case False{}:
      +ef1 = ev.eval_field(1n, Mc.M.g(r), st, c, hr, hc)
      +eadd = ev.eval_op(Wa.Wasm.Op.add{}, Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1), st, Hp.Fd(1n, Lg.St.cells(st), c), 1, ef1, {==})
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st), Some{1}, enot2) :
        {Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), st),
          u => Cr.Cir.Out.next{st}) ==
          Cr.Cir.Out.next{Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))} : Cr.Cir.Out}
      Lg.exec.store(0n, 1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)), st, c,
        U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1), hr, eadd, hc)

def ev.exec_inc_inner(+fl: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +hz: {U32.is_zero(c) == False{} : Bool},
  +efl: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == fl : Bool}) ->
  {Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st) ==
    Cr.Cir.Out.next{Bool.pick(Cr.Cir.State, fl, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))} : Cr.Cir.Out}:
  +eflag = ev.eval_flag(r, Mc.F.static(), st, c, hr, hc)
  +enot = ev.eval_eqz(Mc.M.flag(Mc.M.g(r), Mc.F.static()), st, Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())), eflag)
  +enot2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())), st),
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()))))},
    Some{Bool.to_u32(U32.is_zero(Bool.to_u32(fl)))}, enot,
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(U32.is_zero(Bool.to_u32(z)))},
      Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), fl, efl))
  ev.exec_inc_inner_b(fl, r, st, c, hr, hc, enot2)

def ev.exec_inc_outer_b(z: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +ez: {U32.is_zero(c) == z : Bool}) ->
  {Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
    Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
    u => Cr.Cir.Out.next{st}) ==
    Cr.Cir.Out.next{Bool.pick(Cr.Cir.State, z || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), st,
      Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))} : Cr.Cir.Out}:
  match z:
    case True{}:
      {==}
    case False{}:
      ev.exec_inc_inner(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), r, st, c, hr, hc, ez, {==})

def ev.exec_inc_outer(+z: Bool, +r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  +ez: {U32.is_zero(c) == z : Bool}) ->
  {Cr.Cir.exec(0n, Mc.M.inc(r), st) == Cr.Cir.Out.next{ev.inc_st(st, c)} : Cr.Cir.Out}:
  +ene = ev.eval_op(Wa.Wasm.Op.ne{}, Mc.M.g(r), Mc.M.c(0), st, c, 0, hr, {==})
  +ez2 = Equal.trans(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), U32.is_zero(c), z, ev.zero_ne0(c), ez)
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(r), Mc.M.c(0)), st), Some{Bool.to_u32(U32.is_ne(c, 0))}, ene) :
    {Cr.Cir.exec.if(_, u => Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{ev.inc_st(st, c)} : Cr.Cir.Out}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(c, 0))), z, ez2) :
    {Cr.Cir.exec.if.of(_, u => Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      u => Cr.Cir.Out.next{st}) == Cr.Cir.Out.next{ev.inc_st(st, c)} : Cr.Cir.Out}
  %Equal.sym(Bool, U32.is_zero(c), z, ez) :
    {Cr.Cir.exec.if.of(z, u => Cr.Cir.exec(0n, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), st),
      u => Cr.Cir.Out.next{st}) ==
      Cr.Cir.Out.next{Bool.pick(Cr.Cir.State, _ || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), st,
        Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))} : Cr.Cir.Out}
  ev.exec_inc_outer_b(z, r, st, c, hr, hc, ez)

def ev.exec_inc(+r: Nat, +st: Cr.Cir.State, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool}) ->
  {Cr.Cir.exec(0n, Mc.M.inc(r), st) == Cr.Cir.Out.next{ev.inc_st(st, c)} : Cr.Cir.Out}:
  ev.exec_inc_outer(U32.is_zero(c), r, st, c, hr, hc, {==})

def ev.inc_post_from_any(+s: Cr.Cir.Stmt, +st: Cr.Cir.State, +st2: Cr.Cir.State, -Q: Cr.Cir.State -> Type,
  +ex: {Cr.Cir.exec(0n, s, st) == Cr.Cir.Out.next{st2} : Cr.Cir.Out},
  ha: Or({Cr.Cir.exec(0n, s, st) == Cr.Cir.Out.not_done{} : Cr.Cir.Out},
    Lg.Ok(Cr.Cir.exec(0n, s, st), Lg.Lim(st), 0n, Q, Lg.No))) -> Q(st2):
  match ha:
    case Inl{e}:
      ev.next_ne_nd(st2, Q(st2),
        Equal.trans(Cr.Cir.Out, Cr.Cir.Out.next{st2}, Cr.Cir.exec(0n, s, st), Cr.Cir.Out.not_done{},
          Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, s, st), Cr.Cir.Out.next{st2}, ex), e))
    case Inr{ok}:
      %ex : Lg.Ok(_, Lg.Lim(st), 0n, Q, Lg.No)
      ok

def ev.inc_exact(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hn: {Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool}) ->
  {Hp.H(x, ev.inc_st(st, c), L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) &&
    Nat.is_le(R.Stat(ev.inc_st(st, c)), R.Stat(st)) == True{} : Bool}:
  +hn12 = K.bool.and_l(Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L), hn)
  +hin = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.is(Hp.V.at(x, st, c, d), t),
    K.bool.and_l(Hp.V.Held(x, st, L, c, d, t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hn12))
  +hc = ev.in_is_cell(x, st, L, rs, fs, chs, c, hs, hin)
  +st2 = ev.inc_st(st, c)
  +ex = ev.exec_inc(r, st, c, hr, hc)
  +Q = (u => {Hp.H(x, u, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, u, L, []) &&
    U32.is_eq(Lg.St.next(u), Lg.St.next(st)) && Nat.is_le(R.Stat(u), R.Stat(st)) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(u)) == True{} : Bool})
  +tinc = R.inc.spec(x, st, L, rs, fs, chs, r, c, d, t, hs, hr, hn, hb)
  +hq0 = ev.inc_post_from_any(Mc.M.inc(r), st, st2, Q, ex, Lg.tot.any(Mc.M.inc(r), st, 0n, Q, Lg.No, tinc, 0n))
  +p3 = Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, []) && U32.is_eq(Lg.St.next(st2), Lg.St.next(st))
  +p4 = p3 && Nat.is_le(R.Stat(st2), R.Stat(st))
  +hq = K.bool.and_l(p4, I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(st2)), hq0)
  +p2 = Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(st, st2, L, [])
  +hh2 = K.bool.and_l(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(st, st2, L, []),
    K.bool.and_l(p2, U32.is_eq(Lg.St.next(st2), Lg.St.next(st)), K.bool.and_l(p3, Nat.is_le(R.Stat(st2), R.Stat(st)), hq)))
  +hstat = K.bool.and_r(p3, Nat.is_le(R.Stat(st2), R.Stat(st)), hq)
  K.bool.and_i(Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), Nat.is_le(R.Stat(st2), R.Stat(st)), hh2, hstat)

# Frame laws of ev.inc_st (all registers, next/first/image/nregs, all fields k != 1n)
# -----------------------------------------------------------------------------------

def ev.inc_reg(+st: Cr.Cir.State, +c: U32, +q: Nat) -> {Lg.Reg(ev.inc_st(st, c), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  K.bool.case(U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Lg.Reg(ev.inc_st(st, c), q) == Lg.Reg(st, q) : Maybe<&2, U32>},
    ht => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
      {Lg.Reg(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))), q) == Lg.Reg(st, q) : Maybe<&2, U32>};
      {==}),
    hf => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
      {Lg.Reg(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))), q) == Lg.Reg(st, q) : Maybe<&2, U32>};
      Lg.reg.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1), q)))

def ev.inc_next(+st: Cr.Cir.State, +c: U32) -> {Lg.St.next(ev.inc_st(st, c)) == Lg.St.next(st) : U32}:
  K.bool.case(U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Lg.St.next(ev.inc_st(st, c)) == Lg.St.next(st) : U32},
    ht => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
      {Lg.St.next(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) == Lg.St.next(st) : U32};
      {==}),
    hf => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
      {Lg.St.next(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) == Lg.St.next(st) : U32};
      Lg.next.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))))

def ev.store_first(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.first(Lg.St.store(st, k, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.store_image(st: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.image(Lg.St.store(st, k, c, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def ev.inc_first(+st: Cr.Cir.State, +c: U32) -> {Lg.St.first(ev.inc_st(st, c)) == Lg.St.first(st) : U32}:
  K.bool.case(U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Lg.St.first(ev.inc_st(st, c)) == Lg.St.first(st) : U32},
    ht => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
      {Lg.St.first(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) == Lg.St.first(st) : U32};
      {==}),
    hf => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
      {Lg.St.first(Bool.pick(Cr.Cir.State, _, st, Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1)))) == Lg.St.first(st) : U32};
      ev.store_first(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))))

def ev.inc_agree(+cs: List<&2, U32>, +st: Cr.Cir.State, +c: U32) ->
  {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c))) == True{} : Bool}:
  K.bool.case(U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
    {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c))) == True{} : Bool},
    ht => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), True{}, ht) :
      {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(Bool.pick(Cr.Cir.State, _, st,
        Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))))) == True{} : Bool};
      Hp.agree.refl(cs, Lg.St.cells(st))),
    hf => (%Equal.sym(Bool, U32.is_zero(c) || Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), False{}, hf) :
      {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(Bool.pick(Cr.Cir.State, _, st,
        Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))))) == True{} : Bool};
      %Equal.sym(Cr.Cir.Cells, Lg.St.cells(Lg.St.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))),
        Cr.Cir.Cells.set(Lg.St.cells(st), c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(Lg.St.cells(st), c),
          U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))),
        Lg.cells.store(st, 1n, c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))) :
        {Hp.Agree(cs, Lg.St.cells(st), _) == True{} : Bool};
      Hp.agree.store1(cs, Lg.St.cells(st), c, U32.add(Hp.Fd(1n, Lg.St.cells(st), c), 1))))

def ev.inc_same(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.V.same(Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c)), p) == True{} : Bool}:
  K.bool.and_l(Hp.V.same(Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c)), p), True{}, ev.inc_agree([p], st, c))

def ev.inc_fd0(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.Fd(0n, Lg.St.cells(ev.inc_st(st, c)), p) == Hp.Fd(0n, Lg.St.cells(st), p) : U32}:
  +hs = ev.inc_same(st, c, p)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(ev.inc_st(st, c))
  +s3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)) &&
    U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), U32.is_eq(Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p)), hs)
  +s2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)),
    U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), s3)
  SB.U32.eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)), U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)), s2))

def ev.inc_fd2(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.Fd(2n, Lg.St.cells(ev.inc_st(st, c)), p) == Hp.Fd(2n, Lg.St.cells(st), p) : U32}:
  +hs = ev.inc_same(st, c, p)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(ev.inc_st(st, c))
  +s3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)) &&
    U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), U32.is_eq(Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p)), hs)
  +s2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)),
    U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), s3)
  SB.U32.eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)), U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)), s2))

def ev.inc_fd3(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.Fd(3n, Lg.St.cells(ev.inc_st(st, c)), p) == Hp.Fd(3n, Lg.St.cells(st), p) : U32}:
  +hs = ev.inc_same(st, c, p)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(ev.inc_st(st, c))
  +s3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)) &&
    U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), U32.is_eq(Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p)), hs)
  SB.U32.eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)),
      U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), s3))

def ev.inc_fd4(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.Fd(4n, Lg.St.cells(ev.inc_st(st, c)), p) == Hp.Fd(4n, Lg.St.cells(st), p) : U32}:
  +hs = ev.inc_same(st, c, p)
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(ev.inc_st(st, c))
  SB.U32.eq(Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p),
    K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, p), Hp.Fd(0n, m, p)) && U32.is_eq(Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p)) &&
      U32.is_eq(Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p)), U32.is_eq(Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p)), hs))

def ev.inc_v_mask(+st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.V.mask(Lg.St.cells(ev.inc_st(st, c)), p) == Hp.V.mask(Lg.St.cells(st), p) : U32}:
  Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(U32.and(z, Mc.F.build()), 0),
    U32.and(Hs.Tbl.mask(U32.and(z, 63)), U32.not(U32.shrn(U32.and(z, 57344), 13n))), Hs.Tbl.mask(U32.and(z, 63))),
    Hp.Fd(0n, Lg.St.cells(ev.inc_st(st, c)), p), Hp.Fd(0n, Lg.St.cells(st), p), ev.inc_fd0(st, c, p))

def ev.inc_v_cells(g: Nat, +st: Cr.Cir.State, +c: U32, +p: U32) ->
  {Hp.V.cells(g, Lg.St.cells(ev.inc_st(st, c)), p) == Hp.V.cells(g, Lg.St.cells(st), p) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n+(+f):
      +m = Lg.St.cells(st)
      +m2 = Lg.St.cells(ev.inc_st(st, c))
      +emk = ev.inc_v_mask(st, c, p)
      +e2 = Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)), Hp.V.cells(f, m2, Hp.Fd(2n, m, p)), Hp.V.cells(f, m, Hp.Fd(2n, m, p)),
        Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(2n, m2, p), Hp.Fd(2n, m, p), ev.inc_fd2(st, c, p)),
        ev.inc_v_cells(f, st, c, Hp.Fd(2n, m, p)))
      +e3 = Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)), Hp.V.cells(f, m2, Hp.Fd(3n, m, p)), Hp.V.cells(f, m, Hp.Fd(3n, m, p)),
        Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(3n, m2, p), Hp.Fd(3n, m, p), ev.inc_fd3(st, c, p)),
        ev.inc_v_cells(f, st, c, Hp.Fd(3n, m, p)))
      +e4 = Equal.trans(List<&2, U32>, Hp.V.cells(f, m2, Hp.Fd(4n, m2, p)), Hp.V.cells(f, m2, Hp.Fd(4n, m, p)), Hp.V.cells(f, m, Hp.Fd(4n, m, p)),
        Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(f, m2, z), Hp.Fd(4n, m2, p), Hp.Fd(4n, m, p), ev.inc_fd4(st, c, p)),
        ev.inc_v_cells(f, st, c, Hp.Fd(4n, m, p)))
      %emk : {Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
        Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, p)), [])))} ==
        Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, p)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, p)),
            Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, p)), [])))} : List<&2, U32>}
      %e2 : {Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
        Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, p)), [])))} ==
        Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), _,
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, p)),
            Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, p)), [])))} : List<&2, U32>}
      %e3 : {Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
        Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, p)), [])))} ==
        Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), _,
            Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, p)), [])))} : List<&2, U32>}
      %e4 : {Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
        Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, p)), [])))} ==
        Con{p, Hp.V.app(U32.and(Hp.V.mask(m2, p), 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, p)),
          Hp.V.app(U32.and(Hp.V.mask(m2, p), 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, p)),
            Hp.V.app(U32.and(Hp.V.mask(m2, p), 4), _, [])))} : List<&2, U32>}
      {==}

def ev.inc_v_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +p: U32) ->
  {Hp.V.in(x, ev.inc_st(st, c), L, p) == Hp.V.in(x, st, L, p) : Bool}:
  Equal.cong(U32, Bool, z => K.Mem(L, p) || (Bool.not(U32.is_zero(p)) && U32.is_le(p, Hp.Cx.im(x)) &&
    U32.is_ne(U32.and(z, Mc.F.static()), 0)),
    Hp.Fd(0n, Lg.St.cells(ev.inc_st(st, c)), p), Hp.Fd(0n, Lg.St.cells(st), p), ev.inc_fd0(st, c, p))

def ev.inc_v_at(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +p: U32, +d: Nat) ->
  {Hp.V.at(x, ev.inc_st(st, c), p, d) == Hp.V.at(x, st, p, d) : Maybe<&2, Bk.Term>}:
  +g = U32.to_nat(Lg.St.next(st))
  %Equal.sym(U32, Lg.St.next(ev.inc_st(st, c)), Lg.St.next(st), ev.inc_next(st, c)) :
    {Hp.V.tm(U32.to_nat(_), x, Lg.St.cells(ev.inc_st(st, c)), p, d) == Hp.V.tm(g, x, Lg.St.cells(st), p, d) : Maybe<&2, Bk.Term>}
  Hp.view.frame(g, x, Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c)), p, d,
    ev.inc_agree(Hp.V.cells(g, Lg.St.cells(st), p), st, c))

def ev.inc_v_rc(+st: Cr.Cir.State, +c: U32, +p: U32, +d: Nat) ->
  {Hp.V.rc(U32.to_nat(Lg.St.next(ev.inc_st(st, c))), Lg.St.cells(ev.inc_st(st, c)), p, d) ==
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d) : Bool}:
  +g = U32.to_nat(Lg.St.next(st))
  %Equal.sym(U32, Lg.St.next(ev.inc_st(st, c)), Lg.St.next(st), ev.inc_next(st, c)) :
    {Hp.V.rc(U32.to_nat(_), Lg.St.cells(ev.inc_st(st, c)), p, d) == Hp.V.rc(g, Lg.St.cells(st), p, d) : Bool}
  Hp.view.rc_frame(g, Lg.St.cells(st), Lg.St.cells(ev.inc_st(st, c)), p, d,
    ev.inc_agree(Hp.V.cells(g, Lg.St.cells(st), p), st, c))

def ev.inc_all_in(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32) ->
  {Hp.V.all.in(cs, x, ev.inc_st(st, c), L) == Hp.V.all.in(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      %ev.inc_v_in(x, st, L, c, p) : {Hp.V.in(x, ev.inc_st(st, c), L, p) && Hp.V.all.in(rest, x, ev.inc_st(st, c), L) ==
        _ && Hp.V.all.in(rest, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Hp.V.in(x, ev.inc_st(st, c), L, p) && z,
        Hp.V.all.in(rest, x, ev.inc_st(st, c), L), Hp.V.all.in(rest, x, st, L),
        ev.inc_all_in(rest, x, st, L, c))

def ev.inc_keep_held_rc(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +p: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.Held(x, st, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L) == True{} : Bool}) ->
  {Hp.V.Held(x, ev.inc_st(st, c), L, p, d, u) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(ev.inc_st(st, c))), Lg.St.cells(ev.inc_st(st, c)), p, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(ev.inc_st(st, c))), Lg.St.cells(ev.inc_st(st, c)), p), x, ev.inc_st(st, c), L) == True{} : Bool}:
  +st2 = ev.inc_st(st, c)
  +ecells = Equal.trans(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st2), p), Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p),
    Equal.cong(U32, List<&2, U32>, z => Hp.V.cells(U32.to_nat(z), Lg.St.cells(st2), p), Lg.St.next(st2), Lg.St.next(st), ev.inc_next(st, c)),
    ev.inc_v_cells(U32.to_nat(Lg.St.next(st)), st, c, p))
  %Equal.sym(List<&2, U32>, Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p),
    Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), ecells) :
    {Hp.V.Held(x, st2, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d) &&
      Hp.V.all.in(_, x, st2, L) == True{} : Bool}
  %Equal.sym(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st2, L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L),
    ev.inc_all_in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L, c)) :
    {Hp.V.Held(x, st2, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d) && _ == True{} : Bool}
  %Equal.sym(Bool, Hp.V.in(x, st2, L, p), Hp.V.in(x, st, L, p), ev.inc_v_in(x, st, L, c, p)) :
    {_ && Hp.V.is(Hp.V.at(x, st2, p, d), u) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L) == True{} : Bool}
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.at(x, st2, p, d), Hp.V.at(x, st, p, d), ev.inc_v_at(x, st, c, p, d)) :
    {Hp.V.in(x, st, L, p) && Hp.V.is(_, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L) == True{} : Bool}
  %Equal.sym(Bool, Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d),
    Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d), ev.inc_v_rc(st, c, p, d)) :
    {Hp.V.Held(x, st, L, p, d, u) && _ &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L) == True{} : Bool}
  h

def ev.set_keep_held_rc(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: U32, +L: List<&2, U32>, +p: U32, +d: Nat, +u: Bk.Term,
  +h: {Hp.V.Held(x, st, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L) == True{} : Bool}) ->
  {Hp.V.Held(x, Lg.St.set(st, r, v), L, p, d, u) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), p, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(Lg.St.set(st, r, v))), Lg.St.cells(Lg.St.set(st, r, v)), p), x, Lg.St.set(st, r, v), L) == True{} : Bool}:
  +st2 = Lg.St.set(st, r, v)
  %Equal.sym(Bool, Hp.V.Held(x, st2, L, p, d, u), Hp.V.Held(x, st, L, p, d, u), ev.set_v_held(x, st, r, v, L, p, d, u)) :
    {_ && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), p), x, st2, L) == True{} : Bool}
  %Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), Lg.next.set(st, r, v)) :
    {Hp.V.Held(x, st, L, p, d, u) && Hp.V.rc(U32.to_nat(_), Lg.St.cells(st2), p, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(_), Lg.St.cells(st2), p), x, st2, L) == True{} : Bool}
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st), Lg.cells.set(st, r, v)) :
    {Hp.V.Held(x, st, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), _, p, d) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), _, p), x, st2, L) == True{} : Bool}
  %Equal.sym(Bool, Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st2, L),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, L),
    ev.set_all_in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), x, st, r, v, L)) :
    {Hp.V.Held(x, st, L, p, d, u) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p, d) && _ == True{} : Bool}
  h

# Section 7: Budget, Need, and Next.mem arithmetic
# ------------------------------------------------

def ev.plug_size_le(fr: A.AF, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t))):
  match fr:
    case A.AF{A.FK.arg{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.val{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.fun{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))
    case A.AF{A.FK.let{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.tupb{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.tupa{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))
    case A.AF{A.FK.rwt{}, _, _, +a, +b}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))),
        N.le_add_r(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(b))))
    case A.AF{A.FK.minb{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(t), Pg.Term.size(a)), N.le_add_r(Pg.Term.size(t), Pg.Term.size(a)))
    case A.AF{A.FK.mina{}, _, _, +a, _}:
      N.le_succ(Pg.Term.size(t), Nat.add(Pg.Term.size(a), Pg.Term.size(t)), N.le_add_l(Pg.Term.size(a), Pg.Term.size(t)))

def ev.plugs_size_le(fs: List<&2, A.AF>, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plugs(fs, t))):
  match fs:
    case Nil{}:
      N.le_refl(Pg.Term.size(t))
    case Con{+fr, +rest}:
      N.le_trans(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t)), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
        ev.plug_size_le(fr, t), ev.plugs_size_le(rest, A.AF.plug(fr, t)))

def ev.le_mul3(+a: Nat) -> N.Le(a, Nat.mul(3n, a)):
  N.le_add_r(a, Nat.mul(2n, a))

def ev.add2_le_mul3(+a: Nat) -> N.Le(Nat.add(a, a), Nat.mul(3n, a)):
  N.add_mono(a, a, a, Nat.mul(2n, a), N.le_refl(a), N.le_add_r(a, Nat.mul(1n, a)))

def ev.need_ge_1(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +iv: {R.MInv(x, st, s) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s)):
  +ds = Hp.Cx.ds(x)
  +T = A.AS.term(s)
  +sz = Pg.Term.size(T)
  +mx = Nat.max(sz, Me.StepSize(ds, T))
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), sz), Me.live.le(x, st, s, iv))
  +h1 = N.le_rw_r(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+Nat.add(Me.Stat(st), sz), Nat.add(Me.Stat(st), 1n+sz),
    Equal.sym(Nat, Nat.add(Me.Stat(st), 1n+sz), 1n+Nat.add(Me.Stat(st), sz), N.add_succ_r(Me.Stat(st), sz)), hlive)
  +hsz = N.le_trans(sz, mx, Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))),
    ev.max_l(sz, Me.StepSize(ds, T)),
    N.le_trans(mx, Nat.mul(3n, mx), Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))),
      ev.le_mul3(mx), N.le_add_r(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds)))))
  +hrest = N.add_mono(1n, 16n, sz, Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))), Unit{}, hsz)
  N.le_trans(1n+List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), 1n+sz), Me.Need(ds, st, s), h1,
    N.add_mono(Me.Stat(st), Me.Stat(st), 1n+sz,
      Nat.add(16n, Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds)))), N.le_refl(Me.Stat(st)), hrest))

def ev.need_ge_unlet(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +L2: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}) == True{} : Bool},
  +hl2: {Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}) ->
  N.Le(Nat.add(List.length(&2, U32, L2), Nat.add(1n, Pg.Term.size(f))),
    Me.Need(Hp.Cx.ds(x), st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs})):
  +s = A.AS{False{}, Bk.Term.Let{q, v, f}, fs}
  +ds = Hp.Cx.ds(x)
  +T = A.AS.term(s)
  +sz = Pg.Term.size(T)
  +mx = Nat.max(sz, Me.StepSize(ds, T))
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), sz), Me.live.le(x, st, s, iv))
  +hfle = N.le_trans(Pg.Term.size(f), Pg.Term.size(Bk.Term.Let{q, v, f}), sz,
    N.le_succ(Pg.Term.size(f), Nat.add(Pg.Term.size(v), Pg.Term.size(f)), N.le_add_l(Pg.Term.size(v), Pg.Term.size(f))),
    ev.plugs_size_le(fs, Bk.Term.Let{q, v, f}))
  +ha = N.le_trans(List.length(&2, U32, L2), 1n+List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), 1n+sz),
    N.toLe(List.length(&2, U32, L2), 1n+List.length(&2, U32, Hp.V.Live(st)), hl2),
    N.le_rw_r(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+Nat.add(Me.Stat(st), sz), Nat.add(Me.Stat(st), 1n+sz),
      Equal.sym(Nat, Nat.add(Me.Stat(st), 1n+sz), 1n+Nat.add(Me.Stat(st), sz), N.add_succ_r(Me.Stat(st), sz)), hlive))
  +hsum = N.add_mono(List.length(&2, U32, L2), Nat.add(Me.Stat(st), 1n+sz), 1n+Pg.Term.size(f), 1n+sz, ha, hfle)
  +eassoc = N.add_assoc(Me.Stat(st), 1n+sz, 1n+sz)
  +etwo = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(sz, 1n+sz), 1n+Nat.add(sz, sz), N.add_succ_r(sz, sz))
  +erear = Equal.trans(Nat, Nat.add(Nat.add(Me.Stat(st), 1n+sz), 1n+sz), Nat.add(Me.Stat(st), Nat.add(1n+sz, 1n+sz)),
    Nat.add(Me.Stat(st), 2n+Nat.add(sz, sz)), eassoc,
    Equal.cong(Nat, Nat, z => Nat.add(Me.Stat(st), z), Nat.add(1n+sz, 1n+sz), 2n+Nat.add(sz, sz), etwo))
  +hsum2 = N.le_rw_r(Nat.add(List.length(&2, U32, L2), 1n+Pg.Term.size(f)), Nat.add(Nat.add(Me.Stat(st), 1n+sz), 1n+sz),
    Nat.add(Me.Stat(st), 2n+Nat.add(sz, sz)), erear, hsum)
  +h2sz = N.le_trans(Nat.add(sz, sz), Nat.add(mx, mx), Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))),
    N.add_mono(sz, mx, sz, mx, ev.max_l(sz, Me.StepSize(ds, T)), ev.max_l(sz, Me.StepSize(ds, T))),
    N.le_trans(Nat.add(mx, mx), Nat.mul(3n, mx), Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))),
      ev.add2_le_mul3(mx), N.le_add_r(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds)))))
  +hrest = N.add_mono(2n, 16n, Nat.add(sz, sz), Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds))), Unit{}, h2sz)
  N.le_trans(Nat.add(List.length(&2, U32, L2), 1n+Pg.Term.size(f)), Nat.add(Me.Stat(st), 2n+Nat.add(sz, sz)),
    Me.Need(ds, st, s), hsum2,
    N.add_mono(Me.Stat(st), Me.Stat(st), 2n+Nat.add(sz, sz),
      Nat.add(16n, Nat.add(Nat.mul(3n, mx), Nat.mul(3n, Me.Defs.big(ds)))), N.le_refl(Me.Stat(st)), hrest))

def ev.bytes_le_budget(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +k: Nat,
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s))) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +n = Pg.Term.size(A.AS.term(s))
  +h1 = N.mul_mono_r(20n, Nat.add(fi, k), Nat.add(fi, nd), N.add_mono(fi, fi, k, nd, N.le_refl(fi), hk))
  +h2 = N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), nd), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n),
    h1, N.le_add_r(I.Cells.bytes(Hp.Cx.fi(x), nd), n))
  ev.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)),
    N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Me.Budget(x, st, s),
      h2, ev.max_l(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Nat.add(Nat.mul(20n, U32.to_nat(Lg.St.next(st))), n))))

def ev.hw_chain(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +k1: Nat, +k2: Nat, +K: Nat,
  +h1: {R.Hw(st, st1, fi, k1) == True{} : Bool},
  +h2: {R.Hw(st1, st2, fi, k2) == True{} : Bool},
  hk1: N.Le(k1, K), hk2: N.Le(k2, K)) -> {R.Hw(st, st2, fi, K) == True{} : Bool}:
  +n0 = U32.to_nat(Lg.St.next(st))
  +n1 = U32.to_nat(Lg.St.next(st1))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +f0 = U32.to_nat(fi)
  +mx = Nat.max(n0, Nat.add(f0, K))
  +l1 = N.le_trans(n1, Nat.max(n0, Nat.add(f0, k1)), mx, N.toLe(n1, Nat.max(n0, Nat.add(f0, k1)), h1),
    ev.max_mono(n0, Nat.add(f0, k1), n0, Nat.add(f0, K), N.le_refl(n0), N.add_mono(f0, f0, k1, K, N.le_refl(f0), hk1)))
  +l2 = N.le_trans(n2, Nat.max(n1, Nat.add(f0, k2)), mx, N.toLe(n2, Nat.max(n1, Nat.add(f0, k2)), h2),
    ev.max_le(n1, Nat.add(f0, k2), mx, l1,
      N.le_trans(Nat.add(f0, k2), Nat.add(f0, K), mx, N.add_mono(f0, f0, k2, K, N.le_refl(f0), hk2), ev.max_r(n0, Nat.add(f0, K)))))
  ev.fromT(Nat.is_le(n2, mx), l2)

def ev.hw_to_next_mem(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +s: A.AS, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hhw: {R.Hw(st, st2, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool}) ->
  {Mv.Next.mem(x, st, s, st2) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +n0 = U32.to_nat(Lg.St.next(st))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +h1 = ev.sub_mono(n2, Nat.max(n0, Nat.add(fi, k)), fi, N.toLe(n2, Nat.max(n0, Nat.add(fi, k)), hhw))
  +e1 = Equal.trans(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi),
    Nat.max(Nat.sub(n0, fi), Nat.sub(Nat.add(fi, k), fi)), Nat.max(Nat.sub(n0, fi), k),
    ev.sub_max(n0, Nat.add(fi, k), fi),
    Equal.cong(Nat, Nat, z => Nat.max(Nat.sub(n0, fi), z), Nat.sub(Nat.add(fi, k), fi), k, ev.sub_add_cancel(fi, k)))
  +h2 = N.le_trans(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), k), Nat.max(Nat.sub(n0, fi), nd),
    N.le_rw_r(Nat.sub(n2, fi), Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi), Nat.max(Nat.sub(n0, fi), k), e1, h1),
    ev.max_mono(Nat.sub(n0, fi), k, Nat.sub(n0, fi), nd, N.le_refl(Nat.sub(n0, fi)), hk))
  +h3 = {(%ef1 : N.Le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.sub(n0, U32.to_nat(_)), nd)); h2) :
    N.Le(Nat.sub(n2, U32.to_nat(Lg.St.first(st))), Nat.max(Me.Mem.cells(st), nd))}
  +h4 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    N.Le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Me.Mem.cells(st), nd)); h3) :
    N.Le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd))}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)),
    hstat, ev.fromT(Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)), h4))

def ev.same_next_mem(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +s: A.AS,
  +enx: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +ef2: {Lg.St.first(st2) == Lg.St.first(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool}) ->
  {Mv.Next.mem(x, st, s, st2) == True{} : Bool}:
  +hmem = ev.fromT(Nat.is_le(Me.Mem.cells(st), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))),
    ev.max_l(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s)))
  +hmem2 = {(%Equal.sym(U32, Lg.St.next(st2), Lg.St.next(st), enx) :
    {Nat.is_le(Nat.sub(U32.to_nat(_), U32.to_nat(Lg.St.first(st))), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))) == True{} : Bool}; hmem) :
    {Nat.is_le(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.first(st))), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))) == True{} : Bool}}
  +hmem3 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    {Nat.is_le(Nat.sub(U32.to_nat(Lg.St.next(st2)), U32.to_nat(_)), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))) == True{} : Bool}; hmem2) :
    {Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))) == True{} : Bool}}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)),
    Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))), hstat, hmem3)

# Section 8: Tot combinators and M.ev prefix / dispatch
# -----------------------------------------------------

def ev.tot_nop(+st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, q: Q(st)) ->
  Lg.Tot(Cr.Cir.Stmt.nop{}, st, b, Q, H):
  (0n, q)

def ev.tot_halt(+k: U32, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, h: H(k, st)) ->
  Lg.Tot(Cr.Cir.Stmt.halt{k}, st, b, Q, H):
  (0n, h)

def ev.tot_set(+r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, q: Q(Lg.St.set(st, r, v))) ->
  Lg.Tot(Cr.Cir.Stmt.set{r, e}, st, b, Q, H):
  (0n, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Cr.Cir.Stmt.set{r, e}, st), Cr.Cir.Out.next{Lg.St.set(st, r, v)},
    Lg.exec.set(0n, r, e, st, v, he, hr)) : Lg.Ok(_, Lg.Lim(st), b, Q, H); q))

def ev.tot_seq_set(+r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  next: Lg.Tot(rest, Lg.St.set(st, r, v), b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, st, b, Q, H):
  Lg.tot.seq(Cr.Cir.Stmt.set{r, e}, rest, st, b, Q, H,
    ev.tot_set(r, e, st, b, u => Lg.Tot(rest, u, b, Q, H), H, v, he, hr, next))

def ev.tot_seq_inc(+r: Nat, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +c: U32,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>}, +hc: {Lg.St.is_cell(st, c) == True{} : Bool},
  next: Lg.Tot(rest, ev.inc_st(st, c), b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.inc(r), rest}, st, b, Q, H):
  +t1 = {(0n, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec(0n, Mc.M.inc(r), st), Cr.Cir.Out.next{ev.inc_st(st, c)},
    ev.exec_inc(r, st, c, hr, hc)) : Lg.Ok(_, Lg.Lim(st), b, u => Lg.Tot(rest, u, b, Q, H), H); next)) :
    Lg.Tot(Mc.M.inc(r), st, b, u => Lg.Tot(rest, u, b, Q, H), H)}
  Lg.tot.seq(Mc.M.inc(r), rest, st, b, Q, H, t1)

def ev.tot_seq_nop(+a: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, t: Lg.Tot(a, st, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.nop{}}, st, b, Q, H):
  Lg.tot.seq(a, Cr.Cir.Stmt.nop{}, st, b, Q, H,
    Lg.tot.wk(a, st, b, b, Q, u => Lg.Tot(Cr.Cir.Stmt.nop{}, u, b, Q, H), H, H,
      ev.le_refl(b), +u => q => ev.tot_nop(u, b, Q, H, q), k => u => h => h, t))

def ev.tot_seq_rout(+a: Cr.Cir.Stmt, +rest: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -Q1: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  t1: Lg.Tot(a, st, b1, Q1, Lg.No),
  k: @+u: Cr.Cir.State -> Q1(u) -> Lg.Tot(rest, u, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.seq{a, rest}, st, b, Q, H):
  Lg.tot.seq(a, rest, st, b, Q, H,
    Lg.tot.wk(a, st, b1, b, Q1, u => Lg.Tot(rest, u, b, Q, H), Lg.No, H, hb, k,
      j => u => e => Empty.absurd(H(j, u), e), t1))

def ev.tot_if_t(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == False{} : Bool}, ty: Lg.Tot(y, st, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), False{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); ty))

def ev.tot_if_f(+c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  +hz: {U32.is_zero(v) == True{} : Bool}, tn: Lg.Tot(n, st, b, Q, H)) ->
  Lg.Tot(Cr.Cir.Stmt.if{c, y, n}, st, b, Q, H):
  Lg.tot.if(c, y, n, st, b, Q, H, v, he,
    (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot(Bool.pick(Cr.Cir.Stmt, _, n, y), st, b, Q, H); tn))

# Tag dispatch if-chain inside M.ev (after the value check)
def ev.tag_chain() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.app())), Mc.M.ev.app(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(),
    Mc.M.halt(2))))))))

def ev.tot_tag_eq(+tg: U32, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +et: {Lg.Reg(st, Mc.R.tag()) == Some{tg} : Maybe<&2, U32>},
  ty: Lg.Tot(y, st, b, Q, H)) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(tg)), y, n), st, b, Q, H):
  +ev0 = ev.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(tg), st, tg, tg, et, {==})
  +ev1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(tg)), st),
    Some{Bool.to_u32(U32.is_eq(tg, tg))}, Some{1}, ev0,
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, tg), True{}, ev.u32_eq_refl(tg)))
  ev.tot_if_t(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(tg)), y, n, st, b, Q, H, 1, ev1, {==}, ty)

def ev.tot_tag_ne(+tg: U32, +k: U32, +y: Cr.Cir.Stmt, +n: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +et: {Lg.Reg(st, Mc.R.tag()) == Some{tg} : Maybe<&2, U32>},
  +hne: {U32.is_eq(tg, k) == False{} : Bool},
  tn: Lg.Tot(n, st, b, Q, H)) ->
  Lg.Tot(Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(k)), y, n), st, b, Q, H):
  +ev0 = ev.eval_op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(k), st, tg, k, et, {==})
  +ev1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(k)), st),
    Some{Bool.to_u32(U32.is_eq(tg, k))}, Some{0}, ev0,
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(tg, k), False{}, hne))
  ev.tot_if_f(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(k)), y, n, st, b, Q, H, 0, ev1, {==}, tn)

# State after the first two sets of M.ev: c := focus, tag := tag(c)
def ev.st2(+st: Cr.Cir.State, +t: Bk.Term) -> Cr.Cir.State:
  +c = Lg.St.reg(st, Mc.R.focus())
  Lg.St.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), Hp.V.tag(t))

# Evaluate the value-check condition of M.ev in st2
def ev.eval_val_cond(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
    Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), ev.st2(st, t)) ==
    Some{U32.or(Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t)))} : Maybe<&2, U32>}:
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +tg = Hp.V.tag(t)
  +rs = {[Hp.Rt{c, 0n, t}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, rs, fs, []), iv)
  +hfix = ev.h_fix(x, st, L, rs, fs, [], hh)
  +hnregs = ev.fix_nregs(x, st, hfix)
  +himg = ev.fix_imgok(x, st, hfix)
  +hrts = ev.h_rts(x, st, L, rs, fs, [], hh)
  +hc0 = ev.rts_is_cell(x, st, c, 0n, t, [], hrts)
  +eat = ev.rts_at(x, st, c, 0n, t, [], hrts)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n, t, eat)
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +st2 = Lg.St.set(st1, Mc.R.tag(), tg)
  +hlc = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hnregs) : {Nat.is_lt(Mc.R.c(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.c(), Lg.St.nregs(st)) == True{} : Bool}}
  +hlt1 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n,
    Lg.nregs.set(st, Mc.R.c(), c), hnregs)) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  +erc1 = Lg.reg.set(st, Mc.R.c(), c, Mc.R.c(), hlc)
  +erc2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.c()), Lg.Reg(st1, Mc.R.c()), Some{c},
    Lg.reg.set(st1, Mc.R.tag(), tg, Mc.R.c(), hlt1), erc1)
  +ecells = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(st1), Lg.St.cells(st),
    Lg.cells.set(st1, Mc.R.tag(), tg), Lg.cells.set(st, Mc.R.c(), c))
  +hc2 = {(%Equal.sym(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st, c),
    Equal.trans(Bool, Lg.St.is_cell(st2, c), Lg.St.is_cell(st1, c), Lg.St.is_cell(st, c),
      ev.set_is_cell(st1, Mc.R.tag(), tg, c), ev.set_is_cell(st, Mc.R.c(), c, c))) : {_ == True{} : Bool}; hc0) :
    {Lg.St.is_cell(st2, c) == True{} : Bool}}
  +efl0 = ev.eval_flag(Mc.R.c(), Mc.F.value(), st2, c, erc2, hc2)
  +efl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()), st2),
    Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st2), c, Mc.F.value()))}, Some{Bool.to_u32(Mv.Vb(st))}, efl0,
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, m => Some{Bool.to_u32(Hp.Fl(m, c, Mc.F.value()))},
      Lg.St.cells(st2), Lg.St.cells(st), ecells))
  +etg2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.c())), st2),
    Some{Hp.Tg(Lg.St.cells(st2), c)}, Some{tg}, ev.eval_tag(Mc.R.c(), st2, c, erc2, hc2),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(st2), c)}, Some{Hp.Tg(Lg.St.cells(st), c)}, Some{tg},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, m => Some{Hp.Tg(m, c)}, Lg.St.cells(st2), Lg.St.cells(st), ecells),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), c), tg, etg)))
  +eidx = ev.eval_op(Wa.Wasm.Op.add{}, Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(Mc.R.c())), st2, Mc.I.table(), tg, {==}, etg2)
  +htcell0 = ev.tbl_is_cell(x, st, t, hfix)
  +htcell2 = {(%Equal.sym(Bool, Lg.St.is_cell(st2, U32.add(Mc.I.table(), tg)), Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)),
    Equal.trans(Bool, Lg.St.is_cell(st2, U32.add(Mc.I.table(), tg)), Lg.St.is_cell(st1, U32.add(Mc.I.table(), tg)),
      Lg.St.is_cell(st, U32.add(Mc.I.table(), tg)),
      ev.set_is_cell(st1, Mc.R.tag(), tg, U32.add(Mc.I.table(), tg)),
      ev.set_is_cell(st, Mc.R.c(), c, U32.add(Mc.I.table(), tg)))) : {_ == True{} : Bool}; htcell0) :
    {Lg.St.is_cell(st2, U32.add(Mc.I.table(), tg)) == True{} : Bool}}
  +eent = ev.eval_field(4n, Mc.M.add(Mc.M.c(Mc.I.table()), Mc.M.tag(Mc.M.g(Mc.R.c()))), st2,
    U32.add(Mc.I.table(), tg), eidx, htcell2)
  +ene0 = ev.eval_op(Wa.Wasm.Op.ne{}, Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0), st2,
    Hp.Fd(4n, Lg.St.cells(st2), U32.add(Mc.I.table(), tg)), 0, eent, {==})
  +ene = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(U32.is_ne(Hp.Fd(4n, Lg.St.cells(st2), U32.add(Mc.I.table(), tg)), 0))},
    Some{Bool.to_u32(A.AM.former(t))}, ene0,
    Equal.trans(Maybe<&2, U32>, Some{Bool.to_u32(U32.is_ne(Hp.Fd(4n, Lg.St.cells(st2), U32.add(Mc.I.table(), tg)), 0))},
      Some{Bool.to_u32(U32.is_ne(Hp.Fd(4n, Lg.St.cells(st), U32.add(Mc.I.table(), tg)), 0))},
      Some{Bool.to_u32(A.AM.former(t))},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, m => Some{Bool.to_u32(U32.is_ne(Hp.Fd(4n, m, U32.add(Mc.I.table(), tg)), 0))},
        Lg.St.cells(st2), Lg.St.cells(st), ecells),
      Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)},
        U32.is_ne(Hp.Fd(4n, Lg.St.cells(st), U32.add(Mc.I.table(), tg)), 0), A.AM.former(t), ev.entry4_eq(x, Lg.St.cells(st), t, himg))))
  ev.eval_op(Wa.Wasm.Op.or{}, Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
    Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2,
    Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t)), efl, ene)

# Common M.ev prefix for the non-value branch (enters ev.tag_chain at ev.st2(st, t))
def ev.prefix_step(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>, +o: A.AO,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +hv: {Mv.Vb(st) == False{} : Bool},
  +hf: {A.AM.former(t) == False{} : Bool},
  body: Lg.Tot(ev.tag_chain(), ev.st2(st, t), Me.Budget(x, st, A.AS{False{}, t, fs}),
    Mv.Next(x, st, A.AS{False{}, t, fs}, o), Mv.Halt(o))) ->
  Lg.Tot(Mc.M.ev(), st, Me.Budget(x, st, A.AS{False{}, t, fs}),
    Mv.Next(x, st, A.AS{False{}, t, fs}, o), Mv.Halt(o)):
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +tg = Hp.V.tag(t)
  +rs = {[Hp.Rt{c, 0n, t}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, rs, fs, []), iv)
  +hfix = ev.h_fix(x, st, L, rs, fs, [], hh)
  +hnregs = ev.fix_nregs(x, st, hfix)
  +hrts = ev.h_rts(x, st, L, rs, fs, [], hh)
  +hc0 = ev.rts_is_cell(x, st, c, 0n, t, [], hrts)
  +eat = ev.rts_at(x, st, c, 0n, t, [], hrts)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n, t, eat)
  +hlf = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hnregs) : {Nat.is_lt(Mc.R.focus(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)) == True{} : Bool}}
  +hlc = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hnregs) : {Nat.is_lt(Mc.R.c(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.c(), Lg.St.nregs(st)) == True{} : Bool}}
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +st2 = Lg.St.set(st1, Mc.R.tag(), tg)
  +hlt1 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n,
    Lg.nregs.set(st, Mc.R.c(), c), hnregs)) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  +erc1 = Lg.reg.set(st, Mc.R.c(), c, Mc.R.c(), hlc)
  +hc1 = {(%Equal.sym(Bool, Lg.St.is_cell(st1, c), Lg.St.is_cell(st, c), ev.set_is_cell(st, Mc.R.c(), c, c)) :
    {_ == True{} : Bool}; hc0) : {Lg.St.is_cell(st1, c) == True{} : Bool}}
  +etg1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.c())), st1),
    Some{Hp.Tg(Lg.St.cells(st1), c)}, Some{tg}, ev.eval_tag(Mc.R.c(), st1, c, erc1, hc1),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(st1), c)}, Some{Hp.Tg(Lg.St.cells(st), c)}, Some{tg},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, m => Some{Hp.Tg(m, c)}, Lg.St.cells(st1), Lg.St.cells(st), Lg.cells.set(st, Mc.R.c(), c)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), c), tg, etg)))
  +econd = ev.eval_val_cond(x, st, t, fs, iv)
  +hor = K.bool.or_f(Mv.Vb(st), A.AM.former(t), hv, hf)
  +hz = Equal.trans(Bool, U32.is_zero(U32.or(Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t)))),
    Bool.not(Bool.or(Mv.Vb(st), A.AM.former(t))), True{}, ev.not_or_u32(Mv.Vb(st), A.AM.former(t)),
    K.bool.not_f(Bool.or(Mv.Vb(st), A.AM.former(t)), hor))
  +tif = ev.tot_if_f(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
    Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))),
    Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain(), st2, B, Q, H,
    U32.or(Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t))), econd, hz, body)
  ev.tot_seq_set(Mc.R.c(), Mc.M.g(Mc.R.focus()),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.c()))),
      Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        Cr.Cir.Stmt.nop{}}},
    st, B, Q, H, c, Lg.reg.some(st, Mc.R.focus(), hlf), hlc,
    ev.tot_seq_set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.c())),
      Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        Cr.Cir.Stmt.nop{}},
      st1, B, Q, H, tg, etg1, hlt1,
      ev.tot_seq_nop(Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        st2, B, Q, H, tif)))

# Facts about ev.st2(st, t) from MInv(x, st, AS{False, t, fs})
# ------------------------------------------------------------

def ev.st2_h(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}) ->
  {Hp.H(x, ev.st2(st, t), Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}:
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +rs = {[Hp.Rt{c, 0n, t}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, rs, fs, []), iv)
  +hh1 = Hp.h.set(x, st, L, rs, fs, [], Mc.R.c(), c, hh, {==})
  Hp.h.set(x, Lg.St.set(st, Mc.R.c(), c), L, rs, fs, [], Mc.R.tag(), Hp.V.tag(t), hh1, {==})

def ev.st2_reg_c(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}) ->
  {Lg.Reg(ev.st2(st, t), Mc.R.c()) == Some{Lg.St.reg(st, Mc.R.focus())} : Maybe<&2, U32>}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, []), iv)
  +hn = ev.fix_nregs(x, st, ev.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, [], hh))
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +hlc = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hn) : {Nat.is_lt(Mc.R.c(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.c(), Lg.St.nregs(st)) == True{} : Bool}}
  +hlt = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n,
    Lg.nregs.set(st, Mc.R.c(), c), hn)) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  Equal.trans(Maybe<&2, U32>, Lg.Reg(ev.st2(st, t), Mc.R.c()), Lg.Reg(st1, Mc.R.c()), Some{c},
    Lg.reg.set(st1, Mc.R.tag(), Hp.V.tag(t), Mc.R.c(), hlt), Lg.reg.set(st, Mc.R.c(), c, Mc.R.c(), hlc))

def ev.st2_reg_tag(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}) ->
  {Lg.Reg(ev.st2(st, t), Mc.R.tag()) == Some{Hp.V.tag(t)} : Maybe<&2, U32>}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, []), iv)
  +hn = ev.fix_nregs(x, st, ev.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, [], hh))
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +hlt = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n,
    Lg.nregs.set(st, Mc.R.c(), c), hn)) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  Lg.reg.set(st1, Mc.R.tag(), Hp.V.tag(t), Mc.R.tag(), hlt)

def ev.st2_reg_mode(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool}) ->
  {Lg.Reg(ev.st2(st, t), Mc.R.mode()) == Some{0} : Maybe<&2, U32>}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +hm = ev.mb_eq(Lg.Reg(st, Mc.R.mode()), 0,
    K.bool.and_l(R.MInv.mode(st, False{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, []), iv)
  +hn = ev.fix_nregs(x, st, ev.h_fix(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, [], hh))
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +hlc = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hn) : {Nat.is_lt(Mc.R.c(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.c(), Lg.St.nregs(st)) == True{} : Bool}}
  +hlt = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n,
    Lg.nregs.set(st, Mc.R.c(), c), hn)) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  Equal.trans(Maybe<&2, U32>, Lg.Reg(ev.st2(st, t), Mc.R.mode()), Lg.Reg(st1, Mc.R.mode()), Some{0},
    Lg.reg.set(st1, Mc.R.tag(), Hp.V.tag(t), Mc.R.mode(), hlt),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{0},
      Lg.reg.set(st, Mc.R.c(), c, Mc.R.mode(), hlc), hm))

def ev.st2_stat(+st: Cr.Cir.State, +t: Bk.Term) -> {R.Stat(ev.st2(st, t)) == R.Stat(st) : Nat}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  Equal.trans(Nat, R.Stat(ev.st2(st, t)), R.Stat(st1), R.Stat(st),
    ev.set_stat(st1, Mc.R.tag(), Hp.V.tag(t)), ev.set_stat(st, Mc.R.c(), c))

def ev.st2_next(+st: Cr.Cir.State, +t: Bk.Term) -> {Lg.St.next(ev.st2(st, t)) == Lg.St.next(st) : U32}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  Equal.trans(U32, Lg.St.next(ev.st2(st, t)), Lg.St.next(st1), Lg.St.next(st),
    Lg.next.set(st1, Mc.R.tag(), Hp.V.tag(t)), Lg.next.set(st, Mc.R.c(), c))

def ev.st2_first(+st: Cr.Cir.State, +t: Bk.Term) -> {Lg.St.first(ev.st2(st, t)) == Lg.St.first(st) : U32}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  Equal.trans(U32, Lg.St.first(ev.st2(st, t)), Lg.St.first(st1), Lg.St.first(st),
    ev.set_first(st1, Mc.R.tag(), Hp.V.tag(t)), ev.set_first(st, Mc.R.c(), c))

# Common epilogue: dec(R.c()) then set(R.focus(), g(rf)), reaching Next(x, st, s, next(AS{False, ta, fs2}))
# ---------------------------------------------------------------------------------------------------------

def ev.finish_dec_cont(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st_pre: Cr.Cir.State, +st_d: Cr.Cir.State,
  +L: List<&2, U32>, +ca: U32, +ta: Bk.Term, +fs2: List<&2, A.AF>, +rf: Nat, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efp: {Lg.St.first(st_pre) == Lg.St.first(st) : U32},
  +erf: {Lg.Reg(st_pre, rf) == Some{ca} : Maybe<&2, U32>},
  +erm: {Lg.Reg(st_pre, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  +hrf_nscr: {K.Has(Mc.M.dec.scr(), rf) == False{} : Bool},
  +hhw: {R.Hw(st, st_pre, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat: {Nat.is_le(R.Stat(st_pre), R.Stat(st)) == True{} : Bool},
  pdec: &L2:List<&2, U32> -> {Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []) &&
    R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st_d), Lg.St.next(st_pre)) && Nat.is_le(R.Stat(st_d), R.Stat(st_pre)) &&
    I.ImgOK.agree(x, Lg.St.cells(st_pre), Lg.St.cells(st_d)) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(rf)), Cr.Cir.Stmt.nop{}},
    st_d, Me.Budget(x, st, s), Mv.Next(x, st, s, A.AO.next{A.AS{False{}, ta, fs2}}),
    Mv.Halt(A.AO.next{A.AS{False{}, ta, fs2}})):
  match pdec:
    case Tuple{+L2, +hd0}:
      +B = Me.Budget(x, st, s)
      +o = A.AO.next{A.AS{False{}, ta, fs2}}
      +Q = Mv.Next(x, st, s, o)
      +H = Mv.Halt(o)
      +p4 = Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []) && R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()) &&
        R.Shrunk(L2, L) && U32.is_eq(Lg.St.next(st_d), Lg.St.next(st_pre))
      +p5 = p4 && Nat.is_le(R.Stat(st_d), R.Stat(st_pre))
      +hd = K.bool.and_l(p5, I.ImgOK.agree(x, Lg.St.cells(st_pre), Lg.St.cells(st_d)), hd0)
      +p3 = Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []) && R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L)
      +p2 = Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []) && R.Kept(st_pre, st_d, L2, Mc.M.dec.scr())
      +hstat_d = K.bool.and_r(p4, Nat.is_le(R.Stat(st_d), R.Stat(st_pre)), hd)
      +enx_d = SB.U32.eq(Lg.St.next(st_d), Lg.St.next(st_pre),
        K.bool.and_r(p3, U32.is_eq(Lg.St.next(st_d), Lg.St.next(st_pre)), K.bool.and_l(p4, Nat.is_le(R.Stat(st_d), R.Stat(st_pre)), hd)))
      +h2 = K.bool.and_l(p2, R.Shrunk(L2, L),
        K.bool.and_l(p3, U32.is_eq(Lg.St.next(st_d), Lg.St.next(st_pre)), K.bool.and_l(p4, Nat.is_le(R.Stat(st_d), R.Stat(st_pre)), hd)))
      +hh_d = K.bool.and_l(Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []), R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()), h2)
      +hsame_d = ev.same_of_kept(st_pre, st_d, L2, Mc.M.dec.scr(),
        K.bool.and_r(Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []), R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()), h2))
      +erf_d = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_d, rf), Lg.Reg(st_pre, rf), Some{ca},
        ev.same_reg(st_pre, st_d, Mc.M.dec.scr(), rf, hsame_d, hrf_nscr), erf)
      +erm_d = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_d, Mc.R.mode()), Lg.Reg(st_pre, Mc.R.mode()), Some{0},
        ev.same_reg(st_pre, st_d, Mc.M.dec.scr(), Mc.R.mode(), hsame_d, {==}), erm)
      +hn_d = ev.fix_nregs(x, st_d, ev.h_fix(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, [], hh_d))
      +hlf_d = {(%Equal.sym(Nat, Lg.St.nregs(st_d), 53n, hn_d) : {Nat.is_lt(Mc.R.focus(), _) == True{} : Bool}; {==}) :
        {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st_d)) == True{} : Bool}}
      +st_f = Lg.St.set(st_d, Mc.R.focus(), ca)
      +hh_f = Hp.h.live(x, st_f, L2, [Hp.Rt{ca, 0n, ta}], fs2, [], Hp.h.set(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, [], Mc.R.focus(), ca, hh_d, {==}))
      +efoc = ev.reg_val(st_f, Mc.R.focus(), ca, Lg.reg.set(st_d, Mc.R.focus(), ca, Mc.R.focus(), hlf_d))
      +hh_f2 = {(%Equal.sym(U32, Lg.St.reg(st_f, Mc.R.focus()), ca, efoc) :
        {Hp.H(x, st_f, Hp.V.Live(st_f), [Hp.Rt{_, 0n, ta}], fs2, []) == True{} : Bool}; hh_f) :
        {Hp.H(x, st_f, Hp.V.Live(st_f), [Hp.Rt{Lg.St.reg(st_f, Mc.R.focus()), 0n, ta}], fs2, []) == True{} : Bool}}
      +erm_f = ev.mb_of_some(Lg.Reg(st_f, Mc.R.mode()), 0,
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st_f, Mc.R.mode()), Lg.Reg(st_d, Mc.R.mode()), Some{0},
          Lg.reg.set(st_d, Mc.R.focus(), ca, Mc.R.mode(), hlf_d), erm_d))
      +hminv = K.bool.and_i(R.MInv.mode(st_f, False{}),
        Hp.H(x, st_f, Hp.V.Live(st_f), [Hp.Rt{Lg.St.reg(st_f, Mc.R.focus()), 0n, ta}], fs2, []), erm_f, hh_f2)
      +enx_f = Equal.trans(U32, Lg.St.next(st_f), Lg.St.next(st_d), Lg.St.next(st_pre),
        Lg.next.set(st_d, Mc.R.focus(), ca), enx_d)
      +hhw_f = {(%Equal.sym(U32, Lg.St.next(st_f), Lg.St.next(st_pre), enx_f) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), k))) == True{} : Bool}; hhw) :
        {R.Hw(st, st_f, Hp.Cx.fi(x), k) == True{} : Bool}}
      +ef_f = Equal.trans(U32, Lg.St.first(st_f), Lg.St.first(st_d), Lg.St.first(st),
        ev.set_first(st_d, Mc.R.focus(), ca),
        Equal.trans(U32, Lg.St.first(st_d), Lg.St.first(st_pre), Lg.St.first(st),
          ev.same_first(st_pre, st_d, Mc.M.dec.scr(), hsame_d), efp))
      +hstat_f = ev.le_trans(R.Stat(st_f), R.Stat(st_d), R.Stat(st),
        (%Equal.sym(Nat, R.Stat(st_f), R.Stat(st_d), ev.set_stat(st_d, Mc.R.focus(), ca)) :
          {Nat.is_le(_, R.Stat(st_d)) == True{} : Bool}; ev.le_refl(R.Stat(st_d))),
        ev.le_trans(R.Stat(st_d), R.Stat(st_pre), R.Stat(st), hstat_d, hstat))
      +hmem = ev.hw_to_next_mem(x, st, st_f, s, k, ef1, ef_f, hhw_f, hk, hstat_f)
      ev.tot_seq_set(Mc.R.focus(), Mc.M.g(rf), Cr.Cir.Stmt.nop{}, st_d, B, Q, H, ca, erf_d, hlf_d,
        ev.tot_nop(st_f, B, Q, H, K.bool.and_i(Mv.Next.is(x, o, st_f), Mv.Next.mem(x, st, s, st_f), hminv, hmem)))

def ev.finish_dec_set_hw(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st_pre: Cr.Cir.State, +L: List<&2, U32>,
  +c: U32, +t: Bk.Term, +ca: U32, +ta: Bk.Term, +fs2: List<&2, A.AF>, +rf: Nat, +k: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efp: {Lg.St.first(st_pre) == Lg.St.first(st) : U32},
  +hh: {Hp.H(x, st_pre, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs2, []) == True{} : Bool},
  +erc: {Lg.Reg(st_pre, Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +erf: {Lg.Reg(st_pre, rf) == Some{ca} : Maybe<&2, U32>},
  +erm: {Lg.Reg(st_pre, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  +hrf_nscr: {K.Has(Mc.M.dec.scr(), rf) == False{} : Bool},
  +hhw: {R.Hw(st, st_pre, Hp.Cx.fi(x), k) == True{} : Bool},
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat: {Nat.is_le(R.Stat(st_pre), R.Stat(st)) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(rf)), Cr.Cir.Stmt.nop{}}},
    st_pre, Me.Budget(x, st, s), Mv.Next(x, st, s, A.AO.next{A.AS{False{}, ta, fs2}}),
    Mv.Halt(A.AO.next{A.AS{False{}, ta, fs2}})):
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, ta, fs2}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +hh_sw = Hp.h.rts_swap(x, st_pre, L, [], Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}, [], fs2, [], hh)
  +tdec = R.dec.spec(x, st_pre, L, [Hp.Rt{ca, 0n, ta}], fs2, [], Mc.R.c(), c, 0n, t, hh_sw, erc, {==})
  ev.tot_seq_rout(Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(rf)), Cr.Cir.Stmt.nop{}},
    st_pre, 0n, B,
    st_d => &L2:List<&2, U32> -> {Hp.H(x, st_d, L2, [Hp.Rt{ca, 0n, ta}], fs2, []) &&
      R.Kept(st_pre, st_d, L2, Mc.M.dec.scr()) && R.Shrunk(L2, L) &&
      U32.is_eq(Lg.St.next(st_d), Lg.St.next(st_pre)) && Nat.is_le(R.Stat(st_d), R.Stat(st_pre)) &&
      I.ImgOK.agree(x, Lg.St.cells(st_pre), Lg.St.cells(st_d)) == True{} : Bool},
    Q, H, ev.fromT(Nat.is_le(0n, B), N.le_zero(B)), tdec,
    +st_d => pdec => ev.finish_dec_cont(x, st, s, st_pre, st_d, L, ca, ta, fs2, rf, k, ef1, efp, erf, erm, hrf_nscr, hhw, hk, hstat, pdec))

def ev.push_cont(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st_pre: Cr.Cir.State, +st_p: Cr.Cir.State,
  +L: List<&2, U32>, +c: U32, +t: Bk.Term, +ca: U32, +ta: Bk.Term, +fr: A.AF, +fs: List<&2, A.AF>,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +efp: {Lg.St.first(st_pre) == Lg.St.first(st) : U32},
  +enxp: {Lg.St.next(st_pre) == Lg.St.next(st) : U32},
  +erc: {Lg.Reg(st_pre, Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +erx: {Lg.Reg(st_pre, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +erm: {Lg.Reg(st_pre, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  hk1: N.Le(1n+List.length(&2, U32, L), Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat: {Nat.is_le(R.Stat(st_pre), R.Stat(st)) == True{} : Bool},
  ppush: &L2:List<&2, U32> -> {Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) &&
    R.Kept(st_pre, st_p, L, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
    R.Hw(st_pre, st_p, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st_p), R.Stat(st_pre)) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}},
    st_p, Me.Budget(x, st, s), Mv.Next(x, st, s, A.AO.next{A.AS{False{}, ta, Con{fr, fs}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, ta, Con{fr, fs}}})):
  match ppush:
    case Tuple{+L2, +hp}:
      +p4 = Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) &&
        R.Kept(st_pre, st_p, L, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
        R.Hw(st_pre, st_p, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
      +p3 = Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) &&
        R.Kept(st_pre, st_p, L, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L))
      +p2 = Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) && R.Kept(st_pre, st_p, L, Mc.M.push.scr())
      +hstatp = K.bool.and_r(p4, Nat.is_le(R.Stat(st_p), R.Stat(st_pre)), hp)
      +hhwp_pre = K.bool.and_r(p3, R.Hw(st_pre, st_p, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
        K.bool.and_l(p4, Nat.is_le(R.Stat(st_p), R.Stat(st_pre)), hp))
      +h2 = K.bool.and_l(p2, Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)),
        K.bool.and_l(p3, R.Hw(st_pre, st_p, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
          K.bool.and_l(p4, Nat.is_le(R.Stat(st_p), R.Stat(st_pre)), hp)))
      +hhp = K.bool.and_l(Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []),
        R.Kept(st_pre, st_p, L, Mc.M.push.scr()), h2)
      +hsamep = ev.same_of_kept(st_pre, st_p, L, Mc.M.push.scr(),
        K.bool.and_r(Hp.H(x, st_p, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []),
          R.Kept(st_pre, st_p, L, Mc.M.push.scr()), h2))
      +ercp = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_p, Mc.R.c()), Lg.Reg(st_pre, Mc.R.c()), Some{c},
        ev.same_reg(st_pre, st_p, Mc.M.push.scr(), Mc.R.c(), hsamep, {==}), erc)
      +erxp = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_p, Mc.R.x()), Lg.Reg(st_pre, Mc.R.x()), Some{ca},
        ev.same_reg(st_pre, st_p, Mc.M.push.scr(), Mc.R.x(), hsamep, {==}), erx)
      +ermp = Equal.trans(Maybe<&2, U32>, Lg.Reg(st_p, Mc.R.mode()), Lg.Reg(st_pre, Mc.R.mode()), Some{0},
        ev.same_reg(st_pre, st_p, Mc.M.push.scr(), Mc.R.mode(), hsamep, {==}), erm)
      +hhwp = {(%enxp : {Nat.is_le(U32.to_nat(Lg.St.next(st_p)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}; hhwp_pre) :
        {R.Hw(st, st_p, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}}
      +ef_p = Equal.trans(U32, Lg.St.first(st_p), Lg.St.first(st_pre), Lg.St.first(st),
        ev.same_first(st_pre, st_p, Mc.M.push.scr(), hsamep), efp)
      +hstatp_0 = ev.le_trans(R.Stat(st_p), R.Stat(st_pre), R.Stat(st), hstatp, hstat)
      ev.finish_dec_set_hw(x, st, s, st_p, L2, c, t, ca, ta, Con{fr, fs}, Mc.R.x(), 1n+List.length(&2, U32, L),
        ef1, ef_p, hhp, ercp, erxp, ermp, {==}, hhwp, hk1, hstatp_0)

# Section 9: Reusable helper for M.ev.frame(h, fa, fb)
# ----------------------------------------------------

# Ev of M.header(tag, M.q(M.g(R.c())), M.c(0))
def ev.ev_header_q(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +tag: U32, +q: Bk.Quan,
  +erc: {Lg.Reg(st, Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +eq: {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(q) : U32}) ->
  {R.Ev(Mc.M.header(tag, Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), x, st, L, [Mc.R.fr(), Mc.R.free()]) ==
    Some{U32.or(U32.or(tag, U32.shln(Mc.Img.quan(q), 6n)), 0)} : Maybe<&2, U32>}:
  +ws = {[Mc.R.fr(), Mc.R.free()] : List<&2, Nat>}
  +ef0 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.c()), Some{c}, erc) :
    {R.Ev.field(0n, _, x, st, L) == Some{Hp.Fd(0n, Lg.St.cells(st), c)} : Maybe<&2, U32>};
    %Equal.sym(Bool, Hp.V.in(x, st, L, c), True{}, hin) :
      {Bool.pick(Maybe<&2, U32>, _, Some{Hp.Fd(0n, Lg.St.cells(st), c)}, None{}) == Some{Hp.Fd(0n, Lg.St.cells(st), c)} : Maybe<&2, U32>};
    {==}) :
    {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.c())), x, st, L, ws) == Some{Hp.Fd(0n, Lg.St.cells(st), c)} : Maybe<&2, U32>}}
  %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.c())), x, st, L, ws), Some{Hp.Fd(0n, Lg.St.cells(st), c)}, ef0) :
    {Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Some{tag},
      Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{6}), Some{3}), Some{6})),
      Some{0}) == Some{U32.or(U32.or(tag, U32.shln(Mc.Img.quan(q), 6n)), 0)} : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.or(U32.or(tag, U32.shln(z, 6n)), 0)},
    Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q), eq)

# Execute M.ev.frame(h, fa, fb) from st2 = ev.st2(st, t) for non-Rwt frames
def ev.run_frame(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>,
  +h: Cr.Cir.Expr, +fa: Nat, +fb: Nat, +ta: Bk.Term, +tb: Bk.Term, +fr: A.AF,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +hnz: {U32.is_zero(Hp.V.tag(t)) == False{} : Bool},
  +hka: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(fa))) == False{} : Bool},
  +hkb: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(fb))) == False{} : Bool},
  +eka: {Hp.V.kid(t, fa) == Some{ta} : Maybe<&2, Bk.Term>},
  +ekb: {Hp.V.kid(t, fb) == Some{tb} : Maybe<&2, Bk.Term>},
  +eda: {Hs.Tbl.bind(Hp.V.tag(t), fa) == 0n : Nat},
  +epr: {R.Push.rts(fr, Hp.Fd(fb, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), 0,
    [Hp.Rt{Hp.Fd(fa, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), 0n, ta}, Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}]) ==
    [Hp.Rt{Hp.Fd(fb, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Hs.Tbl.bind(Hp.V.tag(t), fb), tb},
      Hp.Rt{Hp.Fd(fa, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), 0n, ta}, Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}] :
    List<&2, Hp.Rt>},
  hev: @+u: Cr.Cir.State ->
    {Lg.Reg(u, Mc.R.c()) == Some{Lg.St.reg(st, Mc.R.focus())} : Maybe<&2, U32>} ->
    {Hp.V.in(x, u, Hp.V.Live(st), Lg.St.reg(st, Mc.R.focus())) == True{} : Bool} ->
    {Hp.Fd(0n, Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())) == Hp.Fd(0n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())) : U32} ->
    {R.Ev(h, x, u, Hp.V.Live(st), [Mc.R.fr(), Mc.R.free()]) == Some{R.Fr.header(fr)} : Maybe<&2, U32>}) ->
  Lg.Tot(Mc.M.ev.frame(h, fa, fb), ev.st2(st, t), Me.Budget(x, st, A.AS{False{}, t, fs}),
    Mv.Next(x, st, A.AS{False{}, t, fs}, A.AO.next{A.AS{False{}, ta, Con{fr, fs}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, ta, Con{fr, fs}}})):
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, ta, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +ca = Hp.Fd(fa, m, c)
  +cb = Hp.Fd(fb, m, c)
  +db = Hs.Tbl.bind(Hp.V.tag(t), fb)
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, [Hp.Rt{c, 0n, t}], fs, []), iv)
  +hfix0 = ev.h_fix(x, st, L, [Hp.Rt{c, 0n, t}], fs, [], hh0)
  +ef1 = ev.fix_fi(x, st, hfix0)
  +st2 = ev.st2(st, t)
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +erc2 = ev.st2_reg_c(x, st, t, fs, iv)
  +erm2 = ev.st2_reg_mode(x, st, t, fs, iv)
  +hrts2 = ev.h_rts(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2)
  +hc2 = ev.rts_is_cell(x, st2, c, 0n, t, [], hrts2)
  +hcin2 = ev.v_in_of_tm(U32.to_nat(Lg.St.next(st2)), x, st2, L, c, 0n, t, ev.rts_at(x, st2, c, 0n, t, [], hrts2),
    ev.cov_root_cells(x, st2, L, c, 0n, t, [], fs, [], hh2))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(Lg.St.set(st, Mc.R.c(), c)), m,
    Lg.cells.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), Hp.V.tag(t)), Lg.cells.set(st, Mc.R.c(), c))
  +hka_raw = ev.kid_held(x, st2, L, c, t, [], fs, [], fa, ta, hh2, hnz, hka, eka)
  +hkb_raw = ev.kid_held(x, st2, L, c, t, [], fs, [], fb, tb, hh2, hnz, hkb, ekb)
  +hka2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(fa, _, c), Hs.Tbl.bind(Hp.V.tag(t), fa), ta) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(fa, _, c), Hs.Tbl.bind(Hp.V.tag(t), fa)) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(fa, _, c)), x, st2, L) == True{} : Bool};
    hka_raw) :
    {Hp.V.Held(x, st2, L, ca, Hs.Tbl.bind(Hp.V.tag(t), fa), ta) &&
      Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca, Hs.Tbl.bind(Hp.V.tag(t), fa)) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca), x, st2, L) == True{} : Bool}}
  +hka2_0 = {(%eda : {Hp.V.Held(x, st2, L, ca, _, ta) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca, _) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca), x, st2, L) == True{} : Bool}; hka2) :
    {Hp.V.Held(x, st2, L, ca, 0n, ta) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca), x, st2, L) == True{} : Bool}}
  +hkb2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(fb, _, c), db, tb) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(fb, _, c), db) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(fb, _, c)), x, st2, L) == True{} : Bool}; hkb_raw) :
    {Hp.V.Held(x, st2, L, cb, db, tb) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cb, db) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cb), x, st2, L) == True{} : Bool}}
  +hn2 = ev.fix_nregs(x, st2, ev.h_fix(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +hlx2 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 53n, hn2) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.x(), Lg.St.nregs(st2)) == True{} : Bool}}
  +efa2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(fa, Mc.M.g(Mc.R.c())), st2), Some{Hp.Fd(fa, Lg.St.cells(st2), c)}, Some{ca},
    ev.eval_field(fa, Mc.M.g(Mc.R.c()), st2, c, erc2, hc2),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(fa, mm, c)}, Lg.St.cells(st2), m, ecells2))
  # st3 = set(st2, R.x(), ca)
  +st3 = Lg.St.set(st2, Mc.R.x(), ca)
  +hh3 = Hp.h.set(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.x(), ca, hh2, {==})
  +hn3 = Equal.trans(Nat, Lg.St.nregs(st3), Lg.St.nregs(st2), 53n, Lg.nregs.set(st2, Mc.R.x(), ca), hn2)
  +hly3 = {(%Equal.sym(Nat, Lg.St.nregs(st3), 53n, hn3) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.y(), Lg.St.nregs(st3)) == True{} : Bool}}
  +erc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.c()), Lg.Reg(st2, Mc.R.c()), Some{c},
    Lg.reg.set(st2, Mc.R.x(), ca, Mc.R.c(), hlx2), erc2)
  +erx3 = Lg.reg.set(st2, Mc.R.x(), ca, Mc.R.x(), hlx2)
  +erm3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.mode()), Lg.Reg(st2, Mc.R.mode()), Some{0},
    Lg.reg.set(st2, Mc.R.x(), ca, Mc.R.mode(), hlx2), erm2)
  +hc3 = {(%Equal.sym(Bool, Lg.St.is_cell(st3, c), Lg.St.is_cell(st2, c), ev.set_is_cell(st2, Mc.R.x(), ca, c)) :
    {_ == True{} : Bool}; hc2) : {Lg.St.is_cell(st3, c) == True{} : Bool}}
  +ecells3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(st2), m, Lg.cells.set(st2, Mc.R.x(), ca), ecells2)
  +efb3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(fb, Mc.M.g(Mc.R.c())), st3), Some{Hp.Fd(fb, Lg.St.cells(st3), c)}, Some{cb},
    ev.eval_field(fb, Mc.M.g(Mc.R.c()), st3, c, erc3, hc3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(fb, mm, c)}, Lg.St.cells(st3), m, ecells3))
  # st4 = set(st3, R.y(), cb)
  +st4 = Lg.St.set(st3, Mc.R.y(), cb)
  +hh4 = Hp.h.set(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cb, hh3, {==})
  +erc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.c()), Lg.Reg(st3, Mc.R.c()), Some{c},
    Lg.reg.set(st3, Mc.R.y(), cb, Mc.R.c(), hly3), erc3)
  +erx4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.x()), Lg.Reg(st3, Mc.R.x()), Some{ca},
    Lg.reg.set(st3, Mc.R.y(), cb, Mc.R.x(), hly3), erx3)
  +ery4 = Lg.reg.set(st3, Mc.R.y(), cb, Mc.R.y(), hly3)
  +erm4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.mode()), Lg.Reg(st3, Mc.R.mode()), Some{0},
    Lg.reg.set(st3, Mc.R.y(), cb, Mc.R.mode(), hly3), erm3)
  +ecells4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), m, Lg.cells.set(st3, Mc.R.y(), cb), ecells3)
  +enx4_2 = Equal.trans(U32, Lg.St.next(st4), Lg.St.next(st3), Lg.St.next(st2),
    Lg.next.set(st3, Mc.R.y(), cb), Lg.next.set(st2, Mc.R.x(), ca))
  +ecells4_2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), Lg.St.cells(st2),
    Lg.cells.set(st3, Mc.R.y(), cb), Lg.cells.set(st2, Mc.R.x(), ca))
  +hka4 = ev.set_keep_held_rc(x, st3, Mc.R.y(), cb, L, ca, 0n, ta, ev.set_keep_held_rc(x, st2, Mc.R.x(), ca, L, ca, 0n, ta, hka2_0))
  +hkb4 = ev.set_keep_held_rc(x, st3, Mc.R.y(), cb, L, cb, db, tb, ev.set_keep_held_rc(x, st2, Mc.R.x(), ca, L, cb, db, tb, hkb2))
  +hcin4 = {(%Equal.sym(Bool, Hp.V.in(x, st4, L, c), Hp.V.in(x, st2, L, c),
    Equal.trans(Bool, Hp.V.in(x, st4, L, c), Hp.V.in(x, st3, L, c), Hp.V.in(x, st2, L, c),
      ev.set_v_in(x, st3, Mc.R.y(), cb, L, c), ev.set_v_in(x, st2, Mc.R.x(), ca, L, c))) : {_ == True{} : Bool}; hcin2) :
    {Hp.V.in(x, st4, L, c) == True{} : Bool}}
  +hca4_cell = ev.in_is_cell(x, st4, L, [Hp.Rt{c, 0n, t}], fs, [], ca, hh4,
    K.bool.and_l(Hp.V.in(x, st4, L, ca), Hp.V.is(Hp.V.at(x, st4, ca, 0n), ta),
      K.bool.and_l(Hp.V.Held(x, st4, L, ca, 0n, ta), Hp.V.rc(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), ca, 0n),
        K.bool.and_l(Hp.V.Held(x, st4, L, ca, 0n, ta) && Hp.V.rc(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), ca, 0n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st4)), Lg.St.cells(st4), ca), x, st4, L), hka4))))
  # st5 = ev.inc_st(st4, ca)
  +st5 = ev.inc_st(st4, ca)
  +hinc5 = ev.inc_exact(x, st4, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.x(), ca, 0n, ta, hh4, erx4, hka4, {==})
  +hh5 = K.bool.and_l(Hp.H(x, st5, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st5), R.Stat(st4)), hinc5)
  +hstat5 = K.bool.and_r(Hp.H(x, st5, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st5), R.Stat(st4)), hinc5)
  +erc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.c()), Lg.Reg(st4, Mc.R.c()), Some{c}, ev.inc_reg(st4, ca, Mc.R.c()), erc4)
  +erx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.x()), Lg.Reg(st4, Mc.R.x()), Some{ca}, ev.inc_reg(st4, ca, Mc.R.x()), erx4)
  +ery5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.y()), Lg.Reg(st4, Mc.R.y()), Some{cb}, ev.inc_reg(st4, ca, Mc.R.y()), ery4)
  +erm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.mode()), Lg.Reg(st4, Mc.R.mode()), Some{0}, ev.inc_reg(st4, ca, Mc.R.mode()), erm4)
  +hkb5 = ev.inc_keep_held_rc(x, st4, L, ca, cb, db, tb, hkb4)
  +hcin5 = {(%Equal.sym(Bool, Hp.V.in(x, st5, L, c), Hp.V.in(x, st4, L, c), ev.inc_v_in(x, st4, L, ca, c)) :
    {_ == True{} : Bool}; hcin4) : {Hp.V.in(x, st5, L, c) == True{} : Bool}}
  +hcb5_cell = ev.in_is_cell(x, st5, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, [], cb, hh5,
    K.bool.and_l(Hp.V.in(x, st5, L, cb), Hp.V.is(Hp.V.at(x, st5, cb, db), tb),
      K.bool.and_l(Hp.V.Held(x, st5, L, cb, db, tb), Hp.V.rc(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cb, db),
        K.bool.and_l(Hp.V.Held(x, st5, L, cb, db, tb) && Hp.V.rc(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cb, db),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cb), x, st5, L), hkb5))))
  # st6 = ev.inc_st(st5, cb)
  +st6 = ev.inc_st(st5, cb)
  +hinc6 = ev.inc_exact(x, st5, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cb, db, tb, hh5, ery5, hkb5, {==})
  +hh6 = K.bool.and_l(Hp.H(x, st6, L, [Hp.Rt{cb, db, tb}, Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, []),
    Nat.is_le(R.Stat(st6), R.Stat(st5)), hinc6)
  +hstat6 = K.bool.and_r(Hp.H(x, st6, L, [Hp.Rt{cb, db, tb}, Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, []),
    Nat.is_le(R.Stat(st6), R.Stat(st5)), hinc6)
  +erc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.c()), Lg.Reg(st5, Mc.R.c()), Some{c}, ev.inc_reg(st5, cb, Mc.R.c()), erc5)
  +erx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.x()), Lg.Reg(st5, Mc.R.x()), Some{ca}, ev.inc_reg(st5, cb, Mc.R.x()), erx5)
  +ery6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.y()), Lg.Reg(st5, Mc.R.y()), Some{cb}, ev.inc_reg(st5, cb, Mc.R.y()), ery5)
  +erm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.mode()), Lg.Reg(st5, Mc.R.mode()), Some{0}, ev.inc_reg(st5, cb, Mc.R.mode()), erm5)
  +hcin6 = {(%Equal.sym(Bool, Hp.V.in(x, st6, L, c), Hp.V.in(x, st5, L, c), ev.inc_v_in(x, st5, L, cb, c)) :
    {_ == True{} : Bool}; hcin5) : {Hp.V.in(x, st6, L, c) == True{} : Bool}}
  +efd0_6 = Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(st6), c), Hp.Fd(0n, Lg.St.cells(st5), c), Hp.Fd(0n, m, c),
    ev.inc_fd0(st5, cb, c),
    Equal.trans(U32, Hp.Fd(0n, Lg.St.cells(st5), c), Hp.Fd(0n, Lg.St.cells(st4), c), Hp.Fd(0n, m, c),
      ev.inc_fd0(st4, ca, c),
      Equal.cong(Cr.Cir.Cells, U32, mm => Hp.Fd(0n, mm, c), Lg.St.cells(st4), m, ecells4)))
  +hh6_pr = {(%Equal.sym(List<&2, Hp.Rt>, R.Push.rts(fr, cb, 0, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}]),
    [Hp.Rt{cb, db, tb}, Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], epr) :
    {Hp.H(x, st6, L, _, fs, []) == True{} : Bool}; hh6) :
    {Hp.H(x, st6, L, R.Push.rts(fr, cb, 0, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}]), fs, []) == True{} : Bool}}
  +evh6 = hev(st6, erc6, hcin6, efd0_6)
  +hevs6 = {(%Equal.sym(Maybe<&2, U32>, R.Ev(h, x, st6, L, [Mc.R.fr(), Mc.R.free()]), Some{R.Fr.header(fr)}, evh6) :
    {R.Evs.con(_, R.Evs.con(Lg.Reg(st6, Mc.R.y()), Some{[0]})) == Some{[R.Fr.header(fr), cb, 0]} : Maybe<&2, List<&2, U32>>};
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.y()), Some{cb}, ery6) :
      {R.Evs.con(Some{R.Fr.header(fr)}, R.Evs.con(_, Some{[0]})) == Some{[R.Fr.header(fr), cb, 0]} : Maybe<&2, List<&2, U32>>};
    {==}) :
    {R.Evs([h, Mc.M.g(Mc.R.y()), Mc.M.c(0)], x, st6, L, [Mc.R.fr(), Mc.R.free()]) == Some{[R.Fr.header(fr), cb, 0]} :
      Maybe<&2, List<&2, U32>>}}
  +enx6 = Equal.trans(U32, Lg.St.next(st6), Lg.St.next(st5), Lg.St.next(st), ev.inc_next(st5, cb),
    Equal.trans(U32, Lg.St.next(st5), Lg.St.next(st4), Lg.St.next(st), ev.inc_next(st4, ca),
      Equal.trans(U32, Lg.St.next(st4), Lg.St.next(st2), Lg.St.next(st), enx4_2, ev.st2_next(st, t))))
  +ef_6 = Equal.trans(U32, Lg.St.first(st6), Lg.St.first(st5), Lg.St.first(st), ev.inc_first(st5, cb),
    Equal.trans(U32, Lg.St.first(st5), Lg.St.first(st4), Lg.St.first(st), ev.inc_first(st4, ca),
      Equal.trans(U32, Lg.St.first(st4), Lg.St.first(st3), Lg.St.first(st), ev.set_first(st3, Mc.R.y(), cb),
        Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st), ev.set_first(st2, Mc.R.x(), ca),
          ev.st2_first(st, t)))))
  +estat4 = Equal.trans(Nat, R.Stat(st4), R.Stat(st3), R.Stat(st), ev.set_stat(st3, Mc.R.y(), cb),
    Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), ev.set_stat(st2, Mc.R.x(), ca), ev.st2_stat(st, t)))
  +hstat6_0 = ev.le_trans(R.Stat(st6), R.Stat(st5), R.Stat(st), hstat6,
    (%estat4 : {Nat.is_le(R.Stat(st5), _) == True{} : Bool}; hstat5))
  +hk1 = ev.need_ge_1(x, st, s, iv)
  +tpush = R.push.spec(x, st6, L, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], fs, [], fr, h, Mc.M.g(Mc.R.y()), Mc.M.c(0), cb, 0, hh6_pr, hevs6)
  +tail_push = ev.tot_seq_rout(Mc.M.push(h, Mc.M.g(Mc.R.y()), Mc.M.c(0)),
    Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}},
    st6, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B,
    st7 => &L2:List<&2, U32> -> {Hp.H(x, st7, L2, [Hp.Rt{ca, 0n, ta}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) &&
      R.Kept(st6, st7, L, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
      R.Hw(st6, st7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st7), R.Stat(st6)) == True{} : Bool},
    Q, H, ev.bytes_le_budget(x, st, s, 1n+List.length(&2, U32, L), hk1), tpush,
    +st7 => ppush => ev.push_cont(x, st, s, st6, st7, L, c, t, ca, ta, fr, fs, ef1, ef_6, enx6, erc6, erx6, erm6, hk1, hstat6_0, ppush))
  ev.tot_seq_set(Mc.R.x(), Mc.M.f(fa, Mc.M.g(Mc.R.c())),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.y(), Mc.M.f(fb, Mc.M.g(Mc.R.c()))),
      Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.x()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()),
        Cr.Cir.Stmt.seq{Mc.M.push(h, Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}}},
    st2, B, Q, H, ca, efa2, hlx2,
    ev.tot_seq_set(Mc.R.y(), Mc.M.f(fb, Mc.M.g(Mc.R.c())),
      Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.x()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()),
        Cr.Cir.Stmt.seq{Mc.M.push(h, Mc.M.g(Mc.R.y()), Mc.M.c(0)),
          Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}},
      st3, B, Q, H, cb, efb3, hly3,
      ev.tot_seq_inc(Mc.R.x(),
        Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()),
          Cr.Cir.Stmt.seq{Mc.M.push(h, Mc.M.g(Mc.R.y()), Mc.M.c(0)),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}},
        st4, B, Q, H, ca, erx4, hca4_cell,
        ev.tot_seq_inc(Mc.R.y(),
          Cr.Cir.Stmt.seq{Mc.M.push(h, Mc.M.g(Mc.R.y()), Mc.M.c(0)),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}},
          st5, B, Q, H, cb, ery5, hcb5_cell, tail_push))))

# Helper for the q != 0 branch in M.ev.let and M.ev.tup
def ev.eval_q_ne0(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>, +q: Bk.Quan,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +eqk: {Hp.V.q.ok(Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), t) == U32.is_eq(Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q)) : Bool}) ->
  {Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), ev.st2(st, t)) == Some{Bool.to_u32(El.Quan.live(q))} : Maybe<&2, U32>}:
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +st2 = ev.st2(st, t)
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, [Hp.Rt{c, 0n, t}], fs, []), iv)
  +hrts0 = ev.h_rts(x, st, L, [Hp.Rt{c, 0n, t}], fs, [], hh0)
  +eat0 = ev.rts_at(x, st, c, 0n, t, [], hrts0)
  +hqok = ev.chk_q_ok(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n, t, eat0)
  +eqn = SB.U32.eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q),
    (%eqk : {_ == True{} : Bool}; hqok))
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +erc2 = ev.st2_reg_c(x, st, t, fs, iv)
  +hc2 = ev.rts_is_cell(x, st2, c, 0n, t, [], ev.h_rts(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(Lg.St.set(st, Mc.R.c(), c)), Lg.St.cells(st),
    Lg.cells.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), Hp.V.tag(t)), Lg.cells.set(st, Mc.R.c(), c))
  +evq0 = ev.eval_q(Mc.R.c(), st2, c, erc2, hc2)
  +evq1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.c())), st2),
    Some{Hp.Qn(Lg.St.cells(st2), c)}, Some{Mc.Img.quan(q)}, evq0,
    Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(st2), c)}, Some{Hp.Qn(Lg.St.cells(st), c)}, Some{Mc.Img.quan(q)},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Qn(mm, c)}, Lg.St.cells(st2), Lg.St.cells(st), ecells2),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q), eqn)))
  +ene = ev.eval_op(Wa.Wasm.Op.ne{}, Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0), st2, Mc.Img.quan(q), 0, evq1, {==})
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(U32.is_ne(Mc.Img.quan(q), 0))}, Some{Bool.to_u32(El.Quan.live(q))}, ene,
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, U32.is_ne(Mc.Img.quan(q), 0), El.Quan.live(q), ev.quan_live_ne0(q)))

def ev.qn_eq_of_m(+x: Hp.Cx, +st: Cr.Cir.State, +t: Bk.Term, +fs: List<&2, A.AF>, +q: Bk.Quan,
  +iv: {R.MInv(x, st, A.AS{False{}, t, fs}) == True{} : Bool},
  +eqk: {Hp.V.q.ok(Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), t) == U32.is_eq(Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q)) : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())) == Mc.Img.quan(q) : U32}:
  +c = Lg.St.reg(st, Mc.R.focus())
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, []), iv)
  +eat0 = ev.rts_at(x, st, c, 0n, t, [], ev.h_rts(x, st, Hp.V.Live(st), [Hp.Rt{c, 0n, t}], fs, [], hh0))
  +hqok = ev.chk_q_ok(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n, t, eat0)
  SB.U32.eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q), (%eqk : {_ == True{} : Bool}; hqok))

# Section 10: The 10 move laws
# ----------------------------

def Mv.mv.ev.val(x, st, t, fs, iv, hv):
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{True{}, t, fs}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +tg = Hp.V.tag(t)
  +rs = {[Hp.Rt{c, 0n, t}] : List<&2, Hp.Rt>}
  +hh = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, rs, fs, []), iv)
  +hfix = ev.h_fix(x, st, L, rs, fs, [], hh)
  +hnregs = ev.fix_nregs(x, st, hfix)
  +hrts = ev.h_rts(x, st, L, rs, fs, [], hh)
  +hc0 = ev.rts_is_cell(x, st, c, 0n, t, [], hrts)
  +eat = ev.rts_at(x, st, c, 0n, t, [], hrts)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n, t, eat)
  +hlf = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hnregs) : {Nat.is_lt(Mc.R.focus(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(st)) == True{} : Bool}}
  +hlc = {(%Equal.sym(Nat, Lg.St.nregs(st), 53n, hnregs) : {Nat.is_lt(Mc.R.c(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.c(), Lg.St.nregs(st)) == True{} : Bool}}
  +st1 = Lg.St.set(st, Mc.R.c(), c)
  +st2 = Lg.St.set(st1, Mc.R.tag(), tg)
  +hn1 = Equal.trans(Nat, Lg.St.nregs(st1), Lg.St.nregs(st), 53n, Lg.nregs.set(st, Mc.R.c(), c), hnregs)
  +hlt1 = {(%Equal.sym(Nat, Lg.St.nregs(st1), 53n, hn1) : {Nat.is_lt(Mc.R.tag(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.tag(), Lg.St.nregs(st1)) == True{} : Bool}}
  +hn2 = Equal.trans(Nat, Lg.St.nregs(st2), Lg.St.nregs(st1), 53n, Lg.nregs.set(st1, Mc.R.tag(), tg), hn1)
  +hlm2 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 53n, hn2) : {Nat.is_lt(Mc.R.mode(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.mode(), Lg.St.nregs(st2)) == True{} : Bool}}
  +erc1 = Lg.reg.set(st, Mc.R.c(), c, Mc.R.c(), hlc)
  +hc1 = {(%Equal.sym(Bool, Lg.St.is_cell(st1, c), Lg.St.is_cell(st, c), ev.set_is_cell(st, Mc.R.c(), c, c)) :
    {_ == True{} : Bool}; hc0) : {Lg.St.is_cell(st1, c) == True{} : Bool}}
  +etg1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.c())), st1),
    Some{Hp.Tg(Lg.St.cells(st1), c)}, Some{tg}, ev.eval_tag(Mc.R.c(), st1, c, erc1, hc1),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(st1), c)}, Some{Hp.Tg(Lg.St.cells(st), c)}, Some{tg},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Tg(mm, c)}, Lg.St.cells(st1), Lg.St.cells(st), Lg.cells.set(st, Mc.R.c(), c)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), c), tg, etg)))
  +econd = ev.eval_val_cond(x, st, t, fs, iv)
  +hz = Equal.trans(Bool, U32.is_zero(U32.or(Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t)))),
    Bool.not(Bool.or(Mv.Vb(st), A.AM.former(t))), False{}, ev.not_or_u32(Mv.Vb(st), A.AM.former(t)),
    Equal.cong(Bool, Bool, b => Bool.not(b), Bool.or(Mv.Vb(st), A.AM.former(t)), True{}, hv))
  # st3 = set(st2, R.mode(), 1)
  +st3 = Lg.St.set(st2, Mc.R.mode(), 1)
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +hh3 = Hp.h.live(x, st3, L, rs, fs, [], Hp.h.set(x, st2, L, rs, fs, [], Mc.R.mode(), 1, hh2, {==}))
  +efoc3 = ev.reg_val(st3, Mc.R.focus(), c,
    Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.focus()), Lg.Reg(st2, Mc.R.focus()), Some{c},
      Lg.reg.set(st2, Mc.R.mode(), 1, Mc.R.focus(), hlm2),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.focus()), Lg.Reg(st1, Mc.R.focus()), Some{c},
        Lg.reg.set(st1, Mc.R.tag(), tg, Mc.R.focus(), hlt1),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(st1, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{c},
          Lg.reg.set(st, Mc.R.c(), c, Mc.R.focus(), hlc), Lg.reg.some(st, Mc.R.focus(), hlf)))))
  +hh3_f = {(%Equal.sym(U32, Lg.St.reg(st3, Mc.R.focus()), c, efoc3) :
    {Hp.H(x, st3, Hp.V.Live(st3), [Hp.Rt{_, 0n, t}], fs, []) == True{} : Bool}; hh3) :
    {Hp.H(x, st3, Hp.V.Live(st3), [Hp.Rt{Lg.St.reg(st3, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}}
  +erm3 = ev.mb_of_some(Lg.Reg(st3, Mc.R.mode()), 1, Lg.reg.set(st2, Mc.R.mode(), 1, Mc.R.mode(), hlm2))
  +hminv = K.bool.and_i(R.MInv.mode(st3, True{}),
    Hp.H(x, st3, Hp.V.Live(st3), [Hp.Rt{Lg.St.reg(st3, Mc.R.focus()), 0n, t}], fs, []), erm3, hh3_f)
  +enx3 = Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st2), Lg.St.next(st), Lg.next.set(st2, Mc.R.mode(), 1), ev.st2_next(st, t))
  +ef_3 = Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st), ev.set_first(st2, Mc.R.mode(), 1), ev.st2_first(st, t))
  +estat3 = Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), ev.set_stat(st2, Mc.R.mode(), 1), ev.st2_stat(st, t))
  +hstat3 = {(%Equal.sym(Nat, R.Stat(st3), R.Stat(st), estat3) : {Nat.is_le(_, R.Stat(st)) == True{} : Bool}; ev.le_refl(R.Stat(st))) :
    {Nat.is_le(R.Stat(st3), R.Stat(st)) == True{} : Bool}}
  +hmem = ev.same_next_mem(x, st, st3, s, enx3, ef_3, hstat3)
  +tset = ev.tot_set(Mc.R.mode(), Mc.M.c(1), st2, B, Q, H, 1, {==}, hlm2,
    K.bool.and_i(Mv.Next.is(x, o, st3), Mv.Next.mem(x, st, s, st3), hminv, hmem))
  +tif = ev.tot_if_t(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
    Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))),
    Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain(), st2, B, Q, H,
    U32.or(Bool.to_u32(Mv.Vb(st)), Bool.to_u32(A.AM.former(t))), econd, hz, tset)
  ev.tot_seq_set(Mc.R.c(), Mc.M.g(Mc.R.focus()),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.c()))),
      Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        Cr.Cir.Stmt.nop{}}},
    st, B, Q, H, c, Lg.reg.some(st, Mc.R.focus(), hlf), hlc,
    ev.tot_seq_set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.c())),
      Cr.Cir.Stmt.seq{Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        Cr.Cir.Stmt.nop{}},
      st1, B, Q, H, tg, etg1, hlt1,
      ev.tot_seq_nop(Mc.M.if(Mc.M.or(Mc.M.flag(Mc.M.g(Mc.R.c()), Mc.F.value()),
        Mc.M.ne(Mc.M.entry(4n, Mc.M.g(Mc.R.c())), Mc.M.c(0))), Mc.M.set(Mc.R.mode(), Mc.M.c(1)), ev.tag_chain()),
        st2, B, Q, H, tif)))

def Mv.mv.ev.var(x, st, i, fs, iv, hv):
  +t = Bk.Term.Var{i}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.halt{2, []}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +t7 = ev.tot_tag_ne(0, Mc.T.min(), Mc.M.ev.min(), Mc.M.halt(2), st2, B, Q, H, et, {==},
    ev.tot_halt(2, st2, B, Q, H, {==}))
  +t6 = ev.tot_tag_ne(0, Mc.T.rwt(), Mc.M.ev.rwt(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)), st2, B, Q, H, et, {==}, t7)
  +t5 = ev.tot_tag_ne(0, Mc.T.tup(), Mc.M.ev.tup(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))), st2, B, Q, H, et, {==}, t6)
  +t4 = ev.tot_tag_ne(0, Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, {==}, t5)
  +t3 = ev.tot_tag_ne(0, Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(0, Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(0, Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.app(x, st, q, f, a, fs, iv, hv):
  +t = Bk.Term.App{q, f, a}
  +fr = A.AF{A.FK.arg{}, q, False{}, a, a}
  +s = A.AS{False{}, t, fs}
  +o = A.AO.next{A.AS{False{}, f, Con{fr, fs}}}
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +eqn = ev.qn_eq_of_m(x, st, t, fs, q, iv, {==})
  +tapp = ev.run_frame(x, st, t, fs, Mc.M.header(Mc.K.app_arg(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    2n, 3n, f, a, fr, iv, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    +u => erc => hin => efd0 => ev.ev_header_q(x, u, Hp.V.Live(st), Lg.St.reg(st, Mc.R.focus()), Mc.K.app_arg(), q, erc, hin,
      Equal.trans(U32, Hp.Qn(Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())),
        Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3),
          Hp.Fd(0n, Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())), Hp.Fd(0n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), efd0),
        eqn)))
  +t1 = ev.tot_tag_eq(Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))),
    st2, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), et, tapp)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.ann(x, st, a, b, fs, iv, hv):
  +t = Bk.Term.Ann{a, b}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, a, fs}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +ca = Hp.Fd(2n, m, c)
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, [Hp.Rt{c, 0n, t}], fs, []), iv)
  +ef1 = ev.fix_fi(x, st, ev.h_fix(x, st, L, [Hp.Rt{c, 0n, t}], fs, [], hh0))
  +st2 = ev.st2(st, t)
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +erc2 = ev.st2_reg_c(x, st, t, fs, iv)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +erm2 = ev.st2_reg_mode(x, st, t, fs, iv)
  +hc2 = ev.rts_is_cell(x, st2, c, 0n, t, [], ev.h_rts(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(Lg.St.set(st, Mc.R.c(), c)), m,
    Lg.cells.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), 2), Lg.cells.set(st, Mc.R.c(), c))
  +hka_raw = ev.kid_held(x, st2, L, c, t, [], fs, [], 2n, a, hh2, {==}, {==}, {==})
  +hka2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(2n, _, c), 0n, a) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c)), x, st2, L) == True{} : Bool}; hka_raw) :
    {Hp.V.Held(x, st2, L, ca, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), ca), x, st2, L) == True{} : Bool}}
  +hn2 = ev.fix_nregs(x, st2, ev.h_fix(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +hln2 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 53n, hn2) : {Nat.is_lt(Mc.R.n(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.n(), Lg.St.nregs(st2)) == True{} : Bool}}
  +efa2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.c())), st2), Some{Hp.Fd(2n, Lg.St.cells(st2), c)}, Some{ca},
    ev.eval_field(2n, Mc.M.g(Mc.R.c()), st2, c, erc2, hc2),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(2n, mm, c)}, Lg.St.cells(st2), m, ecells2))
  # st3 = set(st2, R.n(), ca)
  +st3 = Lg.St.set(st2, Mc.R.n(), ca)
  +hh3 = Hp.h.set(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.n(), ca, hh2, {==})
  +erc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.c()), Lg.Reg(st2, Mc.R.c()), Some{c},
    Lg.reg.set(st2, Mc.R.n(), ca, Mc.R.c(), hln2), erc2)
  +ern3 = Lg.reg.set(st2, Mc.R.n(), ca, Mc.R.n(), hln2)
  +erm3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.mode()), Lg.Reg(st2, Mc.R.mode()), Some{0},
    Lg.reg.set(st2, Mc.R.n(), ca, Mc.R.mode(), hln2), erm2)
  +hka3 = ev.set_keep_held_rc(x, st2, Mc.R.n(), ca, L, ca, 0n, a, hka2)
  +hca3_cell = ev.in_is_cell(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], ca, hh3,
    K.bool.and_l(Hp.V.in(x, st3, L, ca), Hp.V.is(Hp.V.at(x, st3, ca, 0n), a),
      K.bool.and_l(Hp.V.Held(x, st3, L, ca, 0n, a), Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), ca, 0n),
        K.bool.and_l(Hp.V.Held(x, st3, L, ca, 0n, a) && Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), ca, 0n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), ca), x, st3, L), hka3))))
  # st4 = ev.inc_st(st3, ca)
  +st4 = ev.inc_st(st3, ca)
  +hinc4 = ev.inc_exact(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.n(), ca, 0n, a, hh3, ern3, hka3, {==})
  +hh4 = K.bool.and_l(Hp.H(x, st4, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st4), R.Stat(st3)), hinc4)
  +hstat4 = K.bool.and_r(Hp.H(x, st4, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st4), R.Stat(st3)), hinc4)
  +erc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.c()), Lg.Reg(st3, Mc.R.c()), Some{c}, ev.inc_reg(st3, ca, Mc.R.c()), erc3)
  +ern4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.n()), Lg.Reg(st3, Mc.R.n()), Some{ca}, ev.inc_reg(st3, ca, Mc.R.n()), ern3)
  +erm4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.mode()), Lg.Reg(st3, Mc.R.mode()), Some{0}, ev.inc_reg(st3, ca, Mc.R.mode()), erm3)
  +enx4 = Equal.trans(U32, Lg.St.next(st4), Lg.St.next(st3), Lg.St.next(st), ev.inc_next(st3, ca),
    Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st2), Lg.St.next(st), Lg.next.set(st2, Mc.R.n(), ca), ev.st2_next(st, t)))
  +ef_4 = Equal.trans(U32, Lg.St.first(st4), Lg.St.first(st3), Lg.St.first(st), ev.inc_first(st3, ca),
    Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st), ev.set_first(st2, Mc.R.n(), ca), ev.st2_first(st, t)))
  +estat3 = Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), ev.set_stat(st2, Mc.R.n(), ca), ev.st2_stat(st, t))
  +hstat4_0 = {(%estat3 : {Nat.is_le(R.Stat(st4), _) == True{} : Bool}; hstat4) : {Nat.is_le(R.Stat(st4), R.Stat(st)) == True{} : Bool}}
  +hhw4 = {(%Equal.sym(U32, Lg.St.next(st4), Lg.St.next(st), enx4) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 0n))) == True{} : Bool};
    ev.fromT(Nat.is_le(U32.to_nat(Lg.St.next(st)), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 0n))),
      ev.max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 0n)))) :
    {R.Hw(st, st4, Hp.Cx.fi(x), 0n) == True{} : Bool}}
  +tann = ev.tot_seq_set(Mc.R.n(), Mc.M.f(2n, Mc.M.g(Mc.R.c())),
    Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.n()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}},
    st2, B, Q, H, ca, efa2, hln2,
    ev.tot_seq_inc(Mc.R.n(),
      Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}},
      st3, B, Q, H, ca, ern3, hca3_cell,
      ev.finish_dec_set_hw(x, st, s, st4, L, c, t, ca, a, fs, Mc.R.n(), 0n,
        ef1, ef_4, hh4, erc4, ern4, erm4, {==}, hhw4, N.le_zero(Me.Need(Hp.Cx.ds(x), st, s)), hstat4_0)))
  +t3 = ev.tot_tag_eq(Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, tann)
  +t2 = ev.tot_tag_ne(Mc.T.ann(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.ann(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.let(x, st, q, v, f, fs, iv, hv, hq):
  +t = Bk.Term.Let{q, v, f}
  +fr = A.AF{A.FK.let{}, q, False{}, f, f}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, v, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +eqn = ev.qn_eq_of_m(x, st, t, fs, q, iv, {==})
  +eqcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(El.Quan.live(q))}, Some{1}, ev.eval_q_ne0(x, st, t, fs, q, iv, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, El.Quan.live(q), True{}, hq))
  +tframe = ev.run_frame(x, st, t, fs, Mc.M.header(Mc.K.let_in(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    2n, 3n, v, f, fr, iv, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    +u => erc => hin => efd0 => ev.ev_header_q(x, u, Hp.V.Live(st), Lg.St.reg(st, Mc.R.focus()), Mc.K.let_in(), q, erc, hin,
      Equal.trans(U32, Hp.Qn(Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())),
        Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3),
          Hp.Fd(0n, Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())), Hp.Fd(0n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), efd0),
        eqn)))
  +tlet = ev.tot_if_t(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    Mc.M.ev.frame(Mc.M.header(Mc.K.let_in(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 2n, 3n),
    Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.c()))), Mc.M.inc(Mc.R.y()), Mc.M.one(Mc.R.y()),
      Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()),
      Mc.M.dec(Mc.R.c()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    st2, B, Q, H, 1, eqcond, {==}, tframe)
  +t4 = ev.tot_tag_eq(Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, tlet)
  +t3 = ev.tot_tag_ne(Mc.T.let(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.let(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.let(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def ev.unlet_rel_cont(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st7: Cr.Cir.State, +st8: Cr.Cir.State,
  +L3: List<&2, U32>, +c: U32, +t: Bk.Term, +nr: U32, +u: Bk.Term, +fs: List<&2, A.AF>, +na: U32,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_7: {Lg.St.first(st7) == Lg.St.first(st) : U32},
  +erc7: {Lg.Reg(st7, Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +ern7: {Lg.Reg(st7, Mc.R.n()) == Some{nr} : Maybe<&2, U32>},
  +erm7: {Lg.Reg(st7, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  +hhw7: {R.Hw(st, st7, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s)) == True{} : Bool},
  +hstat7_0: {Nat.is_le(R.Stat(st7), R.Stat(st)) == True{} : Bool},
  prel: &L4:List<&2, U32> -> {Hp.H(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs,
    [Hp.Ch{Hp.Fd(1n, Lg.St.cells(st7), na), []}]) &&
    R.Kept(st7, st8, L4, Mc.M.release.arg.scr()) && R.Shrunk(L4, L3) &&
    U32.is_eq(Lg.St.next(st8), Lg.St.next(st7)) && Nat.is_le(R.Stat(st8), R.Stat(st7)) &&
    I.ImgOK.agree(x, Lg.St.cells(st7), Lg.St.cells(st8)) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}},
    st8, Me.Budget(x, st, s), Mv.Next(x, st, s, A.AO.next{A.AS{False{}, u, fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})):
  match prel:
    case Tuple{+L4, +hr0}:
      +c0 = Hp.Fd(1n, Lg.St.cells(st7), na)
      +r2 = Hp.H(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{c0, []}]) &&
        R.Kept(st7, st8, L4, Mc.M.release.arg.scr())
      +r3 = r2 && R.Shrunk(L4, L3)
      +r4 = r3 && U32.is_eq(Lg.St.next(st8), Lg.St.next(st7))
      +r5 = r4 && Nat.is_le(R.Stat(st8), R.Stat(st7))
      +hr = K.bool.and_l(r5, I.ImgOK.agree(x, Lg.St.cells(st7), Lg.St.cells(st8)), hr0)
      +hstat8 = K.bool.and_r(r4, Nat.is_le(R.Stat(st8), R.Stat(st7)), hr)
      +hr4 = K.bool.and_l(r4, Nat.is_le(R.Stat(st8), R.Stat(st7)), hr)
      +enx8 = SB.U32.eq(Lg.St.next(st8), Lg.St.next(st7), K.bool.and_r(r3, U32.is_eq(Lg.St.next(st8), Lg.St.next(st7)), hr4))
      +hr2 = K.bool.and_l(r2, R.Shrunk(L4, L3), K.bool.and_l(r3, U32.is_eq(Lg.St.next(st8), Lg.St.next(st7)), hr4))
      +hh8 = ev.h_drop_empty_ch(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, c0,
        K.bool.and_l(Hp.H(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{c0, []}]),
          R.Kept(st7, st8, L4, Mc.M.release.arg.scr()), hr2))
      +hsame8 = ev.same_of_kept(st7, st8, L4, Mc.M.release.arg.scr(),
        K.bool.and_r(Hp.H(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{c0, []}]),
          R.Kept(st7, st8, L4, Mc.M.release.arg.scr()), hr2))
      +erc8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.c()), Lg.Reg(st7, Mc.R.c()), Some{c},
        ev.same_reg(st7, st8, Mc.M.release.arg.scr(), Mc.R.c(), hsame8, {==}), erc7)
      +ern8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.n()), Lg.Reg(st7, Mc.R.n()), Some{nr},
        ev.same_reg(st7, st8, Mc.M.release.arg.scr(), Mc.R.n(), hsame8, {==}), ern7)
      +erm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.mode()), Lg.Reg(st7, Mc.R.mode()), Some{0},
        ev.same_reg(st7, st8, Mc.M.release.arg.scr(), Mc.R.mode(), hsame8, {==}), erm7)
      +hhw8 = {(%Equal.sym(U32, Lg.St.next(st8), Lg.St.next(st7), enx8) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s)))) == True{} : Bool}; hhw7) :
        {R.Hw(st, st8, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s)) == True{} : Bool}}
      +ef_8 = Equal.trans(U32, Lg.St.first(st8), Lg.St.first(st7), Lg.St.first(st),
        ev.same_first(st7, st8, Mc.M.release.arg.scr(), hsame8), ef_7)
      +hstat8_0 = ev.le_trans(R.Stat(st8), R.Stat(st7), R.Stat(st), hstat8, hstat7_0)
      ev.finish_dec_set_hw(x, st, s, st8, L4, c, t, nr, u, fs, Mc.R.n(), Me.Need(Hp.Cx.ds(x), st, s),
        ef1, ef_8, hh8, erc8, ern8, erm8, {==}, hhw8, N.le_refl(Me.Need(Hp.Cx.ds(x), st, s)), hstat8_0)

def ev.unlet_copy_cont(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st5: Cr.Cir.State, +st7: Cr.Cir.State,
  +L: List<&2, U32>, +L2: List<&2, U32>, +c: U32, +t: Bk.Term, +v: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +na: U32, +cf: U32,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_5: {Lg.St.first(st5) == Lg.St.first(st) : U32},
  +erc6: {Lg.Reg(Lg.St.set(st5, Mc.R.z(), cf), Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +ewa6: {Lg.Reg(Lg.St.set(st5, Mc.R.z(), cf), Mc.R.wa()) == Some{na} : Maybe<&2, U32>},
  +erm6: {Lg.Reg(Lg.St.set(st5, Mc.R.z(), cf), Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  +hhw5: {R.Hw(st, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
  hk1: N.Le(1n+List.length(&2, U32, L), Me.Need(Hp.Cx.ds(x), st, s)),
  hk2: N.Le(Nat.add(List.length(&2, U32, L2), Nat.add(1n, Pg.Term.size(f))), Me.Need(Hp.Cx.ds(x), st, s)),
  +hstat5_0: {Nat.is_le(R.Stat(st5), R.Stat(st)) == True{} : Bool},
  pcopy: &nr:U32 -> &L3:List<&2, U32> -> {I.Mb.is(Lg.Reg(st7, Mc.R.n()), nr) &&
    Hp.H(x, st7, L3, [Hp.Rt{nr, 0n, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(Lg.St.set(st5, Mc.R.z(), cf), st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
    Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), Pg.Term.size(f))) &&
    R.Hw(Lg.St.set(st5, Mc.R.z(), cf), st7, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L2), Nat.add(1n, Pg.Term.size(f)))) &&
    Nat.is_le(R.Stat(st7), R.Stat(Lg.St.set(st5, Mc.R.z(), cf))) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}},
    st7, Me.Budget(x, st, s), Mv.Next(x, st, s, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  match pcopy:
    case Tuple{+nr, pcopy2}:
      match pcopy2:
        case Tuple{+L3, +hc}:
          +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
          +u = A.AM.copy(f, es)
          +B = Me.Budget(x, st, s)
          +o = A.AO.next{A.AS{False{}, u, fs}}
          +Q = Mv.Next(x, st, s, o)
          +H = Mv.Halt(o)
          +st6 = Lg.St.set(st5, Mc.R.z(), cf)
          +kcopy = Nat.add(List.length(&2, U32, L2), Nat.add(1n, Pg.Term.size(f)))
          +w2 = I.Mb.is(Lg.Reg(st7, Mc.R.n()), nr) && Hp.H(x, st7, L3, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}])
          +w3 = w2 && R.Kept(st6, st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()})
          +w4 = w3 && Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), Pg.Term.size(f)))
          +w5 = w4 && R.Hw(st6, st7, Hp.Cx.fi(x), kcopy)
          +hstat7 = K.bool.and_r(w5, Nat.is_le(R.Stat(st7), R.Stat(st6)), hc)
          +hw5 = K.bool.and_l(w5, Nat.is_le(R.Stat(st7), R.Stat(st6)), hc)
          +hhw7_6 = K.bool.and_r(w4, R.Hw(st6, st7, Hp.Cx.fi(x), kcopy), hw5)
          +hw4 = K.bool.and_l(w4, R.Hw(st6, st7, Hp.Cx.fi(x), kcopy), hw5)
          +hw3 = K.bool.and_l(w3, Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), Pg.Term.size(f))), hw4)
          +hsame7 = ev.same_of_kept(st6, st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()},
            K.bool.and_r(w2, R.Kept(st6, st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()}), hw3))
          +hw2 = K.bool.and_l(w2, R.Kept(st6, st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()}), hw3)
          +hh7 = K.bool.and_r(I.Mb.is(Lg.Reg(st7, Mc.R.n()), nr),
            Hp.H(x, st7, L3, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]), hw2)
          +ern7 = ev.mb_eq(Lg.Reg(st7, Mc.R.n()), nr,
            K.bool.and_l(I.Mb.is(Lg.Reg(st7, Mc.R.n()), nr),
              Hp.H(x, st7, L3, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]), hw2))
          +erc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.c()), Lg.Reg(st6, Mc.R.c()), Some{c},
            ev.same_reg(st6, st7, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.c(), hsame7, {==}), erc6)
          +ewa7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.wa()), Lg.Reg(st6, Mc.R.wa()), Some{na},
            ev.same_reg(st6, st7, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.wa(), hsame7, {==}), ewa6)
          +erm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.mode()), Lg.Reg(st6, Mc.R.mode()), Some{0},
            ev.same_reg(st6, st7, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.mode(), hsame7, {==}), erm6)
          +hhw7_5 = {(%Lg.next.set(st5, Mc.R.z(), cf) :
            {Nat.is_le(U32.to_nat(Lg.St.next(st7)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), kcopy))) == True{} : Bool}; hhw7_6) :
            {R.Hw(st5, st7, Hp.Cx.fi(x), kcopy) == True{} : Bool}}
          +hhw7 = ev.hw_chain(st, st5, st7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L), kcopy, Me.Need(Hp.Cx.ds(x), st, s),
            hhw5, hhw7_5, hk1, hk2)
          +ef_7 = Equal.trans(U32, Lg.St.first(st7), Lg.St.first(st6), Lg.St.first(st),
            ev.same_first(st6, st7, Con{Mc.R.n(), Mc.M.copy.scr()}, hsame7),
            Equal.trans(U32, Lg.St.first(st6), Lg.St.first(st5), Lg.St.first(st), ev.set_first(st5, Mc.R.z(), cf), ef_5))
          +hstat7_0 = ev.le_trans(R.Stat(st7), R.Stat(st5), R.Stat(st),
            (%ev.set_stat(st5, Mc.R.z(), cf) : {Nat.is_le(R.Stat(st7), _) == True{} : Bool}; hstat7), hstat5_0)
          +trel = R.release_arg.spec(x, st7, L3, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [], Mc.R.wa(), na,
            A.Ag{Bk.Quan.Q0{}, False{}, v}, [], hh7, ewa7, {==})
          ev.tot_seq_rout(Mc.M.release.arg(Mc.R.wa()),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}},
            st7, 0n, B,
            st8 => &L4:List<&2, U32> -> {Hp.H(x, st8, L4, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs,
              [Hp.Ch{Hp.Fd(1n, Lg.St.cells(st7), na), []}]) &&
              R.Kept(st7, st8, L4, Mc.M.release.arg.scr()) && R.Shrunk(L4, L3) &&
              U32.is_eq(Lg.St.next(st8), Lg.St.next(st7)) && Nat.is_le(R.Stat(st8), R.Stat(st7)) &&
              I.ImgOK.agree(x, Lg.St.cells(st7), Lg.St.cells(st8)) == True{} : Bool},
            Q, H, ev.fromT(Nat.is_le(0n, B), N.le_zero(B)), trel,
            +st8 => prel => ev.unlet_rel_cont(x, st, s, st7, st8, L3, c, t, nr, u, fs, na, ef1, ef_7, erc7, ern7, erm7, hhw7, hstat7_0, prel))

def ev.unlet_one_cont(+x: Hp.Cx, +st: Cr.Cir.State, +q: Bk.Quan, +v: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +st4: Cr.Cir.State, +st5: Cr.Cir.State, +c: U32,
  +iv: {R.MInv(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_4: {Lg.St.first(st4) == Lg.St.first(st) : U32},
  +enx4: {Lg.St.next(st4) == Lg.St.next(st) : U32},
  +erc4: {Lg.Reg(st4, Mc.R.c()) == Some{c} : Maybe<&2, U32>},
  +erm4: {Lg.Reg(st4, Mc.R.mode()) == Some{0} : Maybe<&2, U32>},
  hk1: N.Le(1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs})),
  +hstat4_0: {Nat.is_le(R.Stat(st4), R.Stat(st)) == True{} : Bool},
  pone: &na:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na) &&
    I.Mb.is(Lg.Reg(st5, Mc.R.clen()), 1) && Hp.H(x, st5, L2, [Hp.Rt{c, 0n, Bk.Term.Let{q, v, f}}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(st4, st5, Hp.V.Live(st), Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, Hp.V.Live(st))) &&
    R.Hw(st4, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, Hp.V.Live(st))) && Nat.is_le(R.Stat(st5), R.Stat(st4)) == True{} : Bool}) ->
  Lg.Tot(Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))),
    Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.z()), Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()),
      Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}}}},
    st5, Me.Budget(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}),
    Mv.Next(x, st, A.AS{False{}, Bk.Term.Let{q, v, f}, fs}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  match pone:
    case Tuple{+na, pone2}:
      match pone2:
        case Tuple{+L2, +ho}:
          +t = Bk.Term.Let{q, v, f}
          +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
          +u = A.AM.copy(f, es)
          +s = A.AS{False{}, t, fs}
          +B = Me.Budget(x, st, s)
          +o = A.AO.next{A.AS{False{}, u, fs}}
          +Q = Mv.Next(x, st, s, o)
          +H = Mv.Halt(o)
          +L = Hp.V.Live(st)
          +q3 = I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.clen()), 1)
          +q4 = q3 && Hp.H(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}])
          +q5 = q4 && R.Kept(st4, st5, L, Mc.M.one.scr())
          +q6 = q5 && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L))
          +q7 = q6 && R.Hw(st4, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
          +hstat5 = K.bool.and_r(q7, Nat.is_le(R.Stat(st5), R.Stat(st4)), ho)
          +h7 = K.bool.and_l(q7, Nat.is_le(R.Stat(st5), R.Stat(st4)), ho)
          +hhw5_4 = K.bool.and_r(q6, R.Hw(st4, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), h7)
          +h6 = K.bool.and_l(q6, R.Hw(st4, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), h7)
          +hl2 = K.bool.and_r(q5, Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)), h6)
          +h5 = K.bool.and_l(q5, Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)), h6)
          +hsame5 = ev.same_of_kept(st4, st5, L, Mc.M.one.scr(), K.bool.and_r(q4, R.Kept(st4, st5, L, Mc.M.one.scr()), h5))
          +h4 = K.bool.and_l(q4, R.Kept(st4, st5, L, Mc.M.one.scr()), h5)
          +hh5 = K.bool.and_r(q3, Hp.H(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]), h4)
          +h3 = K.bool.and_l(q3, Hp.H(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]), h4)
          +eclen5 = ev.mb_eq(Lg.Reg(st5, Mc.R.clen()), 1, K.bool.and_r(I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(st5, Mc.R.clen()), 1), h3))
          +h2 = K.bool.and_l(I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(st5, Mc.R.clen()), 1), h3)
          +ecenv5 = ev.mb_eq(Lg.Reg(st5, Mc.R.cenv()), na, K.bool.and_r(I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na), I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na), h2))
          +ewa5 = ev.mb_eq(Lg.Reg(st5, Mc.R.wa()), na, K.bool.and_l(I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na), I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na), h2))
          +erc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.c()), Lg.Reg(st4, Mc.R.c()), Some{c},
            ev.same_reg(st4, st5, Mc.M.one.scr(), Mc.R.c(), hsame5, {==}), erc4)
          +erm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.mode()), Lg.Reg(st4, Mc.R.mode()), Some{0},
            ev.same_reg(st4, st5, Mc.M.one.scr(), Mc.R.mode(), hsame5, {==}), erm4)
          +hhw5 = {(%enx4 : {Nat.is_le(U32.to_nat(Lg.St.next(st5)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}; hhw5_4) :
            {R.Hw(st, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}}
          +ef_5 = Equal.trans(U32, Lg.St.first(st5), Lg.St.first(st4), Lg.St.first(st),
            ev.same_first(st4, st5, Mc.M.one.scr(), hsame5), ef_4)
          +hstat5_0 = ev.le_trans(R.Stat(st5), R.Stat(st4), R.Stat(st), hstat5, hstat4_0)
          +cf = Hp.Fd(3n, Lg.St.cells(st5), c)
          +hc5 = ev.rts_is_cell(x, st5, c, 0n, t, [], ev.h_rts(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}], hh5))
          +hkf5_all = ev.kid_held(x, st5, L2, c, t, [], fs, [Hp.Ch{na, es}], 3n, f, hh5, {==}, {==}, {==})
          +hn5 = ev.fix_nregs(x, st5, ev.h_fix(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}], hh5))
          +hlz5 = {(%Equal.sym(Nat, Lg.St.nregs(st5), 53n, hn5) : {Nat.is_lt(Mc.R.z(), _) == True{} : Bool}; {==}) :
            {Nat.is_lt(Mc.R.z(), Lg.St.nregs(st5)) == True{} : Bool}}
          +ef3_5 = ev.eval_field(3n, Mc.M.g(Mc.R.c()), st5, c, erc5, hc5)
          +st6 = Lg.St.set(st5, Mc.R.z(), cf)
          +hh6 = Hp.h.set(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}], Mc.R.z(), cf, hh5, {==})
          +erc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.c()), Lg.Reg(st5, Mc.R.c()), Some{c}, Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.c(), hlz5), erc5)
          +erm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.mode()), Lg.Reg(st5, Mc.R.mode()), Some{0}, Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.mode(), hlz5), erm5)
          +ewa6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.wa()), Lg.Reg(st5, Mc.R.wa()), Some{na}, Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.wa(), hlz5), ewa5)
          +ecenv6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.cenv()), Lg.Reg(st5, Mc.R.cenv()), Some{na}, Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.cenv(), hlz5), ecenv5)
          +eclen6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.clen()), Lg.Reg(st5, Mc.R.clen()), Some{1}, Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.clen(), hlz5), eclen5)
          +erz6 = Lg.reg.set(st5, Mc.R.z(), cf, Mc.R.z(), hlz5)
          +hkf6_all = ev.set_keep_held_rc(x, st5, Mc.R.z(), cf, L2, cf, 1n, f, hkf5_all)
          +hkf6_12 = K.bool.and_l(Hp.V.Held(x, st6, L2, cf, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf, 1n),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf), x, st6, L2), hkf6_all)
          +hkf6 = K.bool.and_l(Hp.V.Held(x, st6, L2, cf, 1n, f), Hp.V.rc(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf, 1n), hkf6_12)
          +hcin6 = K.bool.and_r(Hp.V.Held(x, st6, L2, cf, 1n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf, 1n),
            Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf), x, st6, L2), hkf6_all)
          +hc_copy = K.bool.and_i(I.Mb.is(Lg.Reg(st6, Mc.R.z()), cf) && Hp.V.Held(x, st6, L2, cf, 1n, f) &&
            Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf), x, st6, L2),
            Nat.is_le(1n, 1n) || Hp.Fl(Lg.St.cells(st6), cf, Mc.F.static()),
            K.bool.and_i(I.Mb.is(Lg.Reg(st6, Mc.R.z()), cf) && Hp.V.Held(x, st6, L2, cf, 1n, f),
              Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cf), x, st6, L2),
              K.bool.and_i(I.Mb.is(Lg.Reg(st6, Mc.R.z()), cf), Hp.V.Held(x, st6, L2, cf, 1n, f), ev.mb_of_some(Lg.Reg(st6, Mc.R.z()), cf, erz6), hkf6),
              hcin6),
            {==})
          +he_copy = K.bool.and_i(I.Mb.is(Lg.Reg(st6, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(st6, Mc.R.clen()), 1),
            ev.mb_of_some(Lg.Reg(st6, Mc.R.cenv()), na, ecenv6), ev.mb_of_some(Lg.Reg(st6, Mc.R.clen()), 1, eclen6))
          +hk2 = ev.need_ge_unlet(x, st, q, v, f, fs, L2, iv, hl2)
          +tcopy = R.copy.spec(x, st6, L2, [Hp.Rt{c, 0n, t}], fs, [], False{}, cf, f, na, es, hh6, hc_copy, he_copy, {==})
          +kcopy = Nat.add(List.length(&2, U32, L2), Nat.add(1n, Pg.Term.size(f)))
          +tail_copy = ev.tot_seq_rout(Mc.M.copy(Mc.R.n(), Mc.R.z()),
            Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()), Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()),
              Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}},
            st6, R.Copy.budget(x, L2, f, es), B,
            st7 => &nr:U32 -> &L3:List<&2, U32> -> {I.Mb.is(Lg.Reg(st7, Mc.R.n()), nr) &&
              Hp.H(x, st7, L3, [Hp.Rt{nr, 0n, u}, Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]) &&
              R.Kept(st6, st7, L2, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
              Nat.is_le(List.length(&2, U32, L3), Nat.add(List.length(&2, U32, L2), Pg.Term.size(f))) &&
              R.Hw(st6, st7, Hp.Cx.fi(x), kcopy) && Nat.is_le(R.Stat(st7), R.Stat(st6)) == True{} : Bool},
            Q, H, ev.bytes_le_budget(x, st, s, kcopy, hk2), tcopy,
            +st7 => pcopy => ev.unlet_copy_cont(x, st, s, st5, st7, L, L2, c, t, v, f, fs, na, cf, ef1, ef_5, erc6, ewa6, erm6, hhw5, hk1, hk2, hstat5_0, pcopy))
          ev.tot_seq_set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c())),
            Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.z()), Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()),
              Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}}},
            st5, B, Q, H, cf, ef3_5, hlz5, tail_copy)

def Mv.mv.ev.unlet(x, st, q, v, f, fs, iv, hv, hq):
  +t = Bk.Term.Let{q, v, f}
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, u, fs}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +cv = Hp.Fd(2n, m, c)
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, [Hp.Rt{c, 0n, t}], fs, []), iv)
  +ef1 = ev.fix_fi(x, st, ev.h_fix(x, st, L, [Hp.Rt{c, 0n, t}], fs, [], hh0))
  +st2 = ev.st2(st, t)
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +erc2 = ev.st2_reg_c(x, st, t, fs, iv)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +erm2 = ev.st2_reg_mode(x, st, t, fs, iv)
  +hc2 = ev.rts_is_cell(x, st2, c, 0n, t, [], ev.h_rts(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(Lg.St.set(st, Mc.R.c(), c)), m,
    Lg.cells.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), 3), Lg.cells.set(st, Mc.R.c(), c))
  +hkv_raw = ev.kid_held(x, st2, L, c, t, [], fs, [], 2n, v, hh2, {==}, {==}, {==})
  +hkv2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(2n, _, c), 0n, v) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c)), x, st2, L) == True{} : Bool}; hkv_raw) :
    {Hp.V.Held(x, st2, L, cv, 0n, v) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cv, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cv), x, st2, L) == True{} : Bool}}
  +hn2 = ev.fix_nregs(x, st2, ev.h_fix(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +hly2 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 53n, hn2) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.y(), Lg.St.nregs(st2)) == True{} : Bool}}
  +efv2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.c())), st2), Some{Hp.Fd(2n, Lg.St.cells(st2), c)}, Some{cv},
    ev.eval_field(2n, Mc.M.g(Mc.R.c()), st2, c, erc2, hc2),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(2n, mm, c)}, Lg.St.cells(st2), m, ecells2))
  # st3 = set(st2, R.y(), cv)
  +st3 = Lg.St.set(st2, Mc.R.y(), cv)
  +hh3 = Hp.h.set(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cv, hh2, {==})
  +erc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.c()), Lg.Reg(st2, Mc.R.c()), Some{c},
    Lg.reg.set(st2, Mc.R.y(), cv, Mc.R.c(), hly2), erc2)
  +ery3 = Lg.reg.set(st2, Mc.R.y(), cv, Mc.R.y(), hly2)
  +erm3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.mode()), Lg.Reg(st2, Mc.R.mode()), Some{0},
    Lg.reg.set(st2, Mc.R.y(), cv, Mc.R.mode(), hly2), erm2)
  +hkv3 = ev.set_keep_held_rc(x, st2, Mc.R.y(), cv, L, cv, 0n, v, hkv2)
  +hcv3_cell = ev.in_is_cell(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], cv, hh3,
    K.bool.and_l(Hp.V.in(x, st3, L, cv), Hp.V.is(Hp.V.at(x, st3, cv, 0n), v),
      K.bool.and_l(Hp.V.Held(x, st3, L, cv, 0n, v), Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), cv, 0n),
        K.bool.and_l(Hp.V.Held(x, st3, L, cv, 0n, v) && Hp.V.rc(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), cv, 0n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st3)), Lg.St.cells(st3), cv), x, st3, L), hkv3))))
  # st4 = ev.inc_st(st3, cv)
  +st4 = ev.inc_st(st3, cv)
  +hinc4 = ev.inc_exact(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cv, 0n, v, hh3, ery3, hkv3, {==})
  +hh4 = K.bool.and_l(Hp.H(x, st4, L, [Hp.Rt{cv, 0n, v}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st4), R.Stat(st3)), hinc4)
  +hstat4 = K.bool.and_r(Hp.H(x, st4, L, [Hp.Rt{cv, 0n, v}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st4), R.Stat(st3)), hinc4)
  +erc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.c()), Lg.Reg(st3, Mc.R.c()), Some{c}, ev.inc_reg(st3, cv, Mc.R.c()), erc3)
  +ery4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.y()), Lg.Reg(st3, Mc.R.y()), Some{cv}, ev.inc_reg(st3, cv, Mc.R.y()), ery3)
  +erm4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.mode()), Lg.Reg(st3, Mc.R.mode()), Some{0}, ev.inc_reg(st3, cv, Mc.R.mode()), erm3)
  +enx4 = Equal.trans(U32, Lg.St.next(st4), Lg.St.next(st3), Lg.St.next(st), ev.inc_next(st3, cv),
    Equal.trans(U32, Lg.St.next(st3), Lg.St.next(st2), Lg.St.next(st), Lg.next.set(st2, Mc.R.y(), cv), ev.st2_next(st, t)))
  +ef_4 = Equal.trans(U32, Lg.St.first(st4), Lg.St.first(st3), Lg.St.first(st), ev.inc_first(st3, cv),
    Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st), ev.set_first(st2, Mc.R.y(), cv), ev.st2_first(st, t)))
  +estat3 = Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), ev.set_stat(st2, Mc.R.y(), cv), ev.st2_stat(st, t))
  +hstat4_0 = {(%estat3 : {Nat.is_le(R.Stat(st4), _) == True{} : Bool}; hstat4) : {Nat.is_le(R.Stat(st4), R.Stat(st)) == True{} : Bool}}
  +hk1 = ev.need_ge_1(x, st, s, iv)
  +tone = R.one.spec(x, st4, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cv, v, hh4, ery4, {==})
  +tail_one = ev.tot_seq_rout(Mc.M.one(Mc.R.y()),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))),
      Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.z()), Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()),
        Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}}}},
    st4, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B,
    st5 => &na:U32 -> &L2:List<&2, U32> -> {I.Mb.is(Lg.Reg(st5, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(st5, Mc.R.cenv()), na) &&
      I.Mb.is(Lg.Reg(st5, Mc.R.clen()), 1) && Hp.H(x, st5, L2, [Hp.Rt{c, 0n, t}], fs, [Hp.Ch{na, es}]) &&
      R.Kept(st4, st5, L, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
      R.Hw(st4, st5, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st5), R.Stat(st4)) == True{} : Bool},
    Q, H, ev.bytes_le_budget(x, st, s, 1n+List.length(&2, U32, L), hk1), tone,
    +st5 => pone => ev.unlet_one_cont(x, st, q, v, f, fs, st4, st5, c, iv, ef1, ef_4, enx4, erc4, erm4, hk1, hstat4_0, pone))
  +tunlet = ev.tot_seq_set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.c())),
    Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.one(Mc.R.y()),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))),
        Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.z()), Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()),
          Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}}}}}},
    st2, B, Q, H, cv, efv2, hly2,
    ev.tot_seq_inc(Mc.R.y(),
      Cr.Cir.Stmt.seq{Mc.M.one(Mc.R.y()),
        Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))),
          Cr.Cir.Stmt.seq{Mc.M.copy(Mc.R.n(), Mc.R.z()), Cr.Cir.Stmt.seq{Mc.M.release.arg(Mc.R.wa()),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Cr.Cir.Stmt.nop{}}}}}}},
      st3, B, Q, H, cv, ery3, hcv3_cell, tail_one))
  +eqcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(El.Quan.live(q))}, Some{0}, ev.eval_q_ne0(x, st, t, fs, q, iv, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, El.Quan.live(q), False{}, hq))
  +tlet = ev.tot_if_f(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    Mc.M.ev.frame(Mc.M.header(Mc.K.let_in(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 2n, 3n),
    Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.c()))), Mc.M.inc(Mc.R.y()), Mc.M.one(Mc.R.y()),
      Mc.M.set(Mc.R.z(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()),
      Mc.M.dec(Mc.R.c()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    st2, B, Q, H, 0, eqcond, {==}, tunlet)
  +t4 = ev.tot_tag_eq(Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, tlet)
  +t3 = ev.tot_tag_ne(Mc.T.let(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.let(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.let(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.tup(x, st, q, a, b, fs, iv, hv, hq):
  +t = Bk.Term.Tup{q, a, b}
  +fr = A.AF{A.FK.tupb{}, q, False{}, b, b}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, a, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +eqn = ev.qn_eq_of_m(x, st, t, fs, q, iv, {==})
  +eqcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(El.Quan.live(q))}, Some{1}, ev.eval_q_ne0(x, st, t, fs, q, iv, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, bl => Some{Bool.to_u32(bl)}, El.Quan.live(q), True{}, hq))
  +tframe = ev.run_frame(x, st, t, fs, Mc.M.header(Mc.K.tup_b(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    2n, 3n, a, b, fr, iv, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    +u => erc => hin => efd0 => ev.ev_header_q(x, u, Hp.V.Live(st), Lg.St.reg(st, Mc.R.focus()), Mc.K.tup_b(), q, erc, hin,
      Equal.trans(U32, Hp.Qn(Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())),
        Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3),
          Hp.Fd(0n, Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())), Hp.Fd(0n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), efd0),
        eqn)))
  +ttup = ev.tot_if_t(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    Mc.M.ev.frame(Mc.M.header(Mc.K.tup_b(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 2n, 3n),
    Mc.M.ev.frame(Mc.M.header(Mc.K.tup_a(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 3n, 2n),
    st2, B, Q, H, 1, eqcond, {==}, tframe)
  +t5 = ev.tot_tag_eq(Mc.T.tup(), Mc.M.ev.tup(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))), st2, B, Q, H, et, ttup)
  +t4 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, {==}, t5)
  +t3 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.tup0(x, st, q, a, b, fs, iv, hv, hq):
  +t = Bk.Term.Tup{q, a, b}
  +fr = A.AF{A.FK.tupa{}, q, False{}, a, a}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, b, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +eqn = ev.qn_eq_of_m(x, st, t, fs, q, iv, {==})
  +eqcond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), st2),
    Some{Bool.to_u32(El.Quan.live(q))}, Some{0}, ev.eval_q_ne0(x, st, t, fs, q, iv, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, bl => Some{Bool.to_u32(bl)}, El.Quan.live(q), False{}, hq))
  +tframe = ev.run_frame(x, st, t, fs, Mc.M.header(Mc.K.tup_a(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    3n, 2n, b, a, fr, iv, {==}, {==}, {==}, {==}, {==}, {==}, {==},
    +u => erc => hin => efd0 => ev.ev_header_q(x, u, Hp.V.Live(st), Lg.St.reg(st, Mc.R.focus()), Mc.K.tup_a(), q, erc, hin,
      Equal.trans(U32, Hp.Qn(Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())),
        Hp.Qn(Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), Mc.Img.quan(q),
        Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3),
          Hp.Fd(0n, Lg.St.cells(u), Lg.St.reg(st, Mc.R.focus())), Hp.Fd(0n, Lg.St.cells(st), Lg.St.reg(st, Mc.R.focus())), efd0),
        eqn)))
  +ttup = ev.tot_if_f(Mc.M.ne(Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)),
    Mc.M.ev.frame(Mc.M.header(Mc.K.tup_b(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 2n, 3n),
    Mc.M.ev.frame(Mc.M.header(Mc.K.tup_a(), Mc.M.q(Mc.M.g(Mc.R.c())), Mc.M.c(0)), 3n, 2n),
    st2, B, Q, H, 0, eqcond, {==}, tframe)
  +t5 = ev.tot_tag_eq(Mc.T.tup(), Mc.M.ev.tup(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))), st2, B, Q, H, et, ttup)
  +t4 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, {==}, t5)
  +t3 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.tup(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.rwt(x, st, e, P, f, fs, iv, hv):
  +t = Bk.Term.Rwt{e, P, f}
  +fr = A.AF{A.FK.rwt{}, Bk.Quan.Q0{}, False{}, P, f}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, e, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +L = Hp.V.Live(st)
  +c = Lg.St.reg(st, Mc.R.focus())
  +m = Lg.St.cells(st)
  +cx = Hp.Fd(2n, m, c)
  +cy = Hp.Fd(3n, m, c)
  +cz = Hp.Fd(4n, m, c)
  +hh0 = K.bool.and_r(R.MInv.mode(st, False{}), Hp.H(x, st, L, [Hp.Rt{c, 0n, t}], fs, []), iv)
  +ef1 = ev.fix_fi(x, st, ev.h_fix(x, st, L, [Hp.Rt{c, 0n, t}], fs, [], hh0))
  +st2 = ev.st2(st, t)
  +hh2 = ev.st2_h(x, st, t, fs, iv)
  +erc2 = ev.st2_reg_c(x, st, t, fs, iv)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +erm2 = ev.st2_reg_mode(x, st, t, fs, iv)
  +hc2 = ev.rts_is_cell(x, st2, c, 0n, t, [], ev.h_rts(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +ecells2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st2), Lg.St.cells(Lg.St.set(st, Mc.R.c(), c)), m,
    Lg.cells.set(Lg.St.set(st, Mc.R.c(), c), Mc.R.tag(), 18), Lg.cells.set(st, Mc.R.c(), c))
  +hkx2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(2n, _, c), 0n, e) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(2n, _, c)), x, st2, L) == True{} : Bool};
    ev.kid_held(x, st2, L, c, t, [], fs, [], 2n, e, hh2, {==}, {==}, {==})) :
    {Hp.V.Held(x, st2, L, cx, 0n, e) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cx, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cx), x, st2, L) == True{} : Bool}}
  +hky2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(3n, _, c), 2n, P) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(3n, _, c), 2n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(3n, _, c)), x, st2, L) == True{} : Bool};
    ev.kid_held(x, st2, L, c, t, [], fs, [], 3n, P, hh2, {==}, {==}, {==})) :
    {Hp.V.Held(x, st2, L, cy, 2n, P) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cy, 2n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cy), x, st2, L) == True{} : Bool}}
  +hkz2 = {(%ecells2 : {Hp.V.Held(x, st2, L, Hp.Fd(4n, _, c), 0n, f) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(4n, _, c), 0n) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), Hp.Fd(4n, _, c)), x, st2, L) == True{} : Bool};
    ev.kid_held(x, st2, L, c, t, [], fs, [], 4n, f, hh2, {==}, {==}, {==})) :
    {Hp.V.Held(x, st2, L, cz, 0n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cz, 0n) &&
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), cz), x, st2, L) == True{} : Bool}}
  +hn2 = ev.fix_nregs(x, st2, ev.h_fix(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], hh2))
  +hlx2 = {(%Equal.sym(Nat, Lg.St.nregs(st2), 53n, hn2) : {Nat.is_lt(Mc.R.x(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.x(), Lg.St.nregs(st2)) == True{} : Bool}}
  +ef2_2 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.c())), st2), Some{Hp.Fd(2n, Lg.St.cells(st2), c)}, Some{cx},
    ev.eval_field(2n, Mc.M.g(Mc.R.c()), st2, c, erc2, hc2),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(2n, mm, c)}, Lg.St.cells(st2), m, ecells2))
  # st3 = set(st2, R.x(), cx)
  +st3 = Lg.St.set(st2, Mc.R.x(), cx)
  +hh3 = Hp.h.set(x, st2, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.x(), cx, hh2, {==})
  +hn3 = Equal.trans(Nat, Lg.St.nregs(st3), Lg.St.nregs(st2), 53n, Lg.nregs.set(st2, Mc.R.x(), cx), hn2)
  +hly3 = {(%Equal.sym(Nat, Lg.St.nregs(st3), 53n, hn3) : {Nat.is_lt(Mc.R.y(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.y(), Lg.St.nregs(st3)) == True{} : Bool}}
  +erc3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.c()), Lg.Reg(st2, Mc.R.c()), Some{c}, Lg.reg.set(st2, Mc.R.x(), cx, Mc.R.c(), hlx2), erc2)
  +erx3 = Lg.reg.set(st2, Mc.R.x(), cx, Mc.R.x(), hlx2)
  +erm3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st3, Mc.R.mode()), Lg.Reg(st2, Mc.R.mode()), Some{0}, Lg.reg.set(st2, Mc.R.x(), cx, Mc.R.mode(), hlx2), erm2)
  +hc3 = {(%Equal.sym(Bool, Lg.St.is_cell(st3, c), Lg.St.is_cell(st2, c), ev.set_is_cell(st2, Mc.R.x(), cx, c)) : {_ == True{} : Bool}; hc2) :
    {Lg.St.is_cell(st3, c) == True{} : Bool}}
  +ecells3 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st3), Lg.St.cells(st2), m, Lg.cells.set(st2, Mc.R.x(), cx), ecells2)
  +ef3_3 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.c())), st3), Some{Hp.Fd(3n, Lg.St.cells(st3), c)}, Some{cy},
    ev.eval_field(3n, Mc.M.g(Mc.R.c()), st3, c, erc3, hc3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(3n, mm, c)}, Lg.St.cells(st3), m, ecells3))
  # st4 = set(st3, R.y(), cy)
  +st4 = Lg.St.set(st3, Mc.R.y(), cy)
  +hh4 = Hp.h.set(x, st3, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cy, hh3, {==})
  +hn4 = Equal.trans(Nat, Lg.St.nregs(st4), Lg.St.nregs(st3), 53n, Lg.nregs.set(st3, Mc.R.y(), cy), hn3)
  +hlz4 = {(%Equal.sym(Nat, Lg.St.nregs(st4), 53n, hn4) : {Nat.is_lt(Mc.R.z(), _) == True{} : Bool}; {==}) :
    {Nat.is_lt(Mc.R.z(), Lg.St.nregs(st4)) == True{} : Bool}}
  +erc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.c()), Lg.Reg(st3, Mc.R.c()), Some{c}, Lg.reg.set(st3, Mc.R.y(), cy, Mc.R.c(), hly3), erc3)
  +erx4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.x()), Lg.Reg(st3, Mc.R.x()), Some{cx}, Lg.reg.set(st3, Mc.R.y(), cy, Mc.R.x(), hly3), erx3)
  +ery4 = Lg.reg.set(st3, Mc.R.y(), cy, Mc.R.y(), hly3)
  +erm4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st4, Mc.R.mode()), Lg.Reg(st3, Mc.R.mode()), Some{0}, Lg.reg.set(st3, Mc.R.y(), cy, Mc.R.mode(), hly3), erm3)
  +hc4 = {(%Equal.sym(Bool, Lg.St.is_cell(st4, c), Lg.St.is_cell(st3, c), ev.set_is_cell(st3, Mc.R.y(), cy, c)) : {_ == True{} : Bool}; hc3) :
    {Lg.St.is_cell(st4, c) == True{} : Bool}}
  +ecells4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), m, Lg.cells.set(st3, Mc.R.y(), cy), ecells3)
  +ef4_4 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(4n, Mc.M.g(Mc.R.c())), st4), Some{Hp.Fd(4n, Lg.St.cells(st4), c)}, Some{cz},
    ev.eval_field(4n, Mc.M.g(Mc.R.c()), st4, c, erc4, hc4),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, mm => Some{Hp.Fd(4n, mm, c)}, Lg.St.cells(st4), m, ecells4))
  # st5 = set(st4, R.z(), cz)
  +st5 = Lg.St.set(st4, Mc.R.z(), cz)
  +hh5 = Hp.h.set(x, st4, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.z(), cz, hh4, {==})
  +erc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.c()), Lg.Reg(st4, Mc.R.c()), Some{c}, Lg.reg.set(st4, Mc.R.z(), cz, Mc.R.c(), hlz4), erc4)
  +erx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.x()), Lg.Reg(st4, Mc.R.x()), Some{cx}, Lg.reg.set(st4, Mc.R.z(), cz, Mc.R.x(), hlz4), erx4)
  +ery5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.y()), Lg.Reg(st4, Mc.R.y()), Some{cy}, Lg.reg.set(st4, Mc.R.z(), cz, Mc.R.y(), hlz4), ery4)
  +erz5 = Lg.reg.set(st4, Mc.R.z(), cz, Mc.R.z(), hlz4)
  +erm5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st5, Mc.R.mode()), Lg.Reg(st4, Mc.R.mode()), Some{0}, Lg.reg.set(st4, Mc.R.z(), cz, Mc.R.mode(), hlz4), erm4)
  +enx5_2 = Equal.trans(U32, Lg.St.next(st5), Lg.St.next(st4), Lg.St.next(st2), Lg.next.set(st4, Mc.R.z(), cz),
    Equal.trans(U32, Lg.St.next(st4), Lg.St.next(st3), Lg.St.next(st2), Lg.next.set(st3, Mc.R.y(), cy), Lg.next.set(st2, Mc.R.x(), cx)))
  +ecells5_2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(st5), Lg.St.cells(st4), Lg.St.cells(st2), Lg.cells.set(st4, Mc.R.z(), cz),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(st4), Lg.St.cells(st3), Lg.St.cells(st2), Lg.cells.set(st3, Mc.R.y(), cy), Lg.cells.set(st2, Mc.R.x(), cx)))
  +hkx5 = ev.set_keep_held_rc(x, st4, Mc.R.z(), cz, L, cx, 0n, e,
    ev.set_keep_held_rc(x, st3, Mc.R.y(), cy, L, cx, 0n, e, ev.set_keep_held_rc(x, st2, Mc.R.x(), cx, L, cx, 0n, e, hkx2)))
  +hky5 = ev.set_keep_held_rc(x, st4, Mc.R.z(), cz, L, cy, 2n, P,
    ev.set_keep_held_rc(x, st3, Mc.R.y(), cy, L, cy, 2n, P, ev.set_keep_held_rc(x, st2, Mc.R.x(), cx, L, cy, 2n, P, hky2)))
  +hkz5 = ev.set_keep_held_rc(x, st4, Mc.R.z(), cz, L, cz, 0n, f,
    ev.set_keep_held_rc(x, st3, Mc.R.y(), cy, L, cz, 0n, f, ev.set_keep_held_rc(x, st2, Mc.R.x(), cx, L, cz, 0n, f, hkz2)))
  +hcx5_cell = ev.in_is_cell(x, st5, L, [Hp.Rt{c, 0n, t}], fs, [], cx, hh5,
    K.bool.and_l(Hp.V.in(x, st5, L, cx), Hp.V.is(Hp.V.at(x, st5, cx, 0n), e),
      K.bool.and_l(Hp.V.Held(x, st5, L, cx, 0n, e), Hp.V.rc(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cx, 0n),
        K.bool.and_l(Hp.V.Held(x, st5, L, cx, 0n, e) && Hp.V.rc(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cx, 0n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st5)), Lg.St.cells(st5), cx), x, st5, L), hkx5))))
  # st6 = inc(st5, cx)
  +st6 = ev.inc_st(st5, cx)
  +hinc6 = ev.inc_exact(x, st5, L, [Hp.Rt{c, 0n, t}], fs, [], Mc.R.x(), cx, 0n, e, hh5, erx5, hkx5, {==})
  +hh6 = K.bool.and_l(Hp.H(x, st6, L, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st6), R.Stat(st5)), hinc6)
  +hstat6 = K.bool.and_r(Hp.H(x, st6, L, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st6), R.Stat(st5)), hinc6)
  +erc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.c()), Lg.Reg(st5, Mc.R.c()), Some{c}, ev.inc_reg(st5, cx, Mc.R.c()), erc5)
  +erx6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.x()), Lg.Reg(st5, Mc.R.x()), Some{cx}, ev.inc_reg(st5, cx, Mc.R.x()), erx5)
  +ery6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.y()), Lg.Reg(st5, Mc.R.y()), Some{cy}, ev.inc_reg(st5, cx, Mc.R.y()), ery5)
  +erz6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.z()), Lg.Reg(st5, Mc.R.z()), Some{cz}, ev.inc_reg(st5, cx, Mc.R.z()), erz5)
  +erm6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st6, Mc.R.mode()), Lg.Reg(st5, Mc.R.mode()), Some{0}, ev.inc_reg(st5, cx, Mc.R.mode()), erm5)
  +hky6 = ev.inc_keep_held_rc(x, st5, L, cx, cy, 2n, P, hky5)
  +hkz6 = ev.inc_keep_held_rc(x, st5, L, cx, cz, 0n, f, hkz5)
  +hcy6_cell = ev.in_is_cell(x, st6, L, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], cy, hh6,
    K.bool.and_l(Hp.V.in(x, st6, L, cy), Hp.V.is(Hp.V.at(x, st6, cy, 2n), P),
      K.bool.and_l(Hp.V.Held(x, st6, L, cy, 2n, P), Hp.V.rc(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cy, 2n),
        K.bool.and_l(Hp.V.Held(x, st6, L, cy, 2n, P) && Hp.V.rc(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cy, 2n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st6)), Lg.St.cells(st6), cy), x, st6, L), hky6))))
  # st7 = inc(st6, cy)
  +st7 = ev.inc_st(st6, cy)
  +hinc7 = ev.inc_exact(x, st6, L, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], Mc.R.y(), cy, 2n, P, hh6, ery6, hky6, {==})
  +hh7 = K.bool.and_l(Hp.H(x, st7, L, [Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st7), R.Stat(st6)), hinc7)
  +hstat7 = K.bool.and_r(Hp.H(x, st7, L, [Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []), Nat.is_le(R.Stat(st7), R.Stat(st6)), hinc7)
  +erc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.c()), Lg.Reg(st6, Mc.R.c()), Some{c}, ev.inc_reg(st6, cy, Mc.R.c()), erc6)
  +erx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.x()), Lg.Reg(st6, Mc.R.x()), Some{cx}, ev.inc_reg(st6, cy, Mc.R.x()), erx6)
  +ery7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.y()), Lg.Reg(st6, Mc.R.y()), Some{cy}, ev.inc_reg(st6, cy, Mc.R.y()), ery6)
  +erz7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.z()), Lg.Reg(st6, Mc.R.z()), Some{cz}, ev.inc_reg(st6, cy, Mc.R.z()), erz6)
  +erm7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st7, Mc.R.mode()), Lg.Reg(st6, Mc.R.mode()), Some{0}, ev.inc_reg(st6, cy, Mc.R.mode()), erm6)
  +hkz7 = ev.inc_keep_held_rc(x, st6, L, cy, cz, 0n, f, hkz6)
  +hcz7_cell = ev.in_is_cell(x, st7, L, [Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], cz, hh7,
    K.bool.and_l(Hp.V.in(x, st7, L, cz), Hp.V.is(Hp.V.at(x, st7, cz, 0n), f),
      K.bool.and_l(Hp.V.Held(x, st7, L, cz, 0n, f), Hp.V.rc(U32.to_nat(Lg.St.next(st7)), Lg.St.cells(st7), cz, 0n),
        K.bool.and_l(Hp.V.Held(x, st7, L, cz, 0n, f) && Hp.V.rc(U32.to_nat(Lg.St.next(st7)), Lg.St.cells(st7), cz, 0n),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st7)), Lg.St.cells(st7), cz), x, st7, L), hkz7))))
  # st8 = inc(st7, cz)
  +st8 = ev.inc_st(st7, cz)
  +hinc8 = ev.inc_exact(x, st7, L, [Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], Mc.R.z(), cz, 0n, f, hh7, erz7, hkz7, {==})
  +hh8_raw = K.bool.and_l(Hp.H(x, st8, L, [Hp.Rt{cz, 0n, f}, Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []),
    Nat.is_le(R.Stat(st8), R.Stat(st7)), hinc8)
  +hh8 = Hp.h.rts_swap(x, st8, L, [], Hp.Rt{cz, 0n, f}, Hp.Rt{cy, 2n, P}, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], hh8_raw)
  +hstat8 = K.bool.and_r(Hp.H(x, st8, L, [Hp.Rt{cz, 0n, f}, Hp.Rt{cy, 2n, P}, Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, []),
    Nat.is_le(R.Stat(st8), R.Stat(st7)), hinc8)
  +erc8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.c()), Lg.Reg(st7, Mc.R.c()), Some{c}, ev.inc_reg(st7, cz, Mc.R.c()), erc7)
  +erx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.x()), Lg.Reg(st7, Mc.R.x()), Some{cx}, ev.inc_reg(st7, cz, Mc.R.x()), erx7)
  +ery8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.y()), Lg.Reg(st7, Mc.R.y()), Some{cy}, ev.inc_reg(st7, cz, Mc.R.y()), ery7)
  +erz8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.z()), Lg.Reg(st7, Mc.R.z()), Some{cz}, ev.inc_reg(st7, cz, Mc.R.z()), erz7)
  +erm8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.mode()), Lg.Reg(st7, Mc.R.mode()), Some{0}, ev.inc_reg(st7, cz, Mc.R.mode()), erm7)
  +hevs8 = {(%Equal.sym(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.y()), Some{cy}, ery8) :
    {R.Evs.con(Some{38}, R.Evs.con(_, R.Evs.con(Lg.Reg(st8, Mc.R.z()), Some{[]}))) == Some{[38, cy, cz]} : Maybe<&2, List<&2, U32>>};
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(st8, Mc.R.z()), Some{cz}, erz8) :
      {R.Evs.con(Some{38}, R.Evs.con(Some{cy}, R.Evs.con(_, Some{[]}))) == Some{[38, cy, cz]} : Maybe<&2, List<&2, U32>>};
    {==}) :
    {R.Evs([Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())], x, st8, L, [Mc.R.fr(), Mc.R.free()]) ==
      Some{[R.Fr.header(fr), cy, cz]} : Maybe<&2, List<&2, U32>>}}
  +enx8 = Equal.trans(U32, Lg.St.next(st8), Lg.St.next(st7), Lg.St.next(st), ev.inc_next(st7, cz),
    Equal.trans(U32, Lg.St.next(st7), Lg.St.next(st6), Lg.St.next(st), ev.inc_next(st6, cy),
      Equal.trans(U32, Lg.St.next(st6), Lg.St.next(st5), Lg.St.next(st), ev.inc_next(st5, cx),
        Equal.trans(U32, Lg.St.next(st5), Lg.St.next(st2), Lg.St.next(st), enx5_2, ev.st2_next(st, t)))))
  +ef_8 = Equal.trans(U32, Lg.St.first(st8), Lg.St.first(st7), Lg.St.first(st), ev.inc_first(st7, cz),
    Equal.trans(U32, Lg.St.first(st7), Lg.St.first(st6), Lg.St.first(st), ev.inc_first(st6, cy),
      Equal.trans(U32, Lg.St.first(st6), Lg.St.first(st5), Lg.St.first(st), ev.inc_first(st5, cx),
        Equal.trans(U32, Lg.St.first(st5), Lg.St.first(st4), Lg.St.first(st), ev.set_first(st4, Mc.R.z(), cz),
          Equal.trans(U32, Lg.St.first(st4), Lg.St.first(st3), Lg.St.first(st), ev.set_first(st3, Mc.R.y(), cy),
            Equal.trans(U32, Lg.St.first(st3), Lg.St.first(st2), Lg.St.first(st), ev.set_first(st2, Mc.R.x(), cx), ev.st2_first(st, t)))))))
  +estat5 = Equal.trans(Nat, R.Stat(st5), R.Stat(st4), R.Stat(st), ev.set_stat(st4, Mc.R.z(), cz),
    Equal.trans(Nat, R.Stat(st4), R.Stat(st3), R.Stat(st), ev.set_stat(st3, Mc.R.y(), cy),
      Equal.trans(Nat, R.Stat(st3), R.Stat(st2), R.Stat(st), ev.set_stat(st2, Mc.R.x(), cx), ev.st2_stat(st, t))))
  +hstat8_0 = ev.le_trans(R.Stat(st8), R.Stat(st7), R.Stat(st), hstat8,
    ev.le_trans(R.Stat(st7), R.Stat(st6), R.Stat(st), hstat7,
      (%estat5 : {Nat.is_le(R.Stat(st6), _) == True{} : Bool}; hstat6)))
  +hk1 = ev.need_ge_1(x, st, s, iv)
  +tpush = R.push.spec(x, st8, L, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], fs, [], fr, Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z()), cy, cz, hh8, hevs8)
  +tail_push = ev.tot_seq_rout(Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
    Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}},
    st8, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)), B,
    st9 => &L2:List<&2, U32> -> {Hp.H(x, st9, L2, [Hp.Rt{cx, 0n, e}, Hp.Rt{c, 0n, t}], Con{fr, fs}, []) &&
      R.Kept(st8, st9, L, Mc.M.push.scr()) && Nat.is_le(List.length(&2, U32, L2), 1n+List.length(&2, U32, L)) &&
      R.Hw(st8, st9, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) && Nat.is_le(R.Stat(st9), R.Stat(st8)) == True{} : Bool},
    Q, H, ev.bytes_le_budget(x, st, s, 1n+List.length(&2, U32, L), hk1), tpush,
    +st9 => ppush => ev.push_cont(x, st, s, st8, st9, L, c, t, cx, e, fr, fs, ef1, ef_8, enx8, erc8, erx8, erm8, hk1, hstat8_0, ppush))
  +trwt = ev.tot_seq_set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.c())),
    Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.y(), Mc.M.f(3n, Mc.M.g(Mc.R.c()))),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(4n, Mc.M.g(Mc.R.c()))),
        Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.x()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.z()),
          Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}}}}},
    st2, B, Q, H, cx, ef2_2, hlx2,
    ev.tot_seq_set(Mc.R.y(), Mc.M.f(3n, Mc.M.g(Mc.R.c())),
      Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.z(), Mc.M.f(4n, Mc.M.g(Mc.R.c()))),
        Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.x()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.z()),
          Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}}}},
      st3, B, Q, H, cy, ef3_3, hly3,
      ev.tot_seq_set(Mc.R.z(), Mc.M.f(4n, Mc.M.g(Mc.R.c())),
        Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.x()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.z()),
          Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
            Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}}},
        st4, B, Q, H, cz, ef4_4, hlz4,
        ev.tot_seq_inc(Mc.R.x(),
          Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.y()), Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.z()),
            Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
              Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}}},
          st5, B, Q, H, cx, erx5, hcx5_cell,
          ev.tot_seq_inc(Mc.R.y(),
            Cr.Cir.Stmt.seq{Mc.M.inc(Mc.R.z()),
              Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
                Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}}},
            st6, B, Q, H, cy, ery6, hcy6_cell,
            ev.tot_seq_inc(Mc.R.z(),
              Cr.Cir.Stmt.seq{Mc.M.push(Mc.M.c(Mc.K.rwt()), Mc.M.g(Mc.R.y()), Mc.M.g(Mc.R.z())),
                Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.c()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.x())), Cr.Cir.Stmt.nop{}}}},
              st7, B, Q, H, cz, erz7, hcz7_cell, tail_push))))))
  +t6 = ev.tot_tag_eq(Mc.T.rwt(), Mc.M.ev.rwt(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)), st2, B, Q, H, et, trwt)
  +t5 = ev.tot_tag_ne(Mc.T.rwt(), Mc.T.tup(), Mc.M.ev.tup(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))), st2, B, Q, H, et, {==}, t6)
  +t4 = ev.tot_tag_ne(Mc.T.rwt(), Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, {==}, t5)
  +t3 = ev.tot_tag_ne(Mc.T.rwt(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.rwt(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.rwt(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

def Mv.mv.ev.min(x, st, a, b, fs, iv, hv):
  +t = Bk.Term.Min{a, b}
  +fr = A.AF{A.FK.minb{}, Bk.Quan.Q0{}, False{}, b, b}
  +s = A.AS{False{}, t, fs}
  +B = Me.Budget(x, st, s)
  +o = A.AO.next{A.AS{False{}, a, Con{fr, fs}}}
  +Q = Mv.Next(x, st, s, o)
  +H = Mv.Halt(o)
  +st2 = ev.st2(st, t)
  +et = ev.st2_reg_tag(x, st, t, fs, iv)
  +tmin = ev.run_frame(x, st, t, fs, Mc.M.c(Mc.K.min_b()), 2n, 3n, a, b, fr, iv,
    {==}, {==}, {==}, {==}, {==}, {==}, {==}, +u => erc => hin => efd0 => {==})
  +t7 = ev.tot_tag_eq(Mc.T.min(), Mc.M.ev.min(), Mc.M.halt(2), st2, B, Q, H, et, tmin)
  +t6 = ev.tot_tag_ne(Mc.T.min(), Mc.T.rwt(), Mc.M.ev.rwt(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)), st2, B, Q, H, et, {==}, t7)
  +t5 = ev.tot_tag_ne(Mc.T.min(), Mc.T.tup(), Mc.M.ev.tup(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))), st2, B, Q, H, et, {==}, t6)
  +t4 = ev.tot_tag_ne(Mc.T.min(), Mc.T.let(), Mc.M.ev.let(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))), st2, B, Q, H, et, {==}, t5)
  +t3 = ev.tot_tag_ne(Mc.T.min(), Mc.T.ann(), Mc.M.ev.ann(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))), st2, B, Q, H, et, {==}, t4)
  +t2 = ev.tot_tag_ne(Mc.T.min(), Mc.T.ref(), Mc.M.ev.ref(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2)))))), st2, B, Q, H, et, {==}, t3)
  +t1 = ev.tot_tag_ne(Mc.T.min(), Mc.T.app(), Mc.M.ev.app(), Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ref())), Mc.M.ev.ref(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.ann())), Mc.M.ev.ann(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.let())), Mc.M.ev.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.tup())), Mc.M.ev.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.rwt())), Mc.M.ev.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.T.min())), Mc.M.ev.min(), Mc.M.halt(2))))))), st2, B, Q, H, et, {==}, t2)
  ev.prefix_step(x, st, t, fs, o, iv, hv, {==}, t1)

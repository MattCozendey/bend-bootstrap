# compiler: layer B4, the proof of walk.spec, the App case
# ========================================================
#
# The App case of R.walk.spec: wa.walk_app proves wk.Rec for
# Bk.Term.App{q, f, ax}, ported from 9b26ed3 to the registers inside
# FN.walk (locals 0 to 16).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
import ../shared.bend as K
import ../logic/spec.bend as Lg
import ../header/spec.bend as Hs
import ../canon/spec.bend as C
import ../am/spec.bend as A
import ../heap/spec.bend as Hp
import ../image/spec.bend as I
import ./spec.bend as R
import ../logic/impl.bend as LgP
import ../header/impl.bend as HsP
import ../canon/impl.bend as CP
import ../am/impl.bend as AP
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ./prims.bend as RP
import ./nth.bend as RN
import ./walk.bend as Wk

# =============================================================================
# Section 1: Registers and states inside FN.walk
# =============================================================================

def wa.regs_set(S: Cr.Cir.State, +r: Nat, +v: U32) ->
  {Lg.St.regs(Lg.St.set(S, r, v)) == List.set(&2, U32, Lg.St.regs(S), r, v) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.regs_store(S: Cr.Cir.State, +k: Nat, +c: U32, +v: U32) ->
  {Lg.St.regs(Lg.St.store(S, k, c, v)) == Lg.St.regs(S) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.regs_make(S: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.regs(R.Make.st(S, r, v)) ==
    List.set(&2, U32, Lg.St.regs(S), r,
      Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      K.bool.case(U32.is_zero(free),
        {Lg.St.regs(R.Make.st.of(U32.is_zero(free), s, r, v)) ==
          List.set(&2, U32, regs, r, Bool.pick(U32, U32.is_zero(free), next, free)) : List<&2, U32>},
        ht => (
          %Equal.sym(Bool, U32.is_zero(free), True{}, ht) :
            {Lg.St.regs(R.Make.st.of(_, s, r, v)) == List.set(&2, U32, regs, r, Bool.pick(U32, _, next, free)) : List<&2, U32>}
          {==}),
        hf => (
          %Equal.sym(Bool, U32.is_zero(free), False{}, hf) :
            {Lg.St.regs(R.Make.st.of(_, s, r, v)) == List.set(&2, U32, regs, r, Bool.pick(U32, _, next, free)) : List<&2, U32>}
          {==}))

def wa.regs_nth(S: Cr.Cir.State, +r1: Nat, +r2: Nat, +c: U32) ->
  {Lg.St.regs(R.Nth.st(S, r1, r2, c)) ==
    List.set(&2, U32, List.set(&2, U32, Lg.St.regs(S), r2, c), r1, 0) : List<&2, U32>}:
  match S:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.with_regs_has_regs(S: Cr.Cir.State, +RS: List<&2, U32>,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>}) -> {Wk.wk.with_regs(S, RS) == S : Cr.Cir.State}:
  %he : {Wk.wk.with_regs(S, _) == S : Cr.Cir.State}
  Wk.wk.with_regs_self(S)

def wa.with_regs_set_erased(S: Cr.Cir.State, +cregs: List<&2, U32>, +r: Nat, +v: U32) ->
  {Wk.wk.with_regs(Lg.St.set(S, r, v), cregs) == Wk.wk.with_regs(S, cregs) : Cr.Cir.State}:
  match S:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.regs_len(S: Cr.Cir.State, +RS: List<&2, U32>,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>}) -> {Lg.St.nregs(S) == List.length(&2, U32, RS) : Nat}:
  Equal.cong(List<&2, U32>, Nat, z => List.length(&2, U32, z), Lg.St.regs(S), RS, he)

def wa.lt_reg(S: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>},
  +h: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool}) ->
  {Nat.is_lt(r, Lg.St.nregs(S)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(S)), Nat.is_lt(r, List.length(&2, U32, RS)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(S), List.length(&2, U32, RS), wa.regs_len(S, RS, he)), h)

def wa.eval_g(S: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +v: U32,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>},
  +hg: {List.get(&2, U32, RS, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.g(r), S) == Some{v} : Maybe<&2, U32>}:
  match S:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +er = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(r), s), List.get(&2, U32, regs, r), Some{v}, {==},
        {(%Equal.sym(List<&2, U32>, regs, RS, he) : {List.get(&2, U32, _, r) == Some{v} : Maybe<&2, U32>}; hg) :
          {List.get(&2, U32, regs, r) == Some{v} : Maybe<&2, U32>}})
      er

# the register list of the walk's state: 0 wt, 1 wargs, 2 wenv, 3 wn, 4 wres,
# then the 12 scratch registers (5 wa, 6 wx, 7 wq, 8 wok, 9 wb, 10 wh,
# 11 t1, 12 t2, 13 t3, 14 t4, 15 t5, 16 t6)
def wa.R0(+tc: U32, +ca: U32, +ce: U32, +n: Nat, +wr: U32,
  +b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32,
  +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32) -> List<&2, U32>:
  Wk.wk.RS(tc, ca, ce, n, wr, [b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16])

def wa.r0_get0(+tc: U32, +ca: U32, +ce: U32, +n: Nat, +wr: U32,
  +b5: U32, +b6: U32, +b7: U32, +b8: U32, +b9: U32, +b10: U32,
  +b11: U32, +b12: U32, +b13: U32, +b14: U32, +b15: U32, +b16: U32) ->
  {List.get(&2, U32, wa.R0(tc, ca, ce, n, wr, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16), 0n) == Some{tc} : Maybe<&2, U32>}:
  {==}

def wa.eq_true(+a: Bool, +b: Bool, +e: {a == b : Bool}, +h: {a == True{} : Bool}) -> {b == True{} : Bool}:
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

def wa.regs_set_eq(S: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +v: U32, +RS2: List<&2, U32>,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>},
  +heq: {List.set(&2, U32, RS, r, v) == RS2 : List<&2, U32>}) ->
  {Lg.St.regs(Lg.St.set(S, r, v)) == RS2 : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lg.St.regs(Lg.St.set(S, r, v)), List.set(&2, U32, Lg.St.regs(S), r, v), RS2,
    wa.regs_set(S, r, v),
    Equal.trans(List<&2, U32>, List.set(&2, U32, Lg.St.regs(S), r, v), List.set(&2, U32, RS, r, v), RS2,
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, r, v), Lg.St.regs(S), RS, he), heq))

def wa.regs_store_eq(S: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +c: U32, +v: U32,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>}) ->
  {Lg.St.regs(Lg.St.store(S, k, c, v)) == RS : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lg.St.regs(Lg.St.store(S, k, c, v)), Lg.St.regs(S), RS, wa.regs_store(S, k, c, v), he)

def wa.regs_make_eq(S: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +RS2: List<&2, U32>,
  +he: {Lg.St.regs(S) == RS : List<&2, U32>},
  +heq: {List.set(&2, U32, RS, r,
    Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))) == RS2 : List<&2, U32>}) ->
  {Lg.St.regs(R.Make.st(S, r, v)) == RS2 : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lg.St.regs(R.Make.st(S, r, v)),
    List.set(&2, U32, Lg.St.regs(S), r, Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))), RS2,
    wa.regs_make(S, r, v),
    Equal.trans(List<&2, U32>,
      List.set(&2, U32, Lg.St.regs(S), r, Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))),
      List.set(&2, U32, RS, r, Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))), RS2,
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.set(&2, U32, z, r, Bool.pick(U32, U32.is_zero(Lg.St.free(S)), Lg.St.next(S), Lg.St.free(S))), Lg.St.regs(S), RS, he), heq))

def wa.v_at_wr(x: Hp.Cx, M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32, +d: Nat) ->
  {Hp.V.at(x, Wk.wk.with_regs(M, RS), c, d) == Hp.V.at(x, M, c, d) : Maybe<&2, Bk.Term>}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.img_wr(x: Hp.Cx, M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32) ->
  {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, RS)), c) == Hp.V.img(x, Lg.St.cells(M), c) : Bool}:
  Equal.cong(Cr.Cir.Cells, Bool, z => Hp.V.img(x, z, c), Lg.St.cells(Wk.wk.with_regs(M, RS)), Lg.St.cells(M),
    Wk.wk.with_regs_cells(M, RS))

def wa.within_wr(x: Hp.Cx, M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32) ->
  {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, RS))), Lg.St.cells(Wk.wk.with_regs(M, RS)), c), x) ==
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c), x) : Bool}:
  match M:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def wa.is_cell_wr(M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32) ->
  {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == Lg.St.is_cell(M, c) : Bool}:
  Wk.wk.with_regs_is_cell(M, c, RS)

def wa.g_eval(+M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +v: U32,
  +hg: {List.get(&2, U32, RS, r) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.g(r), Wk.wk.with_regs(M, RS)) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.g(r), Wk.wk.with_regs(M, RS)),
    List.get(&2, U32, RS, r), Some{v}, Wk.wk.wr_g(True{}, M, RS, r), hg)

def wa.cell_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32,
  +hc: {Lg.St.is_cell(M, c) == True{} : Bool}) ->
  {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool}:
  wa.eq_true(Lg.St.is_cell(M, c), Lg.St.is_cell(Wk.wk.with_regs(M, RS), c),
    Equal.sym(Bool, Lg.St.is_cell(Wk.wk.with_regs(M, RS), c), Lg.St.is_cell(M, c), wa.is_cell_wr(M, RS, c)), hc)

def wa.img_wr_true(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32,
  +himg: {Hp.V.img(x, Lg.St.cells(M), c) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, RS)), c) == True{} : Bool}:
  wa.eq_true(Hp.V.img(x, Lg.St.cells(M), c), Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, RS)), c),
    Equal.sym(Bool, Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, RS)), c), Hp.V.img(x, Lg.St.cells(M), c),
      wa.img_wr(x, M, RS, c)), himg)

def wa.within_wr_true(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32,
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c), x) == True{} : Bool}) ->
  {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, RS))), Lg.St.cells(Wk.wk.with_regs(M, RS)), c), x) == True{} : Bool}:
  wa.eq_true(Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c), x),
    Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, RS))), Lg.St.cells(Wk.wk.with_regs(M, RS)), c), x),
    Equal.sym(Bool,
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, RS))), Lg.St.cells(Wk.wk.with_regs(M, RS)), c), x),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), c), x), wa.within_wr(x, M, RS, c)), hwin)

def wa.v_is_wr(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.is(Hp.V.at(x, M, c, d), t) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, RS), c, d), t) == True{} : Bool}:
  wa.eq_true(Hp.V.is(Hp.V.at(x, M, c, d), t), Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, RS), c, d), t),
    Equal.sym(Bool, Hp.V.is(Hp.V.at(x, Wk.wk.with_regs(M, RS), c, d), t), Hp.V.is(Hp.V.at(x, M, c, d), t),
      Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.at(x, Wk.wk.with_regs(M, RS), c, d), Hp.V.at(x, M, c, d),
        wa.v_at_wr(x, M, RS, c, d))), h)

def wa.f_eval(+M: Cr.Cir.State, +RS: List<&2, U32>, +k: Nat, +r: Nat, +c: U32,
  +hg: {List.get(&2, U32, RS, r) == Some{c} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.f(k, Mc.M.g(r)), Wk.wk.with_regs(M, RS)) ==
    Some{Hp.Fd(k, Lg.St.cells(Wk.wk.with_regs(M, RS)), c)} : Maybe<&2, U32>}:
  Wk.wk.eval_field(True{}, k, Mc.M.g(r), Wk.wk.with_regs(M, RS), c, wa.g_eval(M, RS, r, c, hg), hcell)

def wa.tag_eval(+M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +c: U32, +tg: U32,
  +hg: {List.get(&2, U32, RS, r) == Some{c} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c) == tg : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(r)), Wk.wk.with_regs(M, RS)) == Some{tg} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(r)), Wk.wk.with_regs(M, RS)),
    Some{Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c)}, Some{tg},
    Wk.wk.eval_tag(True{}, Mc.M.g(r), Wk.wk.with_regs(M, RS), c, wa.g_eval(M, RS, r, c, hg), hcell),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c), tg, htg))

def wa.tg_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32,
  +htg: {Hp.Tg(Lg.St.cells(M), c) == 8 : U32}) ->
  {Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c) == 8 : U32}:
  Equal.trans(U32, Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c), Hp.Tg(Lg.St.cells(M), c), 8,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(Wk.wk.with_regs(M, RS)), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS)), htg)

def wa.imgok_H(+x: Hp.Cx, +M: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, M, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(M)) == True{} : Bool}:
  Wk.wk.fix_imgok(x, M, Wk.wk.h_fix(x, M, L, rs, fs, chs, hs))

def wa.imgok_M(+x: Hp.Cx, +M: Cr.Cir.State, +cregs: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(M)) == True{} : Bool}:
  +hfk = Wk.wk.h_fix(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs, hs)
  +hio = Wk.wk.fix_imgok(x, Wk.wk.with_regs(M, cregs), hfk)
  wa.eq_true(Hp.ImgOK(x, Lg.St.cells(Wk.wk.with_regs(M, cregs))), Hp.ImgOK(x, Lg.St.cells(M)),
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.ImgOK(x, z), Lg.St.cells(Wk.wk.with_regs(M, cregs)), Lg.St.cells(M),
      Wk.wk.with_regs_cells(M, cregs)), hio)

def wa.is_cell_img_S(+x: Hp.Cx, +M: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), c) == True{} : Bool}) ->
  {Lg.St.is_cell(Wk.wk.with_regs(M, RS), c) == True{} : Bool}:
  +hfk = Wk.wk.h_fix(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs, hs)
  +hio = Wk.wk.fix_imgok(x, Wk.wk.with_regs(M, cregs), hfk)
  +himg_o = wa.eq_true(Hp.V.img(x, Lg.St.cells(M), c), Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c),
    Equal.sym(Bool, Hp.V.img(x, Lg.St.cells(Wk.wk.with_regs(M, cregs)), c), Hp.V.img(x, Lg.St.cells(M), c),
      wa.img_wr(x, M, cregs, c)), himg)
  +hc_o = Wk.wk.fix_is_cell_img(x, Wk.wk.with_regs(M, cregs), c, hfk, himg_o)
  wa.eq_true(Lg.St.is_cell(Wk.wk.with_regs(M, cregs), c), Lg.St.is_cell(Wk.wk.with_regs(M, RS), c),
    Equal.trans(Bool, Lg.St.is_cell(Wk.wk.with_regs(M, cregs), c), Lg.St.is_cell(M, c), Lg.St.is_cell(Wk.wk.with_regs(M, RS), c),
      wa.is_cell_wr(M, cregs, c), Equal.sym(Bool, Lg.St.is_cell(Wk.wk.with_regs(M, RS), c), Lg.St.is_cell(M, c), wa.is_cell_wr(M, RS, c))),
    hc_o)

def wa.hhw_wr(+st0: Cr.Cir.State, +M: Cr.Cir.State, +cregs: List<&2, U32>, +x: Hp.Cx, +N: Nat,
  +h: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool}) ->
  {R.Hw(st0, Wk.wk.with_regs(M, cregs), Hp.Cx.fi(x), N) == True{} : Bool}:
  +e = Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(Wk.wk.with_regs(M, cregs)), Lg.St.next(M),
    Wk.wk.with_regs_next(M, cregs))
  +eb = Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.max(U32.to_nat(Lg.St.next(st0)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), N))),
    U32.to_nat(Lg.St.next(Wk.wk.with_regs(M, cregs))), U32.to_nat(Lg.St.next(M)), e)
  wa.eq_true(R.Hw(st0, M, Hp.Cx.fi(x), N), R.Hw(st0, Wk.wk.with_regs(M, cregs), Hp.Cx.fi(x), N),
    Equal.sym(Bool, R.Hw(st0, Wk.wk.with_regs(M, cregs), Hp.Cx.fi(x), N), R.Hw(st0, M, Hp.Cx.fi(x), N), eb), h)

def wa.hst_wr(+st0: Cr.Cir.State, +M: Cr.Cir.State, +cregs: List<&2, U32>,
  +h: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool}) ->
  {Nat.is_le(R.Stat(Wk.wk.with_regs(M, cregs)), R.Stat(st0)) == True{} : Bool}:
  +e = Wk.wk.with_regs_stat(M, cregs)
  +eb = Equal.cong(Nat, Bool, z => Nat.is_le(z, R.Stat(st0)), R.Stat(Wk.wk.with_regs(M, cregs)), R.Stat(M), e)
  wa.eq_true(Nat.is_le(R.Stat(M), R.Stat(st0)), Nat.is_le(R.Stat(Wk.wk.with_regs(M, cregs)), R.Stat(st0)),
    Equal.sym(Bool, Nat.is_le(R.Stat(Wk.wk.with_regs(M, cregs)), R.Stat(st0)), Nat.is_le(R.Stat(M), R.Stat(st0)), eb), h)

def wa.hfx_wr(+st0: Cr.Cir.State, +M: Cr.Cir.State, +cregs: List<&2, U32>,
  +h: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed}) ->
  {Lg.St.fixed(Wk.wk.with_regs(M, cregs)) == Lg.St.fixed(st0) : Lg.St.Fixed}:
  Equal.trans(Lg.St.Fixed, Lg.St.fixed(Wk.wk.with_regs(M, cregs)), Lg.St.fixed(M), Lg.St.fixed(st0),
    Wk.wk.with_regs_fixed(M, cregs), h)

def wa.hout_wr(+st0: Cr.Cir.State, +M: Cr.Cir.State, +cregs: List<&2, U32>,
  +h: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>}) ->
  {Lg.St.out(Wk.wk.with_regs(M, cregs)) == Lg.St.out(st0) : List<&2, Word(8n)>}:
  Equal.trans(List<&2, Word(8n)>, Lg.St.out(Wk.wk.with_regs(M, cregs)), Lg.St.out(M), Lg.St.out(st0),
    Wk.wk.with_regs_out(M, cregs), h)

def wa.houtn_wr(+st0: Cr.Cir.State, +M: Cr.Cir.State, +cregs: List<&2, U32>,
  +h: {Lg.St.outn(M) == Lg.St.outn(st0) : U32}) ->
  {Lg.St.outn(Wk.wk.with_regs(M, cregs)) == Lg.St.outn(st0) : U32}:
  Equal.trans(U32, Lg.St.outn(Wk.wk.with_regs(M, cregs)), Lg.St.outn(M), Lg.St.outn(st0),
    Wk.wk.with_regs_outn(M, cregs), h)

def wa.wr_lt(+M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat,
  +h: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool}) ->
  {Nat.is_lt(r, Lg.St.nregs(Wk.wk.with_regs(M, RS))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(Wk.wk.with_regs(M, RS))), Nat.is_lt(r, List.length(&2, U32, RS)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(Wk.wk.with_regs(M, RS)), List.length(&2, U32, RS),
      Wk.wk.wr_nregs(M, RS)), h)

def wa.tot_coerce(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +stmt: Cr.Cir.Stmt,
  +stA: Cr.Cir.State, +stB: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +e: {stA == stB : Cr.Cir.State}, t: Lg.Tot.go(funcs, in_func, stmt, stB, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, stmt, stA, b, Q, H):
  %Equal.sym(Cr.Cir.State, stA, stB, e) : Lg.Tot.go(funcs, in_func, stmt, _, b, Q, H)
  t

def wa.raw_ne_var(+raw: U32, +ax: Bk.Term,
  +htagof: {Hp.V.tag.of(raw) == Hp.V.tag(ax) : U32},
  +hne: {U32.is_ne(Hp.V.tag(ax), Mc.T.var()) == True{} : Bool}) ->
  {U32.is_ne(raw, Mc.T.var()) == True{} : Bool}:
  +hne_eqf = K.bool.not_t(U32.is_eq(Hp.V.tag(ax), Mc.T.var()), hne)
  +heqf = K.bool.case(U32.is_eq(raw, Mc.T.var()), {U32.is_eq(raw, Mc.T.var()) == False{} : Bool},
    ht => (
      +eraw = Wk.wk.u32_eq_ok(raw, Mc.T.var(), ht)
      +eax = {(%eraw : {Hp.V.tag.of(_) == Hp.V.tag(ax) : U32}; htagof) : {Mc.T.var() == Hp.V.tag(ax) : U32}}
      +eqv = Equal.trans(Bool, U32.is_eq(Hp.V.tag(ax), Mc.T.var()), U32.is_eq(Mc.T.var(), Mc.T.var()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.var()), Hp.V.tag(ax), Mc.T.var(), Equal.sym(U32, Mc.T.var(), Hp.V.tag(ax), eax)),
        Wk.wk.u32_eq_refl(Mc.T.var()))
      K.bool.tf2({U32.is_eq(raw, Mc.T.var()) == False{} : Bool}, U32.is_eq(Hp.V.tag(ax), Mc.T.var()), eqv, hne_eqf)),
    hf => hf)
  K.bool.not_f(U32.is_eq(raw, Mc.T.var()), heqf)

def wa.tot_seq_nop(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +stmt: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, stmt, st, b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{stmt, Cr.Cir.Stmt.nop{}}, st, b, Q, H):
  -Q1 = {x => Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.nop{}, x, b, Q, H) : Cr.Cir.State -> Type}
  t1 = Lg.tot.wk.go(funcs, in_func, stmt, st, b, b, Q, Q1, H, H, Wk.wk.nat_le_refl(b),
    x => q => Wk.wk.tot_nop(funcs, in_func, x, b, Q, H, q), k => x => h => h, t)
  Lg.tot.seq.go(funcs, in_func, stmt, Cr.Cir.Stmt.nop{}, st, b, Q, H, t1)

def wa.tot_q_w(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +stmt: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: A.AW -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +w1: A.AW, +w2: A.AW, +e: {w1 == w2 : A.AW},
  t: Lg.Tot.go(funcs, in_func, stmt, st, b, s2 => Q(w1, s2), H)) ->
  Lg.Tot.go(funcs, in_func, stmt, st, b, s2 => Q(w2, s2), H):
  %e : Lg.Tot.go(funcs, in_func, stmt, st, b, s2 => Q(_, s2), H)
  t

def wa.tot_set_at(+funcs: List<&2, Cr.Cir.Func>, +S: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  +r: Nat, +e: Cr.Cir.Expr, +v: U32,
  +he: {Cr.Cir.eval.in(True{}, e, S) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(S)) == True{} : Bool},
  q: Q(Lg.St.set(S, r, v))) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.set{r, e}, S, b, Q, Lg.No):
  Wk.wk.tot_set(funcs, True{}, r, e, S, b, Q, Lg.No, v, he, hr, q)

def wa.fin_loop(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +M: Cr.Cir.State, +b: Nat,
  +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st0: Cr.Cir.State, +N: Nat, +w: A.AW,
  +L: List<&2, U32>, +tc: U32, +ce: U32, +e: List<&2, A.Ag>, +ca: U32, +ys: List<&2, A.Ag>, +sc: List<&2, U32>,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}}) == True{} : Bool},
  +hsc: {List.length(&2, U32, sc) == 12n : Nat},
  +hL: {Nat.is_le(List.length(&2, U32, L), N) == True{} : Bool},
  +hhw: {R.Hw(st0, M, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst: {Nat.is_le(R.Stat(M), R.Stat(st0)) == True{} : Bool},
  +hfx: {Lg.St.fixed(M) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout: {Lg.St.out(M) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn: {Lg.St.outn(M) == Lg.St.outn(st0) : U32},
  +hres: {Wk.wk.Res(x, Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 1, sc)), e, ys, w) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Wk.wk.floop(),
    Wk.wk.with_regs(M, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 1, sc)), b,
    s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2), Lg.No):
  +RSf = Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 1, sc)
  q = Wk.wk.fin(x, cregs, rs, fs, chs, st0, N, w, M, L, tc, ce, e, ca, ys, sc, 1,
    hs, hsc, hL, hhw, hst, hfx, hout, houtn, hres)
  Wk.wk.loop_done(funcs, M, RSf, b, s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2), 1, {==}, {==}, q)

def wa.raw_ne_app(+raw: U32, +u: Bk.Term,
  +htagof: {Hp.V.tag.of(raw) == Hp.V.tag(u) : U32},
  +hne: {U32.is_eq(Hp.V.tag(u), Mc.T.app()) == False{} : Bool}) ->
  {U32.is_eq(raw, Mc.T.app()) == False{} : Bool}:
  K.bool.case(U32.is_eq(raw, Mc.T.app()), {U32.is_eq(raw, Mc.T.app()) == False{} : Bool},
    ht => (
      +eraw = Wk.wk.u32_eq_ok(raw, Mc.T.app(), ht)
      +eu = {(%eraw : {Hp.V.tag.of(_) == Hp.V.tag(u) : U32}; htagof) : {Mc.T.app() == Hp.V.tag(u) : U32}}
      +eqv = Equal.trans(Bool, U32.is_eq(Hp.V.tag(u), Mc.T.app()), U32.is_eq(Mc.T.app(), Mc.T.app()), True{},
        Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.app()), Hp.V.tag(u), Mc.T.app(), Equal.sym(U32, Mc.T.app(), Hp.V.tag(u), eu)),
        Wk.wk.u32_eq_refl(Mc.T.app()))
      K.bool.tf2({U32.is_eq(raw, Mc.T.app()) == False{} : Bool}, U32.is_eq(Hp.V.tag(u), Mc.T.app()), eqv, hne)),
    hf => hf)

def wa.q_list_rewrite(+M: Cr.Cir.State, +RS1: List<&2, U32>, +RS2: List<&2, U32>,
  -Q: Cr.Cir.State -> Type, +e: {RS1 == RS2 : List<&2, U32>},
  q: Q(Wk.wk.with_regs(M, RS1))) -> Q(Wk.wk.with_regs(M, RS2)):
  +es = Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(M, z), RS1, RS2, e)
  %es : Q(Wk.wk.with_regs(M, _))
  q

def wa.v_is_head(+x: Hp.Cx, +M: Cr.Cir.State, +c: U32, +u: Bk.Term,
  +eh: {El.Term.head(u) == u : Bk.Term},
  +h: {Hp.V.is(Hp.V.at(x, M, c, 0n), u) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.at(x, M, c, 0n), El.Term.head(u)) == True{} : Bool}:
  +e = Equal.cong(Bk.Term, Bool, z => Hp.V.is(Hp.V.at(x, M, c, 0n), z), El.Term.head(u), u, eh)
  wa.eq_true(Hp.V.is(Hp.V.at(x, M, c, 0n), u), Hp.V.is(Hp.V.at(x, M, c, 0n), El.Term.head(u)),
    Equal.sym(Bool, Hp.V.is(Hp.V.at(x, M, c, 0n), El.Term.head(u)), Hp.V.is(Hp.V.at(x, M, c, 0n), u), e), h)

def wa.tg_eq_wr(+M: Cr.Cir.State, +RS: List<&2, U32>, +c: U32, +tg: U32,
  +h: {Hp.Tg(Lg.St.cells(M), c) == tg : U32}) ->
  {Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c) == tg : U32}:
  Equal.trans(U32, Hp.Tg(Lg.St.cells(Wk.wk.with_regs(M, RS)), c), Hp.Tg(Lg.St.cells(M), c), tg,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, c), Lg.St.cells(Wk.wk.with_regs(M, RS)), Lg.St.cells(M),
      Wk.wk.with_regs_cells(M, RS)), h)

def wa.HeadDone(+x: Hp.Cx, +M: Cr.Cir.State, +RS: List<&2, U32>, +u: Bk.Term,
  -Q: Cr.Cir.State -> Type) -> Type:
  @+ch: U32 ->
  @+hsget: {List.get(&2, U32, List.set(&2, U32, RS, 10n, ch), 10n) == Some{ch} : Maybe<&2, U32>} ->
  @+himg: {Hp.V.img(x, Lg.St.cells(M), ch) == True{} : Bool} ->
  @+hat: {Hp.V.is(Hp.V.at(x, M, ch, 0n), El.Term.head(u)) == True{} : Bool} ->
  @+hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ch), x) == True{} : Bool} ->
  Q(Wk.wk.with_regs(M, List.set(&2, U32, RS, 10n, ch)))

def wa.lt10(+RS: List<&2, U32>,
  +hlen: {List.length(&2, U32, RS) == 17n : Nat}) ->
  {Nat.is_lt(10n, List.length(&2, U32, RS)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(10n, List.length(&2, U32, RS)), Nat.is_lt(10n, 17n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(10n, z), List.length(&2, U32, RS), 17n, hlen), {==})

def wa.walk_head_non(+u: Bk.Term, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx,
  +M: Cr.Cir.State, +RS: List<&2, U32>, +ch0: U32, +b: Nat,
  -Q: Cr.Cir.State -> Type,
  +hget: {List.get(&2, U32, RS, 10n) == Some{ch0} : Maybe<&2, U32>},
  +hlen: {List.length(&2, U32, RS) == 17n : Nat},
  +hset: {List.set(&2, U32, RS, 10n, ch0) == RS : List<&2, U32>},
  +hfix: {Hp.Fix(x, M) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), ch0) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, ch0, 0n), u) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ch0), x) == True{} : Bool},
  +eh: {El.Term.head(u) == u : Bk.Term},
  +hne: {U32.is_eq(Hp.V.tag(u), Mc.T.app()) == False{} : Bool},
  done: wa.HeadDone(x, M, RS, u, Q)) ->
  Lg.Tot.go(funcs, True{},
    Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())),
      Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))),
    Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  +S = Wk.wk.with_regs(M, RS)
  +hcell = Wk.wk.fix_is_cell_img(x, M, ch0, hfix, himg)
  +hg10 = wa.g_eval(M, RS, 10n, ch0, hget)
  +raw = Hp.Tg(Lg.St.cells(M), ch0)
  +htg_S = wa.tg_eq_wr(M, RS, ch0, raw, {==})
  +htg_ev = wa.tag_eval(M, RS, 10n, ch0, raw, hget, wa.cell_wr(M, RS, ch0, hcell), htg_S)
  +et = Wk.wk.v_is_some(Hp.V.at(x, M, ch0, 0n), u, hat)
  +htagof = Hp.view.tag(U32.to_nat(Lg.St.next(M)), x, Lg.St.cells(M), ch0, 0n, u, et)
  +hne_raw = wa.raw_ne_app(raw, u, htagof, hne)
  +he_eq = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app()), S,
    raw, 8, htg_ev, {==})
  +he0 = Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval.in(True{}, Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())), S),
    Some{Bool.to_u32(U32.is_eq(raw, Mc.T.app()))}, Some{0}, he_eq,
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(raw, Mc.T.app()), False{}, hne_raw))
  +hgs = Wk.wk.list_get_set_same(U32, RS, 10n, ch0, wa.lt10(RS, hlen))
  +hat_h = wa.v_is_head(x, M, ch0, u, eh, hat)
  q = done(ch0, hgs, himg, hat_h, hwin)
  qr = wa.q_list_rewrite(M, List.set(&2, U32, RS, 10n, ch0), RS, Q, hset, q)
  Lg.tot.while.done.go(funcs, True{},
    Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())),
    Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n))), S, b, Q, Lg.No, 0, he0, {==}, qr)

# the App case, when the argument is not a variable: the walk ends at the App
def wa.walk_app_leaf(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st0: Cr.Cir.State, +N: Nat, +q: Bk.Quan, +f: Bk.Term, +ax: Bk.Term,
  +hne: {U32.is_ne(Hp.V.tag(ax), Mc.T.var()) == True{} : Bool},
  hew: @+e: List<&2, A.Ag> -> @+ys: List<&2, A.Ag> ->
    {A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, ax}, e, ys) == A.AW.leaf{Bk.Term.App{q, f, ax}, e, ys} : A.AW},
  ih: Wk.wk.IH(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.App{q, f, ax})) ->
  Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, Bk.Term.App{q, f, ax}):
  Mrec => L => tc => ce => e => ca => ys => sc => hsR => hsc => himg => hat => hwin => hnR => hhw => hst => hfx => hout => houtn =>
  Wk.wk.sc12(sc, s =>
      Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(),
        Wk.wk.with_regs(Mrec, Wk.wk.RS(tc, ca, ce, List.length(&2, A.Ag, e), 0, s)),
        I.Cells.bytes(Hp.Cx.fi(x), N),
        s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
          A.AM.walk(Hp.Cx.ds(x), Bk.Term.App{q, f, ax}, e, ys), s2), Lg.No),
    hsc,
    b5 => b6 => b7 => b8 => b9 => b10 => b11 => b12 => b13 => b14 => b15 => b16 => (
      +n = List.length(&2, A.Ag, e)
      +sub = {Bk.Term.App{q, f, ax} : Bk.Term}
      +B = I.Cells.bytes(Hp.Cx.fi(x), N)
      +chs_old = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{ca, ys}, chs}} : List<&2, Hp.Ch>}
      +hL = Wk.wk.le_of_hn(List.length(&2, U32, L), Pg.Term.size(sub), Wk.wk.pot(ys), N, hnR, Wk.wk.size_pos(sub))
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(Mrec), wa.imgok_M(x, Mrec, cregs, L, rs, fs, chs_old, hsR))
      +htg_M = Wk.wk.tag_of(x, Mrec, tc, sub, 8, {==}, hat, {==})
      +hbit2 = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Mrec), tc), 8, htg_M) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(Lg.St.cells(Mrec), tc)), 2)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Mrec), tc), 8, htg_M) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(Hp.Tg(Lg.St.cells(Mrec), tc), Mc.T.con()) == False{} : Bool}}
      +hnaux = {(%Equal.sym(U32, Hp.Tg(Lg.St.cells(Mrec), tc), 8, htg_M) :
          {Hp.V.has_aux(_) == False{} : Bool}; {==}) :
        {Hp.V.has_aux(Hp.Tg(Lg.St.cells(Mrec), tc)) == False{} : Bool}}
      +hcell_tc = Wk.wk.hic(x, Mrec, cregs, L, rs, fs, chs_old, tc, hsR, himg)
      pkg = Wk.wk.img_child_3(x, Mrec, tc, sub, ax, h307, himg, hat, hwin, hbit2, hncon, hnaux, {==})
      +RS0 = {[tc, ca, ce, U32.from_nat(n), 0, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
      +S0 = Wk.wk.with_regs(Mrec, RS0)
      -Qgoal = {s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N,
        A.AM.walk(Hp.Cx.ds(x), sub, e, ys), s2) : Cr.Cir.State -> Type}
      +w = {A.AM.walk(Hp.Cx.ds(x), sub, e, ys) : A.AW}
      -G = Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), S0, B, s2 => Qgoal(s2), Lg.No)
      Wk.wk.pair_t_elim(
        {Hp.V.img(x, Lg.St.cells(Mrec), Hp.Fd(3n, Lg.St.cells(Mrec), tc)) == True{} : Bool},
        {Hp.V.is(Hp.V.at(x, Mrec, Hp.Fd(3n, Lg.St.cells(Mrec), tc), 0n), ax) == True{} : Bool} &
          {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Mrec)), Lg.St.cells(Mrec), Hp.Fd(3n, Lg.St.cells(Mrec), tc)), x) == True{} : Bool},
        G, pkg,
        himg_wx => rest_p => Wk.wk.pair_elim(
          {Hp.V.is(Hp.V.at(x, Mrec, Hp.Fd(3n, Lg.St.cells(Mrec), tc), 0n), ax) == True{} : Bool},
          {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Mrec)), Lg.St.cells(Mrec), Hp.Fd(3n, Lg.St.cells(Mrec), tc)), x) == True{} : Bool},
          G, rest_p,
          eat_wx_is => hwin_wx_M => (
            +wx = Hp.Fd(3n, Lg.St.cells(Mrec), tc)
            +hcell_wx = Wk.wk.hic(x, Mrec, cregs, L, rs, fs, chs_old, wx, hsR, himg_wx)
            +et_wx = Wk.wk.v_is_some(Hp.V.at(x, Mrec, wx, 0n), ax, eat_wx_is)
            +htagof = Hp.view.tag(U32.to_nat(Lg.St.next(Mrec)), x, Lg.St.cells(Mrec), wx, 0n, ax, et_wx)
            +raw = Hp.Tg(Lg.St.cells(Mrec), wx)
            +hne_raw = wa.raw_ne_var(raw, ax, htagof, hne)
            +RS1 = {[tc, ca, ce, U32.from_nat(n), 0, b5, wx, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
            +S1 = Wk.wk.with_regs(Mrec, RS1)
            +sc_fin = {[b5, wx, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
            +RS2 = {[tc, ca, ce, U32.from_nat(n), 1, b5, wx, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16] : List<&2, U32>}
            +S2 = Wk.wk.with_regs(Mrec, RS2)
            +he_f3 = wa.f_eval(Mrec, RS0, 3n, 0n, tc, {==}, wa.cell_wr(Mrec, RS0, tc, hcell_tc))
            +ec_f3 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, tc), Lg.St.cells(S0), Lg.St.cells(Mrec),
              Wk.wk.with_regs_cells(Mrec, RS0))
            +he_wx = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(3n, Mc.M.g(0n)), S0),
              Some{Hp.Fd(3n, Lg.St.cells(S0), tc)}, Some{wx}, he_f3,
              Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(3n, Lg.St.cells(S0), tc), wx, ec_f3))
            +E1 = Equal.trans(Cr.Cir.State, Lg.St.set(S0, 6n, wx),
              Wk.wk.with_regs(Mrec, List.set(&2, U32, RS0, 6n, wx)), S1,
              Wk.wk.with_regs_set_eq(Mrec, RS0, 6n, wx),
              Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(Mrec, z),
                List.set(&2, U32, RS0, 6n, wx), RS1, {==}))
            +E2 = Equal.trans(Cr.Cir.State, Lg.St.set(S1, 4n, 1),
              Wk.wk.with_regs(Mrec, List.set(&2, U32, RS1, 4n, 1)), S2,
              Wk.wk.with_regs_set_eq(Mrec, RS1, 4n, 1),
              Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(Mrec, z),
                List.set(&2, U32, RS1, 4n, 1), RS2, {==}))
            +hcell_wx_S1 = wa.cell_wr(Mrec, RS1, wx, hcell_wx)
            +hg6 = wa.g_eval(Mrec, RS1, 6n, wx, {==})
            +htg_wx_S1 = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, wx),
              Lg.St.cells(S1), Lg.St.cells(Mrec), Wk.wk.with_regs_cells(Mrec, RS1))
            +htg6 = wa.tag_eval(Mrec, RS1, 6n, wx, raw, {==}, hcell_wx_S1, htg_wx_S1)
            +he_ne = Wk.wk.eval_op(True{}, Cr.Cir.Op.ne{}, Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var()), S1,
              raw, Mc.T.var(), htg6, {==})
            +he_ne1 = Equal.trans(Maybe<&2, U32>,
              Cr.Cir.eval.in(True{}, Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), S1),
              Some{Cr.Cir.op.eval(Cr.Cir.Op.ne{}, raw, Mc.T.var())}, Some{1},
              he_ne,
              Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)},
                U32.is_ne(raw, Mc.T.var()), True{}, hne_raw))
            +hres2 = Wk.wk.res_leaf(x, Mrec, RS2, tc, sub, e, ys, {==}, {==}, himg, hat, hwin)
            q2_leaf = wa.fin_loop(R.Funcs(extra), x, Mrec, B, cregs, rs, fs, chs, st0, N,
              A.AW.leaf{sub, e, ys}, L, tc, ce, e, ca, ys, sc_fin, hsR, {==}, hL, hhw, hst, hfx, hout, houtn, hres2)
            q2 = wa.tot_q_w(R.Funcs(extra), True{}, Wk.wk.floop(), S2, B,
              {w => s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : A.AW -> Cr.Cir.State -> Type}, Lg.No,
              A.AW.leaf{sub, e, ys}, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), Equal.sym(A.AW, A.AM.walk(Hp.Cx.ds(x), sub, e, ys), A.AW.leaf{sub, e, ys}, hew(e, ys)), q2_leaf)
            -KL = {s => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s, B, s2 => Qgoal(s2), Lg.No) : Cr.Cir.State -> Type}
            q_set4 = wa.tot_coerce(R.Funcs(extra), True{}, Wk.wk.floop(),
              Lg.St.set(S1, 4n, 1), S2, B, s2 => Qgoal(s2), Lg.No, E2, q2)
            +inner = Mc.M.do([
              Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(0n))),
              Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())), Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))),
              Mc.M.set(8n, Mc.M.takes(Mc.M.tag(Mc.M.g(10n)))),
              Mc.M.if(Mc.M.not(Mc.M.g(8n)), Mc.M.set(4n, Mc.M.c(1)), Mc.M.do([
              Mc.M.set(11n, Mc.M.f(2n, Mc.M.g(6n))),
              Mc.M.if(Mc.M.lt(Mc.M.g(11n), Mc.M.g(3n)), Mc.M.do([
              Mc.M.set(12n, Mc.M.g(2n)),
              Mc.M.nth_in(11n, 12n),
              Mc.M.set(6n, Mc.M.f(2n, Mc.M.g(12n))),
              Mc.M.inc(6n),
              Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.and(Mc.M.f(0n, Mc.M.g(12n)), Mc.M.c(Mc.F.known()))),
              Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}]),
              Mc.M.do([
              Mc.M.poison(6n),
              Cr.Cir.Stmt.make{5n, Mc.M.header(Mc.K.arg(), Mc.M.q(Mc.M.g(0n)), Mc.M.c(0)), Mc.M.g(1n), Mc.M.g(6n), Mc.M.c(0)}])),
              Mc.M.set(1n, Mc.M.g(5n)),
              Mc.M.set(0n, Mc.M.f(2n, Mc.M.g(0n)))]))])
            t_set4 = wa.tot_set_at(R.Funcs(extra), S1, B, KL,
              4n, Mc.M.c(1), 1, {==}, wa.wr_lt(Mrec, RS1, 4n, {==}), q_set4)
            +restIf = Mc.M.if(Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), Mc.M.set(4n, Mc.M.c(1)), inner)
            t_if = Wk.wk.tot_if_t(R.Funcs(extra), True{},
              Mc.M.ne(Mc.M.tag(Mc.M.g(6n)), Mc.M.c(Mc.T.var())), Mc.M.set(4n, Mc.M.c(1)), inner,
              S1, B, KL, Lg.No, 1, he_ne1, {==}, t_set4)
            t_rest = wa.tot_seq_nop(R.Funcs(extra), True{}, restIf, S1, B, KL, Lg.No, t_if)
            +restStmt : Cr.Cir.Stmt = Cr.Cir.Stmt.seq{restIf, Cr.Cir.Stmt.nop{}}
            restAtSet = wa.tot_coerce(R.Funcs(extra), True{}, restStmt,
              Lg.St.set(S0, 6n, wx), S1, B, KL, Lg.No, E1, t_rest)
            t_body = Wk.wk.tot_set_seq(R.Funcs(extra), True{}, 6n, Mc.M.f(3n, Mc.M.g(0n)),
              restStmt, S0, B, KL, Lg.No, wx, he_wx, wa.wr_lt(Mrec, RS0, 6n, {==}), restAtSet)
            +hpick : {Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(),
                Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)) == Mc.Fn.walk.app() : Cr.Cir.Stmt} = {==}
            t_sw = {(%Equal.sym(Cr.Cir.Stmt, Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(),
                  Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)), Mc.Fn.walk.app(), hpick) :
                Lg.Tot.go(R.Funcs(extra), True{},
                  Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)),
                  S0, B, KL, Lg.No); t_body) :
              Lg.Tot.go(R.Funcs(extra), True{},
                Wk.wk.switch_pick(Wk.wk.cases(), Wk.wk.leaf(), Cr.Cir.br_table.target(9n, U32.sub(8, 7), 0n)),
                S0, B, KL, Lg.No)}
            Wk.wk.loop_step(R.Funcs(extra), Mrec, RS0, B, s2 => Qgoal(s2), tc, 8,
              {==}, {==}, hcell_tc, htg_M, t_sw))))))

def wa.tot_set_wr(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +M: Cr.Cir.State, +RS: List<&2, U32>,
  +r: Nat, +e: Cr.Cir.Expr, +rest: Cr.Cir.Stmt, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval.in(in_func, e, Wk.wk.with_regs(M, RS)) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, List.length(&2, U32, RS)) == True{} : Bool},
  t: Lg.Tot.go(funcs, in_func, rest, Wk.wk.with_regs(M, List.set(&2, U32, RS, r, v)), b, Q, H)) ->
  Lg.Tot.go(funcs, in_func, Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{r, e}, rest}, Wk.wk.with_regs(M, RS), b, Q, H):
  Wk.wk.tot_set_seq(funcs, in_func, r, e, rest, Wk.wk.with_regs(M, RS), b, Q, H, v, he, wa.wr_lt(M, RS, r, hr),
    wa.tot_coerce(funcs, in_func, rest, Lg.St.set(Wk.wk.with_regs(M, RS), r, v),
      Wk.wk.with_regs(M, List.set(&2, U32, RS, r, v)), b, Q, H,
      Wk.wk.with_regs_set_eq(M, RS, r, v), t))

# list helpers for the walk's head loop
def wa.list_len_set17(+RS: List<&2, U32>, +r: Nat, +v: U32,
  +hlen: {List.length(&2, U32, RS) == 17n : Nat}) ->
  {List.length(&2, U32, List.set(&2, U32, RS, r, v)) == 17n : Nat}:
  Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, RS, r, v)),
    List.length(&2, U32, RS), 17n, Wk.wk.list_len_set(U32, RS, r, v), hlen)

def wa.u32_is_eq_of_eq(+a: U32, +b: U32, +e: {a == b : U32}) ->
  {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, e), Wk.wk.u32_eq_refl(b))

def wa.walk_head.non_app(+extra: List<&2, Cr.Cir.Func>, +u: Bk.Term, +x: Hp.Cx,
  +M: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>,
  +hlen: {List.length(&2, U32, RS) == 17n : Nat},
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +wh: U32, +hget: {List.get(&2, U32, RS, 10n) == Some{wh} : Maybe<&2, U32>},
  -Q: Cr.Cir.State -> Type, +b: Nat,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), wh) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, wh, 0n), u) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), wh), x) == True{} : Bool},
  +hne: {U32.is_eq(Hp.V.tag(u), Mc.T.app()) == False{} : Bool},
  +eh: {El.Term.head(u) == u : Bk.Term},
  done: @+ch: U32 ->
    @+hget_f: {List.get(&2, U32, List.set(&2, U32, RS, 10n, ch), 10n) == Some{ch} : Maybe<&2, U32>} ->
    @+himg_f: {Hp.V.img(x, Lg.St.cells(M), ch) == True{} : Bool} ->
    @+hat_f: {Hp.V.is(Hp.V.at(x, M, ch, 0n), El.Term.head(u)) == True{} : Bool} ->
    @+hwin_f: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ch), x) == True{} : Bool} ->
    Q(Wk.wk.with_regs(M, List.set(&2, U32, RS, 10n, ch)))) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())),
      Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))),
    Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  +funcs = R.Funcs(extra)
  +cond = Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app()))
  +body = Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))
  +S = Wk.wk.with_regs(M, RS)
  +hcell_M = Wk.wk.hic(x, M, cregs, L, rs, fs, chs, wh, hs, himg)
  +hcell_S = wa.cell_wr(M, RS, wh, hcell_M)
  +raw = Hp.Tg(Lg.St.cells(M), wh)
  +htg_S = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, wh),
    Lg.St.cells(S), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS))
  +htag_ev = wa.tag_eval(M, RS, 10n, wh, raw, hget, hcell_S, htg_S)
  +et = Wk.wk.v_is_some(Hp.V.at(x, M, wh, 0n), u, hat)
  +htagof = Hp.view.tag(U32.to_nat(Lg.St.next(M)), x, Lg.St.cells(M), wh, 0n, u, et)
  +hrawne = wa.raw_ne_app(raw, u, htagof, hne)
  +he_eq = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app()), S,
    raw, 8, htag_ev, {==})
  +he0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, cond, S),
    Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, raw, 8)}, Some{0}, he_eq,
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(raw, 8), False{}, hrawne))
  +lt10 = wa.lt10(RS, hlen)
  +hget_f = Wk.wk.list_get_set_same(U32, RS, 10n, wh, lt10)
  +hset = RN.nth.list_set_same(U32, RS, 10n, wh, hget)
  +hat_f = wa.v_is_head(x, M, wh, u, eh, hat)
  q = done(wh, hget_f, himg, hat_f, hwin)
  qr = wa.q_list_rewrite(M, List.set(&2, U32, RS, 10n, wh), RS, Q, hset, q)
  Lg.tot.while.done.go(funcs, True{}, cond, body, S, b, Q, Lg.No, 0, he0, {==}, qr)

def wa.walk_head(+extra: List<&2, Cr.Cir.Func>, +u: Bk.Term, +x: Hp.Cx,
  +M: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>,
  +hlen: {List.length(&2, U32, RS) == 17n : Nat},
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +wh: U32, +hget: {List.get(&2, U32, RS, 10n) == Some{wh} : Maybe<&2, U32>},
  -Q: Cr.Cir.State -> Type, +b: Nat,
  +hs: {Hp.H(x, Wk.wk.with_regs(M, cregs), L, rs, fs, chs) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(M), wh) == True{} : Bool},
  +hat: {Hp.V.is(Hp.V.at(x, M, wh, 0n), u) == True{} : Bool},
  +hwin: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), wh), x) == True{} : Bool},
  done: @+ch: U32 ->
    @+hget_f: {List.get(&2, U32, List.set(&2, U32, RS, 10n, ch), 10n) == Some{ch} : Maybe<&2, U32>} ->
    @+himg_f: {Hp.V.img(x, Lg.St.cells(M), ch) == True{} : Bool} ->
    @+hat_f: {Hp.V.is(Hp.V.at(x, M, ch, 0n), El.Term.head(u)) == True{} : Bool} ->
    @+hwin_f: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), ch), x) == True{} : Bool} ->
    Q(Wk.wk.with_regs(M, List.set(&2, U32, RS, 10n, ch)))) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Mc.M.while(Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app())),
      Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))),
    Wk.wk.with_regs(M, RS), b, Q, Lg.No):
  match u:
    case Bk.Term.App{+q2, +f2, +a2}:
      +funcs = R.Funcs(extra)
      +cond = Mc.M.eq(Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app()))
      +body = Mc.M.set(10n, Mc.M.f(2n, Mc.M.g(10n)))
      +S = Wk.wk.with_regs(M, RS)
      +hcell_M = Wk.wk.hic(x, M, cregs, L, rs, fs, chs, wh, hs, himg)
      +hcell_S = wa.cell_wr(M, RS, wh, hcell_M)
      +raw = Hp.Tg(Lg.St.cells(M), wh)
      +htg8 = Wk.wk.tag_of(x, M, wh, u, 8, {==}, hat, {==})
      +htg_S = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, wh),
        Lg.St.cells(S), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS))
      +htag_ev = wa.tag_eval(M, RS, 10n, wh, raw, hget, hcell_S, htg_S)
      +he_eq = Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(10n)), Mc.M.c(Mc.T.app()), S,
        raw, 8, htag_ev, {==})
      +hraw8 = wa.u32_is_eq_of_eq(raw, 8, htg8)
      +he1 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, cond, S),
        Some{Cr.Cir.op.eval(Cr.Cir.Op.eq{}, raw, 8)}, Some{1}, he_eq,
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_eq(raw, 8), True{}, hraw8))
      +he_field_raw = wa.f_eval(M, RS, 2n, 10n, wh, hget, hcell_S)
      +wh2 = Hp.Fd(2n, Lg.St.cells(M), wh)
      +ec_cells = Wk.wk.with_regs_cells(M, RS)
      +efd_cells = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, wh),
        Lg.St.cells(S), Lg.St.cells(M), ec_cells)
      +he_field = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(10n)), S),
        Some{Hp.Fd(2n, Lg.St.cells(S), wh)}, Some{wh2}, he_field_raw,
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(2n, Lg.St.cells(S), wh), wh2, efd_cells))
      +h307 = Wk.wk.imgok_im_ge(x, Lg.St.cells(M), wa.imgok_M(x, M, cregs, L, rs, fs, chs, hs))
      +hbit1 = {(%Equal.sym(U32, raw, 8, htg8) :
          {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) :
        {U32.is_zero(U32.and(Hs.Tbl.mask(raw), 1)) == False{} : Bool}}
      +hncon = {(%Equal.sym(U32, raw, 8, htg8) :
          {U32.is_eq(_, Mc.T.con()) == False{} : Bool}; {==}) :
        {U32.is_eq(raw, Mc.T.con()) == False{} : Bool}}
      Wk.wk.pair_t_elim({Hp.V.img(x, Lg.St.cells(M), wh2) == True{} : Bool},
        {Hp.V.is(Hp.V.at(x, M, wh2, 0n), f2) == True{} : Bool} &
          {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), wh2), x) == True{} : Bool},
        Lg.Tot.go(funcs, True{},
          Mc.M.while(cond, body), S, b, Q, Lg.No),
        Wk.wk.img_child_2(x, M, wh, u, f2, h307, himg, hat, hwin, hbit1, hncon, {==}),
        himg2 => rest_p => Wk.wk.pair_elim(
          {Hp.V.is(Hp.V.at(x, M, wh2, 0n), f2) == True{} : Bool},
          {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(M)), Lg.St.cells(M), wh2), x) == True{} : Bool},
          Lg.Tot.go(funcs, True{}, Mc.M.while(cond, body), S, b, Q, Lg.No),
          rest_p, hat2 => hwin2 => (
            +lt10 = wa.lt10(RS, hlen)
            +hlen1 = wa.list_len_set17(RS, 10n, wh2, hlen)
            +hget1 = Wk.wk.list_get_set_same(U32, RS, 10n, wh2, lt10)
            rec = wa.walk_head(extra, f2, x, M, cregs, List.set(&2, U32, RS, 10n, wh2), hlen1,
              L, rs, fs, chs, wh2, hget1, Q, b, hs, himg2, hat2, hwin2,
              ch => hget_f => himg_f => hat_f => hwin_f => (
                +e_set = RN.nth.list_set_set(U32, RS, 10n, wh2, ch)
                +e_get = Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 10n),
                  List.set(&2, U32, List.set(&2, U32, RS, 10n, wh2), 10n, ch),
                  List.set(&2, U32, RS, 10n, ch), e_set)
                +hget0 = Equal.trans(Maybe<&2, U32>,
                  List.get(&2, U32, List.set(&2, U32, RS, 10n, ch), 10n),
                  List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, RS, 10n, wh2), 10n, ch), 10n),
                  Some{ch}, Equal.sym(Maybe<&2, U32>,
                    List.get(&2, U32, List.set(&2, U32, List.set(&2, U32, RS, 10n, wh2), 10n, ch), 10n),
                    List.get(&2, U32, List.set(&2, U32, RS, 10n, ch), 10n), e_get), hget_f)
                q0 = done(ch, hget0, himg_f, hat_f, hwin_f)
                wa.q_list_rewrite(M, List.set(&2, U32, RS, 10n, ch),
                  List.set(&2, U32, List.set(&2, U32, RS, 10n, wh2), 10n, ch), Q,
                  Equal.sym(List<&2, U32>,
                    List.set(&2, U32, List.set(&2, U32, RS, 10n, wh2), 10n, ch),
                    List.set(&2, U32, RS, 10n, ch), e_set), q0)))
            t_seq = Wk.wk.tot_set(funcs, True{}, 10n, Mc.M.f(2n, Mc.M.g(10n)), S, b,
              s1 => Lg.Tot.go(funcs, True{}, Mc.M.while(cond, body), s1, b, Q, Lg.No), Lg.No,
              wh2, he_field, wa.wr_lt(M, RS, 10n, lt10),
              wa.tot_coerce(funcs, True{}, Mc.M.while(cond, body), Lg.St.set(S, 10n, wh2),
                Wk.wk.with_regs(M, List.set(&2, U32, RS, 10n, wh2)), b,
                Q, Lg.No,
                Wk.wk.with_regs_set_eq(M, RS, 10n, wh2), rec))
            Lg.tot.while.step.go(funcs, True{}, cond, body, S, b, Q, Lg.No, 1, he1, {==}, t_seq))))
    case Bk.Term.Var{+n}:
      wa.walk_head.non_app(extra, Bk.Term.Var{n}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Ref{+n}:
      wa.walk_head.non_app(extra, Bk.Term.Ref{n}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Ann{+t1, +t2}:
      wa.walk_head.non_app(extra, Bk.Term.Ann{t1, t2}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Let{+t1, +t2, +t3}:
      wa.walk_head.non_app(extra, Bk.Term.Let{t1, t2, t3}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Typ{+n}:
      wa.walk_head.non_app(extra, Bk.Term.Typ{n}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Min{+n, +t1}:
      wa.walk_head.non_app(extra, Bk.Term.Min{n, t1}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.All{+q, +t1, +t2}:
      wa.walk_head.non_app(extra, Bk.Term.All{q, t1, t2}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Lam{+p, +t1}:
      wa.walk_head.non_app(extra, Bk.Term.Lam{p, t1}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Sig{+q, +t1, +t2}:
      wa.walk_head.non_app(extra, Bk.Term.Sig{q, t1, t2}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Tup{+q, +t1, +t2}:
      wa.walk_head.non_app(extra, Bk.Term.Tup{q, t1, t2}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Prj{+t1}:
      wa.walk_head.non_app(extra, Bk.Term.Prj{t1}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Enu{+ns}:
      wa.walk_head.non_app(extra, Bk.Term.Enu{ns}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Lab{+n}:
      wa.walk_head.non_app(extra, Bk.Term.Lab{n}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Mat{+k, +t1, +t2}:
      wa.walk_head.non_app(extra, Bk.Term.Mat{k, t1, t2}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Efq{}:
      wa.walk_head.non_app(extra, Bk.Term.Efq{}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Eql{+t1, +t2, +t3}:
      wa.walk_head.non_app(extra, Bk.Term.Eql{t1, t2, t3}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Rfl{}:
      wa.walk_head.non_app(extra, Bk.Term.Rfl{}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)
    case Bk.Term.Rwt{+t1, +t2, +t3}:
      wa.walk_head.non_app(extra, Bk.Term.Rwt{t1, t2, t3}, x, M, cregs, RS, hlen, L, rs, fs, chs, wh, hget, Q, b, hs, himg, hat, hwin, {==}, {==}, done)

def wa.takes_eq(u: Bk.Term) ->
  {U32.or(U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj()))),
          U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq())))) ==
   Bool.to_u32(El.Term.takes(u)) : U32}:
  match u:
    case Bk.Term.Var{_}: {==}
    case Bk.Term.Ref{_}: {==}
    case Bk.Term.Ann{_, _}: {==}
    case Bk.Term.Let{_, _, _}: {==}
    case Bk.Term.Typ{_}: {==}
    case Bk.Term.Min{_, _}: {==}
    case Bk.Term.All{_, _, _}: {==}
    case Bk.Term.Lam{_, _}: {==}
    case Bk.Term.App{_, _, _}: {==}
    case Bk.Term.Sig{_, _, _}: {==}
    case Bk.Term.Tup{_, _, _}: {==}
    case Bk.Term.Prj{_}: {==}
    case Bk.Term.Enu{_}: {==}
    case Bk.Term.Lab{_}: {==}
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def wa.eval_takes(+M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +ch: U32, +u: Bk.Term,
  +hget: {List.get(&2, U32, RS, r) == Some{ch} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), ch) == True{} : Bool},
  +htg: {Hp.Tg(Lg.St.cells(M), ch) == Hp.V.tag(u) : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.takes(Mc.M.tag(Mc.M.g(r))), Wk.wk.with_regs(M, RS)) ==
    Some{Bool.to_u32(El.Term.takes(u))} : Maybe<&2, U32>}:
  +S = Wk.wk.with_regs(M, RS)
  +raw = Hp.Tg(Lg.St.cells(M), ch)
  +htg_S = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, ch),
    Lg.St.cells(S), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS))
  +htag0 = wa.tag_eval(M, RS, r, ch, raw, hget, hcell, htg_S)
  +etg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.tag(Mc.M.g(r)), S),
    Some{raw}, Some{Hp.V.tag(u)}, htag0,
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, raw, Hp.V.tag(u), htg))
  +te = Mc.M.tag(Mc.M.g(r))
  +e1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.eq(te, Mc.M.c(Mc.T.lam())), Mc.M.eq(te, Mc.M.c(Mc.T.prj())), S,
    Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj())),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.lam()), S, Hp.V.tag(u), Mc.T.lam(), etg, {==}),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.prj()), S, Hp.V.tag(u), Mc.T.prj(), etg, {==}))
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.eq(te, Mc.M.c(Mc.T.mat())), Mc.M.eq(te, Mc.M.c(Mc.T.efq())), S,
    Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq())),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.mat()), S, Hp.V.tag(u), Mc.T.mat(), etg, {==}),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.efq()), S, Hp.V.tag(u), Mc.T.efq(), etg, {==}))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.takes(te), S),
    Some{U32.or(U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj()))),
      U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq()))))},
    Some{Bool.to_u32(El.Term.takes(u))},
    Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.eq(te, Mc.M.c(Mc.T.lam())), Mc.M.eq(te, Mc.M.c(Mc.T.prj()))),
      Mc.M.or(Mc.M.eq(te, Mc.M.c(Mc.T.mat())), Mc.M.eq(te, Mc.M.c(Mc.T.efq()))), S,
      U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj()))),
      U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq()))), e1, e2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
      U32.or(U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj()))),
        U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq())))),
      Bool.to_u32(El.Term.takes(u)), wa.takes_eq(u)))

def wa.var_idx_eq(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +wx: U32, +v: Nat,
  +himg: {Hp.V.img(x, m, wx) == True{} : Bool},
  +et: {Hp.V.tm(g, x, m, wx, 0n) == Some{Bk.Term.Var{v}} : Maybe<&2, Bk.Term>}) ->
  {U32.to_nat(Hp.Fd(2n, m, wx)) == v : Nat}:
  +hfl = K.bool.and_r(Bool.not(U32.is_zero(wx)) && U32.is_le(wx, Hp.Cx.im(x)), Hp.Fl(m, wx, Mc.F.static()), himg)
  +hchk = Hp.view.chk(g, x, m, wx, 0n, Bk.Term.Var{v}, et)
  +htgof = Hp.view.tag(g, x, m, wx, 0n, Bk.Term.Var{v}, et)
  +htg = Wk.wk.v_tag_of_eq(Hp.Tg(m, wx), 0, {==}, htgof)
  +hnp = HpV.view.st.no_poison(m, wx, hfl, HpV.view.chk.st(x, m, wx, 0n, Bk.Term.Var{v}, hchk), htg)
  +hleaf = HpV.view.chk.leaf(x, m, wx, 0n, Bk.Term.Var{v}, hchk)
  +heq = {(%hnp : {Bool.pick(Bool, _, Nat.is_eq(v, 0n), Nat.is_eq(v, U32.to_nat(Hp.Fd(2n, m, wx)))) == True{} : Bool} hleaf) :
    {Nat.is_eq(v, U32.to_nat(Hp.Fd(2n, m, wx))) == True{} : Bool}}
  Equal.sym(Nat, v, U32.to_nat(Hp.Fd(2n, m, wx)), K.nat.is_eq_ok(v, U32.to_nat(Hp.Fd(2n, m, wx)), heq))

def wa.var_lt_eq(+u: U32, +v: Nat, +n: Nat, +b: U32,
  +eu: {U32.to_nat(u) == v : Nat}, hle: N.Le(n, U32.to_nat(b))) ->
  {U32.is_lt(u, U32.from_nat(n)) == Nat.is_lt(v, n) : Bool}:
  +en = Wk.wk.from_nat_to_nat(n, b, hle)
  K.bool.case(Nat.is_lt(v, n), {U32.is_lt(u, U32.from_nat(n)) == Nat.is_lt(v, n) : Bool},
    ht => (
      %Equal.sym(Bool, Nat.is_lt(v, n), True{}, ht) : {U32.is_lt(u, U32.from_nat(n)) == _ : Bool}
      RP.pr.u32_lt_of_nat(u, U32.from_nat(n),
        N.le_rw_l(1n+v, 1n+U32.to_nat(u), U32.to_nat(U32.from_nat(n)),
          Equal.cong(Nat, Nat, z => 1n+z, v, U32.to_nat(u), Equal.sym(Nat, U32.to_nat(u), v, eu)),
          N.le_rw_r(1n+v, n, U32.to_nat(U32.from_nat(n)), Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, en),
            Wk.wk.nat_le_succ_of_lt(v, n, ht))))),
    hf => (
      %Equal.sym(Bool, Nat.is_lt(v, n), False{}, hf) : {U32.is_lt(u, U32.from_nat(n)) == _ : Bool}
      K.bool.case(U32.is_lt(u, U32.from_nat(n)), {U32.is_lt(u, U32.from_nat(n)) == False{} : Bool},
        hut => (
          hlt = N.le_rw_l(1n+U32.to_nat(u), 1n+v, n, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(u), v, eu),
            N.le_rw_r(1n+U32.to_nat(u), U32.to_nat(U32.from_nat(n)), n, en, RN.nth.u32_lt_nat(u, U32.from_nat(n), hut)))
          K.bool.tf2({U32.is_lt(u, U32.from_nat(n)) == False{} : Bool}, Nat.is_lt(v, n), Wk.wk.nat_lt_of_le_succ(v, n, hlt), hf)),
        huf => huf)))

def wa.cells_bytes_le(+fi: U32, +n1: Nat, +n2: Nat, h: N.Le(n1, n2)) ->
  {Nat.is_le(I.Cells.bytes(fi, n1), I.Cells.bytes(fi, n2)) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(I.Cells.bytes(fi, n1), I.Cells.bytes(fi, n2)),
    Wk.wk.nat_mul_le_r(16n, Nat.add(U32.to_nat(fi), n1), Nat.add(U32.to_nat(fi), n2),
      Wk.wk.nat_add_le_r(U32.to_nat(fi), n1, n2, h)))

def wa.le_of_eq(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  %Equal.sym(Bool, Nat.is_le(a, b), True{}, h) : N.T(_)
  Unit{}

def wa.from_nat_of_to_nat(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  Wk.wk.u32_eq_of_nat_eq(U32.from_nat(U32.to_nat(a)), a,
    Wk.wk.from_nat_to_nat(U32.to_nat(a), a, N.le_refl(U32.to_nat(a))))

def wa.add_one_r(+a: Nat) -> {Nat.add(a, 1n) == 1n+a : Nat}:
  Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, N.add_succ_r(a, 0n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), a, N.add_zero(a)))

def wa.nat_le_from_T(+a: Nat, +b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  Wk.wk.fromT(Nat.is_le(a, b), h)

def wa.is_eq_of_eq(+a: U32, +b: U32, +e: {a == b : U32}) ->
  {U32.is_eq(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(a, b), U32.is_eq(b, b), True{},
    Equal.cong(U32, Bool, z => U32.is_eq(z, b), a, b, e), Wk.wk.u32_eq_refl(b))

def wa.nat_lt_of_le_succ(a: Nat, b: Nat, h: N.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Wk.wk.nat_lt_of_le_succ(a, b, h)

def wa.app_size_eq(+q: Bk.Quan, +f: Bk.Term, +v: Nat) ->
  {Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})) == 1n+(1n+(1n+(1n+Nat.mul(2n, Pg.Term.size(f))))) : Nat}:
  +sf = Pg.Term.size(f)
  +e1 = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(sf, 1n), 1n+sf, wa.add_one_r(sf))
  +e2 = Equal.cong(Nat, Nat, z => Nat.mul(2n, z), 1n+Nat.add(sf, 1n), 1n+(1n+sf), e1)
  +e3 = Equal.cong(Nat, Nat, z => 1n+(1n+z), Nat.add(sf, 1n+(1n+Nat.add(sf, 0n))), 1n+(1n+Nat.add(sf, Nat.add(sf, 0n))),
    Equal.trans(Nat, Nat.add(sf, 1n+(1n+Nat.add(sf, 0n))), 1n+Nat.add(sf, 1n+Nat.add(sf, 0n)), 1n+(1n+Nat.add(sf, Nat.add(sf, 0n))),
      N.add_succ_r(sf, 1n+Nat.add(sf, 0n)),
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(sf, 1n+Nat.add(sf, 0n)), 1n+Nat.add(sf, Nat.add(sf, 0n)), N.add_succ_r(sf, Nat.add(sf, 0n)))))
  Equal.trans(Nat, Nat.mul(2n, 1n+Nat.add(sf, 1n)), Nat.mul(2n, 1n+(1n+sf)), 1n+(1n+(1n+(1n+Nat.mul(2n, sf)))), e2, e3)

def wa.app_size_le(+q: Bk.Quan, +f: Bk.Term, +v: Nat, +k: Nat, hk: N.Le(k, 2n)) ->
  {Nat.is_le(Nat.add(k, Nat.mul(2n, Pg.Term.size(f))), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}}))) == True{} : Bool}:
  +m = Nat.mul(2n, Pg.Term.size(f))
  Wk.wk.fromT(Nat.is_le(Nat.add(k, m), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}}))),
    N.le_rw_r(Nat.add(k, m), 1n+(1n+(1n+(1n+m))), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})),
      Equal.sym(Nat, Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), 1n+(1n+(1n+(1n+m))), wa.app_size_eq(q, f, v)),
      N.le_trans(Nat.add(k, m), 1n+(1n+m), 1n+(1n+(1n+(1n+m))),
        Wk.wk.nat_add_le_l(k, 2n, m, hk),
        N.le_succ(1n+(1n+m), 1n+(1n+(1n+m)), N.le_succ(1n+(1n+m), 1n+(1n+m), N.le_refl(1n+(1n+m)))))))

def wa.app_k_le_budget(+x: Hp.Cx, +L: List<&2, U32>, +q: Bk.Quan, +f: Bk.Term, +v: Nat, +k: Nat, hk: N.Le(k, 4n)) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), k)),
    R.Walk.budget(x, L, Bk.Term.App{q, f, Bk.Term.Var{v}})) == True{} : Bool}:
  +m = Nat.mul(2n, Pg.Term.size(f))
  wa.cells_bytes_le(Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L), k),
    Nat.add(List.length(&2, U32, L), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}}))),
    Wk.wk.nat_add_le_r(List.length(&2, U32, L), k, Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})),
      N.le_rw_r(k, 1n+(1n+(1n+(1n+m))), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})),
        Equal.sym(Nat, Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), 1n+(1n+(1n+(1n+m))), wa.app_size_eq(q, f, v)),
        N.le_trans(k, 4n, 1n+(1n+(1n+(1n+m))), hk, N.le_zero(m)))))

def wa.walk_app_var_eq_f(+q: Bk.Quan, +f: Bk.Term, +v: Nat, +ds: List<&2, Bk.Def>,
  +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>, +ag: A.Ag,
  +htk: {El.Term.takes(El.Term.head(f)) == True{} : Bool},
  +eloc: {A.AM.local(e, q, v) == ag : A.Ag}) ->
  {A.AM.walk(ds, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) == A.AM.walk(ds, f, e, Con{ag, ys}) : A.AW}:
  %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), True{}, htk) :
    {A.AM.walk.app(_, A.AM.walk(ds, f, e, Con{A.AM.local(e, q, v), ys}), Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) ==
     A.AM.walk(ds, f, e, Con{ag, ys}) : A.AW}
  %Equal.sym(A.Ag, A.AM.local(e, q, v), ag, eloc) :
    {A.AM.walk(ds, f, e, Con{_, ys}) == A.AM.walk(ds, f, e, Con{ag, ys}) : A.AW}
  {==}

def wa.q_w_rewrite(+x: Hp.Cx, +cregs: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st0: Cr.Cir.State, +N: Nat, +w1: A.AW, +w2: A.AW, +ew: {w1 == w2 : A.AW}, +s2: Cr.Cir.State,
  q: Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w1, s2)) ->
  Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w2, s2):
  match q:
    case Tuple{+L2, r1}:
      match r1:
        case Tuple{+e2, r2}:
          match r2:
            case Tuple{+ys2, r3}:
              match r3:
                case Tuple{+hp, r4}:
                  +hp2 = {(%Equal.sym(A.AW, w1, w2, ew) :
                      {Wk.wk.Post(x, cregs, st0, N, s2, L2, rs, fs, chs, e2, ys2, _) == True{} : Bool}; hp) :
                    {Wk.wk.Post(x, cregs, st0, N, s2, L2, rs, fs, chs, e2, ys2, w2) == True{} : Bool}}
                  (L2, (e2, (ys2, (hp2, r4))))

def wa.tag_of_is_eq_lt19(+raw: U32, +k: U32,
  +hk: {U32.is_eq(k, 10) == False{} : Bool},
  +hkl: {U32.is_lt(k, 19) == True{} : Bool}) ->
  {U32.is_eq(Hp.V.tag.of(raw), k) == U32.is_eq(raw, k) : Bool}:
  K.bool.case(U32.is_le(19, raw) && U32.is_le(raw, 22),
    {U32.is_eq(Hp.V.tag.of(raw), k) == U32.is_eq(raw, k) : Bool},
    ht => (
      +htg : {Hp.V.tag.of(raw) == 10 : U32} = Equal.cong(Bool, U32, z => Bool.pick(U32, z, 10, raw),
        U32.is_le(19, raw) && U32.is_le(raw, 22), True{}, ht)
      +h10k = Wk.wk.u32_ne_sym(k, 10, hk)
      +hle19 = K.bool.and_l(U32.is_le(19, raw), U32.is_le(raw, 22), ht)
      +hkr = RP.pr.u32_lt_of_nat(k, raw,
        N.le_trans(1n+U32.to_nat(k), U32.to_nat(19), U32.to_nat(raw),
          RP.pr.u32_lt_nat(k, 19, hkl), RP.pr.u32_le_nat(19, raw, hle19)))
      +hrawk = RP.pr.u32_ne_sym(k, raw, RP.pr.u32_ne_of_lt(k, raw, hkr))
      Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(raw), k), False{}, U32.is_eq(raw, k),
        Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(raw), k), U32.is_eq(10, k), False{},
          Equal.cong(U32, Bool, z => U32.is_eq(z, k), Hp.V.tag.of(raw), 10, htg), h10k),
        Equal.sym(Bool, U32.is_eq(raw, k), False{}, hrawk))),
    hf => (
      %Equal.sym(Bool, U32.is_le(19, raw) && U32.is_le(raw, 22), False{}, hf) :
        {U32.is_eq(Bool.pick(U32, _, 10, raw), k) == U32.is_eq(raw, k) : Bool}
      {==}))

def wa.takes_of_tagof(+raw: U32, +u: Bk.Term, +htgof: {Hp.V.tag.of(raw) == Hp.V.tag(u) : U32}) ->
  {U32.or(U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj()))),
    U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq())))) ==
   Bool.to_u32(El.Term.takes(u)) : U32}:
  +h7 = wa.tag_of_is_eq_lt19(raw, Mc.T.lam(), {==}, {==})
  +h11 = wa.tag_of_is_eq_lt19(raw, Mc.T.prj(), {==}, {==})
  +h14 = wa.tag_of_is_eq_lt19(raw, Mc.T.mat(), {==}, {==})
  +h15 = wa.tag_of_is_eq_lt19(raw, Mc.T.efq(), {==}, {==})
  +e7 = Equal.trans(Bool, U32.is_eq(raw, Mc.T.lam()), U32.is_eq(Hp.V.tag.of(raw), Mc.T.lam()), U32.is_eq(Hp.V.tag(u), Mc.T.lam()),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag.of(raw), Mc.T.lam()), U32.is_eq(raw, Mc.T.lam()), h7),
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.lam()), Hp.V.tag.of(raw), Hp.V.tag(u), htgof))
  +e11 = Equal.trans(Bool, U32.is_eq(raw, Mc.T.prj()), U32.is_eq(Hp.V.tag.of(raw), Mc.T.prj()), U32.is_eq(Hp.V.tag(u), Mc.T.prj()),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag.of(raw), Mc.T.prj()), U32.is_eq(raw, Mc.T.prj()), h11),
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.prj()), Hp.V.tag.of(raw), Hp.V.tag(u), htgof))
  +e14 = Equal.trans(Bool, U32.is_eq(raw, Mc.T.mat()), U32.is_eq(Hp.V.tag.of(raw), Mc.T.mat()), U32.is_eq(Hp.V.tag(u), Mc.T.mat()),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag.of(raw), Mc.T.mat()), U32.is_eq(raw, Mc.T.mat()), h14),
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.mat()), Hp.V.tag.of(raw), Hp.V.tag(u), htgof))
  +e15 = Equal.trans(Bool, U32.is_eq(raw, Mc.T.efq()), U32.is_eq(Hp.V.tag.of(raw), Mc.T.efq()), U32.is_eq(Hp.V.tag(u), Mc.T.efq()),
    Equal.sym(Bool, U32.is_eq(Hp.V.tag.of(raw), Mc.T.efq()), U32.is_eq(raw, Mc.T.efq()), h15),
    Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.efq()), Hp.V.tag.of(raw), Hp.V.tag(u), htgof))
  +b7 = Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_eq(raw, Mc.T.lam()), U32.is_eq(Hp.V.tag(u), Mc.T.lam()), e7)
  +b11 = Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_eq(raw, Mc.T.prj()), U32.is_eq(Hp.V.tag(u), Mc.T.prj()), e11)
  +b14 = Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_eq(raw, Mc.T.mat()), U32.is_eq(Hp.V.tag(u), Mc.T.mat()), e14)
  +b15 = Equal.cong(Bool, U32, z => Bool.to_u32(z), U32.is_eq(raw, Mc.T.efq()), U32.is_eq(Hp.V.tag(u), Mc.T.efq()), e15)
  +o7 = U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj())))
  +o7u = U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj())))
  +o15 = U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq())))
  +o15u = U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq())))
  +eL = Equal.trans(U32, o7, U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj()))), o7u,
    Equal.cong(U32, U32, z => U32.or(z, Bool.to_u32(U32.is_eq(raw, Mc.T.prj()))),
      Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), b7),
    Equal.cong(U32, U32, z => U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.lam())), z),
      Bool.to_u32(U32.is_eq(raw, Mc.T.prj())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.prj())), b11))
  +eR = Equal.trans(U32, o15, U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq()))), o15u,
    Equal.cong(U32, U32, z => U32.or(z, Bool.to_u32(U32.is_eq(raw, Mc.T.efq()))),
      Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), b14),
    Equal.cong(U32, U32, z => U32.or(Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.mat())), z),
      Bool.to_u32(U32.is_eq(raw, Mc.T.efq())), Bool.to_u32(U32.is_eq(Hp.V.tag(u), Mc.T.efq())), b15))
  +eAll = Equal.trans(U32, U32.or(o7, o15), U32.or(o7u, o15), U32.or(o7u, o15u),
    Equal.cong(U32, U32, z => U32.or(z, o15), o7, o7u, eL),
    Equal.cong(U32, U32, z => U32.or(o7u, z), o15, o15u, eR))
  Equal.trans(U32, U32.or(o7, o15), U32.or(o7u, o15u), Bool.to_u32(El.Term.takes(u)), eAll, wa.takes_eq(u))

def wa.eval_takes_tagof(+M: Cr.Cir.State, +RS: List<&2, U32>, +r: Nat, +ch: U32, +u: Bk.Term,
  +hget: {List.get(&2, U32, RS, r) == Some{ch} : Maybe<&2, U32>},
  +hcell: {Lg.St.is_cell(Wk.wk.with_regs(M, RS), ch) == True{} : Bool},
  +htgof: {Hp.V.tag.of(Hp.Tg(Lg.St.cells(M), ch)) == Hp.V.tag(u) : U32}) ->
  {Cr.Cir.eval.in(True{}, Mc.M.takes(Mc.M.tag(Mc.M.g(r))), Wk.wk.with_regs(M, RS)) ==
    Some{Bool.to_u32(El.Term.takes(u))} : Maybe<&2, U32>}:
  +S = Wk.wk.with_regs(M, RS)
  +raw = Hp.Tg(Lg.St.cells(M), ch)
  +htg_S = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Tg(z, ch),
    Lg.St.cells(S), Lg.St.cells(M), Wk.wk.with_regs_cells(M, RS))
  +htag0 = wa.tag_eval(M, RS, r, ch, raw, hget, hcell, htg_S)
  +te = Mc.M.tag(Mc.M.g(r))
  +e1 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.eq(te, Mc.M.c(Mc.T.lam())), Mc.M.eq(te, Mc.M.c(Mc.T.prj())), S,
    Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj())),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.lam()), S, raw, Mc.T.lam(), htag0, {==}),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.prj()), S, raw, Mc.T.prj(), htag0, {==}))
  +e2 = Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.eq(te, Mc.M.c(Mc.T.mat())), Mc.M.eq(te, Mc.M.c(Mc.T.efq())), S,
    Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq())),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.mat()), S, raw, Mc.T.mat(), htag0, {==}),
    Wk.wk.eval_op(True{}, Cr.Cir.Op.eq{}, te, Mc.M.c(Mc.T.efq()), S, raw, Mc.T.efq(), htag0, {==}))
  +ol = U32.or(U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj()))),
    U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq()))))
  Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.takes(te), S),
    Some{ol}, Some{Bool.to_u32(El.Term.takes(u))},
    Wk.wk.eval_op(True{}, Cr.Cir.Op.or{}, Mc.M.or(Mc.M.eq(te, Mc.M.c(Mc.T.lam())), Mc.M.eq(te, Mc.M.c(Mc.T.prj()))),
      Mc.M.or(Mc.M.eq(te, Mc.M.c(Mc.T.mat())), Mc.M.eq(te, Mc.M.c(Mc.T.efq()))), S,
      U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.lam())), Bool.to_u32(U32.is_eq(raw, Mc.T.prj()))),
      U32.or(Bool.to_u32(U32.is_eq(raw, Mc.T.mat())), Bool.to_u32(U32.is_eq(raw, Mc.T.efq()))), e1, e2),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, ol, Bool.to_u32(El.Term.takes(u)), wa.takes_of_tagof(raw, u, htgof)))

def wa.maked_state(+S: Cr.Cir.State, +cregs: List<&2, U32>, +RS: List<&2, U32>,
  +hregs: {Lg.St.regs(S) == RS : List<&2, U32>}) ->
  {Wk.wk.with_regs(Wk.wk.with_regs(S, cregs), RS) == S : Cr.Cir.State}:
  Equal.trans(Cr.Cir.State, Wk.wk.with_regs(Wk.wk.with_regs(S, cregs), RS), Wk.wk.with_regs(S, RS), S,
    Wk.wk.with_regs_idem(S, cregs, RS),
    Equal.trans(Cr.Cir.State, Wk.wk.with_regs(S, RS), Wk.wk.with_regs(S, Lg.St.regs(S)), S,
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(S, z), RS, Lg.St.regs(S),
        Equal.sym(List<&2, U32>, Lg.St.regs(S), RS, hregs)),
      Wk.wk.with_regs_self(S)))

def wa.hn_new(+q: Bk.Quan, +f: Bk.Term, +v: Nat,
  +ys_old: List<&2, A.Ag>, +ys_new: List<&2, A.Ag>,
  +L: List<&2, U32>, +L_new: List<&2, U32>, +N: Nat,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys_old))), 2n+N) == True{} : Bool},
  +hlen: {List.length(&2, U32, L_new) == 1n+List.length(&2, U32, L) : Nat},
  +hpot: {Nat.is_le(Wk.wk.pot(ys_new), 2n) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(List.length(&2, U32, L_new),
    Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(ys_new))), 2n+N) == True{} : Bool}:
  +n = List.length(&2, U32, L)
  +sf = Pg.Term.size(f)
  +m = Nat.mul(2n, sf)
  +pN = Wk.wk.pot(ys_new)
  +pO = Wk.wk.pot(ys_old)
  +Ln = List.length(&2, U32, L_new)
  +lhs = Nat.add(Ln, Nat.add(m, pN))
  +X = Nat.add(m, pN)
  +h1 = Wk.wk.nat_add_le_r(m, pN, 2n, N.toT(Nat.is_le(pN, 2n), hpot))
  +h2 = N.add_mono(1n, 1n, X, Nat.add(m, 2n), N.le_refl(1n), h1)
  +h3 = N.add_mono(n, n, Nat.add(1n, X), Nat.add(1n, Nat.add(m, 2n)), N.le_refl(n), h2)
  +e_lhs1 = Equal.trans(Nat, Nat.add(Ln, X), Nat.add(Nat.add(n, 1n), X), Nat.add(n, Nat.add(1n, X)),
    Equal.trans(Nat, Nat.add(Ln, X), Nat.add(1n+n, X), Nat.add(Nat.add(n, 1n), X),
      Equal.cong(Nat, Nat, z => Nat.add(z, X), Ln, 1n+n, hlen),
      Equal.cong(Nat, Nat, z => Nat.add(z, X), 1n+n, Nat.add(n, 1n), Equal.sym(Nat, Nat.add(n, 1n), 1n+n, wa.add_one_r(n)))),
    Wk.wk.nat_add_assoc(n, 1n, X))
  +hstepm = N.le_rw_l(Nat.add(n, Nat.add(1n, X)), lhs, Nat.add(n, Nat.add(1n, Nat.add(m, 2n))),
    Equal.sym(Nat, lhs, Nat.add(n, Nat.add(1n, X)), e_lhs1), h3)
  +h12 = N.le_succ(1n, 1n, N.le_refl(1n))
  +hin0 = N.add_mono(1n, 2n, Nat.add(m, 2n), Nat.add(m, 2n), h12, N.le_refl(Nat.add(m, 2n)))
  +hin1 = N.le_trans(Nat.add(1n, Nat.add(m, 2n)), Nat.add(2n, Nat.add(m, 2n)),
    Nat.add(Nat.add(2n, Nat.add(m, 2n)), pO), hin0, N.le_add_r(Nat.add(2n, Nat.add(m, 2n)), pO))
  +hmid = Wk.wk.nat_add_le_r(n, Nat.add(1n, Nat.add(m, 2n)), Nat.add(Nat.add(2n, Nat.add(m, 2n)), pO), hin1)
  +e_app2 = Equal.trans(Nat, Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})),
    Nat.add(Nat.mul(2n, 1n), Nat.mul(2n, Nat.add(sf, 1n))), Nat.add(2n, Nat.add(m, 2n)),
    Wk.wk.nat_mul2_add(1n, Nat.add(sf, 1n)),
    Equal.cong(Nat, Nat, z => Nat.add(2n, z), Nat.mul(2n, Nat.add(sf, 1n)), Nat.add(m, 2n),
      Wk.wk.nat_mul2_add(sf, 1n)))
  +old = Nat.add(n, Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), pO))
  +hmid_old = N.le_rw_r(Nat.add(n, Nat.add(1n, Nat.add(m, 2n))),
    Nat.add(n, Nat.add(Nat.add(2n, Nat.add(m, 2n)), pO)),
    Nat.add(n, Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), pO)),
    Equal.cong(Nat, Nat, z => Nat.add(n, Nat.add(z, pO)),
      Nat.add(2n, Nat.add(m, 2n)), Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})),
      Equal.sym(Nat, Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Nat.add(2n, Nat.add(m, 2n)), e_app2)),
    hmid)
  +hfinal = N.le_trans(lhs, old, 2n+N, N.le_trans(lhs, Nat.add(n, Nat.add(1n, Nat.add(m, 2n))), old, hstepm, hmid_old),
    N.toLe(old, 2n+N, hn))
  Wk.wk.fromT(Nat.is_le(lhs, 2n+N), hfinal)

def wa.lt0_17len(+X: List<&2, U32>,
  +h: {List.length(&2, U32, X) == 17n : Nat}) ->
  {Nat.is_lt(0n, List.length(&2, U32, X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, List.length(&2, U32, X)), Nat.is_lt(0n, 17n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(0n, z), List.length(&2, U32, X), 17n, h), {==})

def wa.lt1_17len(+X: List<&2, U32>,
  +h: {List.length(&2, U32, X) == 17n : Nat}) ->
  {Nat.is_lt(1n, List.length(&2, U32, X)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n, List.length(&2, U32, X)), Nat.is_lt(1n, 17n), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(1n, z), List.length(&2, U32, X), 17n, h), {==})

def wa.state_of_regs(+S: Cr.Cir.State, +RS: List<&2, U32>,
  +hregs: {Lg.St.regs(S) == RS : List<&2, U32>}) ->
  {Wk.wk.with_regs(S, RS) == S : Cr.Cir.State}:
  %hregs : {Wk.wk.with_regs(S, _) == S : Cr.Cir.State}
  Wk.wk.with_regs_self(S)

def wa.var_tail(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +cregs: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +st0: Cr.Cir.State, +N: Nat,
  +Mout: Cr.Cir.State, +RS_make: List<&2, U32>, +newcell: U32,
  +tc: U32, +tc_f: U32, +f: Bk.Term, +ce: U32, +e: List<&2, A.Ag>, +sc_new: List<&2, U32>,
  +L_new: List<&2, U32>, +ys_new: List<&2, A.Ag>, +w_outer: A.AW,
  +ew_f: {A.AM.walk(Hp.Cx.ds(x), f, e, ys_new) == w_outer : A.AW},
  +hs_rec: {Hp.H(x, Wk.wk.with_regs(Mout, cregs), L_new, rs, fs,
    Con{Hp.Ch{ce, e}, Con{Hp.Ch{newcell, ys_new}, chs}}) == True{} : Bool},
  +hsc_rec: {List.length(&2, U32, sc_new) == 12n : Nat},
  +himg_tc: {Hp.V.img(x, Lg.St.cells(Mout), tc) == True{} : Bool},
  +himg_f: {Hp.V.img(x, Lg.St.cells(Mout), tc_f) == True{} : Bool},
  +hat_f: {Hp.V.is(Hp.V.at(x, Mout, tc_f, 0n), f) == True{} : Bool},
  +hwin_f: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(Mout)), Lg.St.cells(Mout), tc_f), x) == True{} : Bool},
  +hn_f: {Nat.is_le(Nat.add(List.length(&2, U32, L_new),
    Nat.add(Nat.mul(2n, Pg.Term.size(f)), Wk.wk.pot(ys_new))), 2n+N) == True{} : Bool},
  +hhw_f: {R.Hw(st0, Mout, Hp.Cx.fi(x), N) == True{} : Bool},
  +hst_f: {Nat.is_le(R.Stat(Mout), R.Stat(st0)) == True{} : Bool},
  +hfx_f: {Lg.St.fixed(Mout) == Lg.St.fixed(st0) : Lg.St.Fixed},
  +hout_f: {Lg.St.out(Mout) == Lg.St.out(st0) : List<&2, Word(8n)>},
  +houtn_f: {Lg.St.outn(Mout) == Lg.St.outn(st0) : U32},
  rf: Wk.wk.Rec(extra, x, cregs, rs, fs, chs, st0, N, f),
  +hMregs: {Lg.St.regs(Mout) == RS_make : List<&2, U32>},
  +hlen_make: {List.length(&2, U32, RS_make) == 17n : Nat},
  +hget5_make: {List.get(&2, U32, RS_make, 5n) == Some{newcell} : Maybe<&2, U32>},
  +hget0_make: {List.get(&2, U32, RS_make, 0n) == Some{tc} : Maybe<&2, U32>},
  +etcf_new: {Hp.Fd(2n, Lg.St.cells(Mout), tc) == tc_f : U32},
  +e_final_list: {List.set(&2, U32, List.set(&2, U32, RS_make, 1n, newcell), 0n, tc_f) ==
    Wk.wk.RS(tc_f, newcell, ce, List.length(&2, A.Ag, e), 0, sc_new) : List<&2, U32>}) ->
  Lg.Tot.go(R.Funcs(extra), True{},
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)},
      Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}},
    Mout, I.Cells.bytes(Hp.Cx.fi(x), N),
    s2 => Lg.Tot.go(R.Funcs(extra), True{}, Wk.wk.floop(), s2, I.Cells.bytes(Hp.Cx.fi(x), N),
      s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w_outer, s3), Lg.No), Lg.No):
  +funcs = R.Funcs(extra)
  +B = I.Cells.bytes(Hp.Cx.fi(x), N)
  +n = List.length(&2, A.Ag, e)
  -Qpost = {s3 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w_outer, s3) : Cr.Cir.State -> Type}
  -Qf = {s2 => Lg.Tot.go(funcs, True{}, Wk.wk.floop(), s2, B, Qpost, Lg.No) : Cr.Cir.State -> Type}
  -Qw = {w => s2 => Wk.wk.Q(x, cregs, rs, fs, chs, st0, N, w, s2) : A.AW -> Cr.Cir.State -> Type}
  +s0 = Wk.wk.with_regs(Mout, RS_make)
  +em = wa.state_of_regs(Mout, RS_make, hMregs)
  +RS1 = List.set(&2, U32, RS_make, 1n, newcell)
  +s1 = Wk.wk.with_regs(Mout, RS1)
  +hlen1 = wa.list_len_set17(RS_make, 1n, newcell, hlen_make)
  +RS2 = List.set(&2, U32, RS1, 0n, tc_f)
  +s2 = Wk.wk.with_regs(Mout, RS2)
  +he5 = wa.g_eval(Mout, RS_make, 5n, newcell, hget5_make)
  +hr1 = wa.lt1_17len(RS_make, hlen_make)
  +hget0_1 = Wk.wk.list_get_set_other(U32, RS_make, 1n, 0n, newcell, {==})
  +hget0_s1 = Equal.trans(Maybe<&2, U32>, List.get(&2, U32, RS1, 0n), List.get(&2, U32, RS_make, 0n), Some{tc},
    hget0_1, hget0_make)
  +hchs_rec = {Con{Hp.Ch{ce, e}, Con{Hp.Ch{newcell, ys_new}, chs}} : List<&2, Hp.Ch>}
  +hcell_tc_M = Wk.wk.hic(x, Mout, cregs, L_new, rs, fs, hchs_rec, tc, hs_rec, himg_tc)
  +hcell_tc_s1 = wa.cell_wr(Mout, RS1, tc, hcell_tc_M)
  +he0_raw = wa.f_eval(Mout, RS1, 2n, 0n, tc, hget0_s1, hcell_tc_s1)
  +ecell1 = Wk.wk.with_regs_cells(Mout, RS1)
  +efd_new = Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, tc),
    Lg.St.cells(s1), Lg.St.cells(Mout), ecell1)
  +he0_a = Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
    Hp.Fd(2n, Lg.St.cells(s1), tc), Hp.Fd(2n, Lg.St.cells(Mout), tc), efd_new)
  +he0_b = Equal.cong(U32, Maybe<&2, U32>, z => Some{z},
    Hp.Fd(2n, Lg.St.cells(Mout), tc), tc_f, etcf_new)
  +he0 = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval.in(True{}, Mc.M.f(2n, Mc.M.g(0n)), s1),
    Some{Hp.Fd(2n, Lg.St.cells(s1), tc)}, Some{tc_f}, he0_raw,
    Equal.trans(Maybe<&2, U32>, Some{Hp.Fd(2n, Lg.St.cells(s1), tc)},
      Some{Hp.Fd(2n, Lg.St.cells(Mout), tc)}, Some{tc_f}, he0_a, he0_b))
  +hr0 = wa.lt0_17len(RS1, hlen1)
  rec_q0 = rf(Mout, L_new, tc_f, ce, e, newcell, ys_new, sc_new,
    hs_rec, hsc_rec, himg_f, hat_f, hwin_f, hn_f, hhw_f, hst_f, hfx_f, hout_f, houtn_f)
  rec_q1 = wa.tot_q_w(funcs, True{}, Wk.wk.floop(), Wk.wk.with_regs(Mout, Wk.wk.RS(tc_f, newcell, ce, n, 0, sc_new)),
    B, Qw, Lg.No, A.AM.walk(Hp.Cx.ds(x), f, e, ys_new), w_outer, ew_f, rec_q0)
  +e_wr = Equal.cong(List<&2, U32>, Cr.Cir.State, z => Wk.wk.with_regs(Mout, z), RS2,
    Wk.wk.RS(tc_f, newcell, ce, n, 0, sc_new), e_final_list)
  rec_q2 = wa.tot_coerce(funcs, True{}, Wk.wk.floop(), s2,
    Wk.wk.with_regs(Mout, Wk.wk.RS(tc_f, newcell, ce, n, 0, sc_new)), B, Qpost, Lg.No, e_wr, rec_q1)
  t_set0 = wa.tot_set_wr(funcs, True{}, Mout, RS1, 0n, Mc.M.f(2n, Mc.M.g(0n)), Cr.Cir.Stmt.nop{},
    B, Qf, Lg.No, tc_f, he0, hr0,
    Wk.wk.tot_nop(funcs, True{}, s2, B, Qf, Lg.No, rec_q2))
  t_set1 = wa.tot_set_wr(funcs, True{}, Mout, RS_make, 1n, Mc.M.g(5n),
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}},
    B, Qf, Lg.No, newcell, he5, hr1, t_set0)
  wa.tot_coerce(funcs, True{},
    Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{1n, Mc.M.g(5n)},
      Cr.Cir.Stmt.seq{Cr.Cir.Stmt.set{0n, Mc.M.f(2n, Mc.M.g(0n))}, Cr.Cir.Stmt.nop{}}},
    Mout, s0, B, Qf, Lg.No, Equal.sym(Cr.Cir.State, s0, Mout, em), t_set1)

def wa.chs_go_with_regs(as: List<&2, A.Ag>, +x: Hp.Cx, st: Cr.Cir.State, +regs: List<&2, U32>, +c: U32) ->
  {Hp.Chs.go(as, x, Wk.wk.with_regs(st, regs), c) == Hp.Chs.go(as, x, st, c) : Bool}:
  match as st:
    case Nil{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Con{+ag, +rest} Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s1 = {Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +s0 = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      +ih = wa.chs_go_with_regs(rest, x, s0, regs, Hp.Fd(1n, cells, c))
      Equal.cong(Bool, Bool, z => (Hp.V.own(x, s0, c) && Cr.Cir.is_cell(c, image, first, next) &&
        Bool.not(Hp.Fl(cells, c, Mc.F.static())) && U32.is_eq(Hp.Tg(cells, c), Mc.K.arg()) &&
        U32.is_eq(Hp.Qn(cells, c), Mc.Img.quan(Hp.V.ag.q(ag))) && Hp.V.beq(Hp.Fl(cells, c, Mc.F.known()), Hp.V.ag.k(ag)) &&
        Hp.V.held.at(x, s0, Hp.Fd(2n, cells, c), 0n, Hp.V.ag.t(ag))) && z,
        Hp.Chs.go(rest, x, s1, Hp.Fd(1n, cells, c)), Hp.Chs.go(rest, x, s0, Hp.Fd(1n, cells, c)), ih)

def wa.chs_all_with_regs(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +st: Cr.Cir.State, +regs: List<&2, U32>) ->
  {Hp.Chs.all(chs, x, Wk.wk.with_regs(st, regs)) == Hp.Chs.all(chs, x, st) : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +e1 = wa.chs_go_with_regs(as, x, st, regs, c)
      +e2 = wa.chs_all_with_regs(rest, x, st, regs)
      Equal.trans(Bool, Hp.Chs.go(as, x, Wk.wk.with_regs(st, regs), c) && Hp.Chs.all(rest, x, Wk.wk.with_regs(st, regs)),
        Hp.Chs.go(as, x, st, c) && Hp.Chs.all(rest, x, Wk.wk.with_regs(st, regs)),
        Hp.Chs.go(as, x, st, c) && Hp.Chs.all(rest, x, st),
        Equal.cong(Bool, Bool, z => z && Hp.Chs.all(rest, x, Wk.wk.with_regs(st, regs)),
          Hp.Chs.go(as, x, Wk.wk.with_regs(st, regs), c), Hp.Chs.go(as, x, st, c), e1),
        Equal.cong(Bool, Bool, z => Hp.Chs.go(as, x, st, c) && z,
          Hp.Chs.all(rest, x, Wk.wk.with_regs(st, regs)), Hp.Chs.all(rest, x, st), e2))

def wa.chs_with_regs(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, st: Cr.Cir.State, +regs: List<&2, U32>) ->
  {Hp.Chs(chs, x, Wk.wk.with_regs(st, regs)) == Hp.Chs(chs, x, st) : Bool}:
  match st:
    case Cr.Cir.State{+r0, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      +s0 = {Cr.Cir.State{r0, cells, free, next, first, image, pages, limit, input, out, outn} : Cr.Cir.State}
      Equal.cong(Bool, Bool, z => z && Hp.V.nodup(Hp.Chs.nodes(chs, cells)),
        Hp.Chs.all(chs, x, Wk.wk.with_regs(s0, regs)), Hp.Chs.all(chs, x, s0), wa.chs_all_with_regs(chs, x, s0, regs))

def wa.chs_head_only(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +ce: U32, +e: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}) == True{} : Bool}) ->
  {Hp.Chs([Hp.Ch{ce, e}], x, st) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hchs = Wk.wk.h_chs(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hs)
  +hall = K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, e}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, chs}, m)), hchs)
  +hnd = K.bool.and_r(Hp.Chs.all(Con{Hp.Ch{ce, e}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, chs}, m)), hchs)
  +hgo = K.bool.and_l(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(chs, x, st), hall)
  +hnd_e = Wk.wk.nodup_app_l(Hp.Chs.nodes.go(e, m, ce), Hp.Chs.nodes(chs, m), hnd)
  K.bool.and_i(Hp.Chs.all([Hp.Ch{ce, e}], x, st), Hp.V.nodup(Hp.Chs.nodes([Hp.Ch{ce, e}], m)),
    K.bool.and_i(Hp.Chs.go(e, x, st, ce), True{}, hgo, {==}),
    Equal.trans(Bool, Hp.V.nodup(List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), [])),
      Hp.V.nodup(Hp.Chs.nodes.go(e, m, ce)), True{},
      Equal.cong(List<&2, U32>, Bool, z => Hp.V.nodup(z),
        List.append(&2, U32, Hp.Chs.nodes.go(e, m, ce), []), Hp.Chs.nodes.go(e, m, ce),
        Wk.wk.append_nil(U32, Hp.Chs.nodes.go(e, m, ce))), hnd_e))

def wa.app_size_ge3(+q: Bk.Quan, +f: Bk.Term, +v: Nat) ->
  N.Le(3n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})):
  +hsf = Wk.wk.size_pos(f)
  +hsx : {Nat.is_le(1n, Pg.Term.size(Bk.Term.Var{v})) == True{} : Bool} = {==}
  +hsum = N.add_mono(1n, Pg.Term.size(f), 1n, Pg.Term.size(Bk.Term.Var{v}),
    N.toT(Nat.is_le(1n, Pg.Term.size(f)), hsf), N.toT(Nat.is_le(1n, Pg.Term.size(Bk.Term.Var{v})), hsx))
  N.add_mono(1n, 1n, 2n, Nat.add(Pg.Term.size(f), Pg.Term.size(Bk.Term.Var{v})),
    N.le_refl(1n), hsum)

def wa.len_succ_le_N(+q: Bk.Quan, +f: Bk.Term, +v: Nat,
  +L: List<&2, U32>, +ys: List<&2, A.Ag>, +N: Nat,
  +hn: {Nat.is_le(Nat.add(List.length(&2, U32, L),
    Nat.add(Nat.mul(2n, Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})), Wk.wk.pot(ys))), 2n+N) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, U32, L), N) == True{} : Bool}:
  +n = List.length(&2, U32, L)
  +s = Pg.Term.size(Bk.Term.App{q, f, Bk.Term.Var{v}})
  +p = Wk.wk.pot(ys)
  +h3 = wa.app_size_ge3(q, f, v)
  +h6 = Wk.wk.nat_mul_le_r(2n, 3n, s, h3)
  +h46 = N.le_add_l(2n, 4n)
  +h4s = N.le_trans(4n, 6n, Nat.mul(2n, s), h46, h6)
  +h4sp = N.le_trans(4n, Nat.mul(2n, s), Nat.add(Nat.mul(2n, s), p), h4s, N.le_add_r(Nat.mul(2n, s), p))
  +h4 = Wk.wk.nat_add_le_r(n, 4n, Nat.add(Nat.mul(2n, s), p), h4sp)
  +h2N = N.le_trans(Nat.add(n, 4n), Nat.add(n, Nat.add(Nat.mul(2n, s), p)), 2n+N, h4,
    N.toT(Nat.is_le(Nat.add(n, Nat.add(Nat.mul(2n, s), p)), 2n+N), hn))
  +e1 = Wk.wk.nat_add_comm(n, 4n)
  +e2 = N.add_assoc(2n, 2n, n)
  +e3 = Equal.cong(Nat, Nat, z => 2n+z, Nat.add(2n, n), Nat.add(n, 2n), Wk.wk.nat_add_comm(2n, n))
  +e4 = Equal.trans(Nat, Nat.add(n, 4n), Nat.add(4n, n), Nat.add(2n, Nat.add(2n, n)),
    e1, e2)
  +e5 = Equal.trans(Nat, Nat.add(n, 4n), Nat.add(2n, Nat.add(2n, n)), Nat.add(2n, Nat.add(n, 2n)), e4, e3)
  +h2nN0 = N.le_rw_l(Nat.add(n, 4n), Nat.add(2n, Nat.add(n, 2n)), 2n+N, e5, h2N)
  +h2nN1 = Wk.wk.fromT(Nat.is_le(Nat.add(n, 2n), N), h2nN0)
  +h2nN2 = N.toT(Nat.is_le(Nat.add(n, 2n), N), h2nN1)
  +h2nN = N.le_rw_l(Nat.add(n, 2n), 2n+n, N, Wk.wk.nat_add_2(n), h2nN2)
  +h1n = N.weaken(1n+n, N, h2nN)
  Wk.wk.fromT(Nat.is_le(1n+n, N), h1n)

def wa.walk_app_var_eq_leaf(+q: Bk.Quan, +f: Bk.Term, +v: Nat, +ds: List<&2, Bk.Def>,
  +e: List<&2, A.Ag>, +ys: List<&2, A.Ag>,
  +htk: {El.Term.takes(El.Term.head(f)) == False{} : Bool}) ->
  {A.AM.walk(ds, Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) == A.AW.leaf{Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys} : A.AW}:
  %Equal.sym(Bool, El.Term.takes(El.Term.head(f)), False{}, htk) :
    {A.AM.walk.app(_, A.AM.walk(ds, f, e, Con{A.AM.local(e, q, v), ys}),
      Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys) == A.AW.leaf{Bk.Term.App{q, f, Bk.Term.Var{v}}, e, ys} : A.AW}
  {==}

def wa.chs_head_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +ce: U32, +e: List<&2, A.Ag>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}) == True{} : Bool}) ->
  {Hp.Chs.go(e, x, st, ce) == True{} : Bool} &
  {Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L) == True{} : Bool}:
  +hchs = Wk.wk.h_chs(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hs)
  +hgo = K.bool.and_l(Hp.Chs.go(e, x, st, ce), Hp.Chs.all(chs, x, st),
    K.bool.and_l(Hp.Chs.all(Con{Hp.Ch{ce, e}, chs}, x, st), Hp.V.nodup(Hp.Chs.nodes(Con{Hp.Ch{ce, e}, chs}, Lg.St.cells(st))), hchs))
  +hci = Wk.wk.chs_cells_in(x, st, L, rs, fs, Con{Hp.Ch{ce, e}, chs}, hs)
  +hin = K.bool.and_l(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L),
    Equal.trans(Bool, Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
      Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ce, e}, chs}, st), x, st, L), True{},
      Equal.sym(Bool, Hp.V.all.in(Hp.Chs.cells(Con{Hp.Ch{ce, e}, chs}, st), x, st, L),
        Bool.and(Hp.V.all.in(Hp.Chs.cells.go(e, st, ce), x, st, L), Hp.V.all.in(Hp.Chs.cells(chs, st), x, st, L)),
        {==}), hci))
  (hgo, hin)

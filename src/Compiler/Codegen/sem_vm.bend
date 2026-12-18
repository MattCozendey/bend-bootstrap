# compiler: VM-to-CgH lifting bridge (StripMeta & VM routine specs)
# ==================================================================
#
# Bridges Layer B's proven VM specifications (Machine/routines/spec.bend,
# Machine/moves/spec.bend, Machine/heap/spec.bend) to Layer C's Codegen-aware
# heap invariant SS.CgH (Codegen/sem_spec.bend) via StripCell/StripCells:
#   - Section 0: Small Bool, Nat, U32, List, and State utilities
#   - Section 1: StripCell / StripCells / StripState & exact commutation algebra
#   - Section 2: Bidirectional CgH <-> Hp.H and CgMInv <-> R.MInv bridge
#   - Section 3: Lockstep execution commutation (NoF3, dec, out, copy, walk, prims)
#   - Section 4: CgH-level VM routine & round specs (Cg.dec.sim .. Cg.round.sim)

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
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/image/spec.bend as I
import ../Machine/prims/spec.bend as Pr
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ./impl.bend as Cg
import ./sem_spec.bend as SS
import ../Machine/image/impl.bend as IP

# =============================================================================
# Section 0: Small Bool, Nat, U32, List, and State Utilities
# =============================================================================

def vm.and_l(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, h)

def vm.and_r(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  K.bool.and_r(a, b, h)

def vm.and_i(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  K.bool.and_i(a, b, ha, hb)

def vm.or_l(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  K.bool.or_l(a, b, ha)

def vm.or_r(+a: Bool, -b: Bool, +hb: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  K.bool.or_r(a, b, hb)

def vm.bool_not_t(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  K.bool.not_t(a, h)

def vm.bool_not_f(a: Bool, +h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  K.bool.not_f(a, h)

def vm.bool_and_idemp(a: Bool, b: Bool) -> {Bool.and(Bool.and(a, b), b) == Bool.and(a, b) : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def vm.bool_and_false_r(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      {==}

def vm.word_and_idemp(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.and(n, Word.and(n, a, b), b) == Word.and(n, a, b) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +eb = vm.bool_and_idemp(ab, bb)
          +et = vm.word_and_idemp(p, at, bt)
          %Equal.sym(Bool, Bool.and(Bool.and(ab, bb), bb), Bool.and(ab, bb), eb) :
            {WCon{_, Word.and(p, Word.and(p, at, bt), bt)} == WCon{Bool.and(ab, bb), Word.and(p, at, bt)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), t => WCon{Bool.and(ab, bb), t},
            Word.and(p, Word.and(p, at, bt), bt), Word.and(p, at, bt), et)

def vm.u32_and_idemp(a: U32, b: U32) -> {U32.and(U32.and(a, b), b) == U32.and(a, b) : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, Word.and(32n, aw, bw), bw), Word.and(32n, aw, bw),
        vm.word_and_idemp(32n, aw, bw))

def vm.word_and_zero_r(n: Nat, a: Word(n)) -> {Word.and(n, a, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{+ab, +at}:
          +eb = vm.bool_and_false_r(ab)
          +et = vm.word_and_zero_r(p, at)
          %Equal.sym(Bool, Bool.and(ab, False{}), False{}, eb) :
            {WCon{_, Word.and(p, at, K.word.zero(p))} == WCon{False{}, K.word.zero(p)} : Word(1n+p)}
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t},
            Word.and(p, at, K.word.zero(p)), K.word.zero(p), et)

def vm.shrn8_and255(u: U32) -> {U32.and(U32.shrn(U32.and(u, 255), 8n), 8191) == 0 : U32}:
  match u:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +hi}}}}}}}}}:
      +ez = vm.word_and_zero_r(24n, hi)
      %Equal.sym(Word(24n), Word.and(24n, hi, K.word.zero(24n)), K.word.zero(24n), ez) :
        {U32.and(U32.shrn(U32{WCon{Bool.and(b0, True{}), WCon{Bool.and(b1, True{}), WCon{Bool.and(b2, True{}),
          WCon{Bool.and(b3, True{}), WCon{Bool.and(b4, True{}), WCon{Bool.and(b5, True{}),
          WCon{Bool.and(b6, True{}), WCon{Bool.and(b7, True{}), _}}}}}}}}}, 8n), 8191) == 0 : U32}
      {==}

def vm.word_cmp_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, vm.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
          {==}
        case WCon{True{}, t}:
          %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, vm.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
          {==}

def vm.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, vm.word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def vm.u32_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(U32, a, b, e) : {U32.is_eq(_, b) == True{} : Bool}
  vm.u32_eq_refl(b)

def vm.fin_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def vm.fin_tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def vm.fin_ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def vm.fin_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def vm.word_cmp_ok(n: Nat, +a: Word(n), +b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              vm.fin_ff(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, vm.word_cmp_ok(p, at, bt, ht))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{}, e), vm.fin_ft(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{}, e), vm.fin_tf(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              vm.fin_tt(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, vm.word_cmp_ok(p, at, bt, ht))

def vm.u32_eq_ok(a: U32, b: U32, +e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, aw, bw, vm.word_cmp_ok(32n, aw, bw, e))

def vm.nat_le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      vm.nat_le_refl(p)

def vm.fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a, _):
      a

def vm.snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (_, b):
      b

def vm.elim(-A: Type, -B: A -> Type, -R: Type, p: &a:A -> B(a), k: @a:A -> B(a) -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def vm.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m1, m2) == True{} : Bool}) ->
  {Hp.Agree(xs, m1, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = vm.and_l(Hp.V.same(m1, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m1, m2), h)
      +hr = vm.and_r(Hp.V.same(m1, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m1, m2), h)
      vm.and_i(Hp.V.same(m1, m2, c), Hp.Agree(rest, m1, m2), hc, vm.agree_app_l(rest, ys, m1, m2, hr))

def vm.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m1, m2) == True{} : Bool}) ->
  {Hp.Agree(ys, m1, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      vm.agree_app_r(rest, ys, m1, m2,
        vm.and_r(Hp.V.same(m1, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m1, m2), h))

def vm.v_same_f0(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m1, m2, c) == True{} : Bool}) ->
  {Hp.Fd(0n, m2, c) == Hp.Fd(0n, m1, c) : U32}:
  +h02 = vm.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h)
  vm.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    vm.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), h02))

def vm.v_same_f2(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m1, m2, c) == True{} : Bool}) ->
  {Hp.Fd(2n, m2, c) == Hp.Fd(2n, m1, c) : U32}:
  +h02 = vm.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
    U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h)
  vm.u32_eq_ok(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c),
    vm.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)), h02))

def vm.v_same_f3(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +h: {Hp.V.same(m1, m2, c) == True{} : Bool}) ->
  {Hp.Fd(3n, m2, c) == Hp.Fd(3n, m1, c) : U32}:
  vm.u32_eq_ok(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c),
    vm.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), h))

# =============================================================================
# Section 1: StripCell / StripCells / StripState & Exact Commutation Algebra
# =============================================================================

# Strip cg_id/arity/qmask upper bits (8..31) from field 3 of T.ref cells,
# preserving f0, f1, f2 and low 8 bits (prim_id) on T.ref and all 4 fields on
# every non-T.ref cell.
def StripCell(c: Cr.Cir.Cell) -> Cr.Cir.Cell:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      Bool.pick(Cr.Cir.Cell,
        U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)},
        Cr.Cir.Cell{f0, f1, f2, f3})

def StripCells(m: Cr.Cir.Cells) -> Cr.Cir.Cells:
  match m:
    case Cr.Cir.Cells.none{}:
      Cr.Cir.Cells.none{}
    case Cr.Cir.Cells.one{c}:
      Cr.Cir.Cells.one{StripCell(c)}
    case Cr.Cir.Cells.node{lo, hi}:
      Cr.Cir.Cells.node{StripCells(lo), StripCells(hi)}

def StripState(st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{regs, StripCells(cells), free, next, first, image, pages, limit, input, out, outn}

def StripStateRegs(+crg: List<&2, U32>, st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{crg, StripCells(cells), free, next, first, image, pages, limit, input, out, outn}

def vm.strip_st_cells(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Lg.St.cells(StripStateRegs(crg, st)) == StripCells(Lg.St.cells(st)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_st_next(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Lg.St.next(StripStateRegs(crg, st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_st_reg(+crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.reg(StripStateRegs(crg, st), r) == Maybe.default(&2, U32, List.get(&2, U32, crg, r), 0) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_reg(st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.reg(StripState(st), r) == Lg.St.reg(st, r) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_reg_mb(st: Cr.Cir.State, +r: Nat) ->
  {Lg.Reg(StripState(st), r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_nregs(st: Cr.Cir.State) ->
  {Lg.St.nregs(StripState(st)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_mode(st: Cr.Cir.State, +ret: Bool) ->
  {R.MInv.mode(StripState(st), ret) == R.MInv.mode(st, ret) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# Construct a Mach.regs()-length caller register list holding sp in R.sp()
def CallerRegs(+sp: U32) -> List<&2, U32>:
  List.set(&2, U32, List.replicate(U32, Mc.Mach.regs(), 0), Mc.R.sp(), sp)

def vm.caller_regs_len(+sp: U32) -> {List.length(&2, U32, CallerRegs(sp)) == Mc.Mach.regs() : Nat}:
  {==}

def vm.caller_regs_sp(+sp: U32) -> {List.get(&2, U32, CallerRegs(sp), Mc.R.sp()) == Some{sp} : Maybe<&2, U32>}:
  {==}

def vm.strip_cell_zero() -> {StripCell(Cr.Cir.Cell.zero()) == Cr.Cir.Cell.zero() : Cr.Cir.Cell}:
  {==}

def vm.strip_cell_idemp(c: Cr.Cir.Cell) -> {StripCell(StripCell(c)) == StripCell(c) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {StripCell(StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == StripCell(Cr.Cir.Cell{f0, f1, f2, f3}) : Cr.Cir.Cell},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {StripCell(Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) ==
              Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}) : Cr.Cir.Cell}
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(U32.and(f3, 255), 255)}, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}) ==
              Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)} : Cr.Cir.Cell}
          Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cell{f0, f1, f2, z},
            U32.and(U32.and(f3, 255), 255), U32.and(f3, 255), vm.u32_and_idemp(f3, 255)),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {StripCell(Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) ==
              Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}) : Cr.Cir.Cell}
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}) ==
              Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}
          {==})

def vm.strip_cells_get_at(n: Nat, w: Word(n), m: Cr.Cir.Cells) ->
  {Cr.Cir.Cells.get.at(n, w, StripCells(m)) == StripCell(Cr.Cir.Cells.get.at(n, w, m)) : Cr.Cir.Cell}:
  match n:
    case 0n:
      match m:
        case Cr.Cir.Cells.none{}:
          {==}
        case Cr.Cir.Cells.one{_}:
          {==}
        case Cr.Cir.Cells.node{_, _}:
          {==}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Cr.Cir.Cells.node{lo, _}:
              vm.strip_cells_get_at(p, t, lo)
            case True{} Cr.Cir.Cells.node{_, hi}:
              vm.strip_cells_get_at(p, t, hi)
            case False{} Cr.Cir.Cells.none{}:
              {==}
            case False{} Cr.Cir.Cells.one{_}:
              {==}
            case True{} Cr.Cir.Cells.none{}:
              {==}
            case True{} Cr.Cir.Cells.one{_}:
              {==}

def vm.strip_cells_get(m: Cr.Cir.Cells, i: U32) ->
  {Cr.Cir.Cells.get(StripCells(m), i) == StripCell(Cr.Cir.Cells.get(m, i)) : Cr.Cir.Cell}:
  match i:
    case U32{w}:
      vm.strip_cells_get_at(32n, w, m)

def vm.strip_cells_set_at(n: Nat, w: Word(n), m: Cr.Cir.Cells, +c: Cr.Cir.Cell) ->
  {StripCells(Cr.Cir.Cells.set.at(n, w, m, c)) == Cr.Cir.Cells.set.at(n, w, StripCells(m), StripCell(c)) : Cr.Cir.Cells}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Cr.Cir.Cells.node{lo, +hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, StripCells(hi)},
                StripCells(Cr.Cir.Cells.set.at(p, t, lo, c)),
                Cr.Cir.Cells.set.at(p, t, StripCells(lo), StripCell(c)),
                vm.strip_cells_set_at(p, t, lo, c))
            case True{} Cr.Cir.Cells.node{+lo, hi}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{StripCells(lo), z},
                StripCells(Cr.Cir.Cells.set.at(p, t, hi, c)),
                Cr.Cir.Cells.set.at(p, t, StripCells(hi), StripCell(c)),
                vm.strip_cells_set_at(p, t, hi, c))
            case False{} Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                StripCells(Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, StripCell(c)),
                vm.strip_cells_set_at(p, t, Cr.Cir.Cells.none{}, c))
            case False{} Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{z, Cr.Cir.Cells.none{}},
                StripCells(Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, StripCell(c)),
                vm.strip_cells_set_at(p, t, Cr.Cir.Cells.none{}, c))
            case True{} Cr.Cir.Cells.none{}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                StripCells(Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, StripCell(c)),
                vm.strip_cells_set_at(p, t, Cr.Cir.Cells.none{}, c))
            case True{} Cr.Cir.Cells.one{_}:
              Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{Cr.Cir.Cells.none{}, z},
                StripCells(Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, c)),
                Cr.Cir.Cells.set.at(p, t, Cr.Cir.Cells.none{}, StripCell(c)),
                vm.strip_cells_set_at(p, t, Cr.Cir.Cells.none{}, c))

def vm.strip_cells_set(m: Cr.Cir.Cells, i: U32, +c: Cr.Cir.Cell) ->
  {StripCells(Cr.Cir.Cells.set(m, i, c)) == Cr.Cir.Cells.set(StripCells(m), i, StripCell(c)) : Cr.Cir.Cells}:
  match i:
    case U32{w}:
      vm.strip_cells_set_at(32n, w, m, c)

def vm.strip_cells_idemp(m: Cr.Cir.Cells) -> {StripCells(StripCells(m)) == StripCells(m) : Cr.Cir.Cells}:
  match m:
    case Cr.Cir.Cells.none{}:
      {==}
    case Cr.Cir.Cells.one{+c}:
      Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.one{z},
        StripCell(StripCell(c)), StripCell(c), vm.strip_cell_idemp(c))
    case Cr.Cir.Cells.node{+lo, +hi}:
      +el = vm.strip_cells_idemp(lo)
      +eh = vm.strip_cells_idemp(hi)
      %Equal.sym(Cr.Cir.Cells, StripCells(StripCells(lo)), StripCells(lo), el) :
        {Cr.Cir.Cells.node{_, StripCells(StripCells(hi))} == Cr.Cir.Cells.node{StripCells(lo), StripCells(hi)} : Cr.Cir.Cells}
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.node{StripCells(lo), z},
        StripCells(StripCells(hi)), StripCells(hi), eh)

def vm.strip_cell_get0(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(0n, StripCell(c)) == Cr.Cir.Cell.get(0n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {Cr.Cir.Cell.get(0n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f0 : U32},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f0 : U32}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Cr.Cir.Cell.get(0n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f0 : U32}
          {==})

def vm.strip_cell_get1(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(1n, StripCell(c)) == Cr.Cir.Cell.get(1n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {Cr.Cir.Cell.get(1n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f1 : U32},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Cr.Cir.Cell.get(1n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f1 : U32}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Cr.Cir.Cell.get(1n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f1 : U32}
          {==})

def vm.strip_cell_get2(c: Cr.Cir.Cell) -> {Cr.Cir.Cell.get(2n, StripCell(c)) == Cr.Cir.Cell.get(2n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {Cr.Cir.Cell.get(2n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f2 : U32},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Cr.Cir.Cell.get(2n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f2 : U32}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Cr.Cir.Cell.get(2n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f2 : U32}
          {==})

def vm.strip_cell_get3_non_ref(c: Cr.Cir.Cell,
  +hnr: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, StripCell(c)) == Cr.Cir.Cell.get(3n, c) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()),
        {Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f3 : U32},
        +ht => K.bool.tf({Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f3 : U32},
          Equal.trans(Bool, True{}, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), False{},
            Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()), True{}, ht), hnr)),
        +hn =>
          K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.K.free()),
            {Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f3 : U32},
            +ht => K.bool.tf({Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})) == f3 : U32},
              Equal.trans(Bool, True{}, U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{},
                Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht), hnf)),
            +hnf2 =>
              +hp = K.bool.or_f(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hn, hnf2)
              %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hp) :
                {Cr.Cir.Cell.get(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == f3 : U32}
              {==}))

def vm.strip_cell_get3_ref(c: Cr.Cir.Cell,
  +hr: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, StripCell(c)) == U32.and(Cr.Cir.Cell.get(3n, c), 255) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hp = K.bool.or_l(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hr)
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, hp) :
        {Cr.Cir.Cell.get(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == U32.and(f3, 255) : U32}
      {==}

def vm.strip_cell_get3_and255(c: Cr.Cir.Cell) ->
  {U32.and(Cr.Cir.Cell.get(3n, StripCell(c)), 255) == U32.and(Cr.Cir.Cell.get(3n, c), 255) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {U32.and(Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3})), 255) == U32.and(f3, 255) : U32},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {U32.and(Cr.Cir.Cell.get(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})), 255) == U32.and(f3, 255) : U32}
          vm.u32_and_idemp(f3, 255),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {U32.and(Cr.Cir.Cell.get(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})), 255) == U32.and(f3, 255) : U32}
          {==})

def vm.strip_fd0(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(0n, StripCells(m), c) == Hp.Fd(0n, m, c) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(0n, StripCell(Cr.Cir.Cells.get(m, c))),
    Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m, c)),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(0n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get0(Cr.Cir.Cells.get(m, c)))

def vm.strip_fd1(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(1n, StripCells(m), c) == Hp.Fd(1n, m, c) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(1n, StripCell(Cr.Cir.Cells.get(m, c))),
    Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(m, c)),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(1n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get1(Cr.Cir.Cells.get(m, c)))

def vm.strip_fd2(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fd(2n, StripCells(m), c) == Hp.Fd(2n, m, c) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(2n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(2n, StripCell(Cr.Cir.Cells.get(m, c))),
    Cr.Cir.Cell.get(2n, Cr.Cir.Cells.get(m, c)),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(2n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get2(Cr.Cir.Cells.get(m, c)))

def vm.strip_fd3_non_ref(+m: Cr.Cir.Cells, +c: U32,
  +hnr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}) ->
  {Hp.Fd(3n, StripCells(m), c) == Hp.Fd(3n, m, c) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cells.get(m, c))),
    Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(m, c)),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(3n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get3_non_ref(Cr.Cir.Cells.get(m, c), hnr, hnf))

def vm.strip_fd3_ref(+m: Cr.Cir.Cells, +c: U32,
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool}) ->
  {Hp.Fd(3n, StripCells(m), c) == U32.and(Hp.Fd(3n, m, c), 255) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cells.get(m, c))),
    U32.and(Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(m, c)), 255),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(3n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get3_ref(Cr.Cir.Cells.get(m, c), hr))

def vm.strip_fd3_and255(+m: Cr.Cir.Cells, +c: U32) ->
  {U32.and(Hp.Fd(3n, StripCells(m), c), 255) == U32.and(Hp.Fd(3n, m, c), 255) : U32}:
  Equal.trans(U32,
    U32.and(Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(StripCells(m), c)), 255),
    U32.and(Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cells.get(m, c))), 255),
    U32.and(Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(m, c)), 255),
    Equal.cong(Cr.Cir.Cell, U32, x => U32.and(Cr.Cir.Cell.get(3n, x), 255),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get3_and255(Cr.Cir.Cells.get(m, c)))

def vm.strip_cell_get3_free(c: Cr.Cir.Cell,
  +hf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, StripCell(c)) == U32.and(Cr.Cir.Cell.get(3n, c), 255) : U32}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hp = K.bool.or_r(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hf)
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, hp) :
        {Cr.Cir.Cell.get(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3})) == U32.and(f3, 255) : U32}
      {==}

def vm.strip_fd3_free(+m: Cr.Cir.Cells, +c: U32,
  +hf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == True{} : Bool}) ->
  {Hp.Fd(3n, StripCells(m), c) == U32.and(Hp.Fd(3n, m, c), 255) : U32}:
  Equal.trans(U32,
    Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(StripCells(m), c)),
    Cr.Cir.Cell.get(3n, StripCell(Cr.Cir.Cells.get(m, c))),
    U32.and(Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(m, c)), 255),
    Equal.cong(Cr.Cir.Cell, U32, x => Cr.Cir.Cell.get(3n, x),
      Cr.Cir.Cells.get(StripCells(m), c), StripCell(Cr.Cir.Cells.get(m, c)), vm.strip_cells_get(m, c)),
    vm.strip_cell_get3_free(Cr.Cir.Cells.get(m, c), hf))

def vm.strip_tg(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Tg(StripCells(m), c) == Hp.Tg(m, c) : U32}:
  Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), vm.strip_fd0(m, c))

def vm.strip_qn(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Qn(StripCells(m), c) == Hp.Qn(m, c) : U32}:
  Equal.cong(U32, U32, z => U32.and(U32.shrn(z, 6n), 3), Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), vm.strip_fd0(m, c))

def vm.strip_fl(+m: Cr.Cir.Cells, +c: U32, +bit: U32) -> {Hp.Fl(StripCells(m), c, bit) == Hp.Fl(m, c, bit) : Bool}:
  Equal.cong(U32, Bool, z => U32.is_ne(U32.and(z, bit), 0), Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), vm.strip_fd0(m, c))

def vm.strip_fv(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Fv(StripCells(m), c) == Hp.Fv(m, c) : U32}:
  Equal.cong(U32, U32, z => U32.shrn(z, 13n), Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), vm.strip_fd0(m, c))

def vm.strip_mask(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.mask(StripCells(m), c) == Hp.V.mask(m, c) : U32}:
  +e0 = vm.strip_fd0(m, c)
  %Equal.sym(U32, Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), e0) :
    {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
      U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
      Hs.Tbl.mask(U32.and(_, 63))) == Hp.V.mask(m, c) : U32}
  {==}

def vm.word_and_zero_l(n: Nat, w: Word(n)) -> {Word.and(n, K.word.zero(n), w) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{_, t}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, K.word.zero(p), t), K.word.zero(p), vm.word_and_zero_l(p, t))

def vm.u32_and_zero_l(a: U32) -> {U32.and(0, a) == 0 : U32}:
  match a:
    case U32{w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, K.word.zero(32n), w), K.word.zero(32n), vm.word_and_zero_l(32n, w))

def vm.ref_mask_zero(+m: Cr.Cir.Cells, +c: U32, +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +et = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
  %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et) :
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()),
      U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(_)) == 0 : U32}
  K.bool.case(Hp.Fl(m, c, Mc.F.build()),
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()),
      U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32},
    +hb =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
        {Bool.pick(U32, _, U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32}
      vm.u32_and_zero_l(U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    +hb =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
        {Bool.pick(U32, _, U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32}
      {==})

def vm.free_mask_zero(+m: Cr.Cir.Cells, +c: U32, +hf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == True{} : Bool}) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +et = vm.u32_eq_ok(Hp.Tg(m, c), Mc.K.free(), hf)
  %Equal.sym(U32, Hp.Tg(m, c), Mc.K.free(), et) :
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()),
      U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
      Hs.Tbl.mask(_)) == 0 : U32}
  K.bool.case(Hp.Fl(m, c, Mc.F.build()),
    {Bool.pick(U32, Hp.Fl(m, c, Mc.F.build()),
      U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32},
    +hb =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, hb) :
        {Bool.pick(U32, _, U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32}
      vm.u32_and_zero_l(U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    +hb =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hb) :
        {Bool.pick(U32, _, U32.and(0, U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), 0) == 0 : U32}
      {==})

def vm.strip_ptrs(+m: Cr.Cir.Cells, +c: U32) -> {Hp.Ptrs(StripCells(m), c) == Hp.Ptrs(m, c) : List<&2, U32>}:
  +em = vm.strip_mask(m, c)
  +e2 = vm.strip_fd2(m, c)
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
    {Hp.Ptrs(StripCells(m), c) == Hp.Ptrs(m, c) : List<&2, U32>},
    +hr =>
      +emz = vm.ref_mask_zero(m, c, hr)
      +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
      %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
        {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, StripCells(m), c),
          Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, StripCells(m), c), [])) == Hp.Ptrs(m, c) : List<&2, U32>}
      %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
        {[] == Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c),
          Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) : List<&2, U32>}
      {==},
    +hn =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
        {Hp.Ptrs(StripCells(m), c) == Hp.Ptrs(m, c) : List<&2, U32>},
        +hf =>
          +emz = vm.free_mask_zero(m, c, hf)
          +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
          %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
            {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, StripCells(m), c),
              Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, StripCells(m), c), [])) == Hp.Ptrs(m, c) : List<&2, U32>}
          %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
            {[] == Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, c),
              Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, c), [])) : List<&2, U32>}
          {==},
        +hnf =>
          +e3 = vm.strip_fd3_non_ref(m, c, hn, hnf)
          %Equal.sym(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), em) :
            {Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, StripCells(m), c),
              Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, StripCells(m), c), [])) == Hp.Ptrs(m, c) : List<&2, U32>}
          %Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
            {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), _,
              Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), Hp.Fd(3n, StripCells(m), c), [])) ==
              Hp.Ptrs(m, c) : List<&2, U32>}
          %Equal.sym(U32, Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c), e3) :
            {Hp.V.opt(U32.and(Hp.V.mask(m, c), 1), Hp.Fd(2n, m, c),
              Hp.V.opt(U32.and(Hp.V.mask(m, c), 2), _, [])) == Hp.Ptrs(m, c) : List<&2, U32>}
          {==}))

def vm.strip_fv_kid2(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.fv.kid(StripCells(m), c, 2n, 1) == Hp.V.fv.kid(m, c, 2n, 1) : U32}:
  +et = vm.strip_tg(m, c)
  +e2 = vm.strip_fd2(m, c)
  +efv = vm.strip_fv(m, Hp.Fd(2n, m, c))
  %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0,
      Mc.Img.down(Hp.Fv(StripCells(m), Hp.Fd(2n, StripCells(m), c)), U32.from_nat(Hs.Tbl.bind(_, 2n)))) ==
      Hp.V.fv.kid(m, c, 2n, 1) : U32}
  %Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), 0,
      Mc.Img.down(Hp.Fv(StripCells(m), _), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) ==
      Hp.V.fv.kid(m, c, 2n, 1) : U32}
  %Equal.sym(U32, Hp.Fv(StripCells(m), Hp.Fd(2n, m, c)), Hp.Fv(m, Hp.Fd(2n, m, c)), efv) :
    {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), 0,
      Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) ==
      Hp.V.fv.kid(m, c, 2n, 1) : U32}
  {==}

def vm.strip_fv_kid3(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.fv.kid(StripCells(m), c, 3n, 2) == Hp.V.fv.kid(m, c, 3n, 2) : U32}:
  +et = vm.strip_tg(m, c)
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
    {Hp.V.fv.kid(StripCells(m), c, 3n, 2) == Hp.V.fv.kid(m, c, 3n, 2) : U32},
    +hr =>
      +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
      +ets = Equal.trans(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), Mc.T.ref(), et, et1)
      %Equal.sym(U32, Hp.Tg(StripCells(m), c), Mc.T.ref(), ets) :
        {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
          Mc.Img.down(Hp.Fv(StripCells(m), Hp.Fd(3n, StripCells(m), c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) ==
          Hp.V.fv.kid(m, c, 3n, 2) : U32}
      %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
        {0 == Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) : U32}
      {==},
    +hn =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
        {Hp.V.fv.kid(StripCells(m), c, 3n, 2) == Hp.V.fv.kid(m, c, 3n, 2) : U32},
        +hf =>
          +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.K.free(), hf)
          +ets = Equal.trans(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), Mc.K.free(), et, et1)
          %Equal.sym(U32, Hp.Tg(StripCells(m), c), Mc.K.free(), ets) :
            {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
              Mc.Img.down(Hp.Fv(StripCells(m), Hp.Fd(3n, StripCells(m), c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) ==
              Hp.V.fv.kid(m, c, 3n, 2) : U32}
          %Equal.sym(U32, Hp.Tg(m, c), Mc.K.free(), et1) :
            {0 == Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
              Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) : U32}
          {==},
        +hnf =>
          +e3 = vm.strip_fd3_non_ref(m, c, hn, hnf)
          +efv = vm.strip_fv(m, Hp.Fd(3n, m, c))
          %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
            {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0,
              Mc.Img.down(Hp.Fv(StripCells(m), Hp.Fd(3n, StripCells(m), c)), U32.from_nat(Hs.Tbl.bind(_, 3n)))) ==
              Hp.V.fv.kid(m, c, 3n, 2) : U32}
          %Equal.sym(U32, Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c), e3) :
            {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), 0,
              Mc.Img.down(Hp.Fv(StripCells(m), _), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) ==
              Hp.V.fv.kid(m, c, 3n, 2) : U32}
          %Equal.sym(U32, Hp.Fv(StripCells(m), Hp.Fd(3n, m, c)), Hp.Fv(m, Hp.Fd(3n, m, c)), efv) :
            {Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)), 0,
              Mc.Img.down(_, U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) ==
              Hp.V.fv.kid(m, c, 3n, 2) : U32}
          {==}))

def vm.strip_v_fv_kids(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.fv.kids(StripCells(m), c) == Hp.V.fv.kids(m, c) : U32}:
  +e2 = vm.strip_fv_kid2(m, c)
  +e3 = vm.strip_fv_kid3(m, c)
  Equal.trans(U32,
    U32.max(Hp.V.fv.kid(StripCells(m), c, 2n, 1), Hp.V.fv.kid(StripCells(m), c, 3n, 2)),
    U32.max(Hp.V.fv.kid(m, c, 2n, 1), Hp.V.fv.kid(StripCells(m), c, 3n, 2)),
    U32.max(Hp.V.fv.kid(m, c, 2n, 1), Hp.V.fv.kid(m, c, 3n, 2)),
    Equal.cong(U32, U32, z => U32.max(z, Hp.V.fv.kid(StripCells(m), c, 3n, 2)),
      Hp.V.fv.kid(StripCells(m), c, 2n, 1), Hp.V.fv.kid(m, c, 2n, 1), e2),
    Equal.cong(U32, U32, z => U32.max(Hp.V.fv.kid(m, c, 2n, 1), z),
      Hp.V.fv.kid(StripCells(m), c, 3n, 2), Hp.V.fv.kid(m, c, 3n, 2), e3))

def vm.strip_v_fv_ok(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.fv.ok(StripCells(m), c) == Hp.V.fv.ok(m, c) : Bool}:
  +et = vm.strip_tg(m, c)
  +ef = vm.strip_fv(m, c)
  +e2 = vm.strip_fd2(m, c)
  +ek = vm.strip_v_fv_kids(m, c)
  %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
    {Bool.pick(Bool, U32.is_zero(_),
      U32.is_zero(Hp.Fv(StripCells(m), c)) || U32.is_eq(Hp.Fv(StripCells(m), c), Hp.V.fv.var(Hp.Fd(2n, StripCells(m), c))),
      U32.is_eq(Hp.Fv(StripCells(m), c), Hp.V.fv.kids(StripCells(m), c))) == Hp.V.fv.ok(m, c) : Bool}
  %Equal.sym(U32, Hp.Fv(StripCells(m), c), Hp.Fv(m, c), ef) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
      U32.is_zero(_) || U32.is_eq(_, Hp.V.fv.var(Hp.Fd(2n, StripCells(m), c))),
      U32.is_eq(_, Hp.V.fv.kids(StripCells(m), c))) == Hp.V.fv.ok(m, c) : Bool}
  %Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
      U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(_)),
      U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(StripCells(m), c))) == Hp.V.fv.ok(m, c) : Bool}
  %Equal.sym(U32, Hp.V.fv.kids(StripCells(m), c), Hp.V.fv.kids(m, c), ek) :
    {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
      U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fv(m, c), _)) == Hp.V.fv.ok(m, c) : Bool}
  {==}

def vm.strip_all_static(cs: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {Hp.V.all.static(cs, StripCells(m)) == Hp.V.all.static(cs, m) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ef = vm.strip_fl(m, c, Mc.F.static())
      +er = vm.strip_all_static(rest, m)
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ef) :
        {Bool.and(_, Hp.V.all.static(rest, StripCells(m))) == Hp.V.all.static(Con{c, rest}, m) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.Fl(m, c, Mc.F.static()), z),
        Hp.V.all.static(rest, StripCells(m)), Hp.V.all.static(rest, m), er)

def vm.strip_v_st_ok(+m: Cr.Cir.Cells, +c: U32) -> {Hp.V.st.ok(StripCells(m), c) == Hp.V.st.ok(m, c) : Bool}:
  +es = vm.strip_fl(m, c, Mc.F.static())
  +ep = vm.strip_ptrs(m, c)
  +ea = Equal.trans(Bool,
    Hp.V.all.static(Hp.Ptrs(StripCells(m), c), StripCells(m)),
    Hp.V.all.static(Hp.Ptrs(m, c), StripCells(m)),
    Hp.V.all.static(Hp.Ptrs(m, c), m),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.static(z, StripCells(m)), Hp.Ptrs(StripCells(m), c), Hp.Ptrs(m, c), ep),
    vm.strip_all_static(Hp.Ptrs(m, c), m))
  +et = vm.strip_tg(m, c)
  +ef = vm.strip_fv(m, c)
  %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), es) :
    {Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(StripCells(m), c), StripCells(m)) &&
      (Bool.not(U32.is_zero(Hp.Tg(StripCells(m), c))) || Bool.not(U32.is_zero(Hp.Fv(StripCells(m), c))))) == Hp.V.st.ok(m, c) : Bool}
  %Equal.sym(Bool, Hp.V.all.static(Hp.Ptrs(StripCells(m), c), StripCells(m)), Hp.V.all.static(Hp.Ptrs(m, c), m), ea) :
    {Bool.not(Hp.Fl(m, c, Mc.F.static())) || (_ &&
      (Bool.not(U32.is_zero(Hp.Tg(StripCells(m), c))) || Bool.not(U32.is_zero(Hp.Fv(StripCells(m), c))))) == Hp.V.st.ok(m, c) : Bool}
  %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
    {Bool.not(Hp.Fl(m, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, c), m) &&
      (Bool.not(U32.is_zero(_)) || Bool.not(U32.is_zero(Hp.Fv(StripCells(m), c))))) == Hp.V.st.ok(m, c) : Bool}
  %Equal.sym(U32, Hp.Fv(StripCells(m), c), Hp.Fv(m, c), ef) :
    {Bool.not(Hp.Fl(m, c, Mc.F.static())) || (Hp.V.all.static(Hp.Ptrs(m, c), m) &&
      (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(_)))) == Hp.V.st.ok(m, c) : Bool}
  {==}

def vm.strip_v_aux_chk(+m: Cr.Cir.Cells, +p: U32, +tg: U32) ->
  {Hp.V.aux.chk(StripCells(m), p, tg) == Hp.V.aux.chk(m, p, tg) : Bool}:
  +et = vm.strip_tg(m, p)
  +eb = vm.strip_fl(m, p, Mc.F.build())
  +ef = vm.strip_v_fv_ok(m, p)
  +es = vm.strip_v_st_ok(m, p)
  %Equal.sym(U32, Hp.Tg(StripCells(m), p), Hp.Tg(m, p), et) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(_, tg) && Bool.not(Hp.Fl(StripCells(m), p, Mc.F.build())) &&
      Hp.V.fv.ok(StripCells(m), p) && Hp.V.st.ok(StripCells(m), p) == Hp.V.aux.chk(m, p, tg) : Bool}
  %Equal.sym(Bool, Hp.Fl(StripCells(m), p, Mc.F.build()), Hp.Fl(m, p, Mc.F.build()), eb) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(_) &&
      Hp.V.fv.ok(StripCells(m), p) && Hp.V.st.ok(StripCells(m), p) == Hp.V.aux.chk(m, p, tg) : Bool}
  %Equal.sym(Bool, Hp.V.fv.ok(StripCells(m), p), Hp.V.fv.ok(m, p), ef) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) &&
      _ && Hp.V.st.ok(StripCells(m), p) == Hp.V.aux.chk(m, p, tg) : Bool}
  %Equal.sym(Bool, Hp.V.st.ok(StripCells(m), p), Hp.V.st.ok(m, p), es) :
    {Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) &&
      Hp.V.fv.ok(m, p) && _ == Hp.V.aux.chk(m, p, tg) : Bool}
  {==}

def vm.strip_v_cells(g: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.cells(g, StripCells(m), c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +em = vm.strip_mask(m, c)
      +e2 = vm.strip_fd2(m, c)
      +et = vm.strip_tg(m, c)
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
        {Hp.V.cells(1n+f, StripCells(m), c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>},
        +hr =>
          +emz = vm.ref_mask_zero(m, c, hr)
          +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
          %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
            {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, StripCells(m), Hp.Fd(2n, StripCells(m), c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, StripCells(m), Hp.Fd(3n, StripCells(m), c)), []))} ==
              Hp.V.cells(1n+f, m, c) : List<&2, U32>}
          %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
            {Con{c, []} == Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
          {==},
        +hn =>
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
            {Hp.V.cells(1n+f, StripCells(m), c) == Hp.V.cells(1n+f, m, c) : List<&2, U32>},
            +hf =>
              +emz = vm.free_mask_zero(m, c, hf)
              +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
              %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
                {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, StripCells(m), Hp.Fd(2n, StripCells(m), c)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(f, StripCells(m), Hp.Fd(3n, StripCells(m), c)), []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
                {Con{c, []} == Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))} : List<&2, U32>}
              {==},
            +hnf =>
              +e3 = vm.strip_fd3_non_ref(m, c, hn, hnf)
              +er2 = vm.strip_v_cells(f, m, Hp.Fd(2n, m, c))
              +er3 = vm.strip_v_cells(f, m, Hp.Fd(3n, m, c))
              %Equal.sym(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), em) :
                {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, StripCells(m), Hp.Fd(2n, StripCells(m), c)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(f, StripCells(m), Hp.Fd(3n, StripCells(m), c)), []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              %Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
                {Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, StripCells(m), _),
                  Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, StripCells(m), Hp.Fd(3n, StripCells(m), c)), []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              %Equal.sym(U32, Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c), e3) :
                {Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, StripCells(m), Hp.Fd(2n, m, c)),
                  Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, StripCells(m), _), []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              %Equal.sym(List<&2, U32>, Hp.V.cells(f, StripCells(m), Hp.Fd(2n, m, c)),
                Hp.V.cells(f, m, Hp.Fd(2n, m, c)), er2) :
                {Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), _,
                  Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f, StripCells(m), Hp.Fd(3n, m, c)), []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              %Equal.sym(List<&2, U32>, Hp.V.cells(f, StripCells(m), Hp.Fd(3n, m, c)),
                Hp.V.cells(f, m, Hp.Fd(3n, m, c)), er3) :
                {Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                  Hp.V.app(U32.and(Hp.V.mask(m, c), 2), _, []))} ==
                  Hp.V.cells(1n+f, m, c) : List<&2, U32>}
              {==}))

def vm.strip_v_rc(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.rc(g, StripCells(m), c, d) == Hp.V.rc(g, m, c, d) : Bool}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +em = vm.strip_mask(m, c)
      +et = vm.strip_tg(m, c)
      +ef = vm.strip_fv(m, c)
      +e2 = vm.strip_fd2(m, c)
      +er2 = Equal.trans(Bool,
        Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 2n))),
        Hp.V.rc(f, StripCells(m), Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
        Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
        (%Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
          {Hp.V.rc(f, StripCells(m), _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 2n))) ==
            Hp.V.rc(f, StripCells(m), Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Bool}
         %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
          {Hp.V.rc(f, StripCells(m), Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) ==
            Hp.V.rc(f, StripCells(m), Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Bool}
         {==}),
        vm.strip_v_rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))))
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
        {Hp.V.rc(1n+f, StripCells(m), c, d) == Hp.V.rc(1n+f, m, c, d) : Bool},
        +hr =>
          +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
          +ets = Equal.trans(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), Mc.T.ref(), et, et1)
          +emz = vm.ref_mask_zero(m, c, hr)
          +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
          %Equal.sym(U32, Hp.Tg(StripCells(m), c), Mc.T.ref(), ets) :
            {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(StripCells(m), c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
            {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, 0n))) &&
              Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, 0n))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
            {True{} == Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) : Bool}
          %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
            {True{} == (Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, 0n))) &&
              Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, 0n)))) : Bool}
          {==},
        +hn =>
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
            {Hp.V.rc(1n+f, StripCells(m), c, d) == Hp.V.rc(1n+f, m, c, d) : Bool},
            +hf =>
              +emz = vm.free_mask_zero(m, c, hf)
              +em0 = Equal.trans(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), 0, em, emz)
              +etf = vm.u32_eq_ok(Hp.Tg(m, c), Mc.K.free(), hf)
              +ets = Equal.trans(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), Mc.K.free(), et, etf)
              %Equal.sym(U32, Hp.Tg(StripCells(m), c), Mc.K.free(), ets) :
                {Bool.pick(Bool, U32.is_zero(_),
                  U32.is_zero(Hp.Fv(StripCells(m), c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
                  Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) ==
                  Hp.V.rc(1n+f, m, c, d) : Bool}
              %Equal.sym(U32, Hp.V.mask(StripCells(m), c), 0, em0) :
                {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, 0n))) &&
                  Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, 0n))) ==
                  Hp.V.rc(1n+f, m, c, d) : Bool}
              %Equal.sym(U32, Hp.Tg(m, c), Mc.K.free(), etf) :
                {True{} == Bool.pick(Bool, U32.is_zero(_),
                  U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                  Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))))) : Bool}
              %Equal.sym(U32, Hp.V.mask(m, c), 0, emz) :
                {True{} == (Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, 0n))) &&
                  Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, 0n)))) : Bool}
              {==},
            +hnf =>
          +e3 = vm.strip_fd3_non_ref(m, c, hn, hnf)
          +er3 = Equal.trans(Bool,
            Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 3n))),
            Hp.V.rc(f, StripCells(m), Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
            Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
            (%Equal.sym(U32, Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c), e3) :
              {Hp.V.rc(f, StripCells(m), _, Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 3n))) ==
                Hp.V.rc(f, StripCells(m), Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Bool}
             %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
              {Hp.V.rc(f, StripCells(m), Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) ==
                Hp.V.rc(f, StripCells(m), Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Bool}
             {==}),
            vm.strip_v_rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))
          %Equal.sym(Bool, Hp.V.rc(f, StripCells(m), Hp.Fd(2n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 2n))),
            Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), er2) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(StripCells(m), c)),
              U32.is_zero(Hp.Fv(StripCells(m), c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), _) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(Bool, Hp.V.rc(f, StripCells(m), Hp.Fd(3n, StripCells(m), c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(StripCells(m), c), 3n))),
            Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), er3) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(StripCells(m), c)),
              U32.is_zero(Hp.Fv(StripCells(m), c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), _)) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
            {Bool.pick(Bool, U32.is_zero(_),
              U32.is_zero(Hp.Fv(StripCells(m), c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.Fv(StripCells(m), c), Hp.Fv(m, c), ef) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
              U32.is_zero(_) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, StripCells(m), c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
              U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(_), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(StripCells(m), c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          %Equal.sym(U32, Hp.V.mask(StripCells(m), c), Hp.V.mask(m, c), em) :
            {Bool.pick(Bool, U32.is_zero(Hp.Tg(m, c)),
              U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) ==
              Hp.V.rc(1n+f, m, c, d) : Bool}
          {==}))

# Structural heap properties invariant under StripCells & register swap
def vm.strip_free_list(n: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Free.list(n, StripCells(m), c) == Hp.Free.list(n, m, c) : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +et = vm.strip_tg(m, c)
      +e1 = vm.strip_fd1(m, c)
      +er = Equal.trans(Maybe<&2, List<&2, U32>>,
        Hp.Free.list(k, StripCells(m), Hp.Fd(1n, StripCells(m), c)),
        Hp.Free.list(k, StripCells(m), Hp.Fd(1n, m, c)),
        Hp.Free.list(k, m, Hp.Fd(1n, m, c)),
        Equal.cong(U32, Maybe<&2, List<&2, U32>>, z => Hp.Free.list(k, StripCells(m), z), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c), e1),
        vm.strip_free_list(k, m, Hp.Fd(1n, m, c)))
      %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
        {Hp.V.free.step(U32.is_zero(c), U32.is_eq(_, Mc.K.free()), c, Hp.Free.list(k, StripCells(m), Hp.Fd(1n, StripCells(m), c))) ==
          Hp.Free.list(1n+k, m, c) : Maybe<&2, List<&2, U32>>}
      %Equal.sym(Maybe<&2, List<&2, U32>>, Hp.Free.list(k, StripCells(m), Hp.Fd(1n, StripCells(m), c)), Hp.Free.list(k, m, Hp.Fd(1n, m, c)), er) :
        {Hp.V.free.step(U32.is_zero(c), U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, _) == Hp.Free.list(1n+k, m, c) : Maybe<&2, List<&2, U32>>}
      {==}

def vm.strip_v_all_own(cs: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.V.all.own(cs, x, StripStateRegs(crg, st)) == Hp.V.all.own(cs, x, st) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +eo : {Hp.V.own(x, StripStateRegs(crg, st), c) == Hp.V.own(x, st, c) : Bool} =
        Equal.cong(U32, Bool, nx => U32.is_le(Hp.Cx.fi(x), c) && U32.is_lt(c, nx),
          Lg.St.next(StripStateRegs(crg, st)), Lg.St.next(st), vm.strip_st_next(crg, st))
      +er = vm.strip_v_all_own(rest, x, crg, st)
      %Equal.sym(Bool, Hp.V.own(x, StripStateRegs(crg, st), c), Hp.V.own(x, st, c), eo) :
        {Bool.and(_, Hp.V.all.own(rest, x, StripStateRegs(crg, st))) == Hp.V.all.own(Con{c, rest}, x, st) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.own(x, st, c), z),
        Hp.V.all.own(rest, x, StripStateRegs(crg, st)), Hp.V.all.own(rest, x, st), er)

def vm.strip_part_of(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Part.of(r, x, StripStateRegs(crg, st), L) == Hp.Part.of(r, x, st, L) : Bool}:
  match r:
    case None{}:
      {==}
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +eo = vm.strip_v_all_own(all, x, crg, st)
      +en = vm.strip_st_next(crg, st)
      %Equal.sym(Bool, Hp.V.all.own(all, x, StripStateRegs(crg, st)), Hp.V.all.own(all, x, st), eo) :
        {Hp.V.nodup(all) && _ &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), U32.to_nat(Hp.Cx.fi(x)))) ==
          Hp.Part.of(Some{F}, x, st, L) : Bool}
      %Equal.sym(U32, Lg.St.next(StripStateRegs(crg, st)), Lg.St.next(st), en) :
        {Hp.V.nodup(all) && Hp.V.all.own(all, x, st) &&
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(_), U32.to_nat(Hp.Cx.fi(x)))) ==
          Hp.Part.of(Some{F}, x, st, L) : Bool}
      {==}

def vm.strip_part(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Part(x, StripStateRegs(crg, st), L) == Hp.Part(x, st, L) : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +s0 = {Cr.Cir.State{rg, m, fr, nx, fi, im, pg, lm, inp, ou, on} : Cr.Cir.State}
      Equal.trans(Bool,
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), StripCells(m), fr), x, StripStateRegs(crg, s0), L),
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), m, fr), x, StripStateRegs(crg, s0), L),
        Hp.Part.of(Hp.Free.list(U32.to_nat(nx), m, fr), x, s0, L),
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, r => Hp.Part.of(r, x, StripStateRegs(crg, s0), L),
          Hp.Free.list(U32.to_nat(nx), StripCells(m), fr), Hp.Free.list(U32.to_nat(nx), m, fr),
          vm.strip_free_list(U32.to_nat(nx), m, fr)),
        vm.strip_part_of(Hp.Free.list(U32.to_nat(nx), m, fr), x, crg, s0, L))

def vm.strip_v_refs(L: List<&2, U32>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.refs(L, StripCells(m), c) == Hp.V.refs(L, m, c) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +ep = vm.strip_ptrs(m, l)
      +er = vm.strip_v_refs(rest, m, c)
      %Equal.sym(List<&2, U32>, Hp.Ptrs(StripCells(m), l), Hp.Ptrs(m, l), ep) :
        {Nat.add(Hp.V.occ(_, c), Hp.V.refs(rest, StripCells(m), c)) == Hp.V.refs(Con{l, rest}, m, c) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Hp.V.occ(Hp.Ptrs(m, l), c), z),
        Hp.V.refs(rest, StripCells(m), c), Hp.V.refs(rest, m, c), er)

def vm.strip_v_counted(+m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.counted(StripCells(m), c) == Hp.V.counted(m, c) : Bool}:
  +et = vm.strip_tg(m, c)
  +es = vm.strip_fl(m, c, Mc.F.static())
  +eb = vm.strip_fl(m, c, Mc.F.build())
  %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), et) :
    {U32.is_lt(_, 25) && Bool.not(Hp.Fl(StripCells(m), c, Mc.F.static())) && Bool.not(Hp.Fl(StripCells(m), c, Mc.F.build())) == Hp.V.counted(m, c) : Bool}
  %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), es) :
    {U32.is_lt(Hp.Tg(m, c), 25) && Bool.not(_) && Bool.not(Hp.Fl(StripCells(m), c, Mc.F.build())) == Hp.V.counted(m, c) : Bool}
  %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), eb) :
    {U32.is_lt(Hp.Tg(m, c), 25) && Bool.not(Hp.Fl(m, c, Mc.F.static())) && Bool.not(_) == Hp.V.counted(m, c) : Bool}
  {==}

def vm.strip_cnt_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>) ->
  {Hp.Cnt.go(cs, StripCells(m), L, rs) == Hp.Cnt.go(cs, m, L, rs) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ec = vm.strip_v_counted(m, c)
      +e1 = vm.strip_fd1(m, c)
      +er = vm.strip_v_refs(L, m, c)
      +ek = vm.strip_cnt_go(rest, m, L, rs)
      %Equal.sym(Bool, Hp.V.counted(StripCells(m), c), Hp.V.counted(m, c), ec) :
        {(Bool.not(_) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, StripCells(m), c)), Nat.add(Hp.V.refs(L, StripCells(m), c), Hp.Rt.count(rs, c)))) &&
          Hp.Cnt.go(rest, StripCells(m), L, rs) == Hp.Cnt.go(Con{c, rest}, m, L, rs) : Bool}
      %Equal.sym(U32, Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c), e1) :
        {(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(_), Nat.add(Hp.V.refs(L, StripCells(m), c), Hp.Rt.count(rs, c)))) &&
          Hp.Cnt.go(rest, StripCells(m), L, rs) == Hp.Cnt.go(Con{c, rest}, m, L, rs) : Bool}
      %Equal.sym(Nat, Hp.V.refs(L, StripCells(m), c), Hp.V.refs(L, m, c), er) :
        {(Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(_, Hp.Rt.count(rs, c)))) &&
          Hp.Cnt.go(rest, StripCells(m), L, rs) == Hp.Cnt.go(Con{c, rest}, m, L, rs) : Bool}
      Equal.cong(Bool, Bool,
        z => (Bool.not(Hp.V.counted(m, c)) || Nat.is_eq(U32.to_nat(Hp.Fd(1n, m, c)), Nat.add(Hp.V.refs(L, m, c), Hp.Rt.count(rs, c)))) && z,
        Hp.Cnt.go(rest, StripCells(m), L, rs), Hp.Cnt.go(rest, m, L, rs), ek)

def vm.strip_cnt(+m: Cr.Cir.Cells, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>) ->
  {Hp.Cnt(StripCells(m), L, rs) == Hp.Cnt(m, L, rs) : Bool}:
  vm.strip_cnt_go(L, m, L, rs)

def vm.strip_v_img(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.V.img(x, StripCells(m), c) == Hp.V.img(x, m, c) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && z,
    Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vm.strip_fl(m, c, Mc.F.static()))

def vm.strip_v_in(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>, +c: U32) ->
  {Hp.V.in(x, StripStateRegs(crg, st), L, c) == Hp.V.in(x, st, L, c) : Bool}:
  match st:
    case Cr.Cir.State{_, +m, _, _, _, _, _, _, _, _, _}:
      Equal.cong(Bool, Bool, z => K.Mem(L, c) || z,
        Hp.V.img(x, StripCells(m), c), Hp.V.img(x, m, c), vm.strip_v_img(x, m, c))

def vm.strip_v_all_in(ps: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.V.all.in(ps, x, StripStateRegs(crg, st), L) == Hp.V.all.in(ps, x, st, L) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +ep = vm.strip_v_in(x, crg, st, L, p)
      +er = vm.strip_v_all_in(rest, x, crg, st, L)
      %Equal.sym(Bool, Hp.V.in(x, StripStateRegs(crg, st), L, p), Hp.V.in(x, st, L, p), ep) :
        {Bool.and(_, Hp.V.all.in(rest, x, StripStateRegs(crg, st), L)) == Hp.V.all.in(Con{p, rest}, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.in(x, st, L, p), z),
        Hp.V.all.in(rest, x, StripStateRegs(crg, st), L), Hp.V.all.in(rest, x, st, L), er)

def vm.strip_clo_go(cs: List<&2, U32>, +x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Clo.go(cs, x, StripStateRegs(crg, st), L) == Hp.Clo.go(cs, x, st, L) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(StripStateRegs(crg, st)), c),
        Hp.Ptrs(StripCells(Lg.St.cells(st)), c),
        Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c),
          Lg.St.cells(StripStateRegs(crg, st)), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)),
        vm.strip_ptrs(Lg.St.cells(st), c))
      +ea = Equal.trans(Bool,
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(StripStateRegs(crg, st)), c), x, StripStateRegs(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, StripStateRegs(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L),
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, StripStateRegs(crg, st), L),
          Hp.Ptrs(Lg.St.cells(StripStateRegs(crg, st)), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vm.strip_v_all_in(Hp.Ptrs(Lg.St.cells(st), c), x, crg, st, L))
      +er = vm.strip_clo_go(rest, x, crg, st, L)
      %Equal.sym(Bool, Hp.V.all.in(Hp.Ptrs(Lg.St.cells(StripStateRegs(crg, st)), c), x, StripStateRegs(crg, st), L),
        Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), ea) :
        {Bool.and(_, Hp.Clo.go(rest, x, StripStateRegs(crg, st), L)) == Hp.Clo.go(Con{c, rest}, x, st, L) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(Hp.V.all.in(Hp.Ptrs(Lg.St.cells(st), c), x, st, L), z),
        Hp.Clo.go(rest, x, StripStateRegs(crg, st), L), Hp.Clo.go(rest, x, st, L), er)

def vm.strip_clo(+x: Hp.Cx, +crg: List<&2, U32>, +st: Cr.Cir.State, +L: List<&2, U32>) ->
  {Hp.Clo(x, StripStateRegs(crg, st), L) == Hp.Clo(x, st, L) : Bool}:
  vm.strip_clo_go(L, x, crg, st, L)

def vm.strip_frs_nodes(fs: List<&2, A.AF>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Frs.nodes(fs, StripCells(m), c) == Hp.Frs.nodes(fs, m, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +e1 = vm.strip_fd1(m, c)
      +er = Equal.trans(List<&2, U32>,
        Hp.Frs.nodes(rest, StripCells(m), Hp.Fd(1n, StripCells(m), c)),
        Hp.Frs.nodes(rest, StripCells(m), Hp.Fd(1n, m, c)),
        Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.nodes(rest, StripCells(m), z), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c), e1),
        vm.strip_frs_nodes(rest, m, Hp.Fd(1n, m, c)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Frs.nodes(rest, StripCells(m), Hp.Fd(1n, StripCells(m), c)),
        Hp.Frs.nodes(rest, m, Hp.Fd(1n, m, c)), er)

def vm.strip_chs_nodes_go(as: List<&2, A.Ag>, +m: Cr.Cir.Cells, +c: U32) ->
  {Hp.Chs.nodes.go(as, StripCells(m), c) == Hp.Chs.nodes.go(as, m, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      +e1 = vm.strip_fd1(m, c)
      +er = Equal.trans(List<&2, U32>,
        Hp.Chs.nodes.go(rest, StripCells(m), Hp.Fd(1n, StripCells(m), c)),
        Hp.Chs.nodes.go(rest, StripCells(m), Hp.Fd(1n, m, c)),
        Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.nodes.go(rest, StripCells(m), z), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c), e1),
        vm.strip_chs_nodes_go(rest, m, Hp.Fd(1n, m, c)))
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.Chs.nodes.go(rest, StripCells(m), Hp.Fd(1n, StripCells(m), c)),
        Hp.Chs.nodes.go(rest, m, Hp.Fd(1n, m, c)), er)

def vm.strip_chs_nodes(chs: List<&2, Hp.Ch>, +m: Cr.Cir.Cells) ->
  {Hp.Chs.nodes(chs, StripCells(m)) == Hp.Chs.nodes(chs, m) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +eh = vm.strip_chs_nodes_go(as, m, c)
      +er = vm.strip_chs_nodes(rest, m)
      %Equal.sym(List<&2, U32>, Hp.Chs.nodes.go(as, StripCells(m), c), Hp.Chs.nodes.go(as, m, c), eh) :
        {List.append(&2, U32, _, Hp.Chs.nodes(rest, StripCells(m))) == Hp.Chs.nodes(Con{Hp.Ch{c, as}, rest}, m) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.nodes.go(as, m, c), z),
        Hp.Chs.nodes(rest, StripCells(m)), Hp.Chs.nodes(rest, m), er)

def vm.strip_v_cells_ptrs(ps: List<&2, U32>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.V.cells.ptrs(ps, StripStateRegs(crg, st)) == Hp.V.cells.ptrs(ps, st) : List<&2, U32>}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      +eh = Equal.trans(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), StripCells(Lg.St.cells(st)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p),
        (%Equal.sym(U32, Lg.St.next(StripStateRegs(crg, st)), Lg.St.next(st), vm.strip_st_next(crg, st)) :
          {Hp.V.cells(U32.to_nat(_), Lg.St.cells(StripStateRegs(crg, st)), p) ==
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), StripCells(Lg.St.cells(st)), p) : List<&2, U32>}
         Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, p),
           Lg.St.cells(StripStateRegs(crg, st)), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st))),
        vm.strip_v_cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p))
      +er = vm.strip_v_cells_ptrs(rest, crg, st)
      %Equal.sym(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), p),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), eh) :
        {List.append(&2, U32, _, Hp.V.cells.ptrs(rest, StripStateRegs(crg, st))) == Hp.V.cells.ptrs(Con{p, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), p), z),
        Hp.V.cells.ptrs(rest, StripStateRegs(crg, st)), Hp.V.cells.ptrs(rest, st), er)

def vm.strip_rts_cells(rs: List<&2, Hp.Rt>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.Rts.cells(rs, StripStateRegs(crg, st)) == Hp.Rts.cells(rs, st) : List<&2, U32>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +eh = Equal.trans(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), StripCells(Lg.St.cells(st)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c),
        (%Equal.sym(U32, Lg.St.next(StripStateRegs(crg, st)), Lg.St.next(st), vm.strip_st_next(crg, st)) :
          {Hp.V.cells(U32.to_nat(_), Lg.St.cells(StripStateRegs(crg, st)), c) ==
            Hp.V.cells(U32.to_nat(Lg.St.next(st)), StripCells(Lg.St.cells(st)), c) : List<&2, U32>}
         Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c),
           Lg.St.cells(StripStateRegs(crg, st)), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st))),
        vm.strip_v_cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c))
      +er = vm.strip_rts_cells(rest, crg, st)
      %Equal.sym(List<&2, U32>,
        Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c),
        Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), eh) :
        {List.append(&2, U32, _, Hp.Rts.cells(rest, StripStateRegs(crg, st))) == Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), z),
        Hp.Rts.cells(rest, StripStateRegs(crg, st)), Hp.Rts.cells(rest, st), er)

def vm.strip_frs_cells(fs: List<&2, A.AF>, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32) ->
  {Hp.Frs.cells(fs, StripStateRegs(crg, st), c) == Hp.Frs.cells(fs, st, c) : List<&2, U32>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+fr, +rest}:
      +sts = StripStateRegs(crg, st)
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(StripCells(Lg.St.cells(st)), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c), Lg.St.cells(sts), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)),
        vm.strip_ptrs(Lg.St.cells(st), c))
      +ec = Equal.trans(List<&2, U32>,
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, sts),
          Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vm.strip_v_cells_ptrs(Hp.Ptrs(Lg.St.cells(st), c), crg, st))
      +e1 = Equal.trans(U32,
        Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, StripCells(Lg.St.cells(st)), c), Hp.Fd(1n, Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(1n, m, c), Lg.St.cells(sts), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)),
        vm.strip_fd1(Lg.St.cells(st), c))
      +er = Equal.trans(List<&2, U32>,
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(rest, sts, z), Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), e1),
        vm.strip_frs_cells(rest, crg, st, Hp.Fd(1n, Lg.St.cells(st), c)))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), ec) :
        {Con{c, List.append(&2, U32, _, Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)))} ==
          Hp.Frs.cells(Con{fr, rest}, st, c) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Frs.cells(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Frs.cells(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), er)

def vm.strip_chs_cells_go(as: List<&2, A.Ag>, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32) ->
  {Hp.Chs.cells.go(as, StripStateRegs(crg, st), c) == Hp.Chs.cells.go(as, st, c) : List<&2, U32>}:
  match as:
    case Nil{}:
      {==}
    case Con{+ag, +rest}:
      +sts = StripStateRegs(crg, st)
      +ep = Equal.trans(List<&2, U32>,
        Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(StripCells(Lg.St.cells(st)), c), Hp.Ptrs(Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, List<&2, U32>, m => Hp.Ptrs(m, c), Lg.St.cells(sts), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)),
        vm.strip_ptrs(Lg.St.cells(st), c))
      +ec = Equal.trans(List<&2, U32>,
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => Hp.V.cells.ptrs(z, sts),
          Hp.Ptrs(Lg.St.cells(sts), c), Hp.Ptrs(Lg.St.cells(st), c), ep),
        vm.strip_v_cells_ptrs(Hp.Ptrs(Lg.St.cells(st), c), crg, st))
      +e1 = Equal.trans(U32,
        Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, StripCells(Lg.St.cells(st)), c), Hp.Fd(1n, Lg.St.cells(st), c),
        Equal.cong(Cr.Cir.Cells, U32, m => Hp.Fd(1n, m, c), Lg.St.cells(sts), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)),
        vm.strip_fd1(Lg.St.cells(st), c))
      +er = Equal.trans(List<&2, U32>,
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(st), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)),
        Equal.cong(U32, List<&2, U32>, z => Hp.Chs.cells.go(rest, sts, z), Hp.Fd(1n, Lg.St.cells(sts), c), Hp.Fd(1n, Lg.St.cells(st), c), e1),
        vm.strip_chs_cells_go(rest, crg, st, Hp.Fd(1n, Lg.St.cells(st), c)))
      %Equal.sym(List<&2, U32>, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(sts), c), sts),
        Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), ec) :
        {Con{c, List.append(&2, U32, _, Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)))} ==
          Hp.Chs.cells.go(Con{ag, rest}, st, c) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, List.append(&2, U32, Hp.V.cells.ptrs(Hp.Ptrs(Lg.St.cells(st), c), st), z)},
        Hp.Chs.cells.go(rest, sts, Hp.Fd(1n, Lg.St.cells(sts), c)),
        Hp.Chs.cells.go(rest, st, Hp.Fd(1n, Lg.St.cells(st), c)), er)

def vm.strip_chs_cells(chs: List<&2, Hp.Ch>, +crg: List<&2, U32>, +st: Cr.Cir.State) ->
  {Hp.Chs.cells(chs, StripStateRegs(crg, st)) == Hp.Chs.cells(chs, st) : List<&2, U32>}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      +eh = vm.strip_chs_cells_go(as, crg, st, c)
      +er = vm.strip_chs_cells(rest, crg, st)
      %Equal.sym(List<&2, U32>, Hp.Chs.cells.go(as, StripStateRegs(crg, st), c), Hp.Chs.cells.go(as, st, c), eh) :
        {List.append(&2, U32, _, Hp.Chs.cells(rest, StripStateRegs(crg, st))) == Hp.Chs.cells(Con{Hp.Ch{c, as}, rest}, st) : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, Hp.Chs.cells.go(as, st, c), z),
        Hp.Chs.cells(rest, StripStateRegs(crg, st)), Hp.Chs.cells(rest, st), er)

def vm.strip_v_held(+crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32}) ->
  {Hp.V.held(StripStateRegs(crg, st), rs, fs, chs) == SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}:
  +st0 = StripStateRegs(crg, st)
  +er = vm.strip_rts_cells(rs, crg, st)
  +ef = Equal.trans(List<&2, U32>,
    Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())),
    Hp.Frs.cells(fs, st0, sp),
    Hp.Frs.cells(fs, st, sp),
    Equal.cong(U32, List<&2, U32>, z => Hp.Frs.cells(fs, st0, z), Lg.St.reg(st0, Mc.R.sp()), sp, hsp),
    vm.strip_frs_cells(fs, crg, st, sp))
  +ec = vm.strip_chs_cells(chs, crg, st)
  %Equal.sym(List<&2, U32>, Hp.Rts.cells(rs, st0), Hp.Rts.cells(rs, st), er) :
    {List.append(&2, U32, _, List.append(&2, U32, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Chs.cells(chs, st0))) ==
      SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, Hp.Frs.cells(fs, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.Frs.cells(fs, st, sp), ef) :
    {List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, _, Hp.Chs.cells(chs, st0))) ==
      SS.V.held(st, rs, sp, fs, chs) : List<&2, U32>}
  Equal.cong(List<&2, U32>, List<&2, U32>,
    z => List.append(&2, U32, Hp.Rts.cells(rs, st), List.append(&2, U32, Hp.Frs.cells(fs, st, sp), z)),
    Hp.Chs.cells(chs, st0), Hp.Chs.cells(chs, st), ec)

def vm.strip_cov_go(cs: List<&2, U32>, +m: Cr.Cir.Cells, +hs: List<&2, U32>) ->
  {Hp.Cov.go(cs, StripCells(m), hs) == Hp.Cov.go(cs, m, hs) : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +eb = vm.strip_fl(m, c, Mc.F.build())
      +es = vm.strip_fl(m, c, Mc.F.static())
      +ek = vm.strip_v_st_ok(m, c)
      +er = vm.strip_cov_go(rest, m, hs)
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), eb) :
        {Bool.not(_) && (Hp.Fl(StripCells(m), c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(StripCells(m), c) &&
          Hp.Cov.go(rest, StripCells(m), hs) == Hp.Cov.go(Con{c, rest}, m, hs) : Bool}
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), es) :
        {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (_ || K.Mem(hs, c)) && Hp.V.st.ok(StripCells(m), c) &&
          Hp.Cov.go(rest, StripCells(m), hs) == Hp.Cov.go(Con{c, rest}, m, hs) : Bool}
      %Equal.sym(Bool, Hp.V.st.ok(StripCells(m), c), Hp.V.st.ok(m, c), ek) :
        {Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && _ &&
          Hp.Cov.go(rest, StripCells(m), hs) == Hp.Cov.go(Con{c, rest}, m, hs) : Bool}
      Equal.cong(Bool, Bool,
        z => Bool.not(Hp.Fl(m, c, Mc.F.build())) && (Hp.Fl(m, c, Mc.F.static()) || K.Mem(hs, c)) && Hp.V.st.ok(m, c) && z,
        Hp.Cov.go(rest, StripCells(m), hs), Hp.Cov.go(rest, m, hs), er)

def vm.strip_v_stat(L: List<&2, U32>, +m: Cr.Cir.Cells) ->
  {Hp.V.stat(L, StripCells(m)) == Hp.V.stat(L, m) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +es = vm.strip_fl(m, c, Mc.F.static())
      +er = vm.strip_v_stat(rest, m)
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), es) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), Hp.V.stat(rest, StripCells(m))) == Hp.V.stat(Con{c, rest}, m) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        Hp.V.stat(rest, StripCells(m)), Hp.V.stat(rest, m), er)

def vm.strip_cov(+x: Hp.Cx, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State, +L: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32}) ->
  {Hp.Cov(x, StripStateRegs(crg, st), L, rs, fs, chs) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}:
  +st0 = StripStateRegs(crg, st)
  +m = Lg.St.cells(st)
  +eh = vm.strip_v_held(crg, sp, st, rs, fs, chs, hsp)
  +hs0 = Hp.V.held(st0, rs, fs, chs)
  +hs = SS.V.held(st, rs, sp, fs, chs)
  +ec0 = Equal.cong(Cr.Cir.Cells, Bool, m0 => Hp.Cov.go(L, m0, hs0), Lg.St.cells(st0), StripCells(m), vm.strip_st_cells(crg, st))
  +ec = Equal.trans(Bool, Hp.Cov.go(L, Lg.St.cells(st0), hs0), Hp.Cov.go(L, StripCells(m), hs0), Hp.Cov.go(L, m, hs), ec0,
    Equal.trans(Bool, Hp.Cov.go(L, StripCells(m), hs0), Hp.Cov.go(L, StripCells(m), hs), Hp.Cov.go(L, m, hs),
      Equal.cong(List<&2, U32>, Bool, z => Hp.Cov.go(L, StripCells(m), z), hs0, hs, eh),
      vm.strip_cov_go(L, m, hs)))
  +ea = Equal.trans(Bool, Hp.V.all.in(hs0, x, st0, L), Hp.V.all.in(hs, x, st0, L), Hp.V.all.in(hs, x, st, L),
    Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st0, L), hs0, hs, eh),
    vm.strip_v_all_in(hs, x, crg, st, L))
  +es0 = Equal.cong(Cr.Cir.Cells, Nat, m0 => Hp.V.stat(L, m0), Lg.St.cells(st0), StripCells(m), vm.strip_st_cells(crg, st))
  +es = Equal.cong(Nat, Bool, z => Nat.is_le(z, 6144n), Hp.V.stat(L, Lg.St.cells(st0)), Hp.V.stat(L, m),
    Equal.trans(Nat, Hp.V.stat(L, Lg.St.cells(st0)), Hp.V.stat(L, StripCells(m)), Hp.V.stat(L, m), es0, vm.strip_v_stat(L, m)))
  %Equal.sym(Bool, Hp.Cov.go(L, Lg.St.cells(st0), hs0), Hp.Cov.go(L, m, hs), ec) :
    {_ && Hp.V.all.in(hs0, x, st0, L) && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Bool, Hp.V.all.in(hs0, x, st0, L), Hp.V.all.in(hs, x, st, L), ea) :
    {Hp.Cov.go(L, m, hs) && _ && Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n) == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  %Equal.sym(Bool, Nat.is_le(Hp.V.stat(L, Lg.St.cells(st0)), 6144n), Nat.is_le(Hp.V.stat(L, m), 6144n), es) :
    {Hp.Cov.go(L, m, hs) && Hp.V.all.in(hs, x, st, L) && _ == SS.Cov(x, st, L, rs, sp, fs, chs) : Bool}
  {==}

def vm.strip_stat_go(n: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {R.Stat.go(n, StripCells(m), c) == R.Stat.go(n, m, c) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +ef = vm.strip_fl(m, c, Mc.F.static())
      +er = vm.strip_stat_go(k, m, U32.inc(c))
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), ef) :
        {Nat.add(Bool.pick(Nat, _, 1n, 0n), R.Stat.go(k, StripCells(m), U32.inc(c))) == R.Stat.go(1n+k, m, c) : Nat}
      Equal.cong(Nat, Nat, z => Nat.add(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n), z),
        R.Stat.go(k, StripCells(m), U32.inc(c)), R.Stat.go(k, m, U32.inc(c)), er)

def vm.strip_stat(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {R.Stat(StripStateRegs(crg, st)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +m, _, +nx, +fi, _, _, _, _, _, _}:
      vm.strip_stat_go(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), m, fi)

def vm.strip_live(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {Hp.V.Live(StripStateRegs(crg, st)) == Hp.V.Live(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, +m, +fr, +nx, +fi, _, _, _, _, _, _}:
      Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>,
        r => Hp.V.live.go(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), fi, Hp.V.free.or(r)),
        Hp.Free.list(U32.to_nat(nx), StripCells(m), fr), Hp.Free.list(U32.to_nat(nx), m, fr),
        vm.strip_free_list(U32.to_nat(nx), m, fr))

# =============================================================================
# Section 2: Bidirectional CgH <-> Hp.H and CgMInv <-> R.MInv Bridge
# =============================================================================

# moved to sem_spec (SS.FuncOk names them); these aliases unfold to them
def MetaPrimOk.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, t: Bk.Term) -> Bool:
  SS.MetaPrimOk.entry(x, meta, t)

def MetaPrimOk.go(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie) -> Bool:
  SS.MetaPrimOk.go(ts, x, meta)

def MetaPrimOkB(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Bool:
  SS.MetaPrimOkB(x, meta)

def MetaPrimOk(+x: Hp.Cx, +meta: Mc.Img.Trie) -> Data:
  SS.MetaPrimOk(x, meta)

def RefMetaOk.entry(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, t: Bk.Term) -> Bool:
  SS.RefMetaOk.entry(x, meta, m, c, t)

def RefMetaOk.go(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: Nat) -> Bool:
  SS.RefMetaOk.go(ts, x, meta, m, i)

def TblF3Low(n: Nat, +at: U32, +m: Cr.Cir.Cells) -> Bool:
  SS.TblF3Low(n, at, m)

def RefMetaOkB(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Bool:
  SS.RefMetaOkB(x, meta, m)

def RefMetaOk(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells) -> Data:
  SS.RefMetaOk(x, meta, m)

# U32 round-trip: U32.inc(U32.from_nat(U32.to_nat(U32.sub(c, 1)))) == c
def vm.word_sub0(k: Nat, w: Word(k)) -> {Word.adc(k, w, Word.zero(k), True{}, True{}) == w : Word(k)}:
  match k:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.adc(p, r, Word.zero(p), True{}, True{}), r, vm.word_sub0(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, r, Word.zero(p), True{}, True{}), r, vm.word_sub0(p, r))

def vm.word_dec_inc(k: Nat, w: Word(k)) ->
  {Word.inc(k, Word.adc(k, w, Word.zero(k), True{}, False{})) == w : Word(k)}:
  match k:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
            Word.inc(p, Word.adc(p, r, Word.zero(p), True{}, False{})), r, vm.word_dec_inc(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
            Word.adc(p, r, Word.zero(p), True{}, True{}), r, vm.word_sub0(p, r))

def vm.u32_dec_inc(+x: U32) -> {U32.inc(U32.sub(x, 1)) == x : U32}:
  match x:
    case U32{+w}:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}},
            Word.inc(31n, Word.adc(31n, r, Word.zero(31n), True{}, False{})), r, vm.word_dec_inc(31n, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}},
            Word.adc(31n, r, Word.zero(31n), True{}, True{}), r, vm.word_sub0(31n, r))

def vm.word_from_nat(+k: Nat, n: Nat) -> Word(k):
  match n:
    case 0n:
      Word.zero(k)
    case 1n+p:
      Word.inc(k, vm.word_from_nat(k, p))

def vm.word_from_nat_double(+k: Nat, n: Nat) ->
  {vm.word_from_nat(1n+k, Nat.double(n)) == WCon{False{}, vm.word_from_nat(k, n)} : Word(1n+k)}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Word(1n+k), Word(1n+k), z => Word.inc(1n+k, Word.inc(1n+k, z)),
        vm.word_from_nat(1n+k, Nat.double(p)), WCon{False{}, vm.word_from_nat(k, p)},
        vm.word_from_nat_double(k, p))

def vm.word_from_to(k: Nat, w: Word(k)) -> {vm.word_from_nat(k, Word.to_nat(k, w)) == w : Word(k)}:
  match k:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{False{}, +r}:
          Equal.trans(Word(1n+p),
            vm.word_from_nat(1n+p, Nat.double(Word.to_nat(p, r))),
            WCon{False{}, vm.word_from_nat(p, Word.to_nat(p, r))},
            WCon{False{}, r},
            vm.word_from_nat_double(p, Word.to_nat(p, r)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z},
              vm.word_from_nat(p, Word.to_nat(p, r)), r, vm.word_from_to(p, r)))
        case WCon{True{}, +r}:
          Equal.trans(Word(1n+p),
            Word.inc(1n+p, vm.word_from_nat(1n+p, Nat.double(Word.to_nat(p, r)))),
            WCon{True{}, vm.word_from_nat(p, Word.to_nat(p, r))},
            WCon{True{}, r},
            Equal.cong(Word(1n+p), Word(1n+p), z => Word.inc(1n+p, z),
              vm.word_from_nat(1n+p, Nat.double(Word.to_nat(p, r))),
              WCon{False{}, vm.word_from_nat(p, Word.to_nat(p, r))},
              vm.word_from_nat_double(p, Word.to_nat(p, r))),
            Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z},
              vm.word_from_nat(p, Word.to_nat(p, r)), r, vm.word_from_to(p, r)))

def vm.u32_from_nat_eq(n: Nat) -> {U32.from_nat(n) == U32{vm.word_from_nat(32n, n)} : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, U32.inc, U32.from_nat(p), U32{vm.word_from_nat(32n, p)}, vm.u32_from_nat_eq(p))

def vm.u32_from_to(+a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+w}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, w)), U32{vm.word_from_nat(32n, Word.to_nat(32n, w))}, U32{w},
        vm.u32_from_nat_eq(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, z => U32{z}, vm.word_from_nat(32n, Word.to_nat(32n, w)), w, vm.word_from_to(32n, w)))

def vm.u32_inc_from_sub1(+c: U32) -> {U32.inc(U32.from_nat(U32.to_nat(U32.sub(c, 1)))) == c : U32}:
  Equal.trans(U32, U32.inc(U32.from_nat(U32.to_nat(U32.sub(c, 1)))), U32.inc(U32.sub(c, 1)), c,
    Equal.cong(U32, U32, U32.inc, U32.from_nat(U32.to_nat(U32.sub(c, 1))), U32.sub(c, 1), vm.u32_from_to(U32.sub(c, 1))),
    vm.u32_dec_inc(c))

def vm.nat_add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), vm.nat_add_succ_r(p, b))

def vm.meta_prim_go_at(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, i: Nat, +k: List<&2, Word(8n)>,
  +hgo: {MetaPrimOk.go(ts, x, meta) == True{} : Bool},
  +hat: {List.get(&2, Bk.Term, ts, i) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_zero(U32.and(Mc.Img.trie.find(meta, k), 255)) ||
    U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255),
      Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k)) == True{} : Bool}:
  match ts i:
    case Nil{} _:
      K.bool.ff({U32.is_zero(U32.and(Mc.Img.trie.find(meta, k), 255)) ||
        U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255),
          Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k)) == True{} : Bool},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{Bk.Term.Ref{k}}, hat))
    case Con{+t, +rest} 0n:
      +he = vm.and_l(MetaPrimOk.entry(x, meta, t), MetaPrimOk.go(rest, x, meta), hgo)
      +et = Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, mb => Maybe.default(&2, Bk.Term, mb, t), Some{t}, Some{Bk.Term.Ref{k}}, hat)
      %et : {MetaPrimOk.entry(x, meta, _) == True{} : Bool}
      he
    case Con{+t, +rest} 1n+ip:
      vm.meta_prim_go_at(rest, x, meta, ip, k, vm.and_r(MetaPrimOk.entry(x, meta, t), MetaPrimOk.go(rest, x, meta), hgo), hat)

def vm.meta_prim_at(+x: Hp.Cx, +meta: Mc.Img.Trie, +c: U32, +k: List<&2, Word(8n)>,
  +mp: MetaPrimOk(x, meta),
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {U32.is_zero(U32.and(Mc.Img.trie.find(meta, k), 255)) ||
    U32.is_eq(U32.and(Mc.Img.trie.find(meta, k), 255),
      Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k)) == True{} : Bool}:
  vm.meta_prim_go_at(Hp.Cx.img(x), x, meta, U32.to_nat(U32.sub(c, 1)), k, mp, hat)

def vm.ref_meta_go_at(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  i: Nat, +start: Nat, +k: List<&2, Word(8n)>,
  +hgo: {RefMetaOk.go(ts, x, meta, m, start) == True{} : Bool},
  +hat: {List.get(&2, Bk.Term, ts, i) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hcond: {Bool.not(U32.is_zero(U32.inc(U32.from_nat(Nat.add(i, start))))) &&
    U32.is_le(U32.inc(U32.from_nat(Nat.add(i, start))), Hp.Cx.im(x)) &&
    U32.is_eq(Hp.Tg(m, U32.inc(U32.from_nat(Nat.add(i, start)))), Mc.T.ref()) == True{} : Bool}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, m, U32.inc(U32.from_nat(Nat.add(i, start)))), k) == True{} : Bool}:
  match ts i:
    case Nil{} _:
      K.bool.ff({SS.V.ref.meta(meta, Hp.Fd(3n, m, U32.inc(U32.from_nat(Nat.add(i, start)))), k) == True{} : Bool},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{Bk.Term.Ref{k}}, hat))
    case Con{+t, +rest} 0n:
      +c = U32.inc(U32.from_nat(start))
      +he = vm.and_l(RefMetaOk.entry(x, meta, m, c, t), RefMetaOk.go(rest, x, meta, m, 1n+start), hgo)
      +et = Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, mb => Maybe.default(&2, Bk.Term, mb, t), Some{t}, Some{Bk.Term.Ref{k}}, hat)
      +he2 : {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
        ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
         (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k))) == True{} : Bool} =
        (%et : {RefMetaOk.entry(x, meta, m, c, _) == True{} : Bool}; he)
      +h12 = vm.and_l(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), hcond)
      +hr0 = vm.and_r(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), hcond)
      +hbody : {(U32.is_le(c, 282) || U32.is_le(308, c)) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k)) == True{} : Bool} =
        (%h12 : {Bool.not(_) || ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k))) == True{} : Bool}; he2)
      +hmeta = vm.and_r(U32.is_le(c, 282) || U32.is_le(308, c),
        Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k), hbody)
      %hr0 : {Bool.not(_) || SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}
      hmeta
    case Con{+t, +rest} 1n++ip:
      +ea = vm.nat_add_succ_r(ip, start)
      +hc2 : {Bool.not(U32.is_zero(U32.inc(U32.from_nat(Nat.add(ip, 1n+start))))) &&
        U32.is_le(U32.inc(U32.from_nat(Nat.add(ip, 1n+start))), Hp.Cx.im(x)) &&
        U32.is_eq(Hp.Tg(m, U32.inc(U32.from_nat(Nat.add(ip, 1n+start)))), Mc.T.ref()) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(ip, 1n+start), 1n+Nat.add(ip, start), ea) :
          {Bool.not(U32.is_zero(U32.inc(U32.from_nat(_)))) && U32.is_le(U32.inc(U32.from_nat(_)), Hp.Cx.im(x)) &&
            U32.is_eq(Hp.Tg(m, U32.inc(U32.from_nat(_))), Mc.T.ref()) == True{} : Bool}; hcond)
      %ea : {SS.V.ref.meta(meta, Hp.Fd(3n, m, U32.inc(U32.from_nat(_))), k) == True{} : Bool}
      vm.ref_meta_go_at(rest, x, meta, m, ip, 1n+start, k,
        vm.and_r(RefMetaOk.entry(x, meta, m, U32.inc(U32.from_nat(start)), t), RefMetaOk.go(rest, x, meta, m, 1n+start), hgo),
        hat, hc2)

def vm.nat_add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, vm.nat_add_zero_r(p))

def vm.ref_meta_at(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +rm: RefMetaOk(x, meta, m),
  +hnz: {Bool.not(U32.is_zero(c)) == True{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool},
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>}) ->
  {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool}:
  +idx = U32.to_nat(U32.sub(c, 1))
  +ec : {U32.inc(U32.from_nat(Nat.add(idx, 0n))) == c : U32} =
    Equal.trans(U32, U32.inc(U32.from_nat(Nat.add(idx, 0n))), U32.inc(U32.from_nat(idx)), c,
      Equal.cong(Nat, U32, z => U32.inc(U32.from_nat(z)), Nat.add(idx, 0n), idx, vm.nat_add_zero_r(idx)),
      vm.u32_inc_from_sub1(c))
  +hc : {Bool.not(U32.is_zero(U32.inc(U32.from_nat(Nat.add(idx, 0n))))) &&
    U32.is_le(U32.inc(U32.from_nat(Nat.add(idx, 0n))), Hp.Cx.im(x)) &&
    U32.is_eq(Hp.Tg(m, U32.inc(U32.from_nat(Nat.add(idx, 0n)))), Mc.T.ref()) == True{} : Bool} =
    %Equal.sym(U32, U32.inc(U32.from_nat(Nat.add(idx, 0n))), c, ec) :
      {Bool.not(U32.is_zero(_)) && U32.is_le(_, Hp.Cx.im(x)) && U32.is_eq(Hp.Tg(m, _), Mc.T.ref()) == True{} : Bool}
    vm.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
      vm.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle), hr)
  %ec : {SS.V.ref.meta(meta, Hp.Fd(3n, m, _), k) == True{} : Bool}
  vm.ref_meta_go_at(Hp.Cx.img(x), x, meta, m, idx, 0n, k,
    vm.and_r(U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m), RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm), hat, hc)

# V.ref.meta -> Hp.V.ref.prim on U32.and(n3, 255)
def vm.ref_meta_to_prim(+x: Hp.Cx, +meta: Mc.Img.Trie, +c: U32, +n3: U32, +k: List<&2, Word(8n)>,
  +mp: MetaPrimOk(x, meta),
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hm: {SS.V.ref.meta(meta, n3, k) == True{} : Bool}) ->
  {Hp.V.ref.prim(x, U32.and(n3, 255), k) == True{} : Bool}:
  +p = U32.and(U32.and(n3, 255), 255)
  +ep = vm.u32_and_idemp(n3, 255)
  +pr = Mc.Img.trie.find(Mc.Img.prims(Hp.Cx.ds(x), Mc.Img.refs(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), Mc.Img.Trie.none{})), k)
  +hlow : {U32.is_zero(p) || U32.is_eq(p, pr) == True{} : Bool} =
    %Equal.sym(U32, p, U32.and(n3, 255), ep) : {U32.is_zero(_) || U32.is_eq(_, pr) == True{} : Bool}
    K.bool.case(U32.is_zero(n3),
      {U32.is_zero(U32.and(n3, 255)) || U32.is_eq(U32.and(n3, 255), pr) == True{} : Bool},
      +hz =>
        +ez = K.u32.is_zero_t(n3, hz)
        %Equal.sym(U32, n3, 0, ez) : {U32.is_zero(U32.and(_, 255)) || U32.is_eq(U32.and(_, 255), pr) == True{} : Bool}
        {==},
      +hnz =>
        +heq = {(%hnz : {Bool.or(_, U32.is_eq(n3, Mc.Img.trie.find(meta, k))) == True{} : Bool}; hm) :
          {U32.is_eq(n3, Mc.Img.trie.find(meta, k)) == True{} : Bool}}
        +en = vm.u32_eq_ok(n3, Mc.Img.trie.find(meta, k), heq)
        %Equal.sym(U32, n3, Mc.Img.trie.find(meta, k), en) :
          {U32.is_zero(U32.and(_, 255)) || U32.is_eq(U32.and(_, 255), pr) == True{} : Bool}
        vm.meta_prim_at(x, meta, c, k, mp, hat))
  hlow

def vm.is_ref_mb(mb: Maybe<&2, Bk.Term>) -> Bool:
  match mb:
    case Some{Bk.Term.Ref{_}}:
      True{}
    case _:
      False{}

def vm.mk1_not_ref(k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>,
  hk: @a:Bk.Term -> {vm.is_ref_mb(Some{k(a)}) == False{} : Bool}) ->
  {vm.is_ref_mb(Hp.V.mk1(k, r)) == False{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{a}:
      hk(a)

def vm.mk2_not_ref(k: Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>,
  hk: @a:Bk.Term -> @b:Bk.Term -> {vm.is_ref_mb(Some{k(a, b)}) == False{} : Bool}) ->
  {vm.is_ref_mb(Hp.V.mk2(k, r, s)) == False{} : Bool}:
  match r s:
    case Some{a} Some{b}:
      hk(a, b)
    case None{} _:
      {==}
    case Some{_} None{}:
      {==}

def vm.bind_not_ref(r: Maybe<&2, Bk.Term>, k: Bk.Term -> Maybe<&2, Bk.Term>,
  hk: @a:Bk.Term -> {vm.is_ref_mb(k(a)) == False{} : Bool}) ->
  {vm.is_ref_mb(Hp.V.bind(r, k)) == False{} : Bool}:
  match r:
    case None{}:
      {==}
    case Some{a}:
      hk(a)

def vm.enu_not_ref(b: Bool, r: Maybe<&2, Bk.Term>) -> {vm.is_ref_mb(Hp.V.enu(b, r)) == False{} : Bool}:
  match b r:
    case True{} Some{Bk.Term.Enu{_}}:
      {==}
    case True{} Some{Bk.Term.Var{_}}:
      {==}
    case True{} Some{Bk.Term.Ref{_}}:
      {==}
    case True{} Some{Bk.Term.Ann{_, _}}:
      {==}
    case True{} Some{Bk.Term.Let{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Typ{_}}:
      {==}
    case True{} Some{Bk.Term.Min{_, _}}:
      {==}
    case True{} Some{Bk.Term.All{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Lam{_, _}}:
      {==}
    case True{} Some{Bk.Term.App{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Prj{_}}:
      {==}
    case True{} Some{Bk.Term.Lab{_}}:
      {==}
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Efq{}}:
      {==}
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      {==}
    case True{} Some{Bk.Term.Rfl{}}:
      {==}
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      {==}
    case True{} None{}:
      {==}
    case False{} _:
      {==}

def vm.lab_not_ref(n: Maybe<&2, List<&2, Word(8n)>>) -> {vm.is_ref_mb(Hp.V.lab(n)) == False{} : Bool}:
  match n:
    case Some{_}:
      {==}
    case None{}:
      {==}

def vm.mat_not_ref(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>) ->
  {vm.is_ref_mb(Hp.V.mat(n, r, s)) == False{} : Bool}:
  match n r s:
    case Some{_} Some{_} Some{_}:
      {==}
    case None{} _ _:
      {==}
    case Some{_} None{} _:
      {==}
    case Some{_} Some{_} None{}:
      {==}

def vm.word_not_ref(n: Nat, +v: U32) -> {vm.is_ref_mb(Some{Hp.V.word(n, v)}) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def vm.nat_not_ref(n: Nat) -> {vm.is_ref_mb(Some{Hp.V.nat(n)}) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def vm.aux_not_ref(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  hk: @a:Bk.Term -> @b:Bk.Term -> {vm.is_ref_mb(k(a, b)) == False{} : Bool}) ->
  {vm.is_ref_mb(Hp.V.aux(m, p, tg, r1, r2, k)) == False{} : Bool}:
  match r1 r2:
    case Some{a} Some{b}:
      K.bool.case(Hp.V.aux.chk(m, p, tg),
        {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, Hp.V.aux.chk(m, p, tg), k(a, b), None{})) == False{} : Bool},
        +ht => (%Equal.sym(Bool, Hp.V.aux.chk(m, p, tg), True{}, ht) : {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{})) == False{} : Bool}; hk(a, b)),
        +hf => (%Equal.sym(Bool, Hp.V.aux.chk(m, p, tg), False{}, hf) : {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{})) == False{} : Bool}; {==}))
    case None{} _:
      {==}
    case Some{_} None{}:
      {==}

# If tag != 1n and r3p preserves non-Ref, V.build never returns Some{Ref{_}}
def vm.v_build_not_ref(tag: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hr3p: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    (@a:Bk.Term -> @b:Bk.Term -> {vm.is_ref_mb(k(a, b)) == False{} : Bool}) ->
    {vm.is_ref_mb(r3p(tg, d1, d2, k)) == False{} : Bool},
  +hne: {Nat.is_eq(tag, 1n) == False{} : Bool}) ->
  {vm.is_ref_mb(Hp.V.build(tag, x, m, c, d, q, r2, r3, r3p)) == False{} : Bool}:
  match tag:
    case 0n:
      {==}
    case 1n:
      K.bool.tf({vm.is_ref_mb(Hp.V.build(1n, x, m, c, d, q, r2, r3, r3p)) == False{} : Bool}, hne)
    case 2n:
      vm.mk2_not_ref(a => b => Bk.Term.Ann{a, b}, r2(d), r3(d), _ => _ => {==})
    case 3n:
      vm.mk2_not_ref(a => b => Bk.Term.Let{q, a, b}, r2(d), r3(1n+d), _ => _ => {==})
    case 4n:
      vm.mk1_not_ref(a => Bk.Term.Typ{a}, r2(d), _ => {==})
    case 5n:
      vm.mk2_not_ref(a => b => Bk.Term.Min{a, b}, r2(d), r3(d), _ => _ => {==})
    case 6n:
      vm.mk2_not_ref(a => b => Bk.Term.All{q, a, b}, r2(d), r3(1n+d), _ => _ => {==})
    case 7n:
      vm.mk1_not_ref(a => Bk.Term.Lam{q, a}, r2(1n+d), _ => {==})
    case 8n:
      vm.mk2_not_ref(a => b => Bk.Term.App{q, a, b}, r2(d), r3(d), _ => _ => {==})
    case 9n:
      vm.mk2_not_ref(a => b => Bk.Term.Sig{q, a, b}, r2(d), r3(1n+d), _ => _ => {==})
    case 10n:
      vm.mk2_not_ref(a => b => Bk.Term.Tup{q, a, b}, r2(d), r3(d), _ => _ => {==})
    case 11n:
      vm.mk1_not_ref(a => Bk.Term.Prj{a}, r2(d), _ => {==})
    case 12n:
      vm.enu_not_ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c))
    case 13n:
      vm.lab_not_ref(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)))
    case 14n:
      hr3p(Mc.T.pair(), d, d, h => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}),
        h => ml => vm.mat_not_ref(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{h}, Some{ml}))
    case 15n:
      {==}
    case 16n:
      vm.bind_not_ref(r2(d), a => r3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => hr3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}, _ => _ => {==}))
    case 17n:
      {==}
    case 18n:
      vm.bind_not_ref(r2(d), e => r3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => hr3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}, _ => _ => {==}))
    case 19n:
      K.bool.case(Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
        {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
          Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{})) == False{} : Bool},
        +ht => (%Equal.sym(Bool, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), True{}, ht) :
          {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{})) == False{} : Bool}
          vm.word_not_ref(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))),
        +hf => (%Equal.sym(Bool, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)), False{}, hf) :
          {vm.is_ref_mb(Bool.pick(Maybe<&2, Bk.Term>, _, Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{})) == False{} : Bool}; {==}))
    case 20n:
      {==}
    case 21n:
      vm.nat_not_ref(U32.to_nat(Hp.Fd(2n, m, c)))
    case 22n:
      vm.mk2_not_ref(h => tl => Hp.V.con(h, tl), r2(d), r3(d), _ => _ => {==})
    case 23n+_:
      {==}

def vm.leaf_ok_non_ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +z: Bool, +n: U32, +n3: U32, +n3s: U32, +d: Nat,
  t: Bk.Term, +hnr: {vm.is_ref_mb(Some{t}) == False{} : Bool}) ->
  {Hp.V.leaf.ok(x, z, n, n3s, d, t) == SS.V.leaf.ok(x, meta, z, n, n3, d, t) : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      K.bool.tf({Hp.V.leaf.ok(x, z, n, n3s, d, Bk.Term.Ref{k}) == SS.V.leaf.ok(x, meta, z, n, n3, d, Bk.Term.Ref{k}) : Bool}, hnr)
    case Bk.Term.Var{_}:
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

def vm.double_ne1(n: Nat) -> {Nat.is_eq(Nat.double(n), 1n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def vm.double_zero(n: Nat, +h: {Nat.is_eq(Nat.double(n), 0n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.ff({1n+p == 0n : Nat}, h)

def vm.word_to_nat_zero(n: Nat, w: Word(n), +h: {Word.to_nat(n, w) == 0n : Nat}) -> {w == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n++p:
      match w:
        case WCon{False{}, +t}:
          +et = vm.double_zero(Word.to_nat(p, t),
            (%Equal.sym(Nat, Nat.double(Word.to_nat(p, t)), 0n, h) : {Nat.is_eq(_, 0n) == True{} : Bool}; {==}))
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, t, K.word.zero(p), vm.word_to_nat_zero(p, t, et))
        case WCon{True{}, +t}:
          K.bool.ff({WCon{True{}, t} == WCon{False{}, K.word.zero(p)} : Word(1n+p)},
            Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+Nat.double(Word.to_nat(p, t)), 0n, h))

def vm.u32_to_nat_ne1(u: U32, +hne: {U32.is_eq(u, 1) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(u), 1n) == False{} : Bool}:
  match u:
    case U32{WCon{False{}, +t}}:
      vm.double_ne1(Word.to_nat(31n, t))
    case U32{WCon{True{}, +t}}:
      K.bool.case(Nat.is_eq(Nat.double(Word.to_nat(31n, t)), 0n),
        {Nat.is_eq(Nat.double(Word.to_nat(31n, t)), 0n) == False{} : Bool},
        +hz =>
          +ez = vm.word_to_nat_zero(31n, t, vm.double_zero(Word.to_nat(31n, t), hz))
          +eu = Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, t, K.word.zero(31n), ez)
          K.bool.tf({Nat.is_eq(Nat.double(Word.to_nat(31n, t)), 0n) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(U32{WCon{True{}, t}}, 1), False{},
            Equal.sym(Bool, U32.is_eq(U32{WCon{True{}, t}}, 1), True{}, vm.u32_eq_of(U32{WCon{True{}, t}}, 1, eu)), hne)),
        +hf => hf)

def vm.v_chk_non_ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hnr: {vm.is_ref_mb(Some{t}) == False{} : Bool}) ->
  {Hp.V.chk(x, StripCells(m), c, d, t) == SS.V.chk(x, meta, m, c, d, t) : Bool}:
  +ms = StripCells(m)
  +eb = vm.strip_fl(m, c, Mc.F.build())
  +ed = vm.strip_fl(m, c, Mc.F.data())
  +ev = vm.strip_fl(m, c, Mc.F.value())
  +et = vm.strip_tg(m, c)
  +eq = vm.strip_qn(m, c)
  +ef = vm.strip_fv(m, c)
  +e2 = vm.strip_fd2(m, c)
  +el = Equal.trans(Bool,
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, ms, c), d, t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    (%Equal.sym(U32, Hp.Fv(ms, c), Hp.Fv(m, c), ef) :
      {Hp.V.leaf.ok(x, U32.is_zero(_), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) ==
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, ms, c), d, t) : Bool}
     Equal.cong(U32, Bool, z => Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), z, Hp.Fd(3n, ms, c), d, t), Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c), e2)),
    vm.leaf_ok_non_ref(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), Hp.Fd(3n, ms, c), d, t, hnr))
  +efv = vm.strip_v_fv_ok(m, c)
  +est = vm.strip_v_st_ok(m, c)
  %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), eb) :
    {Bool.not(_) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.data()), Hp.Fl(m, c, Mc.F.data()), ed) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(_, El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.value()), Hp.Fl(m, c, Mc.F.value()), ev) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || _) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(U32, Hp.Tg(ms, c), Hp.Tg(m, c), et) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(U32, Hp.Qn(ms, c), Hp.Qn(m, c), eq) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(_, t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), el) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      _ && Hp.V.fv.ok(ms, c) && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.fv.ok(ms, c), Hp.V.fv.ok(m, c), efv) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
      _ && Hp.V.st.ok(ms, c) == SS.V.chk(x, meta, m, c, d, t) : Bool}
  %Equal.sym(Bool, Hp.V.st.ok(ms, c), Hp.V.st.ok(m, c), est) :
    {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
      Hp.V.fv.ok(m, c) && _ == SS.V.chk(x, meta, m, c, d, t) : Bool}
  {==}

def vm.v_chk_ref_to_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +k: List<&2, Word(8n)>, +mp: MetaPrimOk(x, meta),
  +hat: {Hp.V.img.at(Hp.Cx.img(x), c) == Some{Bk.Term.Ref{k}} : Maybe<&2, Bk.Term>},
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool},
  +hc: {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}) ->
  {Hp.V.chk(x, StripCells(m), c, d, Bk.Term.Ref{k}) == True{} : Bool}:
  +ms = StripCells(m)
  +t = {Bk.Term.Ref{k} : Bk.Term}
  +a6 = vm.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +hst = vm.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
    Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +a5 = vm.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    Hp.V.fv.ok(m, c), a6)
  +hfv = vm.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    Hp.V.fv.ok(m, c), a6)
  +a4 = vm.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), a5)
  +hlf = vm.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), a5)
  +href_n = vm.and_l(U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)),
    SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k), hlf)
  +href_m = vm.and_r(U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)),
    SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k), hlf)
  +hlf_s : {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) == True{} : Bool} =
    %Equal.sym(U32, Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c), vm.strip_fd2(m, c)) :
      {U32.is_eq(_, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) && Hp.V.ref.prim(x, Hp.Fd(3n, ms, c), k) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, ms, c), U32.and(Hp.Fd(3n, m, c), 255), vm.strip_fd3_ref(m, c, hr)) :
      {U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) && Hp.V.ref.prim(x, _, k) == True{} : Bool}
    vm.and_i(U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)),
      Hp.V.ref.prim(x, U32.and(Hp.Fd(3n, m, c), 255), k), href_n, vm.ref_meta_to_prim(x, meta, c, Hp.Fd(3n, m, c), k, mp, hat, href_m))
  +a4_s : {Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) == True{} : Bool} =
    %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.build()), Hp.Fl(m, c, Mc.F.build()), vm.strip_fl(m, c, Mc.F.build())) :
      {Bool.not(_) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.data()), Hp.Fl(m, c, Mc.F.data()), vm.strip_fl(m, c, Mc.F.data())) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(_, El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(ms, c, Mc.F.value()), Hp.Fl(m, c, Mc.F.value()), vm.strip_fl(m, c, Mc.F.value())) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || _) && Hp.V.q.ok(Hp.Qn(ms, c), t) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(ms, c), Hp.Tg(m, c), vm.strip_tg(m, c)) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) == True{} : Bool}
    %Equal.sym(U32, Hp.Qn(ms, c), Hp.Qn(m, c), vm.strip_qn(m, c)) :
      {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(_, t) == True{} : Bool}
    a4
  +hfv_s : {Hp.V.fv.ok(ms, c) == True{} : Bool} =
    %Equal.sym(Bool, Hp.V.fv.ok(ms, c), Hp.V.fv.ok(m, c), vm.strip_v_fv_ok(m, c)) : {_ == True{} : Bool}
    hfv
  +hst_s : {Hp.V.st.ok(ms, c) == True{} : Bool} =
    %Equal.sym(Bool, Hp.V.st.ok(ms, c), Hp.V.st.ok(m, c), vm.strip_v_st_ok(m, c)) : {_ == True{} : Bool}
    hst
  vm.and_i(
    Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
      Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
      Hp.V.fv.ok(ms, c),
    Hp.V.st.ok(ms, c),
    vm.and_i(
      Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
      Hp.V.fv.ok(ms, c),
      vm.and_i(
        Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t),
        Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
        a4_s, hlf_s),
      hfv_s),
    hst_s)

def vm.v_chk_ref_from_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +k: List<&2, Word(8n)>,
  +hm: {SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k) == True{} : Bool},
  +hc: {Hp.V.chk(x, StripCells(m), c, d, Bk.Term.Ref{k}) == True{} : Bool}) ->
  {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool}:
  +ms = StripCells(m)
  +t = {Bk.Term.Ref{k} : Bk.Term}
  +a6 = vm.and_l(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
    Hp.V.fv.ok(ms, c), Hp.V.st.ok(ms, c), hc)
  +hst_s = vm.and_r(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t) &&
    Hp.V.fv.ok(ms, c), Hp.V.st.ok(ms, c), hc)
  +a5 = vm.and_l(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
    Hp.V.fv.ok(ms, c), a6)
  +hfv_s = vm.and_r(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t),
    Hp.V.fv.ok(ms, c), a6)
  +a4_s = vm.and_l(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t), a5)
  +hlf_s = vm.and_r(Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(ms, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(ms, c)), Hp.Fd(2n, ms, c), Hp.Fd(3n, ms, c), d, t), a5)
  +href_ns = vm.and_l(U32.is_eq(Hp.Fd(2n, ms, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)),
    Hp.V.ref.prim(x, Hp.Fd(3n, ms, c), k), hlf_s)
  +href_n : {U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) == True{} : Bool} =
    %vm.strip_fd2(m, c) : {U32.is_eq(_, Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)) == True{} : Bool}
    href_ns
  +hlf = vm.and_i(U32.is_eq(Hp.Fd(2n, m, c), Mc.Img.ref(Mc.Img.defs(Hp.Cx.ds(x), Mc.I.book()), k)),
    SS.V.ref.meta(meta, Hp.Fd(3n, m, c), k), href_n, hm)
  +a4 : {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool} =
    %vm.strip_fl(m, c, Mc.F.build()) :
      {Bool.not(_) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}
    %vm.strip_fl(m, c, Mc.F.data()) :
      {Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(_, El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}
    %vm.strip_fl(m, c, Mc.F.value()) :
      {Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || _) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}
    %vm.strip_tg(m, c) :
      {Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}
    %vm.strip_qn(m, c) :
      {Bool.not(Hp.Fl(ms, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(ms, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(ms, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(ms, c), Mc.T.con())) || Hp.Fl(ms, c, Mc.F.value())) && Hp.V.q.ok(_, t) == True{} : Bool}
    a4_s
  +hfv : {Hp.V.fv.ok(m, c) == True{} : Bool} =
    %vm.strip_v_fv_ok(m, c) : {_ == True{} : Bool}
    hfv_s
  +hst : {Hp.V.st.ok(m, c) == True{} : Bool} =
    %vm.strip_v_st_ok(m, c) : {_ == True{} : Bool}
    hst_s
  vm.and_i(
    Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
      SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
      Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c),
    vm.and_i(
      Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
      Hp.V.fv.ok(m, c),
      vm.and_i(
        Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
        SS.V.leaf.ok(x, meta, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
        a4, hlf),
      hfv),
    hst)

# Helper: if V.keep returns Some{t}, extract zero == False, r == Some{t}, and V.chk == True
def vm.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +t: Bk.Term, +h: {SS.V.keep(z, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  ({z == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}):
  match z r:
    case False{} Some{+u}:
      K.bool.case(SS.V.chk(x, meta, m, c, d, u),
        ({False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
        +hc =>
          +es : {Some{u} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h)
          +eut = Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, mb => Maybe.default(&2, Bk.Term, mb, u), Some{u}, Some{t}, es)
          ({==}, (es, (%eut : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; hc))),
        +hn =>
          +en : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hn : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h)
          K.bool.ff(({False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
            Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, en)))
    case True{} _:
      K.bool.ff(({True{} == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case False{} None{}:
      K.bool.ff(({False{} == False{} : Bool} & {None{} == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}),
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

def vm.hp_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +t: Bk.Term, +h: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  ({z == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}):
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u),
        ({False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
        +hc =>
          +es : {Some{u} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h)
          +eut = Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, mb => Maybe.default(&2, Bk.Term, mb, u), Some{u}, Some{t}, es)
          ({==}, (es, (%eut : {Hp.V.chk(x, m, c, d, _) == True{} : Bool}; hc))),
        +hn =>
          +en : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hn : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h)
          K.bool.ff(({False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
            Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, en)))
    case True{} _:
      K.bool.ff(({True{} == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case False{} None{}:
      K.bool.ff(({False{} == False{} : Bool} & {None{} == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}),
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

def vm.v_ref_elim(-R: Type, inside: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.ref(inside, r) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+name:List<&2, Word(8n)> -> {inside == True{} : Bool} -> {r == Some{Bk.Term.Ref{name}} : Maybe<&2, Bk.Term>} -> {t == Bk.Term.Ref{name} : Bk.Term} -> R) -> R:
  match inside r:
    case True{} Some{Bk.Term.Ref{+name}}:
      +et = Equal.sym(Bk.Term, Bk.Term.Ref{name}, t,
        Equal.cong(Maybe<&2, Bk.Term>, Bk.Term, mb => Maybe.default(&2, Bk.Term, mb, t), Some{Bk.Term.Ref{name}}, Some{t}, h))
      k(name, {==}, {==}, et)
    case True{} Some{Bk.Term.Var{_}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Ann{_, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Let{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Typ{_}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Min{_, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.All{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Lam{_, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.App{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Sig{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Tup{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Prj{_}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Enu{_}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Lab{_}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Mat{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Efq{}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Eql{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Rfl{}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} Some{Bk.Term.Rwt{_, _, _}}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case True{} None{}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case False{} _:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

def vm.mk1_mono(f: Bk.Term -> Bk.Term, r1a: Maybe<&2, Bk.Term>, r1b: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hr: @+a:Bk.Term -> {r1a == Some{a} : Maybe<&2, Bk.Term>} -> {r1b == Some{a} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.mk1(f, r1a) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk1(f, r1b) == Some{t} : Maybe<&2, Bk.Term>}:
  match r1a:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1b, Some{a}, hr(a, {==})) : {Hp.V.mk1(f, _) == Some{t} : Maybe<&2, Bk.Term>}
      h
    case None{}:
      K.bool.ff({Hp.V.mk1(f, r1b) == Some{t} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

def vm.mk2_mono(f: Bk.Term -> Bk.Term -> Bk.Term, r1a: Maybe<&2, Bk.Term>, r1b: Maybe<&2, Bk.Term>,
  r2a: Maybe<&2, Bk.Term>, r2b: Maybe<&2, Bk.Term>, +t: Bk.Term,
  hr1: @+a:Bk.Term -> {r1a == Some{a} : Maybe<&2, Bk.Term>} -> {r1b == Some{a} : Maybe<&2, Bk.Term>},
  hr2: @+b:Bk.Term -> {r2a == Some{b} : Maybe<&2, Bk.Term>} -> {r2b == Some{b} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.mk2(f, r1a, r2a) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.mk2(f, r1b, r2b) == Some{t} : Maybe<&2, Bk.Term>}:
  match r1a r2a:
    case Some{+a} Some{+b}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1b, Some{a}, hr1(a, {==})) : {Hp.V.mk2(f, _, r2b) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, r2b, Some{b}, hr2(b, {==})) : {Hp.V.mk2(f, Some{a}, _) == Some{t} : Maybe<&2, Bk.Term>}
      h
    case None{} _:
      K.bool.ff({Hp.V.mk2(f, r1b, r2b) == Some{t} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))
    case Some{_} None{}:
      K.bool.ff({Hp.V.mk2(f, r1b, r2b) == Some{t} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

def vm.bind_mono(r1a: Maybe<&2, Bk.Term>, r1b: Maybe<&2, Bk.Term>,
  fa: Bk.Term -> Maybe<&2, Bk.Term>, fb: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term,
  hr: @+a:Bk.Term -> {r1a == Some{a} : Maybe<&2, Bk.Term>} -> {r1b == Some{a} : Maybe<&2, Bk.Term>},
  hf: @+a:Bk.Term -> {fa(a) == Some{t} : Maybe<&2, Bk.Term>} -> {fb(a) == Some{t} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.bind(r1a, fa) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(r1b, fb) == Some{t} : Maybe<&2, Bk.Term>}:
  match r1a:
    case Some{+a}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1b, Some{a}, hr(a, {==})) : {Hp.V.bind(_, fb) == Some{t} : Maybe<&2, Bk.Term>}
      hf(a, h)
    case None{}:
      K.bool.ff({Hp.V.bind(r1b, fb) == Some{t} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{t}, h))

# Combined V.build monotonicity + non-Ref guarantee (uses r2a/r3a/r3pa linearly, zero duplication!)
def vm.v_build_mono(tag: Nat, +x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, +d: Nat, q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r2b: Nat -> Maybe<&2, Bk.Term>,
  r3a: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +t: Bk.Term,
  +hne1: {Nat.is_eq(tag, 1n) == False{} : Bool},
  +efv: {Hp.Fv(m1, c) == Hp.Fv(m2, c) : U32},
  +ef2: {Hp.Fd(2n, m1, c) == Hp.Fd(2n, m2, c) : U32},
  ef3: {Nat.is_eq(tag, 19n) == True{} : Bool} -> {Hp.Fd(3n, m1, c) == Hp.Fd(3n, m2, c) : U32},
  hr2: @+e:Nat -> @+u:Bk.Term -> {r2a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r2b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3: @+e:Nat -> @+u:Bk.Term -> {r3a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r3b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3p: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    {U32.is_eq(tg, Mc.K.free()) == False{} : Bool} ->
    {r3pa(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3pb(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.build(tag, x, m1, c, d, q, r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tag, x, m2, c, d, q, r2b, r3b, r3pb) == Some{t} : Maybe<&2, Bk.Term>}:
  match tag:
    case 0n:
      %efv : {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(_), d, U32.to_nat(Hp.Fd(2n, m2, c)))}} == Some{t} : Maybe<&2, Bk.Term>}
      %ef2 : {Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m1, c)), d, U32.to_nat(_))}} == Some{t} : Maybe<&2, Bk.Term>}
      h
    case 1n:
      K.bool.tf({Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>}, hne1)
    case 2n:
      vm.mk2_mono(a => b => Bk.Term.Ann{a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 3n:
      vm.mk2_mono(a => b => Bk.Term.Let{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 4n:
      vm.mk1_mono(a => Bk.Term.Typ{a}, r2a(d), r2b(d), t, hr2(d), h)
    case 5n:
      vm.mk2_mono(a => b => Bk.Term.Min{a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 6n:
      vm.mk2_mono(a => b => Bk.Term.All{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 7n:
      vm.mk1_mono(a => Bk.Term.Lam{q, a}, r2a(1n+d), r2b(1n+d), t, hr2(1n+d), h)
    case 8n:
      vm.mk2_mono(a => b => Bk.Term.App{q, a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 9n:
      vm.mk2_mono(a => b => Bk.Term.Sig{q, a, b}, r2a(d), r2b(d), r3a(1n+d), r3b(1n+d), t, hr2(d), hr3(1n+d), h)
    case 10n:
      vm.mk2_mono(a => b => Bk.Term.Tup{q, a, b}, r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 11n:
      vm.mk1_mono(a => Bk.Term.Prj{a}, r2a(d), r2b(d), t, hr2(d), h)
    case 12n:
      h
    case 13n:
      %ef2 : {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), _)) == Some{t} : Maybe<&2, Bk.Term>}
      h
    case 14n:
      %ef2 : {r3pb(Mc.T.pair(), d, d, h0 => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), _), Some{h0}, Some{ml})) == Some{t} : Maybe<&2, Bk.Term>}
      hr3p(Mc.T.pair(), d, d, h0 => ml => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m1, c)), Some{h0}, Some{ml}), t, {==}, {==}, h)
    case 15n:
      h
    case 16n:
      vm.bind_mono(r2a(d), r2b(d),
        a => r3pa(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        a => r3pb(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}),
        t, hr2(d), a => ha => hr3p(Mc.T.pair(), d, d, b => u => Some{Bk.Term.Eql{a, b, u}}, t, {==}, {==}, ha), h)
    case 17n:
      h
    case 18n:
      vm.bind_mono(r2a(d), r2b(d),
        e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        t, hr2(d), e => he => hr3p(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}, t, {==}, {==}, he), h)
    case 19n:
      +e3 = ef3({==})
      %ef2 : {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m2, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m2, c))}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      %e3 : {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m1, c), _), Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m1, c)), _)}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      h
    case 20n:
      %ef2 : {Some{Hp.V.u32(_)} == Some{t} : Maybe<&2, Bk.Term>}
      h
    case 21n:
      %ef2 : {Some{Hp.V.nat(U32.to_nat(_))} == Some{t} : Maybe<&2, Bk.Term>}
      h
    case 22n:
      vm.mk2_mono(a => b => Hp.V.con(a, b), r2a(d), r2b(d), r3a(d), r3b(d), t, hr2(d), hr3(d), h)
    case 23n+_:
      h

def vm.v_aux_mono(+m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +p: U32, +tg: U32,
  r1a: Maybe<&2, Bk.Term>, r1b: Maybe<&2, Bk.Term>,
  r2a: Maybe<&2, Bk.Term>, r2b: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +u: Bk.Term,
  +echk: {Hp.V.aux.chk(m1, p, tg) == Hp.V.aux.chk(m2, p, tg) : Bool},
  hr1: @+a:Bk.Term -> {r1a == Some{a} : Maybe<&2, Bk.Term>} -> {r1b == Some{a} : Maybe<&2, Bk.Term>},
  hr2: @+b:Bk.Term -> {r2a == Some{b} : Maybe<&2, Bk.Term>} -> {r2b == Some{b} : Maybe<&2, Bk.Term>},
  +h: {Hp.V.aux(m1, p, tg, r1a, r2a, k) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.aux(m2, p, tg, r1b, r2b, k) == Some{u} : Maybe<&2, Bk.Term>}:
  match r1a r2a:
    case Some{+a} Some{+b}:
      %Equal.sym(Maybe<&2, Bk.Term>, r1b, Some{a}, hr1(a, {==})) :
        {Hp.V.aux(m2, p, tg, _, r2b, k) == Some{u} : Maybe<&2, Bk.Term>}
      %Equal.sym(Maybe<&2, Bk.Term>, r2b, Some{b}, hr2(b, {==})) :
        {Hp.V.aux(m2, p, tg, Some{a}, _, k) == Some{u} : Maybe<&2, Bk.Term>}
      %echk : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{u} : Maybe<&2, Bk.Term>}
      h
    case None{} _:
      K.bool.ff({Hp.V.aux(m2, p, tg, r1b, r2b, k) == Some{u} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))
    case Some{_} None{}:
      K.bool.ff({Hp.V.aux(m2, p, tg, r1b, r2b, k) == Some{u} : Maybe<&2, Bk.Term>},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))

def vm.v_aux_false(-R: Type, +m: Cr.Cir.Cells, +p: U32, +tg: U32,
  r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +u: Bk.Term,
  +hf: {Hp.V.aux.chk(m, p, tg) == False{} : Bool},
  +h: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{u} : Maybe<&2, Bk.Term>}) -> R:
  match r1 r2:
    case Some{+a} Some{+b}:
      +en : {None{} == Some{u} : Maybe<&2, Bk.Term>} =
        (%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == Some{u} : Maybe<&2, Bk.Term>}; h)
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, en))
    case None{} _:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))
    case Some{_} None{}:
      K.bool.ff(R, Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))

def vm.pair_elim(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def vm.v_keep_elim(-R: Type, z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +t: Bk.Term, +h: {SS.V.keep(z, r, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  k: {z == False{} : Bool} -> {r == Some{t} : Maybe<&2, Bk.Term>} -> {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool} -> R) -> R:
  vm.pair_elim({z == False{} : Bool}, {r == Some{t} : Maybe<&2, Bk.Term>} & {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}, R,
    vm.v_keep_some(z, r, x, meta, m, c, d, t, h),
    +hz => p2 => vm.pair_elim({r == Some{t} : Maybe<&2, Bk.Term>}, {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}, R, p2,
      +hr => +hc => k(hz, hr, hc)))

def vm.hp_keep_elim(-R: Type, z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +t: Bk.Term, +h: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  k: {z == False{} : Bool} -> {r == Some{t} : Maybe<&2, Bk.Term>} -> {Hp.V.chk(x, m, c, d, t) == True{} : Bool} -> R) -> R:
  vm.pair_elim({z == False{} : Bool}, {r == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.chk(x, m, c, d, t) == True{} : Bool}, R,
    vm.hp_keep_some(z, r, x, m, c, d, t, h),
    +hz => p2 => vm.pair_elim({r == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.chk(x, m, c, d, t) == True{} : Bool}, R, p2,
      +hr => +hc => k(hz, hr, hc)))

def vm.none_ne_some(-A: Data, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  +eb = Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_some(&2, A, m), None{}, Some{x}, e)
  K.bool.ff(Empty, eb)

def vm.build_some_u_ne_free(+u: U32, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan, +t: Bk.Term,
  r2a: Nat -> Maybe<&2, Bk.Term>, r3a: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +hb: {Hp.V.build(U32.to_nat(u), x, m, c, d, q, r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>},
  +hf: {U32.is_eq(u, Mc.K.free()) == True{} : Bool}) -> Empty:
  +etg = vm.u32_eq_ok(u, Mc.K.free(), hf)
  +enat = Equal.cong(U32, Nat, U32.to_nat, u, Mc.K.free(), etg)
  +hb46 : {Hp.V.build(U32.to_nat(Mc.K.free()), x, m, c, d, q, r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>} =
    %enat :
      {Hp.V.build(_, x, m, c, d, q, r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>}
    hb
  +hbN : {None{} == Some{t} : Maybe<&2, Bk.Term>} = hb46
  vm.none_ne_some(Bk.Term, t, hbN)

# tag of an aux pair cell from its aux check
def vm.aux_some_tag(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +r1: Maybe<&2, Bk.Term>, +r2: Maybe<&2, Bk.Term>,
  k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +u: Bk.Term,
  +h: {Hp.V.aux(m, p, tg, r1, r2, k) == Some{u} : Maybe<&2, Bk.Term>}) ->
  {U32.is_eq(Hp.Tg(m, p), tg) == True{} : Bool}:
  match r1 r2:
    case Some{+a} Some{+b}:
      +h2 : {Bool.pick(Maybe<&2, Bk.Term>, Hp.V.aux.chk(m, p, tg), k(a, b), None{}) == Some{u} : Maybe<&2, Bk.Term>} = h
      K.bool.case(Hp.V.aux.chk(m, p, tg),
        {U32.is_eq(Hp.Tg(m, p), tg) == True{} : Bool},
        +ht =>
          +ht0 : {(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) &&
            Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p)) == True{} : Bool} = ht
          +ht1 = vm.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) &&
            Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p), Hp.V.st.ok(m, p), ht0)
          +ht2 = vm.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg) &&
            Bool.not(Hp.Fl(m, p, Mc.F.build())), Hp.V.fv.ok(m, p), ht1)
          +ht3 = vm.and_l(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), tg),
            Bool.not(Hp.Fl(m, p, Mc.F.build())), ht2)
          vm.and_r(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg), ht3),
        +hf =>
          +hchk = Equal.cong(Bool, Maybe<&2, Bk.Term>, z => Bool.pick(Maybe<&2, Bk.Term>, z, k(a, b), None{}),
            Hp.V.aux.chk(m, p, tg), False{}, hf)
          +hN : {None{} == Some{u} : Maybe<&2, Bk.Term>} =
            Equal.trans(Maybe<&2, Bk.Term>, None{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.aux.chk(m, p, tg), k(a, b), None{}), Some{u},
              Equal.sym(Maybe<&2, Bk.Term>, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.aux.chk(m, p, tg), k(a, b), None{}), None{}, hchk), h2)
          K.bool.ff({U32.is_eq(Hp.Tg(m, p), tg) == True{} : Bool},
            Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, hN)))
    case None{} _:
      K.bool.ff({U32.is_eq(Hp.Tg(m, p), tg) == True{} : Bool},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))
    case Some{_} None{}:
      K.bool.ff({U32.is_eq(Hp.Tg(m, p), tg) == True{} : Bool},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, mb => Maybe.is_some(&2, Bk.Term, mb), None{}, Some{u}, h))

def vm.u32_ne_of_eq_ne(+a: U32, +b: U32, +c: U32,
  +hab: {U32.is_eq(a, b) == True{} : Bool},
  +hbc: {U32.is_eq(b, c) == False{} : Bool}) -> {U32.is_eq(a, c) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, c),
    {U32.is_eq(a, c) == False{} : Bool},
    +ht =>
      +eac = vm.u32_eq_ok(a, c, ht)
      +eab = vm.u32_eq_ok(a, b, hab)
      +ebc : {b == c : U32} = Equal.trans(U32, b, a, c, Equal.sym(U32, a, b, eab), eac)
      K.bool.tf({U32.is_eq(a, c) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(b, c), False{}, Equal.sym(Bool, U32.is_eq(b, c), True{}, vm.u32_eq_of(b, c, ebc)), hbc)),
    +hn => hn)

def vm.u32_ne_of_free_neq(+a: U32, +tg: U32,
  +hf: {U32.is_eq(a, Mc.K.free()) == True{} : Bool},
  +htg: {U32.is_eq(tg, Mc.K.free()) == False{} : Bool}) -> {U32.is_eq(a, tg) == False{} : Bool}:
  K.bool.case(U32.is_eq(a, tg),
    {U32.is_eq(a, tg) == False{} : Bool},
    +ht =>
      +eat = vm.u32_eq_ok(a, tg, ht)
      +eaf = vm.u32_eq_ok(a, Mc.K.free(), hf)
      +etf : {tg == Mc.K.free() : U32} = Equal.trans(U32, tg, a, Mc.K.free(), Equal.sym(U32, a, tg, eat), eaf)
      K.bool.tf({U32.is_eq(a, tg) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(tg, Mc.K.free()), False{},
          Equal.sym(Bool, U32.is_eq(tg, Mc.K.free()), True{}, vm.u32_eq_of(tg, Mc.K.free(), etf)), htg)),
    +hn => hn)

def vm.aux_chk_false_of_tg_ne(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +h: {U32.is_eq(Hp.Tg(m, p), tg) == False{} : Bool}) -> {Hp.V.aux.chk(m, p, tg) == False{} : Bool}:
  +heq2 : {Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)) == False{} : Bool} =
    Equal.trans(Bool, Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
      Bool.and(Bool.not(U32.is_zero(p)), False{}), False{},
      Equal.cong(Bool, Bool, z => Bool.and(Bool.not(U32.is_zero(p)), z),
        U32.is_eq(Hp.Tg(m, p), tg), False{}, h),
      vm.bool_and_false_r(Bool.not(U32.is_zero(p))))
  +he1 : {Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
    Bool.not(Hp.Fl(m, p, Mc.F.build()))) == False{} : Bool} =
    Equal.trans(Bool,
      Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)), Bool.not(Hp.Fl(m, p, Mc.F.build()))),
      Bool.and(False{}, Bool.not(Hp.Fl(m, p, Mc.F.build()))), False{},
      Equal.cong(Bool, Bool, z => Bool.and(z, Bool.not(Hp.Fl(m, p, Mc.F.build()))),
        Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)), False{}, heq2),
      {==})
  +he2 : {Bool.and(Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
    Bool.not(Hp.Fl(m, p, Mc.F.build()))), Hp.V.fv.ok(m, p)) == False{} : Bool} =
    Equal.trans(Bool,
      Bool.and(Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
        Bool.not(Hp.Fl(m, p, Mc.F.build()))), Hp.V.fv.ok(m, p)),
      Bool.and(False{}, Hp.V.fv.ok(m, p)), False{},
      Equal.cong(Bool, Bool, z => Bool.and(z, Hp.V.fv.ok(m, p)),
        Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
          Bool.not(Hp.Fl(m, p, Mc.F.build()))), False{}, he1),
      {==})
  Equal.trans(Bool,
    Bool.and(Bool.and(Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
      Bool.not(Hp.Fl(m, p, Mc.F.build()))), Hp.V.fv.ok(m, p)), Hp.V.st.ok(m, p)),
    Bool.and(False{}, Hp.V.st.ok(m, p)), False{},
    Equal.cong(Bool, Bool, z => Bool.and(z, Hp.V.st.ok(m, p)),
      Bool.and(Bool.and(Bool.and(Bool.not(U32.is_zero(p)), U32.is_eq(Hp.Tg(m, p), tg)),
        Bool.not(Hp.Fl(m, p, Mc.F.build()))), Hp.V.fv.ok(m, p)), False{}, he2),
    {==})

def vm.keep_none(zero: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.keep(zero, None{}, x, m, c, d) == None{} : Maybe<&2, Bk.Term>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def vm.tm_some_ne_free(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}:
  match g:
    case 0n:
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
        {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
        +hf => Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
          vm.none_ne_some(Bk.Term, t, h)),
        +hnf => hnf)
    case 1n:
      +hb : {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} = h
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
        {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
        +hf =>
          +et = vm.u32_eq_ok(Hp.Tg(m, c), Mc.K.free(), hf)
          +hbK : {Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} =
            %et :
              {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
            hb
          +hbN2 : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), Some{t},
              Equal.sym(Maybe<&2, Bk.Term>, Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
                vm.keep_none(U32.is_zero(c), x, m, c, d)), hbK)
          Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}, vm.none_ne_some(Bk.Term, t, hbN2)),
        +hnf => hnf)
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +hb : {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
          Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} = h
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
        {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
        +hf =>
          +et = vm.u32_eq_ok(Hp.Tg(m, c), Mc.K.free(), hf)
          +hbK : {Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} =
            %et :
              {Hp.V.keep(U32.is_zero(c), Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
                e => Hp.V.tm(1n+f2, x, m, p, e),
                tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1),
                  Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              hb
          +hbN2 : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), Some{t},
              Equal.sym(Maybe<&2, Bk.Term>, Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
                vm.keep_none(U32.is_zero(c), x, m, c, d)), hbK)
          Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool}, vm.none_ne_some(Bk.Term, t, hbN2)),
        +hnf => hnf)

# Split Ref vs Non-Ref steps (every function param linear & no U32.to_nat in error context)
def vm.v_tm_to_strip_nonref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hn: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
  +hnr: {vm.is_ref_mb(Some{t}) == False{} : Bool},
  +tag: Nat, +etag: {tag == U32.to_nat(Hp.Tg(m, c)) : Nat},
  r2a: Nat -> Maybe<&2, Bk.Term>, r2b: Nat -> Maybe<&2, Bk.Term>,
  r3a: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hr2: @+e:Nat -> @+u:Bk.Term -> {r2a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r2b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3: @+e:Nat -> @+u:Bk.Term -> {r3a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r3b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3p: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    {U32.is_eq(tg, Mc.K.free()) == False{} : Bool} ->
    {r3pa(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3pb(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>},
  +hb: {Hp.V.build(tag, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(False{}, Hp.V.build(tag, x, StripCells(m), c, d, Hp.V.quan(Hp.Qn(m, c)), r2b, r3b, r3pb), x, StripCells(m), c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +ms = StripCells(m)
  +hne1 : {Nat.is_eq(tag, 1n) == False{} : Bool} =
    %Equal.sym(Nat, tag, U32.to_nat(Hp.Tg(m, c)), etag) : {Nat.is_eq(_, 1n) == False{} : Bool}
    vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)
  +hb2 = vm.v_build_mono(tag, x, m, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
    r2a, r2b, r3a, r3b, r3pa, r3pb, t, hne1,
    Equal.sym(U32, Hp.Fv(ms, c), Hp.Fv(m, c), vm.strip_fv(m, c)),
    Equal.sym(U32, Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c), vm.strip_fd2(m, c)),
    _ => Equal.sym(U32, Hp.Fd(3n, ms, c), Hp.Fd(3n, m, c), vm.strip_fd3_non_ref(m, c, hn, hnf)),
    hr2, hr3, hr3p, hb)
  +hcs : {Hp.V.chk(x, ms, c, d, t) == True{} : Bool} =
    %Equal.sym(Bool, Hp.V.chk(x, ms, c, d, t), SS.V.chk(x, meta, m, c, d, t), vm.v_chk_non_ref(x, meta, m, c, d, t, hnr)) :
      {_ == True{} : Bool}
    hc
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.build(tag, x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)), r2b, r3b, r3pb), Some{t}, hb2) :
    {Hp.V.keep(False{}, _, x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, Hp.V.chk(x, ms, c, d, t), True{}, hcs) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def vm.v_tm_to_strip_ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool},
  +hb1: {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.keep(False{}, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), x, StripCells(m), c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +ms = StripCells(m)
  vm.v_ref_elim(
    {Hp.V.keep(False{}, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>},
    U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, hb1,
    +k => _ => +hat => +etk =>
      +hck : {SS.V.chk(x, meta, m, c, d, Bk.Term.Ref{k}) == True{} : Bool} =
        (%etk : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}; hc)
      +hcs : {Hp.V.chk(x, ms, c, d, t) == True{} : Bool} =
        (%Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, etk) : {Hp.V.chk(x, ms, c, d, _) == True{} : Bool}
         vm.v_chk_ref_to_strip(x, meta, m, c, d, k, mp, hat, hr, hck))
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t}, hb1) :
        {Hp.V.keep(False{}, _, x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, ms, c, d, t), True{}, hcs) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==})

def vm.v_aux_chk_ref_false(+m: Cr.Cir.Cells, +p: U32, +tg: U32,
  +hpr: {U32.is_eq(Hp.Tg(m, p), Mc.T.ref()) == True{} : Bool},
  +htgn1: {U32.is_eq(tg, Mc.T.ref()) == False{} : Bool}) ->
  {Hp.V.aux.chk(m, p, tg) == False{} : Bool}:
  +etp = vm.u32_eq_ok(Hp.Tg(m, p), Mc.T.ref(), hpr)
  +efalse : {U32.is_eq(Hp.Tg(m, p), tg) == False{} : Bool} =
    %Equal.sym(U32, Hp.Tg(m, p), Mc.T.ref(), etp) : {U32.is_eq(_, tg) == False{} : Bool}
    K.bool.case(U32.is_eq(Mc.T.ref(), tg), {U32.is_eq(Mc.T.ref(), tg) == False{} : Bool},
      +eq1 => K.bool.tf({U32.is_eq(Mc.T.ref(), tg) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(tg, Mc.T.ref()), False{},
          Equal.sym(Bool, U32.is_eq(tg, Mc.T.ref()), True{},
            vm.u32_eq_of(tg, Mc.T.ref(), Equal.sym(U32, Mc.T.ref(), tg, vm.u32_eq_ok(Mc.T.ref(), tg, eq1)))), htgn1)),
      +ne1 => ne1)
  %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, p), tg), False{}, efalse) :
    {Bool.not(U32.is_zero(p)) && _ && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}
  K.bool.case(Bool.not(U32.is_zero(p)),
    {Bool.not(U32.is_zero(p)) && False{} && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool},
    +ht0 => (%Equal.sym(Bool, Bool.not(U32.is_zero(p)), True{}, ht0) : {_ && False{} && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}; {==}),
    +hf0 => (%Equal.sym(Bool, Bool.not(U32.is_zero(p)), False{}, hf0) : {_ && False{} && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}; {==}))

# Forward: SS.V.tm(g, x, meta, m, c, d) == Some{t} -> Hp.V.tm(g, x, StripCells(m), c, d) == Some{t}
def vm.v_tm.to_strip(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.tm(g, x, StripCells(m), c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      h
    case 1n:
      +ms = StripCells(m)
      vm.v_keep_elim(
        {Hp.V.tm(1n, x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        x, meta, m, c, d, t, h,
        +hz => +hb => +hc =>
          %Equal.sym(Bool, U32.is_zero(c), False{}, hz) :
            {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Tg(ms, c), Hp.Tg(m, c), vm.strip_tg(m, c)) :
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Qn(ms, c), Hp.Qn(m, c), vm.strip_qn(m, c)) :
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(_),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +hr =>
              +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
              +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
                (%et1 : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}; hb)
              %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
                {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              vm.v_tm_to_strip_ref(x, meta, m, c, d, t, mp, hr, hb1, hc),
            +hn =>
              +hnr : {vm.is_ref_mb(Some{t}) == False{} : Bool} =
                (%hb : {vm.is_ref_mb(_) == False{} : Bool}
                 vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                   e => None{}, e => None{}, tg => d1 => d2 => k => None{},
                   tg => d1 => d2 => k => hk => {==}, vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
              +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
                K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
                  {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                  +hf => Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                    vm.build_some_u_ne_free(Hp.Tg(m, c), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t,
                      e => None{}, e => None{}, tg => d1 => d2 => k => None{}, hb, hf)),
                  +hnf => hnf)
              vm.v_tm_to_strip_nonref(x, meta, m, c, d, t, hn, hnf, hnr, U32.to_nat(Hp.Tg(m, c)), {==},
                e => None{}, e => None{}, e => None{}, e => None{},
                tg => d1 => d2 => k => None{}, tg => d1 => d2 => k => None{},
                e => u => he => he, e => u => he => he, tg => d1 => d2 => k => u => _ => _ => he => he, hb, hc)))
    case 2n++f2:
      +ms = StripCells(m)
      +p = Hp.Fd(3n, m, c)
      +ps = Hp.Fd(3n, ms, c)
      vm.v_keep_elim(
        {Hp.V.tm(2n+f2, x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
          e => SS.V.tm(1n+f2, x, meta, m, p, e),
          tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)),
        x, meta, m, c, d, t, h,
        +hz => +hb => +hc =>
          %Equal.sym(Bool, U32.is_zero(c), False{}, hz) :
            {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Tg(ms, c), Hp.Tg(m, c), vm.strip_tg(m, c)) :
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          %Equal.sym(U32, Hp.Qn(ms, c), Hp.Qn(m, c), vm.strip_qn(m, c)) :
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(_),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
            {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +hr =>
              +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
              +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
                (%et1 : {Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                  e => SS.V.tm(1n+f2, x, meta, m, p, e),
                  tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                    SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}; hb)
              %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
                {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                  e => Hp.V.tm(1n+f2, x, ms, ps, e),
                  tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                    Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)), x, ms, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              vm.v_tm_to_strip_ref(x, meta, m, c, d, t, mp, hr, hb1, hc),
            +hn =>
              +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
                K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
                  {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                  +hf => Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                    vm.build_some_u_ne_free(Hp.Tg(m, c), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), t,
                      e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                      e => SS.V.tm(1n+f2, x, meta, m, p, e),
                      tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                        SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k), hb, hf)),
                  +hnf => hnf)
              +ep = vm.strip_fd3_non_ref(m, c, hn, hnf)
              +e2 = vm.strip_fd2(m, c)
              +hnr : {vm.is_ref_mb(Some{t}) == False{} : Bool} =
                (%hb : {vm.is_ref_mb(_) == False{} : Bool}
                 vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                   e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                   e => SS.V.tm(1n+f2, x, meta, m, p, e),
                   tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                     SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
                   tg => d1 => d2 => k => hk =>
                     vm.aux_not_ref(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                       SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k, hk),
                   vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
              vm.v_tm_to_strip_nonref(x, meta, m, c, d, t, hn, hnf, hnr, U32.to_nat(Hp.Tg(m, c)), {==},
                e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                e => SS.V.tm(1n+f2, x, meta, m, p, e),
                e => Hp.V.tm(1n+f2, x, ms, ps, e),
                tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                  SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
                tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                  Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k),
                e => u => he =>
                  %Equal.sym(U32, Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c), e2) : {Hp.V.tm(1n+f2, x, ms, _, e) == Some{u} : Maybe<&2, Bk.Term>}
                  vm.v_tm.to_strip(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e, u, mp, he),
                e => u => he =>
                  %Equal.sym(U32, ps, p, ep) : {Hp.V.tm(1n+f2, x, ms, _, e) == Some{u} : Maybe<&2, Bk.Term>}
                  vm.v_tm.to_strip(1n+f2, x, meta, m, p, e, u, mp, he),
                tg => d1 => d2 => k => u => +htgn1 => +htgfree => he =>
                  %Equal.sym(U32, ps, p, ep) :
                    {Hp.V.aux(ms, _, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, _), d1),
                      Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, _), d2), k) == Some{u} : Maybe<&2, Bk.Term>}
                  K.bool.case(U32.is_eq(Hp.Tg(m, p), Mc.K.free()),
                    @k0:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
                      {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                        SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>} ->
                      {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                        Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                    +hfkp => k0 => he0 =>
                      vm.v_aux_false(
                        {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                          Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                        m, p, tg,
                        SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                        SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
                        k0, u,
                        vm.aux_chk_false_of_tg_ne(m, p, tg,
                          vm.u32_ne_of_free_neq(Hp.Tg(m, p), tg, hfkp, htgfree)),
                        he0),
                    +hnkp => k0 => he0 =>
                      K.bool.case(U32.is_eq(Hp.Tg(m, p), Mc.T.ref()),
                        @k0:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
                          {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>} ->
                          {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                        +hpr0 => k00 => he00 =>
                          vm.v_aux_false(
                            {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                              Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k00) == Some{u} : Maybe<&2, Bk.Term>},
                            m, p, tg,
                            SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
                            k00, u, vm.v_aux_chk_ref_false(m, p, tg, hpr0, htgn1), he00),
                        +hpn0 => k00 => he00 =>
                          vm.v_aux_mono(m, ms, p, tg,
                            SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                            Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
                            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2),
                            k00, u, Equal.sym(Bool, Hp.V.aux.chk(ms, p, tg), Hp.V.aux.chk(m, p, tg), vm.strip_v_aux_chk(m, p, tg)),
                            a => ha =>
                              %Equal.sym(U32, Hp.Fd(2n, ms, p), Hp.Fd(2n, m, p), vm.strip_fd2(m, p)) : {Hp.V.tm(f2, x, ms, _, d1) == Some{a} : Maybe<&2, Bk.Term>}
                              vm.v_tm.to_strip(f2, x, meta, m, Hp.Fd(2n, m, p), d1, a, mp, ha),
                            b => hb0 =>
                              %Equal.sym(U32, Hp.Fd(3n, ms, p), Hp.Fd(3n, m, p),
                                vm.strip_fd3_non_ref(m, p, hpn0, hnkp)) : {Hp.V.tm(f2, x, ms, _, d2) == Some{b} : Maybe<&2, Bk.Term>}
                              vm.v_tm.to_strip(f2, x, meta, m, Hp.Fd(3n, m, p), d2, b, mp, hb0),
                            he00))(k0, he0)
                  )(k, he),
                hb, hc)))

def vm.name_eq_refl(k: List<&2, Word(8n)>) -> {Sd.Name.is_eq(k, k) == True{} : Bool}:
  match k:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +hb : {Cmp.is_eq(Word.cmp(8n, b, b)) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(8n, b, b), EQ{}, vm.word_cmp_refl(8n, b)) : {Cmp.is_eq(_) == True{} : Bool}; {==})
      vm.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(rest, rest), hb, vm.name_eq_refl(rest))

# Backward: Hp.V.tm(g, x, StripCells(m), c, d) == Some{t} -> SS.V.tm(g, x, meta, m, c, d) == Some{t}
# (requires RefMetaOk(x, meta, m))
def vm.v_tm_from_strip_nonref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hn: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
  +hnr: {vm.is_ref_mb(Some{t}) == False{} : Bool},
  +tag: Nat, +etag: {tag == U32.to_nat(Hp.Tg(m, c)) : Nat},
  r2a: Nat -> Maybe<&2, Bk.Term>, r2b: Nat -> Maybe<&2, Bk.Term>,
  r3a: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  hr2: @+e:Nat -> @+u:Bk.Term -> {r2a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r2b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3: @+e:Nat -> @+u:Bk.Term -> {r3a(e) == Some{u} : Maybe<&2, Bk.Term>} -> {r3b(e) == Some{u} : Maybe<&2, Bk.Term>},
  hr3p: @+tg:U32 -> @+d1:Nat -> @+d2:Nat -> @k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @+u:Bk.Term ->
    {U32.is_eq(tg, Mc.T.ref()) == False{} : Bool} ->
    {U32.is_eq(tg, Mc.K.free()) == False{} : Bool} ->
    {r3pa(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>} -> {r3pb(tg, d1, d2, k) == Some{u} : Maybe<&2, Bk.Term>},
  +hb0: {Hp.V.build(tag, x, StripCells(m), c, d, Hp.V.quan(Hp.Qn(m, c)), r2a, r3a, r3pa) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {Hp.V.chk(x, StripCells(m), c, d, t) == True{} : Bool}) ->
  {SS.V.keep(False{}, Hp.V.build(tag, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2b, r3b, r3pb), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +ms = StripCells(m)
  +hne1 : {Nat.is_eq(tag, 1n) == False{} : Bool} =
    %Equal.sym(Nat, tag, U32.to_nat(Hp.Tg(m, c)), etag) : {Nat.is_eq(_, 1n) == False{} : Bool}
    vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)
  +hb2 = vm.v_build_mono(tag, x, ms, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    r2a, r2b, r3a, r3b, r3pa, r3pb, t, hne1,
    vm.strip_fv(m, c), vm.strip_fd2(m, c),
    _ => vm.strip_fd3_non_ref(m, c, hn, hnf),
    hr2, hr3, hr3p, hb0)
  +hcs : {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool} =
    %vm.v_chk_non_ref(x, meta, m, c, d, t, hnr) : {_ == True{} : Bool}
    hc
  %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.build(tag, x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), r2b, r3b, r3pb), Some{t}, hb2) :
    {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
  %Equal.sym(Bool, SS.V.chk(x, meta, m, c, d, t), True{}, hcs) :
    {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
  {==}

def vm.v_tm_from_strip_ref(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: RefMetaOk(x, meta, m),
  +hz: {U32.is_zero(c) == False{} : Bool},
  +hr: {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == True{} : Bool},
  +hb1: {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>},
  +hc: {Hp.V.chk(x, StripCells(m), c, d, t) == True{} : Bool}) ->
  {SS.V.keep(False{}, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +ms = StripCells(m)
  vm.v_ref_elim(
    {SS.V.keep(False{}, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
    U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t, hb1,
    +k => +hin => +hat => +etk =>
      +hck : {Hp.V.chk(x, ms, c, d, Bk.Term.Ref{k}) == True{} : Bool} =
        (%etk : {Hp.V.chk(x, ms, c, d, _) == True{} : Bool}; hc)
      +hnz : {Bool.not(U32.is_zero(c)) == True{} : Bool} =
        (%Equal.sym(Bool, U32.is_zero(c), False{}, hz) : {Bool.not(_) == True{} : Bool}; {==})
      +hm = vm.ref_meta_at(x, meta, m, c, k, rm, hnz, hin, hr, hat)
      +hcs : {SS.V.chk(x, meta, m, c, d, t) == True{} : Bool} =
        (%Equal.sym(Bk.Term, t, Bk.Term.Ref{k}, etk) : {SS.V.chk(x, meta, m, c, d, _) == True{} : Bool}
         vm.v_chk_ref_from_strip(x, meta, m, c, d, k, hm, hck))
      %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t}, hb1) :
        {SS.V.keep(False{}, _, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, SS.V.chk(x, meta, m, c, d, t), True{}, hcs) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==})

def vm.v_tm.from_strip(g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.V.tm(g, x, StripCells(m), c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {SS.V.tm(g, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      h
    case 1n:
      +ms = StripCells(m)
      vm.hp_keep_elim(
        {SS.V.tm(1n, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
          e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
        x, ms, c, d, t, h,
        +hz => +hb => +hc =>
          +hb0 : {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>} =
            %vm.strip_tg(m, c) : {Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}
            %vm.strip_qn(m, c) : {Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(_),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}
            hb
          %Equal.sym(Bool, U32.is_zero(c), False{}, hz) :
            {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
            {SS.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +hr =>
              +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
              +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
                (%et1 : {Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{t} : Maybe<&2, Bk.Term>}; hb0)
              %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
                {SS.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              vm.v_tm_from_strip_ref(x, meta, m, c, d, t, rm, hz, hr, hb1, hc),
            +hn =>
              +hnr : {vm.is_ref_mb(Some{t}) == False{} : Bool} =
                (%hb0 : {vm.is_ref_mb(_) == False{} : Bool}
                 vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                   e => None{}, e => None{}, tg => d1 => d2 => k => None{},
                   tg => d1 => d2 => k => hk => {==}, vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
              +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
                K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
                  {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                  +hf => Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                    vm.build_some_u_ne_free(Hp.Tg(m, c), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)), t,
                      e => None{}, e => None{}, tg => d1 => d2 => k => None{}, hb0, hf)),
                  +hnf => hnf)
              vm.v_tm_from_strip_nonref(x, meta, m, c, d, t, hn, hnf, hnr, U32.to_nat(Hp.Tg(m, c)), {==},
                e => None{}, e => None{}, e => None{}, e => None{},
                tg => d1 => d2 => k => None{}, tg => d1 => d2 => k => None{},
                e => u => he => he, e => u => he => he, tg => d1 => d2 => k => u => _ => _ => he => he, hb0, hc)))
    case 2n++f2:
      +ms = StripCells(m)
      +p = Hp.Fd(3n, m, c)
      +ps = Hp.Fd(3n, ms, c)
      vm.hp_keep_elim(
        {SS.V.tm(2n+f2, x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
        U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(ms, c)),
          e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
          e => Hp.V.tm(1n+f2, x, ms, ps, e),
          tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)),
        x, ms, c, d, t, h,
        +hz => +hb => +hc =>
          +hb0 : {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
            e => Hp.V.tm(1n+f2, x, ms, ps, e),
            tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
              Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)) == Some{t} : Maybe<&2, Bk.Term>} =
            %vm.strip_tg(m, c) : {Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}
            %vm.strip_qn(m, c) : {Hp.V.build(U32.to_nat(Hp.Tg(ms, c)), x, ms, c, d, Hp.V.quan(_),
              e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
              e => Hp.V.tm(1n+f2, x, ms, ps, e),
              tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}
            hb
          %Equal.sym(Bool, U32.is_zero(c), False{}, hz) :
            {SS.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
          K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()),
            {SS.V.keep(False{}, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
              e => SS.V.tm(1n+f2, x, meta, m, p, e),
              tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
            +hr =>
              +et1 = vm.u32_eq_ok(Hp.Tg(m, c), Mc.T.ref(), hr)
              +hb1 : {Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)) == Some{t} : Maybe<&2, Bk.Term>} =
                (%et1 : {Hp.V.build(U32.to_nat(_), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                  e => Hp.V.tm(1n+f2, x, ms, ps, e),
                  tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                    Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k)) == Some{t} : Maybe<&2, Bk.Term>}; hb0)
              %Equal.sym(U32, Hp.Tg(m, c), Mc.T.ref(), et1) :
                {SS.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                  e => SS.V.tm(1n+f2, x, meta, m, p, e),
                  tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                    SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k)), x, meta, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
              vm.v_tm_from_strip_ref(x, meta, m, c, d, t, rm, hz, hr, hb1, hc),
            +hn =>
              +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
                K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()),
                  {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                  +hf => Empty.absurd({U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool},
                    vm.build_some_u_ne_free(Hp.Tg(m, c), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)), t,
                      e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                      e => Hp.V.tm(1n+f2, x, ms, ps, e),
                      tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                        Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k), hb0, hf)),
                  +hnf => hnf)
              +ep = vm.strip_fd3_non_ref(m, c, hn, hnf)
              +e2 = vm.strip_fd2(m, c)
              +hnr : {vm.is_ref_mb(Some{t}) == False{} : Bool} =
                (%hb0 : {vm.is_ref_mb(_) == False{} : Bool}
                 vm.v_build_not_ref(U32.to_nat(Hp.Tg(m, c)), x, ms, c, d, Hp.V.quan(Hp.Qn(m, c)),
                   e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                   e => Hp.V.tm(1n+f2, x, ms, ps, e),
                   tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                     Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k),
                   tg => d1 => d2 => k => hk =>
                     vm.aux_not_ref(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                       Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k, hk),
                   vm.u32_to_nat_ne1(Hp.Tg(m, c), hn)))
              vm.v_tm_from_strip_nonref(x, meta, m, c, d, t, hn, hnf, hnr, U32.to_nat(Hp.Tg(m, c)), {==},
                e => Hp.V.tm(1n+f2, x, ms, Hp.Fd(2n, ms, c), e),
                e => SS.V.tm(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e),
                e => Hp.V.tm(1n+f2, x, ms, ps, e),
                e => SS.V.tm(1n+f2, x, meta, m, p, e),
                tg => d1 => d2 => k => Hp.V.aux(ms, ps, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, ps), d1),
                  Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, ps), d2), k),
                tg => d1 => d2 => k => Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                  SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k),
                e => u => he =>
                  vm.v_tm.from_strip(1n+f2, x, meta, m, Hp.Fd(2n, m, c), e, u, rm,
                    (%e2 : {Hp.V.tm(1n+f2, x, ms, _, e) == Some{u} : Maybe<&2, Bk.Term>}; he)),
                e => u => he =>
                  vm.v_tm.from_strip(1n+f2, x, meta, m, p, e, u, rm,
                    (%ep : {Hp.V.tm(1n+f2, x, ms, _, e) == Some{u} : Maybe<&2, Bk.Term>}; he)),
                tg => d1 => d2 => k => u => +htgn1 => +htgfree => he =>
                  +he0 : {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                    Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k) == Some{u} : Maybe<&2, Bk.Term>} =
                    (%ep : {Hp.V.aux(ms, _, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, _), d1),
                      Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, _), d2), k) == Some{u} : Maybe<&2, Bk.Term>}; he)
                  K.bool.case(U32.is_eq(Hp.Tg(m, p), Mc.K.free()),
                    @k0:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
                      {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                        Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>} ->
                      {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                        SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                    +hfkp => k0 => he1 =>
                      +htag = vm.aux_some_tag(ms, p, tg,
                        Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                        Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0, u, he1)
                      +etg = vm.u32_eq_ok(Hp.Tg(m, p), Mc.K.free(), hfkp)
                      +etgs = Equal.trans(U32, Hp.Tg(ms, p), Hp.Tg(m, p), Mc.K.free(), vm.strip_tg(m, p), etg)
                      +hmsTrue : {U32.is_eq(Hp.Tg(ms, p), Mc.K.free()) == True{} : Bool} =
                        vm.u32_eq_of(Hp.Tg(ms, p), Mc.K.free(), etgs)
                      +hmsFalse = vm.u32_ne_of_eq_ne(Hp.Tg(ms, p), tg, Mc.K.free(), htag, htgfree)
                      Empty.absurd(
                        {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                          SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                        K.bool.tf2(Empty, U32.is_eq(Hp.Tg(ms, p), Mc.K.free()), hmsTrue, hmsFalse)),
                    +hnkp => k0 => he1 =>
                      K.bool.case(U32.is_eq(Hp.Tg(m, p), Mc.T.ref()),
                        @k0:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
                          {Hp.V.aux(ms, p, tg, Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>} ->
                          {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k0) == Some{u} : Maybe<&2, Bk.Term>},
                        +hpr0 => k00 => he10 =>
                          +echk : {Hp.V.aux.chk(ms, p, tg) == False{} : Bool} =
                            Equal.trans(Bool, Hp.V.aux.chk(ms, p, tg), Hp.V.aux.chk(m, p, tg), False{},
                              vm.strip_v_aux_chk(m, p, tg), vm.v_aux_chk_ref_false(m, p, tg, hpr0, htgn1))
                          vm.v_aux_false(
                            {Hp.V.aux(m, p, tg, SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                              SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2), k00) == Some{u} : Maybe<&2, Bk.Term>},
                            ms, p, tg,
                            Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2),
                            k00, u, echk, he10),
                        +hpn0 => k00 => he10 =>
                          vm.v_aux_mono(ms, m, p, tg,
                            Hp.V.tm(f2, x, ms, Hp.Fd(2n, ms, p), d1),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(2n, m, p), d1),
                            Hp.V.tm(f2, x, ms, Hp.Fd(3n, ms, p), d2),
                            SS.V.tm(f2, x, meta, m, Hp.Fd(3n, m, p), d2),
                            k00, u, vm.strip_v_aux_chk(m, p, tg),
                            a => ha =>
                              vm.v_tm.from_strip(f2, x, meta, m, Hp.Fd(2n, m, p), d1, a, rm,
                                (%vm.strip_fd2(m, p) : {Hp.V.tm(f2, x, ms, _, d1) == Some{a} : Maybe<&2, Bk.Term>}; ha)),
                            b => hb1 =>
                              vm.v_tm.from_strip(f2, x, meta, m, Hp.Fd(3n, m, p), d2, b, rm,
                                (%vm.strip_fd3_non_ref(m, p, hpn0, hnkp) : {Hp.V.tm(f2, x, ms, _, d2) == Some{b} : Maybe<&2, Bk.Term>}; hb1)),
                            he10))(k0, he1)
                  )(k, he0),
                hb0, hc)))

# V.is lifting between SS.V.tm and Hp.V.tm
def vm.v_is_lift(-R: Type, ma: Maybe<&2, Bk.Term>, +mb: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +h: {Hp.V.is(ma, t) == True{} : Bool},
  f: @+u:Bk.Term -> {ma == Some{u} : Maybe<&2, Bk.Term>} -> {mb == Some{u} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(mb, t) == True{} : Bool}:
  match ma:
    case None{}:
      K.bool.ff({Hp.V.is(mb, t) == True{} : Bool}, h)
    case Some{+u}:
      %Equal.sym(Maybe<&2, Bk.Term>, mb, Some{u}, f(u, {==})) : {Hp.V.is(_, t) == True{} : Bool}
      h

def vm.v_tm.to_strip_is(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +h: {Hp.V.is(SS.V.tm(g, x, meta, m, c, d), t) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.tm(g, x, StripCells(m), c, d), t) == True{} : Bool}:
  vm.v_is_lift(Unit, SS.V.tm(g, x, meta, m, c, d), Hp.V.tm(g, x, StripCells(m), c, d), t, h,
    +u => +hu => vm.v_tm.to_strip(g, x, meta, m, c, d, u, mp, hu))

def vm.v_tm.from_strip_is(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.V.is(Hp.V.tm(g, x, StripCells(m), c, d), t) == True{} : Bool}) ->
  {Hp.V.is(SS.V.tm(g, x, meta, m, c, d), t) == True{} : Bool}:
  vm.v_is_lift(Unit, Hp.V.tm(g, x, StripCells(m), c, d), SS.V.tm(g, x, meta, m, c, d), t, h,
    +u => +hu => vm.v_tm.from_strip(g, x, meta, m, c, d, u, rm, hu))

# Word.inc on a < b never wraps: to_nat(inc a) == 1 + to_nat(a), and inc a <= b
def vm.cmp_fin_lt_cases(a: Bool, b: Bool, c: Cmp) ->
  {Cmp.is_lt(Word.cmp.fin(a, b, c)) ==
    Bool.pick(Bool, Cmp.is_eq(c), Bool.and(Bool.not(a), b), Cmp.is_lt(c)) : Bool}:
  match a b c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def vm.cmp_fin_le_cases(a: Bool, b: Bool, c: Cmp) ->
  {Cmp.is_le(Word.cmp.fin(a, b, c)) ==
    Bool.pick(Bool, Cmp.is_eq(c), Bool.or(Bool.not(a), b), Cmp.is_lt(c)) : Bool}:
  match a b c:
    case False{} False{} LT{}: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} True{} LT{}: {==}
    case False{} True{} EQ{}: {==}
    case False{} True{} GT{}: {==}
    case True{} False{} LT{}: {==}
    case True{} False{} EQ{}: {==}
    case True{} False{} GT{}: {==}
    case True{} True{} LT{}: {==}
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

def vm.cmp_is_eq_of_lt(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.bool.ff({True{} == False{} : Bool}, h)
    case GT{}: K.bool.ff({False{} == False{} : Bool}, h)

def vm.cmp_is_le_of_lt(c: Cmp, +h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.bool.ff({True{} == True{} : Bool}, h)
    case GT{}: K.bool.ff({False{} == True{} : Bool}, h)

def vm.cmp_is_lt_of_le_ne(c: Cmp, +hle: {Cmp.is_le(c) == True{} : Bool}, +hne: {Cmp.is_eq(c) == False{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.bool.tf({False{} == True{} : Bool}, hne)
    case GT{}: K.bool.ff({False{} == True{} : Bool}, hle)

def vm.word_inc_nat_lt(n: Nat, a: Word(n), b: Word(n), +hlt: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, a)) == 1n+Word.to_nat(n, a) : Nat}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          K.bool.ff({0n == 1n : Nat}, hlt)
    case 1n++p:
      match a b:
        case WCon{False{}, +at} WCon{_, _}:
          {==}
        case WCon{True{}, +at} WCon{+bb, +bt}:
          +hlt0 : {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Bool.and(False{}, bb), Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool} =
            (%vm.cmp_fin_lt_cases(True{}, bb, Word.cmp(p, at, bt)) : {_ == True{} : Bool}; hlt)
          +htlt : {Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool} =
            K.bool.case(Cmp.is_eq(Word.cmp(p, at, bt)), {Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool},
              +heq => K.bool.ff({Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool},
                (%heq : {Bool.pick(Bool, _, False{}, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hlt0)),
              +hne => (%hne : {Bool.pick(Bool, _, False{}, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hlt0))
          Equal.cong(Nat, Nat, Nat.double, Word.to_nat(p, Word.inc(p, at)), 1n+Word.to_nat(p, at),
            vm.word_inc_nat_lt(p, at, bt, htlt))

def vm.word_inc_le_lt(n: Nat, a: Word(n), b: Word(n), +hlt: {Cmp.is_lt(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp(n, Word.inc(n, a), b)) == True{} : Bool}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n++p:
      match a b:
        case WCon{False{}, +at} WCon{+bb, +bt}:
          +hlt0 : {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), bb, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool} =
            (%vm.cmp_fin_lt_cases(False{}, bb, Word.cmp(p, at, bt)) : {_ == True{} : Bool}; hlt)
          %Equal.sym(Bool, Cmp.is_le(Word.cmp.fin(True{}, bb, Word.cmp(p, at, bt))),
            Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), bb, Cmp.is_lt(Word.cmp(p, at, bt))),
            vm.cmp_fin_le_cases(True{}, bb, Word.cmp(p, at, bt))) : {_ == True{} : Bool}
          hlt0
        case WCon{True{}, +at} WCon{+bb, +bt}:
          +hlt0 : {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), False{}, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool} =
            (%vm.cmp_fin_lt_cases(True{}, bb, Word.cmp(p, at, bt)) : {_ == True{} : Bool}; hlt)
          +htlt : {Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool} =
            K.bool.case(Cmp.is_eq(Word.cmp(p, at, bt)), {Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool},
              +heq => K.bool.ff({Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool},
                (%heq : {Bool.pick(Bool, _, False{}, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hlt0)),
              +hne => (%hne : {Bool.pick(Bool, _, False{}, Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hlt0))
          +hle = vm.word_inc_le_lt(p, at, bt, htlt)
          %Equal.sym(Bool, Cmp.is_le(Word.cmp.fin(False{}, bb, Word.cmp(p, Word.inc(p, at), bt))),
            Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, Word.inc(p, at), bt)), True{}, Cmp.is_lt(Word.cmp(p, Word.inc(p, at), bt))),
            vm.cmp_fin_le_cases(False{}, bb, Word.cmp(p, Word.inc(p, at), bt))) : {_ == True{} : Bool}
          K.bool.case(Cmp.is_eq(Word.cmp(p, Word.inc(p, at), bt)),
            {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, Word.inc(p, at), bt)), True{}, Cmp.is_lt(Word.cmp(p, Word.inc(p, at), bt))) == True{} : Bool},
            +heq => (%Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, Word.inc(p, at), bt)), True{}, heq) : {Bool.pick(Bool, _, True{}, Cmp.is_lt(Word.cmp(p, Word.inc(p, at), bt))) == True{} : Bool}; {==}),
            +hne => (%Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, Word.inc(p, at), bt)), False{}, hne) : {Bool.pick(Bool, _, True{}, Cmp.is_lt(Word.cmp(p, Word.inc(p, at), bt))) == True{} : Bool}
              vm.cmp_is_lt_of_le_ne(Word.cmp(p, Word.inc(p, at), bt), hle, hne)))

def vm.u32_inc_nat_lt(a: U32, b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{aw} U32{bw}:
      vm.word_inc_nat_lt(32n, aw, bw, hlt)

def vm.u32_inc_le_lt(a: U32, b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  match a b:
    case U32{aw} U32{bw}:
      vm.word_inc_le_lt(32n, aw, bw, hlt)

def vm.u32_lt_of_le_ne(a: U32, b: U32, +hle: {U32.is_le(a, b) == True{} : Bool}, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {U32.is_lt(a, b) == True{} : Bool}:
  match a b:
    case U32{aw} U32{bw}:
      vm.cmp_is_lt_of_le_ne(Word.cmp(32n, aw, bw), hle, hne)

def vm.nat_add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+p: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, vm.nat_add_zero(p))

def vm.nat_lt_irrefl(a: Nat, +h: {Nat.is_lt(a, a) == True{} : Bool}) -> Empty:
  match a:
    case 0n: K.bool.ff(Empty, h)
    case 1n+p: vm.nat_lt_irrefl(p, h)

def vm.nat_le_succ_r(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: K.bool.ff({Nat.is_le(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: vm.nat_le_succ_r(ap, bp, h)

def vm.nat_double_le_bits(a: Nat, b: Nat, ab: Bool, bb: Bool, +h: {Nat.is_le(1n+a, b) == True{} : Bool}) ->
  {Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(a), Nat.double(a)), Bool.pick(Nat, bb, 1n+Nat.double(b), Nat.double(b))) == True{} : Bool}:
  match a b:
    case _ 0n:
      K.bool.ff({Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(a), Nat.double(a)), Bool.pick(Nat, bb, 1n, 0n)) == True{} : Bool}, h)
    case 0n 1n+bp:
      match ab bb:
        case False{} False{}: {==}
        case False{} True{}: {==}
        case True{} False{}: {==}
        case True{} True{}: {==}
    case 1n+ap 1n+bp:
      match ab bb:
        case False{} False{}: vm.nat_double_le_bits(ap, bp, False{}, False{}, h)
        case False{} True{}: vm.nat_double_le_bits(ap, bp, False{}, True{}, h)
        case True{} False{}: vm.nat_double_le_bits(ap, bp, True{}, False{}, h)
        case True{} True{}: vm.nat_double_le_bits(ap, bp, True{}, True{}, h)

def vm.bit_or_le_double(ab: Bool, bb: Bool, +k: Nat, +hbits: {Bool.or(Bool.not(ab), bb) == True{} : Bool}) ->
  {Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(k), Nat.double(k)), Bool.pick(Nat, bb, 1n+Nat.double(k), Nat.double(k))) == True{} : Bool}:
  match ab bb:
    case False{} False{}: vm.nat_le_refl(Nat.double(k))
    case False{} True{}: vm.nat_le_succ_r(Nat.double(k), Nat.double(k), vm.nat_le_refl(Nat.double(k)))
    case True{} True{}: vm.nat_le_refl(Nat.double(k))
    case True{} False{}: K.bool.ff({Nat.is_le(1n+Nat.double(k), Nat.double(k)) == True{} : Bool}, hbits)

def vm.word_to_nat_step(+p: Nat, ab: Bool, +at: Word(p)) ->
  {Word.to_nat(1n+p, WCon{ab, at}) == Bool.pick(Nat, ab, 1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, at))) : Nat}:
  match ab:
    case False{}: {==}
    case True{}: {==}

def vm.nat_le_of_word_le(n: Nat, a: Word(n), b: Word(n), +hle: {Cmp.is_le(Word.cmp(n, a, b)) == True{} : Bool}) ->
  {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, b)) == True{} : Bool}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: {==}
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +hle0 : {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool} =
            (%vm.cmp_fin_le_cases(ab, bb, Word.cmp(p, at, bt)) : {_ == True{} : Bool}; hle)
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{ab, at}), Bool.pick(Nat, ab, 1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, at))), vm.word_to_nat_step(p, ab, at)) :
            {Nat.is_le(_, Word.to_nat(1n+p, WCon{bb, bt})) == True{} : Bool}
          %Equal.sym(Nat, Word.to_nat(1n+p, WCon{bb, bt}), Bool.pick(Nat, bb, 1n+Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, bt))), vm.word_to_nat_step(p, bb, bt)) :
            {Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, at))), _) == True{} : Bool}
          K.bool.case(Cmp.is_eq(Word.cmp(p, at, bt)),
            {Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(Word.to_nat(p, at)), Nat.double(Word.to_nat(p, at))),
              Bool.pick(Nat, bb, 1n+Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, bt)))) == True{} : Bool},
            +heq =>
              +et = vm.word_cmp_ok(p, at, bt, heq)
              +hbits : {Bool.or(Bool.not(ab), bb) == True{} : Bool} =
                (%heq : {Bool.pick(Bool, _, Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hle0)
              %Equal.sym(Word(p), at, bt, et) :
                {Nat.is_le(Bool.pick(Nat, ab, 1n+Nat.double(Word.to_nat(p, _)), Nat.double(Word.to_nat(p, _))),
                  Bool.pick(Nat, bb, 1n+Nat.double(Word.to_nat(p, bt)), Nat.double(Word.to_nat(p, bt)))) == True{} : Bool}
              vm.bit_or_le_double(ab, bb, Word.to_nat(p, bt), hbits),
            +hne =>
              +htlt : {Cmp.is_lt(Word.cmp(p, at, bt)) == True{} : Bool} =
                (%hne : {Bool.pick(Bool, _, Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == True{} : Bool}; hle0)
              +ht_inc_le = vm.nat_le_of_word_le(p, Word.inc(p, at), bt, vm.word_inc_le_lt(p, at, bt, htlt))
              +ht_s_le : {Nat.is_le(1n+Word.to_nat(p, at), Word.to_nat(p, bt)) == True{} : Bool} =
                (%vm.word_inc_nat_lt(p, at, bt, htlt) : {Nat.is_le(_, Word.to_nat(p, bt)) == True{} : Bool}; ht_inc_le)
              vm.nat_double_le_bits(Word.to_nat(p, at), Word.to_nat(p, bt), ab, bb, ht_s_le))

def vm.u32_le_to_nat(a: U32, b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{aw} U32{bw}:
      vm.nat_le_of_word_le(32n, aw, bw, h)

def vm.nat_lt_succ_of_le(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: K.bool.ff({Nat.is_lt(1n+ap, 1n) == True{} : Bool}, h)
    case 1n+ap 1n+bp: vm.nat_lt_succ_of_le(ap, bp, h)

def vm.nat_lt_of_le_sub(a: Nat, b: Nat, c: Nat, +hle: {Nat.is_le(a, b) == True{} : Bool}, +hbc: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_lt(b, Nat.add(a, 1n+Nat.sub(c, a))) == True{} : Bool}:
  match a b c:
    case 0n _ 0n:
      vm.nat_lt_succ_of_le(b, 0n, hbc)
    case 0n _ 1n+cp:
      vm.nat_lt_succ_of_le(b, 1n+cp, hbc)
    case 1n+ap 0n _:
      K.bool.ff({Nat.is_lt(0n, Nat.add(1n+ap, 1n+Nat.sub(c, 1n+ap))) == True{} : Bool}, hle)
    case 1n+ap 1n+bp 0n:
      K.bool.ff({Nat.is_lt(1n+bp, Nat.add(1n+ap, 1n+Nat.sub(0n, 1n+ap))) == True{} : Bool}, hbc)
    case 1n+ap 1n+bp 1n+cp:
      vm.nat_lt_of_le_sub(ap, bp, cp, hle, hbc)

def vm.nat_lt_not_le(a: Nat, b: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, a) == True{} : Bool}) -> Empty:
  match a b:
    case 0n 0n: K.bool.ff(Empty, h2)
    case 0n 1n+_: K.bool.ff(Empty, h2)
    case 1n+_ 0n: K.bool.ff(Empty, h1)
    case 1n+ap 1n+bp: vm.nat_lt_not_le(ap, bp, h1, h2)

def vm.agree_go_cell(n: Nat, +base: U32, +c: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hag: {I.ImgOK.agree.go(n, base, m1, m2) == True{} : Bool},
  +hlo: {U32.is_le(base, c) == True{} : Bool},
  +hhi: {Nat.is_lt(U32.to_nat(c), Nat.add(U32.to_nat(base), n)) == True{} : Bool}) ->
  {Hp.V.same(m1, m2, c) == True{} : Bool}:
  match n:
    case 0n:
      +hlt : {Nat.is_lt(U32.to_nat(c), U32.to_nat(base)) == True{} : Bool} =
        (%vm.nat_add_zero(U32.to_nat(base)) : {Nat.is_lt(U32.to_nat(c), _) == True{} : Bool}; hhi)
      Empty.absurd({Hp.V.same(m1, m2, c) == True{} : Bool},
        vm.nat_lt_not_le(U32.to_nat(base), U32.to_nat(c), vm.u32_le_to_nat(base, c, hlo), hlt))
    case 1n++j:
      +hs = vm.and_l(Hp.V.same(m1, m2, base), I.ImgOK.agree.go(j, U32.inc(base), m1, m2), hag)
      +hr = vm.and_r(Hp.V.same(m1, m2, base), I.ImgOK.agree.go(j, U32.inc(base), m1, m2), hag)
      K.bool.case(U32.is_eq(base, c), {Hp.V.same(m1, m2, c) == True{} : Bool},
        +heq => (%vm.u32_eq_ok(base, c, heq) : {Hp.V.same(m1, m2, _) == True{} : Bool}; hs),
        +hne =>
          +hlt = vm.u32_lt_of_le_ne(base, c, hlo, hne)
          +hlo2 = vm.u32_inc_le_lt(base, c, hlt)
          +einc = vm.u32_inc_nat_lt(base, c, hlt)
          +hhi2 : {Nat.is_lt(U32.to_nat(c), Nat.add(U32.to_nat(U32.inc(base)), j)) == True{} : Bool} =
            %Equal.sym(Nat, U32.to_nat(U32.inc(base)), 1n+U32.to_nat(base), einc) : {Nat.is_lt(U32.to_nat(c), Nat.add(_, j)) == True{} : Bool}
            %vm.nat_add_succ_r(U32.to_nat(base), j) : {Nat.is_lt(U32.to_nat(c), _) == True{} : Bool}
            hhi
          vm.agree_go_cell(j, U32.inc(base), c, m1, m2, hr, hlo2, hhi2))

def vm.nat_le_succ_contra(a: Nat, +h: {Nat.is_le(1n+a, a) == True{} : Bool}) -> Empty:
  match a:
    case 0n: K.bool.ff(Empty, h)
    case 1n+p: vm.nat_le_succ_contra(p, h)

def vm.bit_or_false_and(ab: Bool, bb: Bool, +hbits: {Bool.or(Bool.not(ab), bb) == False{} : Bool}) ->
  {Bool.and(Bool.not(bb), ab) == True{} : Bool}:
  match ab bb:
    case True{} False{}: {==}
    case False{} _: K.bool.tf({Bool.and(Bool.not(bb), False{}) == True{} : Bool}, hbits)
    case True{} True{}: K.bool.tf({False{} == True{} : Bool}, hbits)

def vm.cmp_not_le_of_ne_nlt(c: Cmp, +hne: {Cmp.is_eq(c) == False{} : Bool}, +hnlt: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_le(c) == False{} : Bool}:
  match c:
    case GT{}: {==}
    case LT{}: K.bool.tf({True{} == False{} : Bool}, hnlt)
    case EQ{}: K.bool.tf({True{} == False{} : Bool}, hne)

def vm.cmp_gt_to_lt(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_le(Word.cmp(n, a, b)) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp(n, b, a)) == True{} : Bool}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}: K.bool.tf({False{} == True{} : Bool}, h)
    case 1n++p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +h0 : {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == False{} : Bool} =
            (%vm.cmp_fin_le_cases(ab, bb, Word.cmp(p, at, bt)) : {_ == False{} : Bool}; h)
          %Equal.sym(Bool, Cmp.is_lt(Word.cmp.fin(bb, ab, Word.cmp(p, bt, at))),
            Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, bt, at)), Bool.and(Bool.not(bb), ab), Cmp.is_lt(Word.cmp(p, bt, at))),
            vm.cmp_fin_lt_cases(bb, ab, Word.cmp(p, bt, at))) : {_ == True{} : Bool}
          K.bool.case(Cmp.is_eq(Word.cmp(p, at, bt)),
            {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, bt, at)), Bool.and(Bool.not(bb), ab), Cmp.is_lt(Word.cmp(p, bt, at))) == True{} : Bool},
            +heq =>
              +et = vm.word_cmp_ok(p, at, bt, heq)
              +hbits : {Bool.or(Bool.not(ab), bb) == False{} : Bool} =
                (%heq : {Bool.pick(Bool, _, Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == False{} : Bool}; h0)
              +heqr : {Cmp.is_eq(Word.cmp(p, bt, at)) == True{} : Bool} =
                %Equal.sym(Word(p), at, bt, et) : {Cmp.is_eq(Word.cmp(p, bt, _)) == True{} : Bool}
                %Equal.sym(Cmp, Word.cmp(p, bt, bt), EQ{}, vm.word_cmp_refl(p, bt)) : {Cmp.is_eq(_) == True{} : Bool}
                {==}
              %Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, bt, at)), True{}, heqr) :
                {Bool.pick(Bool, _, Bool.and(Bool.not(bb), ab), Cmp.is_lt(Word.cmp(p, bt, at))) == True{} : Bool}
              vm.bit_or_false_and(ab, bb, hbits),
            +hne =>
              +hnlt : {Cmp.is_lt(Word.cmp(p, at, bt)) == False{} : Bool} =
                (%hne : {Bool.pick(Bool, _, Bool.or(Bool.not(ab), bb), Cmp.is_lt(Word.cmp(p, at, bt))) == False{} : Bool}; h0)
              +hnle = vm.cmp_not_le_of_ne_nlt(Word.cmp(p, at, bt), hne, hnlt)
              +hrlt = vm.cmp_gt_to_lt(p, at, bt, hnle)
              +hrneq = vm.cmp_is_eq_of_lt(Word.cmp(p, bt, at), hrlt)
              %Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, bt, at)), False{}, hrneq) :
                {Bool.pick(Bool, _, Bool.and(Bool.not(bb), ab), Cmp.is_lt(Word.cmp(p, bt, at))) == True{} : Bool}
              hrlt)

def vm.u32_gt_to_inc_le(a: U32, b: U32, +h: {U32.is_le(a, b) == False{} : Bool}) ->
  {U32.is_le(U32.inc(b), a) == True{} : Bool}:
  match a b:
    case U32{+aw} U32{+bw}:
      vm.word_inc_le_lt(32n, bw, aw, vm.cmp_gt_to_lt(32n, aw, bw, h))

def vm.word_zero_le(n: Nat, w: Word(n)) -> {Cmp.is_le(Word.cmp(n, K.word.zero(n), w)) == True{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}: {==}
    case 1n++p:
      match w:
        case WCon{+b, +t}:
          +hl = vm.word_zero_le(p, t)
          %Equal.sym(Bool, Cmp.is_le(Word.cmp.fin(False{}, b, Word.cmp(p, K.word.zero(p), t))),
            Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, K.word.zero(p), t)), True{}, Cmp.is_lt(Word.cmp(p, K.word.zero(p), t))),
            vm.cmp_fin_le_cases(False{}, b, Word.cmp(p, K.word.zero(p), t))) : {_ == True{} : Bool}
          K.bool.case(Cmp.is_eq(Word.cmp(p, K.word.zero(p), t)),
            {Bool.pick(Bool, Cmp.is_eq(Word.cmp(p, K.word.zero(p), t)), True{}, Cmp.is_lt(Word.cmp(p, K.word.zero(p), t))) == True{} : Bool},
            +heq => (%Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, K.word.zero(p), t)), True{}, heq) : {Bool.pick(Bool, _, True{}, Cmp.is_lt(Word.cmp(p, K.word.zero(p), t))) == True{} : Bool}; {==}),
            +hne => (%Equal.sym(Bool, Cmp.is_eq(Word.cmp(p, K.word.zero(p), t)), False{}, hne) : {Bool.pick(Bool, _, True{}, Cmp.is_lt(Word.cmp(p, K.word.zero(p), t))) == True{} : Bool}
              vm.cmp_is_lt_of_le_ne(Word.cmp(p, K.word.zero(p), t), hl, hne)))

def vm.u32_zero_le(c: U32) -> {U32.is_le(0, c) == True{} : Bool}:
  match c:
    case U32{w}: vm.word_zero_le(32n, w)

def vm.u32_nz_to_ge1(+c: U32, +hnz: {Bool.not(U32.is_zero(c)) == True{} : Bool}) ->
  {U32.is_le(1, c) == True{} : Bool}:
  +hf : {U32.is_eq(0, c) == False{} : Bool} =
    K.bool.case(U32.is_eq(0, c), {U32.is_eq(0, c) == False{} : Bool},
      +heq =>
        +ec0 = Equal.sym(U32, 0, c, vm.u32_eq_ok(0, c, heq))
        K.bool.ff({U32.is_eq(0, c) == False{} : Bool}, (%ec0 : {Bool.not(U32.is_zero(_)) == True{} : Bool}; hnz)),
      +hne => hne)
  vm.u32_inc_le_lt(0, c, vm.u32_lt_of_le_ne(0, c, vm.u32_zero_le(c), hf))

def vm.nat_le_trans(a: Nat, b: Nat, c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool}, +h2: {Nat.is_le(b, c) == True{} : Bool}) ->
  {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ 0n: {==}
    case 0n _ 1n+_: {==}
    case 1n+ap 0n _: K.bool.ff({Nat.is_le(1n+ap, c) == True{} : Bool}, h1)
    case 1n+_ 1n+_ 0n: K.bool.ff({False{} == True{} : Bool}, h2)
    case 1n+ap 1n+bp 1n+cp: vm.nat_le_trans(ap, bp, cp, h1, h2)

def vm.nat_sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def vm.nat_sub_pred_step(k: Nat, m: Nat, +h: {Nat.is_le(1n+k, m) == True{} : Bool}) ->
  {Nat.sub(m, k) == 1n+Nat.sub(m, 1n+k) : Nat}:
  match k m:
    case _ 0n: K.bool.ff({Nat.sub(0n, k) == 1n+Nat.sub(0n, 1n+k) : Nat}, h)
    case 0n 1n+mp: Equal.cong(Nat, Nat, z => 1n+z, mp, Nat.sub(mp, 0n), Equal.sym(Nat, Nat.sub(mp, 0n), mp, vm.nat_sub_zero(mp)))
    case 1n+kp 1n+mp: vm.nat_sub_pred_step(kp, mp, h)

def vm.nat_sub_307_308(+im: Nat, +h: {Nat.is_le(308n, im) == True{} : Bool}) ->
  {Nat.sub(im, 307n) == 1n+Nat.sub(im, 308n) : Nat}:
  vm.nat_sub_pred_step(307n, im, h)

def vm.nat_lt_of_le_307(+c: Nat, +im: Nat, +h308: {Nat.is_le(308n, c) == True{} : Bool}, +him: {Nat.is_le(c, im) == True{} : Bool}) ->
  {Nat.is_lt(c, Nat.add(308n, Nat.sub(im, 307n))) == True{} : Bool}:
  +hsub : {Nat.sub(im, 307n) == 1n+Nat.sub(im, 308n) : Nat} =
    vm.nat_sub_307_308(im, vm.nat_le_trans(308n, c, im, h308, him))
  %Equal.sym(Nat, Nat.sub(im, 307n), 1n+Nat.sub(im, 308n), hsub) : {Nat.is_lt(c, Nat.add(308n, _)) == True{} : Bool}
  vm.nat_lt_of_le_sub(308n, c, im, h308, him)

def vm.agree_cell_non_tbl(+x: Hp.Cx, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool},
  +hnz: {Bool.not(U32.is_zero(c)) == True{} : Bool},
  +hle: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +hout: {U32.is_le(c, 282) || U32.is_le(308, c) == True{} : Bool}) ->
  {Hp.V.same(m1, m2, c) == True{} : Bool}:
  +hnlt : {U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool} =
    K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool},
      +hlt =>
        +hinc = vm.u32_inc_le_lt(Hp.Cx.im(x), 307, hlt)
        +en = vm.u32_inc_nat_lt(Hp.Cx.im(x), 307, hlt)
        +h1 : {Nat.is_le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(307)) == True{} : Bool} =
          (%en : {Nat.is_le(_, U32.to_nat(307)) == True{} : Bool}; vm.u32_le_to_nat(U32.inc(Hp.Cx.im(x)), 307, hinc))
        +h2 = vm.u32_le_to_nat(307, Hp.Cx.im(x), h307)
        Empty.absurd({U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool},
          vm.nat_le_succ_contra(U32.to_nat(Hp.Cx.im(x)),
            vm.nat_le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(307), U32.to_nat(Hp.Cx.im(x)), h1, h2))),
      +hf => hf)
  +hrest : {I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2) == True{} : Bool} =
    (%hnlt : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2)) == True{} : Bool}; I.ImgOK.agree.unf(x, m1, m2, hag))
  +h12 = vm.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), hrest)
  +hbod = vm.and_r(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), hrest)
  +hpre = vm.and_l(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), h12)
  K.bool.case(U32.is_le(c, 282), {Hp.V.same(m1, m2, c) == True{} : Bool},
    +h282 =>
      vm.agree_go_cell(282n, 1, c, m1, m2, hpre, vm.u32_nz_to_ge1(c, hnz),
        vm.nat_lt_of_le_sub(1n, U32.to_nat(c), 282n, vm.u32_le_to_nat(1, c, vm.u32_nz_to_ge1(c, hnz)), vm.u32_le_to_nat(c, 282, h282))),
    +hg282 =>
      +h308 : {U32.is_le(308, c) == True{} : Bool} = (%hg282 : {Bool.or(_, U32.is_le(308, c)) == True{} : Bool}; hout)
      vm.agree_go_cell(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), c, m1, m2, hbod, h308,
        vm.nat_lt_of_le_307(U32.to_nat(c), U32.to_nat(Hp.Cx.im(x)), vm.u32_le_to_nat(308, c, h308), vm.u32_le_to_nat(c, Hp.Cx.im(x), hle))))

def vm.ref_meta_entry.agree(+x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32, t: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool},
  +he: {RefMetaOk.entry(x, meta, m1, c, t) == True{} : Bool}) ->
  {RefMetaOk.entry(x, meta, m2, c, t) == True{} : Bool}:
  match t:
    case Bk.Term.Ref{+k}:
      K.bool.case(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)),
        {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
          ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
           (Bool.not(U32.is_eq(Hp.Tg(m2, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m2, c), k))) == True{} : Bool},
        +hin =>
          +hnz = vm.and_l(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hin)
          +hle = vm.and_r(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hin)
          +hbody : {(U32.is_le(c, 282) || U32.is_le(308, c)) &&
            (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k)) == True{} : Bool} =
            (%hin : {Bool.not(_) || ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
              (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k))) == True{} : Bool}; he)
          +hout = vm.and_l(U32.is_le(c, 282) || U32.is_le(308, c),
            Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m1, c), k), hbody)
          +hsame = vm.agree_cell_non_tbl(x, m1, m2, c, h307, hag, hnz, hle, hout)
          +e0 = vm.v_same_f0(m1, m2, c, hsame)
          +e3 = vm.v_same_f3(m1, m2, c, hsame)
          %Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), e0) :
            {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
              ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
               (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m2, c), k))) == True{} : Bool}
          %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c), e3) :
            {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
              ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
               (Bool.not(U32.is_eq(Hp.Tg(m1, c), Mc.T.ref())) || SS.V.ref.meta(meta, _, k))) == True{} : Bool}
          he,
        +hout0 =>
          %Equal.sym(Bool, Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), False{}, hout0) :
            {Bool.not(_) || ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
              (Bool.not(U32.is_eq(Hp.Tg(m2, c), Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m2, c), k))) == True{} : Bool}
          {==})
    case Bk.Term.Var{_}:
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

def vm.ref_meta_go.agree(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +i: Nat,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hgo: {RefMetaOk.go(ts, x, meta, m1, i) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}) ->
  {RefMetaOk.go(ts, x, meta, m2, i) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +c = U32.inc(U32.from_nat(i))
      vm.and_i(RefMetaOk.entry(x, meta, m2, c, t), RefMetaOk.go(rest, x, meta, m2, 1n+i),
        vm.ref_meta_entry.agree(x, meta, m1, m2, c, t, h307, hag,
          vm.and_l(RefMetaOk.entry(x, meta, m1, c, t), RefMetaOk.go(rest, x, meta, m1, 1n+i), hgo)),
        vm.ref_meta_go.agree(rest, x, meta, m1, m2, 1n+i, h307,
          vm.and_r(RefMetaOk.entry(x, meta, m1, c, t), RefMetaOk.go(rest, x, meta, m1, 1n+i), hgo), hag))

def vm.tbl_f3_low.agree(n: Nat, +at: U32, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ht: {TblF3Low(n, at, m1) == True{} : Bool},
  +hag: {I.ImgOK.agree.tbl(n, at, m1, m2) == True{} : Bool}) ->
  {TblF3Low(n, at, m2) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++j:
      +ht1 = vm.and_l(U32.is_eq(U32.and(Hp.Fd(3n, m1, at), 255), Hp.Fd(3n, m1, at)), TblF3Low(j, U32.inc(at), m1), ht)
      +ht2 = vm.and_r(U32.is_eq(U32.and(Hp.Fd(3n, m1, at), 255), Hp.Fd(3n, m1, at)), TblF3Low(j, U32.inc(at), m1), ht)
      +p1 = U32.is_eq(Hp.Fd(1n, m2, at), Hp.Fd(1n, m1, at))
      +p2 = U32.is_eq(Hp.Fd(2n, m2, at), Hp.Fd(2n, m1, at))
      +p3 = U32.is_eq(Hp.Fd(3n, m2, at), Hp.Fd(3n, m1, at))
      +h123 = vm.and_l(p1 && p2 && p3, I.ImgOK.agree.tbl(j, U32.inc(at), m1, m2), hag)
      +hrest = vm.and_r(p1 && p2 && p3, I.ImgOK.agree.tbl(j, U32.inc(at), m1, m2), hag)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +e3 = vm.u32_eq_ok(Hp.Fd(3n, m2, at), Hp.Fd(3n, m1, at), h3)
      +g1 : {U32.is_eq(U32.and(Hp.Fd(3n, m2, at), 255), Hp.Fd(3n, m2, at)) == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(3n, m2, at), Hp.Fd(3n, m1, at), e3) : {U32.is_eq(U32.and(_, 255), _) == True{} : Bool}
        ht1
      vm.and_i(U32.is_eq(U32.and(Hp.Fd(3n, m2, at), 255), Hp.Fd(3n, m2, at)), TblF3Low(j, U32.inc(at), m2),
        g1, vm.tbl_f3_low.agree(j, U32.inc(at), m1, m2, ht2, hrest))

def vm.ref_meta.agree(+x: Hp.Cx, +meta: Mc.Img.Trie, +m1: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +rm: RefMetaOk(x, meta, m1),
  +hag: {I.ImgOK.agree(x, m1, m2) == True{} : Bool}) -> RefMetaOk(x, meta, m2):
  +h12 = vm.and_l(U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m1), RefMetaOk.go(Hp.Cx.img(x), x, meta, m1, 0n), rm)
  +hgo = vm.and_r(U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m1), RefMetaOk.go(Hp.Cx.img(x), x, meta, m1, 0n), rm)
  +h307 = vm.and_l(U32.is_le(307, Hp.Cx.im(x)), TblF3Low(25n, Mc.I.table(), m1), h12)
  +htbl1 = vm.and_r(U32.is_le(307, Hp.Cx.im(x)), TblF3Low(25n, Mc.I.table(), m1), h12)
  +hnlt : {U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool} =
    K.bool.case(U32.is_lt(Hp.Cx.im(x), 307), {U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool},
      +hlt =>
        +hinc = vm.u32_inc_le_lt(Hp.Cx.im(x), 307, hlt)
        +en = vm.u32_inc_nat_lt(Hp.Cx.im(x), 307, hlt)
        +ha : {Nat.is_le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(307)) == True{} : Bool} =
          (%en : {Nat.is_le(_, U32.to_nat(307)) == True{} : Bool}; vm.u32_le_to_nat(U32.inc(Hp.Cx.im(x)), 307, hinc))
        +hb = vm.u32_le_to_nat(307, Hp.Cx.im(x), h307)
        Empty.absurd({U32.is_lt(Hp.Cx.im(x), 307) == False{} : Bool},
          vm.nat_le_succ_contra(U32.to_nat(Hp.Cx.im(x)),
            vm.nat_le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(307), U32.to_nat(Hp.Cx.im(x)), ha, hb))),
      +hf => hf)
  +hrest : {I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2) == True{} : Bool} =
    (%hnlt : {Bool.or(_, I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2)) == True{} : Bool}; I.ImgOK.agree.unf(x, m1, m2, hag))
  +hag12 = vm.and_l(I.ImgOK.agree.go(282n, 1, m1, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2),
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m1, m2), hrest)
  +hag_tbl = vm.and_r(I.ImgOK.agree.go(282n, 1, m1, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m1, m2), hag12)
  +htbl2 = vm.tbl_f3_low.agree(25n, Mc.I.table(), m1, m2, htbl1, hag_tbl)
  vm.and_i(U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m2), RefMetaOk.go(Hp.Cx.img(x), x, meta, m2, 0n),
    vm.and_i(U32.is_le(307, Hp.Cx.im(x)), TblF3Low(25n, Mc.I.table(), m2), h307, htbl2),
    vm.ref_meta_go.agree(Hp.Cx.img(x), x, meta, m1, m2, 0n, h307, hgo, hag))

# ImgOK.bytes and ImgOK.table are invariant under StripCells
def vm.strip_img_bytes.go(n: Nat, +i: U32, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.bytes.go(n, i, StripCells(m)) == Hp.ImgOK.bytes.go(n, i, m) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +c = U32.add(Mc.I.cache(), i)
      +e0 = vm.strip_fd0(m, c)
      +e2 = vm.strip_fd2(m, c)
      +er = vm.strip_img_bytes.go(k, U32.inc(i), m)
      +ht : {U32.is_eq(Hp.Fd(0n, StripCells(m), c), U32.or(Mc.M.h.word(), Mc.F.static())) ==
        U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())) : Bool} =
        Equal.cong(U32, Bool, z => U32.is_eq(z, U32.or(Mc.M.h.word(), Mc.F.static())), Hp.Fd(0n, StripCells(m), c), Hp.Fd(0n, m, c), e0)
      +h2 : {U32.is_eq(Hp.Fd(2n, StripCells(m), c), 8) == U32.is_eq(Hp.Fd(2n, m, c), 8) : Bool} =
        Equal.cong(U32, Bool, z => U32.is_eq(z, 8), Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c), e2)
      K.bool.case(U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())),
        {Hp.ImgOK.bytes.go(1n+k, i, StripCells(m)) == Hp.ImgOK.bytes.go(1n+k, i, m) : Bool},
        +h0 =>
          +ef0 = vm.u32_eq_ok(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static()), h0)
          +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
            %Equal.sym(U32, Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static()), ef0) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}
            {==}
          +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
            %Equal.sym(U32, Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static()), ef0) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == False{} : Bool}
            {==}
          +e3 = vm.strip_fd3_non_ref(m, c, hnr, hnf)
          %Equal.sym(Bool, U32.is_eq(Hp.Fd(0n, StripCells(m), c), U32.or(Mc.M.h.word(), Mc.F.static())),
            U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())), ht) :
            {_ && U32.is_eq(Hp.Fd(2n, StripCells(m), c), 8) && U32.is_eq(Hp.Fd(3n, StripCells(m), c), i) &&
              Hp.ImgOK.bytes.go(k, U32.inc(i), StripCells(m)) == Hp.ImgOK.bytes.go(1n+k, i, m) : Bool}
          %Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, StripCells(m), c), 8), U32.is_eq(Hp.Fd(2n, m, c), 8), h2) :
            {U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())) && _ && U32.is_eq(Hp.Fd(3n, StripCells(m), c), i) &&
              Hp.ImgOK.bytes.go(k, U32.inc(i), StripCells(m)) == Hp.ImgOK.bytes.go(1n+k, i, m) : Bool}
          %Equal.sym(U32, Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c), e3) :
            {U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(_, i) &&
              Hp.ImgOK.bytes.go(k, U32.inc(i), StripCells(m)) == Hp.ImgOK.bytes.go(1n+k, i, m) : Bool}
          Equal.cong(Bool, Bool, z => U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), i) && z,
            Hp.ImgOK.bytes.go(k, U32.inc(i), StripCells(m)), Hp.ImgOK.bytes.go(k, U32.inc(i), m), er),
        +hf =>
          +hfs = Equal.trans(Bool, U32.is_eq(Hp.Fd(0n, StripCells(m), c), U32.or(Mc.M.h.word(), Mc.F.static())),
            U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())), False{}, ht, hf)
          %Equal.sym(Bool, U32.is_eq(Hp.Fd(0n, StripCells(m), c), U32.or(Mc.M.h.word(), Mc.F.static())), False{}, hfs) :
            {_ && U32.is_eq(Hp.Fd(2n, StripCells(m), c), 8) && U32.is_eq(Hp.Fd(3n, StripCells(m), c), i) &&
              Hp.ImgOK.bytes.go(k, U32.inc(i), StripCells(m)) == Hp.ImgOK.bytes.go(1n+k, i, m) : Bool}
          %Equal.sym(Bool, U32.is_eq(Hp.Fd(0n, m, c), U32.or(Mc.M.h.word(), Mc.F.static())), False{}, hf) :
            {False{} == (_ && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), i) && Hp.ImgOK.bytes.go(k, U32.inc(i), m)) : Bool}
          {==})

def vm.strip_img_bytes(n: Nat, +i: U32, +m: Cr.Cir.Cells) ->
  {Hp.ImgOK.bytes(n, i, StripCells(m)) == Hp.ImgOK.bytes(n, i, m) : Bool}:
  Equal.trans(Bool, Hp.ImgOK.bytes(n, i, StripCells(m)), Hp.ImgOK.bytes.go(n, i, StripCells(m)), Hp.ImgOK.bytes(n, i, m),
    Hp.ImgOK.bytes.eq(n, i, StripCells(m)),
    Equal.trans(Bool, Hp.ImgOK.bytes.go(n, i, StripCells(m)), Hp.ImgOK.bytes.go(n, i, m), Hp.ImgOK.bytes(n, i, m),
      vm.strip_img_bytes.go(n, i, m),
      Equal.sym(Bool, Hp.ImgOK.bytes(n, i, m), Hp.ImgOK.bytes.go(n, i, m), Hp.ImgOK.bytes.eq(n, i, m))))

def vm.strip_fd3_of_low(+m: Cr.Cir.Cells, +c: U32,
  +hlow: {U32.is_eq(U32.and(Hp.Fd(3n, m, c), 255), Hp.Fd(3n, m, c)) == True{} : Bool}) ->
  {Hp.Fd(3n, StripCells(m), c) == Hp.Fd(3n, m, c) : U32}:
  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.ref()), {Hp.Fd(3n, StripCells(m), c) == Hp.Fd(3n, m, c) : U32},
    +hr => Equal.trans(U32, Hp.Fd(3n, StripCells(m), c), U32.and(Hp.Fd(3n, m, c), 255), Hp.Fd(3n, m, c),
      vm.strip_fd3_ref(m, c, hr), vm.u32_eq_ok(U32.and(Hp.Fd(3n, m, c), 255), Hp.Fd(3n, m, c), hlow)),
    +hn =>
      K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), {Hp.Fd(3n, StripCells(m), c) == Hp.Fd(3n, m, c) : U32},
        +hf => Equal.trans(U32, Hp.Fd(3n, StripCells(m), c), U32.and(Hp.Fd(3n, m, c), 255), Hp.Fd(3n, m, c),
          vm.strip_fd3_free(m, c, hf), vm.u32_eq_ok(U32.and(Hp.Fd(3n, m, c), 255), Hp.Fd(3n, m, c), hlow)),
        +hnf => vm.strip_fd3_non_ref(m, c, hn, hnf)))

def vm.cells_f3_low(es: List<&2, Cr.Cir.Cell>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{Cr.Cir.Cell{_, _, _, +c}, rest}:
      U32.is_eq(U32.and(c, 255), c) && vm.cells_f3_low(rest)

def vm.strip_img_table_to_go(es: List<&2, Cr.Cir.Cell>, +m: Cr.Cir.Cells, +at: U32,
  +hlow: {vm.cells_f3_low(es) == True{} : Bool},
  +h: {Hp.ImgOK.table(es, m, at) == True{} : Bool}) ->
  {Hp.ImgOK.table(es, StripCells(m), at) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{Cr.Cir.Cell{_, +a, +b, +c}, +rest}:
      +hl1 = vm.and_l(U32.is_eq(U32.and(c, 255), c), vm.cells_f3_low(rest), hlow)
      +hl2 = vm.and_r(U32.is_eq(U32.and(c, 255), c), vm.cells_f3_low(rest), hlow)
      +p1 = U32.is_eq(Hp.Fd(1n, m, at), a)
      +p2 = U32.is_eq(Hp.Fd(2n, m, at), b)
      +p3 = U32.is_eq(Hp.Fd(3n, m, at), c)
      +h123 = vm.and_l(p1 && p2 && p3, Hp.ImgOK.table(rest, m, U32.inc(at)), h)
      +hrest = vm.and_r(p1 && p2 && p3, Hp.ImgOK.table(rest, m, U32.inc(at)), h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +ec = vm.u32_eq_ok(Hp.Fd(3n, m, at), c, h3)
      +h3low : {U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)) == True{} : Bool} =
        (%Equal.sym(U32, Hp.Fd(3n, m, at), c, ec) : {U32.is_eq(U32.and(_, 255), _) == True{} : Bool}; hl1)
      +ms = StripCells(m)
      +g1 : {U32.is_eq(Hp.Fd(1n, ms, at), a) == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(1n, ms, at), Hp.Fd(1n, m, at), vm.strip_fd1(m, at)) : {U32.is_eq(_, a) == True{} : Bool}; h1)
      +g2 : {U32.is_eq(Hp.Fd(2n, ms, at), b) == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(2n, ms, at), Hp.Fd(2n, m, at), vm.strip_fd2(m, at)) : {U32.is_eq(_, b) == True{} : Bool}; h2)
      +g3 : {U32.is_eq(Hp.Fd(3n, ms, at), c) == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(3n, ms, at), Hp.Fd(3n, m, at), vm.strip_fd3_of_low(m, at, h3low)) : {U32.is_eq(_, c) == True{} : Bool}; h3)
      vm.and_i(U32.is_eq(Hp.Fd(1n, ms, at), a) && U32.is_eq(Hp.Fd(2n, ms, at), b) && U32.is_eq(Hp.Fd(3n, ms, at), c),
        Hp.ImgOK.table(rest, ms, U32.inc(at)),
        vm.and_i(U32.is_eq(Hp.Fd(1n, ms, at), a) && U32.is_eq(Hp.Fd(2n, ms, at), b), U32.is_eq(Hp.Fd(3n, ms, at), c),
          vm.and_i(U32.is_eq(Hp.Fd(1n, ms, at), a), U32.is_eq(Hp.Fd(2n, ms, at), b), g1, g2), g3),
        vm.strip_img_table_to_go(rest, m, U32.inc(at), hl2, hrest))

def vm.strip_img_table.to_strip(+m: Cr.Cir.Cells,
  +h: {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}) ->
  {Hp.ImgOK.table(Mc.Img.table([]), StripCells(m), Mc.I.table()) == True{} : Bool}:
  vm.strip_img_table_to_go(Mc.Img.table([]), m, Mc.I.table(), {==}, h)

def vm.nat_pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+p: p

def vm.strip_img_table_from_go(es: List<&2, Cr.Cir.Cell>, n: Nat, +m: Cr.Cir.Cells, +at: U32,
  +hlen: {List.length(&2, Cr.Cir.Cell, es) == n : Nat},
  +ht: {TblF3Low(n, at, m) == True{} : Bool},
  +h: {Hp.ImgOK.table(es, StripCells(m), at) == True{} : Bool}) ->
  {Hp.ImgOK.table(es, m, at) == True{} : Bool}:
  match es n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      K.bool.tf({True{} == True{} : Bool}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+p, hlen))
    case Con{+cl, +rest} 0n:
      K.bool.tf({Hp.ImgOK.table(Con{cl, rest}, m, at) == True{} : Bool},
        Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+List.length(&2, Cr.Cir.Cell, rest), Equal.sym(Nat, 1n+List.length(&2, Cr.Cir.Cell, rest), 0n, hlen)))
    case Con{Cr.Cir.Cell{_, +a, +b, +c}, +rest} 1n++j:
      +ms = StripCells(m)
      +el = Equal.cong(Nat, Nat, vm.nat_pred, 1n+List.length(&2, Cr.Cir.Cell, rest), 1n+j, hlen)
      +hlow = vm.and_l(U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)), TblF3Low(j, U32.inc(at), m), ht)
      +ht2 = vm.and_r(U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)), TblF3Low(j, U32.inc(at), m), ht)
      +p1 = U32.is_eq(Hp.Fd(1n, ms, at), a)
      +p2 = U32.is_eq(Hp.Fd(2n, ms, at), b)
      +p3 = U32.is_eq(Hp.Fd(3n, ms, at), c)
      +h123 = vm.and_l(p1 && p2 && p3, Hp.ImgOK.table(rest, ms, U32.inc(at)), h)
      +hrest = vm.and_r(p1 && p2 && p3, Hp.ImgOK.table(rest, ms, U32.inc(at)), h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +g1 : {U32.is_eq(Hp.Fd(1n, m, at), a) == True{} : Bool} = (%vm.strip_fd1(m, at) : {U32.is_eq(_, a) == True{} : Bool}; h1)
      +g2 : {U32.is_eq(Hp.Fd(2n, m, at), b) == True{} : Bool} = (%vm.strip_fd2(m, at) : {U32.is_eq(_, b) == True{} : Bool}; h2)
      +g3 : {U32.is_eq(Hp.Fd(3n, m, at), c) == True{} : Bool} = (%vm.strip_fd3_of_low(m, at, hlow) : {U32.is_eq(_, c) == True{} : Bool}; h3)
      vm.and_i(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b) && U32.is_eq(Hp.Fd(3n, m, at), c),
        Hp.ImgOK.table(rest, m, U32.inc(at)),
        vm.and_i(U32.is_eq(Hp.Fd(1n, m, at), a) && U32.is_eq(Hp.Fd(2n, m, at), b), U32.is_eq(Hp.Fd(3n, m, at), c),
          vm.and_i(U32.is_eq(Hp.Fd(1n, m, at), a), U32.is_eq(Hp.Fd(2n, m, at), b), g1, g2), g3),
        vm.strip_img_table_from_go(rest, j, m, U32.inc(at), el, ht2, hrest))

def vm.strip_img_table.from_strip(+m: Cr.Cir.Cells,
  +ht: {TblF3Low(25n, Mc.I.table(), m) == True{} : Bool},
  +h: {Hp.ImgOK.table(Mc.Img.table([]), StripCells(m), Mc.I.table()) == True{} : Bool}) ->
  {Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()) == True{} : Bool}:
  vm.strip_img_table_from_go(Mc.Img.table([]), 25n, m, Mc.I.table(), {==}, ht, h)

# ImgOK.at / ImgOK.lab / ImgOK.fixed / ImgOK.bodies / ImgOK to_strip & from_strip
def vm.img_at.to_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.ImgOK.at(g, x, meta, m, c, t) == True{} : Bool}) ->
  {Hp.ImgOK.at(g, x, StripCells(m), c, t) == True{} : Bool}:
  +h12 = vm.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), h)
  +h3 = vm.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, m, c), x), h)
  +h1 = vm.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), h12)
  +h2 = vm.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), h12)
  +g1 : {Hp.Fl(StripCells(m), c, Mc.F.static()) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vm.strip_fl(m, c, Mc.F.static())) : {_ == True{} : Bool}; h1)
  +g2 = vm.v_tm.to_strip_is(g, x, meta, m, c, 0n, t, mp, h2)
  +g3 : {Hp.ImgOK.within(Hp.V.cells(g, StripCells(m), c), x) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g, StripCells(m), c), Hp.V.cells(g, m, c), vm.strip_v_cells(g, m, c)) : {Hp.ImgOK.within(_, x) == True{} : Bool}; h3)
  vm.and_i(Hp.Fl(StripCells(m), c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, StripCells(m), c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, StripCells(m), c), x),
    vm.and_i(Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, StripCells(m), c, 0n), t), g1, g2), g3)

def vm.img_at.from_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.at(g, x, StripCells(m), c, t) == True{} : Bool}) ->
  {SS.ImgOK.at(g, x, meta, m, c, t) == True{} : Bool}:
  +ms = StripCells(m)
  +h12 = vm.and_l(Hp.Fl(ms, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, ms, c), x), h)
  +h3 = vm.and_r(Hp.Fl(ms, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(g, ms, c), x), h)
  +h1 = vm.and_l(Hp.Fl(ms, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), h12)
  +h2 = vm.and_r(Hp.Fl(ms, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, ms, c, 0n), t), h12)
  +g1 : {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool} = (%vm.strip_fl(m, c, Mc.F.static()) : {_ == True{} : Bool}; h1)
  +g2 = vm.v_tm.from_strip_is(g, x, meta, m, c, 0n, t, rm, h2)
  +g3 : {Hp.ImgOK.within(Hp.V.cells(g, m, c), x) == True{} : Bool} = (%vm.strip_v_cells(g, m, c) : {Hp.ImgOK.within(_, x) == True{} : Bool}; h3)
  vm.and_i(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x),
    vm.and_i(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(SS.V.tm(g, x, meta, m, c, 0n), t), g1, g2), g3)

def vm.img_lab.to_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.ImgOK.lab(g, x, meta, m, i, k) == True{} : Bool}) ->
  {Hp.ImgOK.lab(g, x, StripCells(m), i, k) == True{} : Bool}:
  +h1 = vm.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +h2 = vm.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +g1 : {U32.is_eq(Hp.Fd(2n, StripCells(m), Mc.I.lab(i)), i) == True{} : Bool} =
    (%Equal.sym(U32, Hp.Fd(2n, StripCells(m), Mc.I.lab(i)), Hp.Fd(2n, m, Mc.I.lab(i)), vm.strip_fd2(m, Mc.I.lab(i))) : {U32.is_eq(_, i) == True{} : Bool}; h1)
  vm.and_i(U32.is_eq(Hp.Fd(2n, StripCells(m), Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, StripCells(m), Mc.I.lab(i), Bk.Term.Lab{k}),
    g1, vm.img_at.to_strip(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}, mp, h2))

def vm.img_lab.from_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +i: U32, +k: List<&2, Word(8n)>,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.lab(g, x, StripCells(m), i, k) == True{} : Bool}) ->
  {SS.ImgOK.lab(g, x, meta, m, i, k) == True{} : Bool}:
  +ms = StripCells(m)
  +h1 = vm.and_l(U32.is_eq(Hp.Fd(2n, ms, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, ms, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +h2 = vm.and_r(U32.is_eq(Hp.Fd(2n, ms, Mc.I.lab(i)), i), Hp.ImgOK.at(g, x, ms, Mc.I.lab(i), Bk.Term.Lab{k}), h)
  +g1 : {U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i) == True{} : Bool} =
    (%vm.strip_fd2(m, Mc.I.lab(i)) : {U32.is_eq(_, i) == True{} : Bool}; h1)
  vm.and_i(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), SS.ImgOK.at(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}),
    g1, vm.img_at.from_strip(g, x, meta, m, Mc.I.lab(i), Bk.Term.Lab{k}, rm, h2))

# Generic 2-way combinator for && chains (used for 26-conjunct ImgOK.fixed)
def vm.and_map(+a1: Bool, +b1: Bool, +a2: Bool, +b2: Bool,
  fa: {a1 == True{} : Bool} -> {a2 == True{} : Bool},
  fb: {b1 == True{} : Bool} -> {b2 == True{} : Bool},
  +h: {a1 && b1 == True{} : Bool}) -> {a2 && b2 == True{} : Bool}:
  vm.and_i(a2, b2, fa(vm.and_l(a1, b1, h)), fb(vm.and_r(a1, b1, h)))

# Generic 26-conjunct lifter for ImgOK.fixed (works for to_strip, from_strip, and frame!)
def vm.img_fixed.to_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}) ->
  {Hp.ImgOK.fixed(g, x, StripCells(m)) == True{} : Bool}:
  +ms = StripCells(m)
  +a1 = SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  +a2 = a1 && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())
  +a3 = a2 && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())
  +a4 = a3 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +a5 = a4 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +a6 = a5 && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())
  +a7 = a6 && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())
  +a8 = a7 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +a9 = a8 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +a10 = a9 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +a11 = a10 && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())
  +a12 = a11 && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())
  +a13 = a12 && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())
  +a14 = a13 && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())
  +a15 = a14 && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())
  +a16 = a15 && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())
  +a17 = a16 && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())
  +a18 = a17 && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))
  +a19 = a18 && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))
  +a20 = a19 && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))
  +a21 = a20 && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +a22 = a21 && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))
  +a23 = a22 && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +a24 = a23 && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +a25 = a24 && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +b1 = Hp.ImgOK.lab(g, x, ms, Mc.N.unit(), Pg.Program.name.unit())
  +b2 = b1 && Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil())
  +b3 = b2 && Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con())
  +b4 = b3 && Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil())
  +b5 = b4 && Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon())
  +b6 = b5 && Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true())
  +b7 = b6 && Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false())
  +b8 = b7 && Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +b9 = b8 && Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +b10 = b9 && Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +b11 = b10 && Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main())
  +b12 = b11 && Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32())
  +b13 = b12 && Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero())
  +b14 = b13 && Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ())
  +b15 = b14 && Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt())
  +b16 = b15 && Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq())
  +b17 = b16 && Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt())
  +b18 = b17 && Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([]))
  +b19 = b18 && Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{}))
  +b20 = b19 && Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{}))
  +b21 = b20 && Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +b22 = b21 && Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n))
  +b23 = b22 && Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +b24 = b23 && Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +b25 = b24 && Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +h25 = vm.and_l(a25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = vm.and_l(a24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = vm.and_l(a23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = vm.and_l(a22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = vm.and_l(a21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = vm.and_l(a20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = vm.and_l(a19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)
  +h18 = vm.and_l(a18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h19)
  +h17 = vm.and_l(a17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h18)
  +h16 = vm.and_l(a16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h17)
  +h15 = vm.and_l(a15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h16)
  +h14 = vm.and_l(a14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h15)
  +h13 = vm.and_l(a13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h14)
  +h12 = vm.and_l(a12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h13)
  +h11 = vm.and_l(a11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h12)
  +h10 = vm.and_l(a10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h11)
  +h9 = vm.and_l(a9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)
  +h8 = vm.and_l(a8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)
  +h7 = vm.and_l(a7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)
  +h6 = vm.and_l(a6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h7)
  +h5 = vm.and_l(a5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h6)
  +h4 = vm.and_l(a4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)
  +h3 = vm.and_l(a3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)
  +h2 = vm.and_l(a2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h3)
  +h1 = vm.and_l(a1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h2)
  +g1 = vm.img_lab.to_strip(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit(), mp, h1)
  +g2 = vm.and_i(b1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), g1, vm.img_lab.to_strip(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil(), mp, vm.and_r(a1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +g3 = vm.and_i(b2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), g2, vm.img_lab.to_strip(g, x, meta, m, Mc.N.con(), Pg.Program.name.con(), mp, vm.and_r(a2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), h3)))
  +g4 = vm.and_i(b3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), g3, vm.img_lab.to_strip(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil(), mp, vm.and_r(a3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +g5 = vm.and_i(b4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), g4, vm.img_lab.to_strip(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon(), mp, vm.and_r(a4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +g6 = vm.and_i(b5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), g5, vm.img_lab.to_strip(g, x, meta, m, Mc.N.true(), Pg.Program.name.true(), mp, vm.and_r(a5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), h6)))
  +g7 = vm.and_i(b6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), g6, vm.img_lab.to_strip(g, x, meta, m, Mc.N.false(), Pg.Program.name.false(), mp, vm.and_r(a6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), h7)))
  +g8 = vm.and_i(b7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), g7, vm.img_lab.to_strip(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), mp, vm.and_r(a7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +g9 = vm.and_i(b8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), g8, vm.img_lab.to_strip(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), mp, vm.and_r(a8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +g10 = vm.and_i(b9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), g9, vm.img_lab.to_strip(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), mp, vm.and_r(a9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +g11 = vm.and_i(b10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), g10, vm.img_lab.to_strip(g, x, meta, m, Mc.N.main(), Pg.Program.name.main(), mp, vm.and_r(a10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), h11)))
  +g12 = vm.and_i(b11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), g11, vm.img_lab.to_strip(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32(), mp, vm.and_r(a11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), h12)))
  +g13 = vm.and_i(b12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), g12, vm.img_lab.to_strip(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero(), mp, vm.and_r(a12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), h13)))
  +g14 = vm.and_i(b13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), g13, vm.img_lab.to_strip(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ(), mp, vm.and_r(a13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), h14)))
  +g15 = vm.and_i(b14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), g14, vm.img_lab.to_strip(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt(), mp, vm.and_r(a14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), h15)))
  +g16 = vm.and_i(b15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), g15, vm.img_lab.to_strip(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq(), mp, vm.and_r(a15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), h16)))
  +g17 = vm.and_i(b16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), g16, vm.img_lab.to_strip(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt(), mp, vm.and_r(a16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), h17)))
  +g18 = vm.and_i(b17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), g17, vm.img_at.to_strip(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]), mp, vm.and_r(a17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), h18)))
  +g19 = vm.and_i(b18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), g18, vm.img_at.to_strip(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}), mp, vm.and_r(a18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), h19)))
  +g20 = vm.and_i(b19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), g19, vm.img_at.to_strip(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}), mp, vm.and_r(a19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), h20)))
  +g21 = vm.and_i(b20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), g20, vm.img_at.to_strip(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), mp, vm.and_r(a20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)))
  +g22 = vm.and_i(b21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), g21, vm.img_at.to_strip(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n), mp, vm.and_r(a21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), h22)))
  +g23 = vm.and_i(b22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), g22, vm.img_at.to_strip(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), mp, vm.and_r(a22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)))
  +g24 = vm.and_i(b23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), g23, vm.img_at.to_strip(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), mp, vm.and_r(a23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)))
  +g25 = vm.and_i(b24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), g24, vm.img_at.to_strip(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), mp, vm.and_r(a24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)))
  vm.and_i(b25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), g25,
    vm.img_at.to_strip(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, mp, vm.and_r(a25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)))

def vm.img_fixed.from_strip(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.fixed(g, x, StripCells(m)) == True{} : Bool}) ->
  {SS.ImgOK.fixed(g, x, meta, m) == True{} : Bool}:
  +ms = StripCells(m)
  +a1 = Hp.ImgOK.lab(g, x, ms, Mc.N.unit(), Pg.Program.name.unit())
  +a2 = a1 && Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil())
  +a3 = a2 && Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con())
  +a4 = a3 && Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil())
  +a5 = a4 && Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon())
  +a6 = a5 && Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true())
  +a7 = a6 && Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false())
  +a8 = a7 && Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +a9 = a8 && Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +a10 = a9 && Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +a11 = a10 && Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main())
  +a12 = a11 && Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32())
  +a13 = a12 && Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero())
  +a14 = a13 && Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ())
  +a15 = a14 && Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt())
  +a16 = a15 && Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq())
  +a17 = a16 && Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt())
  +a18 = a17 && Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([]))
  +a19 = a18 && Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{}))
  +a20 = a19 && Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{}))
  +a21 = a20 && Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +a22 = a21 && Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n))
  +a23 = a22 && Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +a24 = a23 && Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +a25 = a24 && Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +b1 = SS.ImgOK.lab(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit())
  +b2 = b1 && SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil())
  +b3 = b2 && SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con())
  +b4 = b3 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +b5 = b4 && SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +b6 = b5 && SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true())
  +b7 = b6 && SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false())
  +b8 = b7 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +b9 = b8 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +b10 = b9 && SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +b11 = b10 && SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main())
  +b12 = b11 && SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32())
  +b13 = b12 && SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero())
  +b14 = b13 && SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ())
  +b15 = b14 && SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt())
  +b16 = b15 && SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq())
  +b17 = b16 && SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt())
  +b18 = b17 && SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]))
  +b19 = b18 && SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}))
  +b20 = b19 && SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}))
  +b21 = b20 && SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +b22 = b21 && SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n))
  +b23 = b22 && SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +b24 = b23 && SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +b25 = b24 && SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +h25 = vm.and_l(a25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)
  +h24 = vm.and_l(a24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)
  +h23 = vm.and_l(a23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)
  +h22 = vm.and_l(a22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)
  +h21 = vm.and_l(a21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), h22)
  +h20 = vm.and_l(a20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)
  +h19 = vm.and_l(a19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), h20)
  +h18 = vm.and_l(a18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), h19)
  +h17 = vm.and_l(a17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), h18)
  +h16 = vm.and_l(a16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), h17)
  +h15 = vm.and_l(a15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), h16)
  +h14 = vm.and_l(a14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), h15)
  +h13 = vm.and_l(a13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), h14)
  +h12 = vm.and_l(a12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), h13)
  +h11 = vm.and_l(a11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), h12)
  +h10 = vm.and_l(a10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), h11)
  +h9 = vm.and_l(a9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)
  +h8 = vm.and_l(a8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)
  +h7 = vm.and_l(a7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)
  +h6 = vm.and_l(a6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), h7)
  +h5 = vm.and_l(a5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), h6)
  +h4 = vm.and_l(a4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), h5)
  +h3 = vm.and_l(a3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), h4)
  +h2 = vm.and_l(a2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), h3)
  +h1 = vm.and_l(a1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), h2)
  +g1 = vm.img_lab.from_strip(g, x, meta, m, Mc.N.unit(), Pg.Program.name.unit(), rm, h1)
  +g2 = vm.and_i(b1, SS.ImgOK.lab(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil()), g1, vm.img_lab.from_strip(g, x, meta, m, Mc.N.nil(), Pg.Program.name.nil(), rm, vm.and_r(a1, Hp.ImgOK.lab(g, x, ms, Mc.N.nil(), Pg.Program.name.nil()), h2)))
  +g3 = vm.and_i(b2, SS.ImgOK.lab(g, x, meta, m, Mc.N.con(), Pg.Program.name.con()), g2, vm.img_lab.from_strip(g, x, meta, m, Mc.N.con(), Pg.Program.name.con(), rm, vm.and_r(a2, Hp.ImgOK.lab(g, x, ms, Mc.N.con(), Pg.Program.name.con()), h3)))
  +g4 = vm.and_i(b3, SS.ImgOK.lab(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil()), g3, vm.img_lab.from_strip(g, x, meta, m, Mc.N.wnil(), Pg.Program.name.wnil(), rm, vm.and_r(a3, Hp.ImgOK.lab(g, x, ms, Mc.N.wnil(), Pg.Program.name.wnil()), h4)))
  +g5 = vm.and_i(b4, SS.ImgOK.lab(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon()), g4, vm.img_lab.from_strip(g, x, meta, m, Mc.N.wcon(), Pg.Program.name.wcon(), rm, vm.and_r(a4, Hp.ImgOK.lab(g, x, ms, Mc.N.wcon(), Pg.Program.name.wcon()), h5)))
  +g6 = vm.and_i(b5, SS.ImgOK.lab(g, x, meta, m, Mc.N.true(), Pg.Program.name.true()), g5, vm.img_lab.from_strip(g, x, meta, m, Mc.N.true(), Pg.Program.name.true(), rm, vm.and_r(a5, Hp.ImgOK.lab(g, x, ms, Mc.N.true(), Pg.Program.name.true()), h6)))
  +g7 = vm.and_i(b6, SS.ImgOK.lab(g, x, meta, m, Mc.N.false(), Pg.Program.name.false()), g6, vm.img_lab.from_strip(g, x, meta, m, Mc.N.false(), Pg.Program.name.false(), rm, vm.and_r(a6, Hp.ImgOK.lab(g, x, ms, Mc.N.false(), Pg.Program.name.false()), h7)))
  +g8 = vm.and_i(b7, SS.ImgOK.lab(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), g7, vm.img_lab.from_strip(g, x, meta, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), rm, vm.and_r(a7, Hp.ImgOK.lab(g, x, ms, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), h8)))
  +g9 = vm.and_i(b8, SS.ImgOK.lab(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), g8, vm.img_lab.from_strip(g, x, meta, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), rm, vm.and_r(a8, Hp.ImgOK.lab(g, x, ms, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), h9)))
  +g10 = vm.and_i(b9, SS.ImgOK.lab(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), g9, vm.img_lab.from_strip(g, x, meta, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), rm, vm.and_r(a9, Hp.ImgOK.lab(g, x, ms, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), h10)))
  +g11 = vm.and_i(b10, SS.ImgOK.lab(g, x, meta, m, Mc.N.main(), Pg.Program.name.main()), g10, vm.img_lab.from_strip(g, x, meta, m, Mc.N.main(), Pg.Program.name.main(), rm, vm.and_r(a10, Hp.ImgOK.lab(g, x, ms, Mc.N.main(), Pg.Program.name.main()), h11)))
  +g12 = vm.and_i(b11, SS.ImgOK.lab(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32()), g11, vm.img_lab.from_strip(g, x, meta, m, Mc.N.u32(), Mc.Img.name.u32(), rm, vm.and_r(a11, Hp.ImgOK.lab(g, x, ms, Mc.N.u32(), Mc.Img.name.u32()), h12)))
  +g13 = vm.and_i(b12, SS.ImgOK.lab(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero()), g12, vm.img_lab.from_strip(g, x, meta, m, Mc.N.zero(), Mc.Img.name.zero(), rm, vm.and_r(a12, Hp.ImgOK.lab(g, x, ms, Mc.N.zero(), Mc.Img.name.zero()), h13)))
  +g14 = vm.and_i(b13, SS.ImgOK.lab(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ()), g13, vm.img_lab.from_strip(g, x, meta, m, Mc.N.succ(), Mc.Img.name.succ(), rm, vm.and_r(a13, Hp.ImgOK.lab(g, x, ms, Mc.N.succ(), Mc.Img.name.succ()), h14)))
  +g15 = vm.and_i(b14, SS.ImgOK.lab(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt()), g14, vm.img_lab.from_strip(g, x, meta, m, Mc.N.lt(), Mc.Img.name.lt(), rm, vm.and_r(a14, Hp.ImgOK.lab(g, x, ms, Mc.N.lt(), Mc.Img.name.lt()), h15)))
  +g16 = vm.and_i(b15, SS.ImgOK.lab(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq()), g15, vm.img_lab.from_strip(g, x, meta, m, Mc.N.eq(), Mc.Img.name.eq(), rm, vm.and_r(a15, Hp.ImgOK.lab(g, x, ms, Mc.N.eq(), Mc.Img.name.eq()), h16)))
  +g17 = vm.and_i(b16, SS.ImgOK.lab(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt()), g16, vm.img_lab.from_strip(g, x, meta, m, Mc.N.gt(), Mc.Img.name.gt(), rm, vm.and_r(a16, Hp.ImgOK.lab(g, x, ms, Mc.N.gt(), Mc.Img.name.gt()), h17)))
  +g18 = vm.and_i(b17, SS.ImgOK.at(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([])), g17, vm.img_at.from_strip(g, x, meta, m, Mc.I.nil(), Pg.Program.bytes([]), rm, vm.and_r(a17, Hp.ImgOK.at(g, x, ms, Mc.I.nil(), Pg.Program.bytes([])), h18)))
  +g19 = vm.and_i(b18, SS.ImgOK.at(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{})), g18, vm.img_at.from_strip(g, x, meta, m, Mc.I.true(), Pg.Program.bit(True{}), rm, vm.and_r(a18, Hp.ImgOK.at(g, x, ms, Mc.I.true(), Pg.Program.bit(True{})), h19)))
  +g20 = vm.and_i(b19, SS.ImgOK.at(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{})), g19, vm.img_at.from_strip(g, x, meta, m, Mc.I.false(), Pg.Program.bit(False{}), rm, vm.and_r(a19, Hp.ImgOK.at(g, x, ms, Mc.I.false(), Pg.Program.bit(False{})), h20)))
  +g21 = vm.and_i(b20, SS.ImgOK.at(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), g20, vm.img_at.from_strip(g, x, meta, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}), rm, vm.and_r(a20, Hp.ImgOK.at(g, x, ms, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), h21)))
  +g22 = vm.and_i(b21, SS.ImgOK.at(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n)), g21, vm.img_at.from_strip(g, x, meta, m, Mc.I.zero(), Hp.V.nat(0n), rm, vm.and_r(a21, Hp.ImgOK.at(g, x, ms, Mc.I.zero(), Hp.V.nat(0n)), h22)))
  +g23 = vm.and_i(b22, SS.ImgOK.at(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), g22, vm.img_at.from_strip(g, x, meta, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []), rm, vm.and_r(a22, Hp.ImgOK.at(g, x, ms, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), h23)))
  +g24 = vm.and_i(b23, SS.ImgOK.at(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), g23, vm.img_at.from_strip(g, x, meta, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []), rm, vm.and_r(a23, Hp.ImgOK.at(g, x, ms, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), h24)))
  +g25 = vm.and_i(b24, SS.ImgOK.at(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), g24, vm.img_at.from_strip(g, x, meta, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []), rm, vm.and_r(a24, Hp.ImgOK.at(g, x, ms, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), h25)))
  vm.and_i(b25, SS.ImgOK.at(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), g25,
    vm.img_at.from_strip(g, x, meta, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}, rm, vm.and_r(a25, Hp.ImgOK.at(g, x, ms, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), h)))

# (image agent) StripCells(m) is a strip of m (IP.img.cg.SR), for Hp.ImgOK.cg / low
def vm.strip_sr.cell(+m: Cr.Cir.Cells, +c: U32) -> {IP.img.cg.SR.cell(m, StripCells(m), c) == True{} : Bool}:
  +ms = StripCells(m)
  +A = U32.is_eq(Hp.Tg(m, c), Mc.T.ref())
  +B = U32.is_eq(Hp.Tg(m, c), Mc.K.free())
  +X = U32.is_eq(Hp.Fd(3n, ms, c), U32.and(Hp.Fd(3n, m, c), 255))
  +Y = U32.is_eq(Hp.Fd(3n, ms, c), Hp.Fd(3n, m, c))
  +h3 : {Bool.pick(Bool, A || B, X, Y) == True{} : Bool} =
    K.bool.case(A, {Bool.pick(Bool, A || B, X, Y) == True{} : Bool},
      hr =>
        %Equal.sym(Bool, A, True{}, hr) : {Bool.pick(Bool, _ || B, X, Y) == True{} : Bool}
        IP.img.u32.eq_of(Hp.Fd(3n, ms, c), U32.and(Hp.Fd(3n, m, c), 255), vm.strip_fd3_ref(m, c, hr)),
      hnr => K.bool.case(B, {Bool.pick(Bool, A || B, X, Y) == True{} : Bool},
        hf =>
          %Equal.sym(Bool, A, False{}, hnr) : {Bool.pick(Bool, _ || B, X, Y) == True{} : Bool}
          %Equal.sym(Bool, B, True{}, hf) : {Bool.pick(Bool, False{} || _, X, Y) == True{} : Bool}
          IP.img.u32.eq_of(Hp.Fd(3n, ms, c), U32.and(Hp.Fd(3n, m, c), 255), vm.strip_fd3_free(m, c, hf)),
        hnf =>
          %Equal.sym(Bool, A, False{}, hnr) : {Bool.pick(Bool, _ || B, X, Y) == True{} : Bool}
          %Equal.sym(Bool, B, False{}, hnf) : {Bool.pick(Bool, False{} || _, X, Y) == True{} : Bool}
          IP.img.u32.eq_of(Hp.Fd(3n, ms, c), Hp.Fd(3n, m, c), vm.strip_fd3_non_ref(m, c, hnr, hnf))))
  IP.img.bool.and3_i(U32.is_eq(Hp.Fd(0n, ms, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c)),
    Bool.pick(Bool, A || B, X, Y),
    IP.img.u32.eq_of(Hp.Fd(0n, ms, c), Hp.Fd(0n, m, c), vm.strip_fd0(m, c)),
    IP.img.u32.eq_of(Hp.Fd(2n, ms, c), Hp.Fd(2n, m, c), vm.strip_fd2(m, c)), h3)

def vm.strip_sr.go(n: Nat, +c: U32, +m: Cr.Cir.Cells) -> {IP.img.cg.SR.go(n, c, m, StripCells(m)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      vm.and_i(IP.img.cg.SR.cell(m, StripCells(m), c), IP.img.cg.SR.go(j, U32.inc(c), m, StripCells(m)),
        vm.strip_sr.cell(m, c), vm.strip_sr.go(j, U32.inc(c), m))

def vm.strip_sr(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {IP.img.cg.SR(x, m, StripCells(m)) == True{} : Bool}:
  vm.and_i(IP.img.cg.SR.go(282n, 1, m, StripCells(m)), IP.img.cg.SR.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, StripCells(m)),
    vm.strip_sr.go(282n, 1, m), vm.strip_sr.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))

# (image agent) the meta-free image facts of SS.ImgOK.bodies' end, from Hp's
def vm.img_low.of_cg(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK.cg(x, m) == True{} : Bool}) -> {Hp.ImgOK.low(x, m) == True{} : Bool}:
  IP.img.cg.low_of_cg(x, m, h)

# the empty bodies' facts, as the image facts they reduce to: an induction over the bodies
# rewrites by these at its base case instead of converting them
def vm.bodies_nil.hp(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +at: U32) ->
  {Hp.ImgOK.bodies([], g, x, m, at) == Hp.ImgOK.cg(x, m) : Bool}:
  {==}

def vm.bodies_nil.ss(+g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32) ->
  {SS.ImgOK.bodies([], g, x, meta, m, at) == Hp.ImgOK.low(x, m) : Bool}:
  {==}

def vm.img_bodies.to_strip(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.ImgOK.bodies(dl, g, x, meta, m, at) == True{} : Bool}) ->
  {Hp.ImgOK.bodies(dl, g, x, StripCells(m), at) == True{} : Bool}:
  match dl:
    case Nil{}:
      %Equal.sym(Bool, Hp.ImgOK.bodies([], g, x, StripCells(m), at), Hp.ImgOK.cg(x, StripCells(m)), vm.bodies_nil.hp(g, x, StripCells(m), at)) :
        {_ == True{} : Bool}
      IP.img.cg.cg_of_strip(x, m, StripCells(m),
        {(%vm.bodies_nil.ss(g, x, meta, m, at) : {_ == True{} : Bool}; h) : {Hp.ImgOK.low(x, m) == True{} : Bool}},
        vm.strip_sr(x, m))
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +p1 = Bool.not(U32.is_zero(at))
      +p2 = U32.is_le(at, Hp.Cx.im(x))
      +p3 = SS.ImgOK.at(g, x, meta, m, at, v)
      +p4 = SS.ImgOK.bodies(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)))
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      vm.and_i(p1 && p2 && Hp.ImgOK.at(g, x, StripCells(m), at, v),
        Hp.ImgOK.bodies(rest, g, x, StripCells(m), U32.add(at, Mc.Img.size(v))),
        vm.and_i(p1 && p2, Hp.ImgOK.at(g, x, StripCells(m), at, v), h12, vm.img_at.to_strip(g, x, meta, m, at, v, mp, h3)),
        vm.img_bodies.to_strip(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)), mp, h4))

def vm.img_bodies.from_strip(dl: List<&2, Bk.Def>, +g: Nat, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +at: U32,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK.bodies(dl, g, x, StripCells(m), at) == True{} : Bool}) ->
  {SS.ImgOK.bodies(dl, g, x, meta, m, at) == True{} : Bool}:
  match dl:
    case Nil{}:
      %Equal.sym(Bool, SS.ImgOK.bodies([], g, x, meta, m, at), Hp.ImgOK.low(x, m), vm.bodies_nil.ss(g, x, meta, m, at)) :
        {_ == True{} : Bool}
      IP.img.cg.low_of_strip(x, m, StripCells(m),
        {(%vm.bodies_nil.hp(g, x, StripCells(m), at) : {_ == True{} : Bool}; h) : {Hp.ImgOK.cg(x, StripCells(m)) == True{} : Bool}},
        vm.strip_sr(x, m))
    case Con{Bk.Def{_, _, +v, _}, +rest}:
      +ms = StripCells(m)
      +p1 = Bool.not(U32.is_zero(at))
      +p2 = U32.is_le(at, Hp.Cx.im(x))
      +p3 = Hp.ImgOK.at(g, x, ms, at, v)
      +p4 = Hp.ImgOK.bodies(rest, g, x, ms, U32.add(at, Mc.Img.size(v)))
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      vm.and_i(p1 && p2 && SS.ImgOK.at(g, x, meta, m, at, v),
        SS.ImgOK.bodies(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v))),
        vm.and_i(p1 && p2, SS.ImgOK.at(g, x, meta, m, at, v), h12, vm.img_at.from_strip(g, x, meta, m, at, v, rm, h3)),
        vm.img_bodies.from_strip(rest, g, x, meta, m, U32.add(at, Mc.Img.size(v)), rm, h4))

def vm.img_ok.to_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.ImgOK(x, meta, m) == True{} : Bool}) ->
  {Hp.ImgOK(x, StripCells(m)) == True{} : Bool}:
  +ms = StripCells(m)
  +g = U32.to_nat(Hp.Cx.im(x))
  +p1 = U32.is_le(307, Hp.Cx.im(x))
  +p2 = SS.ImgOK.fixed(g, x, meta, m)
  +p3 = Hp.ImgOK.bytes(256n, 0, m)
  +p4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +p5 = SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book())
  +h1234 = vm.and_l(p1 && p2 && p3 && p4, p5, h)
  +h5 = vm.and_r(p1 && p2 && p3 && p4, p5, h)
  +h123 = vm.and_l(p1 && p2 && p3, p4, h1234)
  +h4 = vm.and_r(p1 && p2 && p3, p4, h1234)
  +h12 = vm.and_l(p1 && p2, p3, h123)
  +h3 = vm.and_r(p1 && p2, p3, h123)
  +h1 = vm.and_l(p1, p2, h12)
  +h2 = vm.and_r(p1, p2, h12)
  +g2 = vm.img_fixed.to_strip(g, x, meta, m, mp, h2)
  +g3 : {Hp.ImgOK.bytes(256n, 0, ms) == True{} : Bool} =
    (%Equal.sym(Bool, Hp.ImgOK.bytes(256n, 0, ms), p3, vm.strip_img_bytes(256n, 0, m)) : {_ == True{} : Bool}; h3)
  +g4 = vm.strip_img_table.to_strip(m, h4)
  +g5 = vm.img_bodies.to_strip(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book(), mp, h5)
  +q2 = Hp.ImgOK.fixed(g, x, ms)
  +q3 = Hp.ImgOK.bytes(256n, 0, ms)
  +q4 = Hp.ImgOK.table(Mc.Img.table([]), ms, Mc.I.table())
  +q5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, ms, Mc.I.book())
  Hp.ImgOK.fold(x, ms, vm.and_i(p1 && q2 && q3 && q4, q5,
    vm.and_i(p1 && q2 && q3, q4,
      vm.and_i(p1 && q2, q3, vm.and_i(p1, q2, h1, g2), g3), g4), g5))

def vm.img_ok.from_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +rm: RefMetaOk(x, meta, m),
  +h: {Hp.ImgOK(x, StripCells(m)) == True{} : Bool}) ->
  {SS.ImgOK(x, meta, m) == True{} : Bool}:
  +ms = StripCells(m)
  +g = U32.to_nat(Hp.Cx.im(x))
  +p1 = U32.is_le(307, Hp.Cx.im(x))
  +p2 = Hp.ImgOK.fixed(g, x, ms)
  +p3 = Hp.ImgOK.bytes(256n, 0, ms)
  +p4 = Hp.ImgOK.table(Mc.Img.table([]), ms, Mc.I.table())
  +p5 = Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, ms, Mc.I.book())
  +hu = Hp.ImgOK.unf(x, ms, h)
  +h1234 = vm.and_l(p1 && p2 && p3 && p4, p5, hu)
  +h5 = vm.and_r(p1 && p2 && p3 && p4, p5, hu)
  +h123 = vm.and_l(p1 && p2 && p3, p4, h1234)
  +h4 = vm.and_r(p1 && p2 && p3, p4, h1234)
  +h12 = vm.and_l(p1 && p2, p3, h123)
  +h3 = vm.and_r(p1 && p2, p3, h123)
  +h1 = vm.and_l(p1, p2, h12)
  +h2 = vm.and_r(p1, p2, h12)
  +g2 = vm.img_fixed.from_strip(g, x, meta, m, rm, h2)
  +g3 : {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool} =
    (%vm.strip_img_bytes(256n, 0, m) : {_ == True{} : Bool}; h3)
  +htbl = vm.and_r(U32.is_le(307, Hp.Cx.im(x)), TblF3Low(25n, Mc.I.table(), m),
    vm.and_l(U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m), RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), rm))
  +g4 = vm.strip_img_table.from_strip(m, htbl, h4)
  +g5 = vm.img_bodies.from_strip(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book(), rm, h5)
  +q2 = SS.ImgOK.fixed(g, x, meta, m)
  +q3 = Hp.ImgOK.bytes(256n, 0, m)
  +q4 = Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table())
  +q5 = SS.ImgOK.bodies(Hp.Cx.ds(x), g, x, meta, m, Mc.I.book())
  vm.and_i(p1 && q2 && q3 && q4, q5,
    vm.and_i(p1 && q2 && q3, q4,
      vm.and_i(p1 && q2, q3, vm.and_i(p1, q2, h1, g2), g3), g4), g5)

# Fix / Room / V.held.at / Rts / Frs / Chs / CgH <-> Hp.H
def vm.fix.to_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, st: Cr.Cir.State,
  +mp: MetaPrimOk(x, meta),
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +h: {SS.Fix(x, meta, nregs, st) == True{} : Bool}) ->
  {Hp.Fix(x, StripStateRegs(crg, st)) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +p1 = SS.ImgOK(x, meta, m)
      +p2 = U32.is_eq(Hp.Cx.im(x), im)
      +p3 = U32.is_eq(Hp.Cx.fi(x), fi)
      +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +p5 = U32.is_le(Hp.Cx.fi(x), nx)
      +p6 = U32.is_le(nx, 268435456)
      +p7 = Nat.is_le(nregs, List.length(&2, U32, rg))
      +p8 = U32.is_zero(on)
      +p9 = Hp.V.no_out(ou)
      +p10 = U32.is_zero(fr) || Cr.Cir.is_cell(fr, im, fi, nx)
      +h9 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +g10 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +h8 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +g9 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +h7 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +g8 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +g6 = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +g5 = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
      +g4 = vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = vm.and_l(p1 && p2, p3, h3)
      +g3 = vm.and_r(p1 && p2, p3, h3)
      +h1 = vm.and_l(p1, p2, h2)
      +g2 = vm.and_r(p1, p2, h2)
      +q1 = Hp.ImgOK(x, StripCells(m))
      +g1 = vm.img_ok.to_strip(x, meta, m, mp, h1)
      +q7 = Nat.is_eq(List.length(&2, U32, crg), Mc.Mach.regs())
      +g7 : {q7 == True{} : Bool} = (%Equal.sym(Nat, List.length(&2, U32, crg), Mc.Mach.regs(), hlen) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; {==})
      +r2 = vm.and_i(q1, p2, g1, g2)
      +r3 = vm.and_i(q1 && p2, p3, r2, g3)
      +r4 = vm.and_i(q1 && p2 && p3, p4, r3, g4)
      +r5 = vm.and_i(q1 && p2 && p3 && p4, p5, r4, g5)
      +r6 = vm.and_i(q1 && p2 && p3 && p4 && p5, p6, r5, g6)
      +r7 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6, q7, r6, g7)
      +r8 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7, p8, r7, g8)
      +r9 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8, p9, r8, g9)
      vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8 && p9, p10, r9, g10)

def vm.fix.from_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, st: Cr.Cir.State,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +h: {Hp.Fix(x, StripStateRegs(crg, st)) == True{} : Bool}) ->
  {SS.Fix(x, meta, nregs, st) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +p1 = Hp.ImgOK(x, StripCells(m))
      +p2 = U32.is_eq(Hp.Cx.im(x), im)
      +p3 = U32.is_eq(Hp.Cx.fi(x), fi)
      +p4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +p5 = U32.is_le(Hp.Cx.fi(x), nx)
      +p6 = U32.is_le(nx, 268435456)
      +p7 = Nat.is_eq(List.length(&2, U32, crg), Mc.Mach.regs())
      +p8 = U32.is_zero(on)
      +p9 = Hp.V.no_out(ou)
      +p10 = U32.is_zero(fr) || Cr.Cir.is_cell(fr, im, fi, nx)
      +h9 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +g10 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8 && p9, p10, h)
      +h8 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +g9 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7 && p8, p9, h9)
      +h7 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +g8 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h8)
      +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +g6 = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +g5 = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
      +g4 = vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = vm.and_l(p1 && p2, p3, h3)
      +g3 = vm.and_r(p1 && p2, p3, h3)
      +h1 = vm.and_l(p1, p2, h2)
      +g2 = vm.and_r(p1, p2, h2)
      +q1 = SS.ImgOK(x, meta, m)
      +g1 = vm.img_ok.from_strip(x, meta, m, rm, h1)
      +q7 = Nat.is_le(nregs, List.length(&2, U32, rg))
      +r2 = vm.and_i(q1, p2, g1, g2)
      +r3 = vm.and_i(q1 && p2, p3, r2, g3)
      +r4 = vm.and_i(q1 && p2 && p3, p4, r3, g4)
      +r5 = vm.and_i(q1 && p2 && p3 && p4, p5, r4, g5)
      +r6 = vm.and_i(q1 && p2 && p3 && p4 && p5, p6, r5, g6)
      +r7 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6, q7, r6, hnr)
      +r8 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7, p8, r7, g8)
      +r9 = vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8, p9, r8, g9)
      vm.and_i(q1 && p2 && p3 && p4 && p5 && p6 && q7 && p8 && p9, p10, r9, g10)

def vm.v_held_at.to_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.V.held.at(x, meta, st, c, d, t) == True{} : Bool}) ->
  {Hp.V.held.at(x, StripStateRegs(crg, st), c, d, t) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +nx = Lg.St.next(st)
  +m = Lg.St.cells(st)
  +h1 = vm.and_l(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), h)
  +h2 = vm.and_r(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), h)
  +g1 : {Hp.V.is(Hp.V.at(x, st0, c, d), t) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.next(st0), nx, vm.strip_st_next(crg, st)) : {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, Lg.St.cells(st0), c, d), t) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(m), vm.strip_st_cells(crg, st)) : {Hp.V.is(Hp.V.tm(U32.to_nat(nx), x, _, c, d), t) == True{} : Bool}
    vm.v_tm.to_strip_is(U32.to_nat(nx), x, meta, m, c, d, t, mp, h1)
  +g2 : {Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.next(st0), nx, vm.strip_st_next(crg, st)) : {Hp.V.rc(U32.to_nat(_), Lg.St.cells(st0), c, d) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(m), vm.strip_st_cells(crg, st)) : {Hp.V.rc(U32.to_nat(nx), _, c, d) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.rc(U32.to_nat(nx), StripCells(m), c, d), Hp.V.rc(U32.to_nat(nx), m, c, d), vm.strip_v_rc(U32.to_nat(nx), m, c, d)) : {_ == True{} : Bool}
    h2
  vm.and_i(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), g1, g2)

def vm.v_held_at.from_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.held.at(x, StripStateRegs(crg, st), c, d, t) == True{} : Bool}) ->
  {SS.V.held.at(x, meta, st, c, d, t) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +nx = Lg.St.next(st)
  +m = Lg.St.cells(st)
  +h1 = vm.and_l(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), h)
  +h2 = vm.and_r(Hp.V.is(Hp.V.at(x, st0, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st0)), Lg.St.cells(st0), c, d), h)
  +h1a : {Hp.V.is(Hp.V.tm(U32.to_nat(nx), x, StripCells(m), c, d), t) == True{} : Bool} =
    %vm.strip_st_next(crg, st) : {Hp.V.is(Hp.V.tm(U32.to_nat(_), x, StripCells(m), c, d), t) == True{} : Bool}
    %vm.strip_st_cells(crg, st) : {Hp.V.is(Hp.V.tm(U32.to_nat(Lg.St.next(st0)), x, _, c, d), t) == True{} : Bool}
    h1
  +h2a : {Hp.V.rc(U32.to_nat(nx), StripCells(m), c, d) == True{} : Bool} =
    %vm.strip_st_next(crg, st) : {Hp.V.rc(U32.to_nat(_), StripCells(m), c, d) == True{} : Bool}
    %vm.strip_st_cells(crg, st) : {Hp.V.rc(U32.to_nat(Lg.St.next(st0)), _, c, d) == True{} : Bool}
    h2
  +g1 = vm.v_tm.from_strip_is(U32.to_nat(nx), x, meta, m, c, d, t, rm, h1a)
  +g2 : {Hp.V.rc(U32.to_nat(nx), m, c, d) == True{} : Bool} =
    (%vm.strip_v_rc(U32.to_nat(nx), m, c, d) : {_ == True{} : Bool}; h2a)
  vm.and_i(Hp.V.is(SS.V.at(x, meta, st, c, d), t), Hp.V.rc(U32.to_nat(nx), m, c, d), g1, g2)

def vm.strip_st_is_cell(+crg: List<&2, U32>, st: Cr.Cir.State, +c: U32) ->
  {Cr.Cir.is_cell(c, Lg.St.image(StripStateRegs(crg, st)), Lg.St.first(StripStateRegs(crg, st)), Lg.St.next(StripStateRegs(crg, st))) ==
    Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_v_own(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32) ->
  {Hp.V.own(x, StripStateRegs(crg, st), c) == Hp.V.own(x, st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.rts.to_strip(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.Rts(rs, x, meta, st) == True{} : Bool}) ->
  {Hp.Rts(rs, x, StripStateRegs(crg, st)) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st0 = StripStateRegs(crg, st)
      +p1 = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = SS.V.held.at(x, meta, st, c, d, t)
      +p4 = SS.Rts(rest, x, meta, st)
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +q1 = Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Hp.V.held.at(x, st0, c, d, t)
      +g1 : {q1 == True{} : Bool} =
        %Equal.sym(Bool, Hp.V.own(x, st0, c), Hp.V.own(x, st, c), vm.strip_v_own(x, crg, st, c)) : {_ || Hp.V.img(x, Lg.St.cells(st0), c) == True{} : Bool}
        %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)) : {Hp.V.own(x, st, c) || Hp.V.img(x, _, c) == True{} : Bool}
        %Equal.sym(Bool, Hp.V.img(x, StripCells(Lg.St.cells(st)), c), Hp.V.img(x, Lg.St.cells(st), c), vm.strip_v_img(x, Lg.St.cells(st), c)) : {Hp.V.own(x, st, c) || _ == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vm.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2)
      +g3 = vm.v_held_at.to_strip(x, meta, crg, st, c, d, t, mp, h3)
      +g4 = vm.rts.to_strip(rest, x, meta, crg, st, mp, h4)
      vm.and_i(q1 && q2 && q3, Hp.Rts(rest, x, st0), vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4)

def vm.rts.from_strip(rs: List<&2, Hp.Rt>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Rts(rs, x, StripStateRegs(crg, st)) == True{} : Bool}) ->
  {SS.Rts(rs, x, meta, st) == True{} : Bool}:
  match rs:
    case Nil{}:
      {==}
    case Con{Hp.Rt{+c, +d, +t}, +rest}:
      +st0 = StripStateRegs(crg, st)
      +p1 = Hp.V.own(x, st0, c) || Hp.V.img(x, Lg.St.cells(st0), c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Hp.V.held.at(x, st0, c, d, t)
      +p4 = Hp.Rts(rest, x, st0)
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +q1 = Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = SS.V.held.at(x, meta, st, c, d, t)
      +g1 : {q1 == True{} : Bool} =
        %vm.strip_v_own(x, crg, st, c) : {_ || Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}
        %vm.strip_v_img(x, Lg.St.cells(st), c) : {Hp.V.own(x, st0, c) || _ == True{} : Bool}
        %vm.strip_st_cells(crg, st) : {Hp.V.own(x, st0, c) || Hp.V.img(x, _, c) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} = (%vm.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2)
      +g3 = vm.v_held_at.from_strip(x, meta, crg, st, c, d, t, rm, h3)
      +g4 = vm.rts.from_strip(rest, x, meta, crg, st, rm, h4)
      vm.and_i(q1 && q2 && q3, SS.Rts(rest, x, meta, st), vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4)

def vm.v_frame_b.to_strip(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.V.frame.b(k, x, meta, st, c, b) == True{} : Bool}) ->
  {Hp.V.frame.b(k, x, StripStateRegs(crg, st), c, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      vm.v_held_at.to_strip(x, meta, crg, st, c, 0n, b, mp, h)
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vm.v_frame_b.from_strip(k: A.FK, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, +b: Bk.Term,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.frame.b(k, x, StripStateRegs(crg, st), c, b) == True{} : Bool}) ->
  {SS.V.frame.b(k, x, meta, st, c, b) == True{} : Bool}:
  match k:
    case A.FK.rwt{}:
      vm.v_held_at.from_strip(x, meta, crg, st, c, 0n, b, rm, h)
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vm.fk_tag_ne_ref(k: A.FK) -> {U32.is_eq(A.FK.tag(k), Mc.T.ref()) == False{} : Bool}:
  match k:
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.rwt{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vm.fk_tag_ne_free(k: A.FK) -> {U32.is_eq(A.FK.tag(k), Mc.K.free()) == False{} : Bool}:
  match k:
    case A.FK.arg{}: {==}
    case A.FK.val{}: {==}
    case A.FK.fun{}: {==}
    case A.FK.let{}: {==}
    case A.FK.tupb{}: {==}
    case A.FK.tupa{}: {==}
    case A.FK.rwt{}: {==}
    case A.FK.minb{}: {==}
    case A.FK.mina{}: {==}

def vm.v_frame.to_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, fr: A.AF,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.V.frame(x, meta, st, c, fr) == True{} : Bool}) ->
  {Hp.V.frame(x, StripStateRegs(crg, st), c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vm.strip_st_cells(crg, st)
      +p1 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +p2 = U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind))
      +p3 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
      +p4 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
      +p5 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a)
      +p6 = SS.V.frame.b(kind, x, meta, st, Hp.Fd(3n, m, c), b)
      +h12345 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h)
      +h6 = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h)
      +h1234 = vm.and_l(p1 && p2 && p3 && p4, p5, h12345)
      +h5 = vm.and_r(p1 && p2 && p3 && p4, p5, h12345)
      +h123 = vm.and_l(p1 && p2 && p3, p4, h1234)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h1234)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +etk = vm.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), h2)
      +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; vm.fk_tag_ne_ref(kind))
      +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; vm.fk_tag_ne_free(kind))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, StripCells(m), em), vm.strip_fd2(m, c))
      +ef3 = Equal.trans(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, StripCells(m), em), vm.strip_fd3_non_ref(m, c, hnr, hnf))
      +q1 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +q2 = U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind))
      +q3 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q))
      +q4 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k)
      +q5 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a)
      +q6 = Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b)
      +g1 : {q1 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vm.strip_fl(m, c, Mc.F.static())) : {Bool.not(_) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), vm.strip_tg(m, c)) : {U32.is_eq(_, A.FK.tag(kind)) == True{} : Bool}
        h2
      +g3 : {q3 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) == True{} : Bool}
        %Equal.sym(U32, Hp.Qn(StripCells(m), c), Hp.Qn(m, c), vm.strip_qn(m, c)) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}
        h3
      +g4 : {q4 == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.known()), Hp.Fl(m, c, Mc.F.known()), vm.strip_fl(m, c, Mc.F.known())) : {Hp.V.beq(_, k) == True{} : Bool}
        h4
      +g5 : {q5 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), ef2) : {Hp.V.held.at(x, st0, _, Hp.V.FK.depth(kind), a) == True{} : Bool}
        vm.v_held_at.to_strip(x, meta, crg, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, mp, h5)
      +g6 : {q6 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, m, c), ef3) : {Hp.V.frame.b(kind, x, st0, _, b) == True{} : Bool}
        vm.v_frame_b.to_strip(kind, x, meta, crg, st, Hp.Fd(3n, m, c), b, mp, h6)
      vm.and_i(q1 && q2 && q3 && q4 && q5, q6,
        vm.and_i(q1 && q2 && q3 && q4, q5,
          vm.and_i(q1 && q2 && q3, q4, vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4), g5), g6)

def vm.v_frame.from_strip(+x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32, fr: A.AF,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.V.frame(x, StripStateRegs(crg, st), c, fr) == True{} : Bool}) ->
  {SS.V.frame(x, meta, st, c, fr) == True{} : Bool}:
  match fr:
    case A.AF{+kind, +q, +k, +a, +b}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vm.strip_st_cells(crg, st)
      +p1 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +p2 = U32.is_eq(Hp.Tg(m0, c), A.FK.tag(kind))
      +p3 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(q))
      +p4 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), k)
      +p5 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), Hp.V.FK.depth(kind), a)
      +p6 = Hp.V.frame.b(kind, x, st0, Hp.Fd(3n, m0, c), b)
      +h12345 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h)
      +h6 = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h)
      +h1234 = vm.and_l(p1 && p2 && p3 && p4, p5, h12345)
      +h5 = vm.and_r(p1 && p2 && p3 && p4, p5, h12345)
      +h123 = vm.and_l(p1 && p2 && p3, p4, h1234)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h1234)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +q1 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +q2 = U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind))
      +q3 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q))
      +q4 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k)
      +q5 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a)
      +q6 = SS.V.frame.b(kind, x, meta, st, Hp.Fd(3n, m, c), b)
      +g1 : {q1 == True{} : Bool} =
        %vm.strip_fl(m, c, Mc.F.static()) : {Bool.not(_) == True{} : Bool}
        %em : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        h1
      +g2 : {q2 == True{} : Bool} =
        %vm.strip_tg(m, c) : {U32.is_eq(_, A.FK.tag(kind)) == True{} : Bool}
        %em : {U32.is_eq(Hp.Tg(_, c), A.FK.tag(kind)) == True{} : Bool}
        h2
      +g3 : {q3 == True{} : Bool} =
        %vm.strip_qn(m, c) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}
        %em : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(q)) == True{} : Bool}
        h3
      +g4 : {q4 == True{} : Bool} =
        %vm.strip_fl(m, c, Mc.F.known()) : {Hp.V.beq(_, k) == True{} : Bool}
        %em : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), k) == True{} : Bool}
        h4
      +etk = vm.u32_eq_ok(Hp.Tg(m, c), A.FK.tag(kind), g2)
      +hnr : {U32.is_eq(Hp.Tg(m, c), Mc.T.ref()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.T.ref()) == False{} : Bool}; vm.fk_tag_ne_ref(kind))
      +hnf : {U32.is_eq(Hp.Tg(m, c), Mc.K.free()) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, c), A.FK.tag(kind), etk) : {U32.is_eq(_, Mc.K.free()) == False{} : Bool}; vm.fk_tag_ne_free(kind))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, StripCells(m), em), vm.strip_fd2(m, c))
      +ef3 = Equal.trans(U32, Hp.Fd(3n, m0, c), Hp.Fd(3n, StripCells(m), c), Hp.Fd(3n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, c), m0, StripCells(m), em), vm.strip_fd3_non_ref(m, c, hnr, hnf))
      +g5 = vm.v_held_at.from_strip(x, meta, crg, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a, rm,
        (%ef2 : {Hp.V.held.at(x, st0, _, Hp.V.FK.depth(kind), a) == True{} : Bool}; h5))
      +g6 = vm.v_frame_b.from_strip(kind, x, meta, crg, st, Hp.Fd(3n, m, c), b, rm,
        (%ef3 : {Hp.V.frame.b(kind, x, st0, _, b) == True{} : Bool}; h6))
      vm.and_i(q1 && q2 && q3 && q4 && q5, q6,
        vm.and_i(q1 && q2 && q3 && q4, q5,
          vm.and_i(q1 && q2 && q3, q4, vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4), g5), g6)

def vm.frs_go.to_strip(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.Frs.go(fs, x, meta, st, c) == True{} : Bool}) ->
  {Hp.Frs.go(fs, x, StripStateRegs(crg, st), c) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+fr, +rest}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +p1 = Hp.V.own(x, st, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = SS.V.frame(x, meta, st, c, fr)
      +p4 = SS.Frs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, StripCells(m), vm.strip_st_cells(crg, st)), vm.strip_fd1(m, c))
      +q1 = Hp.V.own(x, st0, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Hp.V.frame(x, st0, c, fr)
      +q4 = Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +g1 : {q1 == True{} : Bool} = (%Equal.sym(Bool, q1, p1, vm.strip_v_own(x, crg, st, c)) : {_ == True{} : Bool}; h1)
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vm.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2)
      +g3 = vm.v_frame.to_strip(x, meta, crg, st, c, fr, mp, h3)
      +g4 : {q4 == True{} : Bool} =
        %Equal.sym(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), ef1) : {Hp.Frs.go(rest, x, st0, _) == True{} : Bool}
        vm.frs_go.to_strip(rest, x, meta, crg, st, Hp.Fd(1n, m, c), mp, h4)
      vm.and_i(q1 && q2 && q3, q4, vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4)

def vm.frs_go.from_strip(fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Frs.go(fs, x, StripStateRegs(crg, st), c) == True{} : Bool}) ->
  {SS.Frs.go(fs, x, meta, st, c) == True{} : Bool}:
  match fs:
    case Nil{}:
      h
    case Con{+fr, +rest}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +p1 = Hp.V.own(x, st0, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Hp.V.frame(x, st0, c, fr)
      +p4 = Hp.Frs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +h123 = vm.and_l(p1 && p2 && p3, p4, h)
      +h4 = vm.and_r(p1 && p2 && p3, p4, h)
      +h12 = vm.and_l(p1 && p2, p3, h123)
      +h3 = vm.and_r(p1 && p2, p3, h123)
      +h1 = vm.and_l(p1, p2, h12)
      +h2 = vm.and_r(p1, p2, h12)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, StripCells(m), vm.strip_st_cells(crg, st)), vm.strip_fd1(m, c))
      +q1 = Hp.V.own(x, st, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = SS.V.frame(x, meta, st, c, fr)
      +q4 = SS.Frs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +g1 : {q1 == True{} : Bool} = (%vm.strip_v_own(x, crg, st, c) : {_ == True{} : Bool}; h1)
      +g2 : {q2 == True{} : Bool} = (%vm.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2)
      +g3 = vm.v_frame.from_strip(x, meta, crg, st, c, fr, rm, h3)
      +g4 = vm.frs_go.from_strip(rest, x, meta, crg, st, Hp.Fd(1n, m, c), rm,
        (%ef1 : {Hp.Frs.go(rest, x, st0, _) == True{} : Bool}; h4))
      vm.and_i(q1 && q2 && q3, q4, vm.and_i(q1 && q2, q3, vm.and_i(q1, q2, g1, g2), g3), g4)

def vm.frs.to_strip(+fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State,
  +mp: MetaPrimOk(x, meta),
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32},
  +h: {SS.Frs(fs, x, meta, st, sp) == True{} : Bool}) ->
  {Hp.Frs(fs, x, StripStateRegs(crg, st)) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +h1 = vm.and_l(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), h)
  +h2 = vm.and_r(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), h)
  +g1 : {Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st0, Mc.R.sp()), sp, hsp) : {Hp.Frs.go(fs, x, st0, _) == True{} : Bool}
    vm.frs_go.to_strip(fs, x, meta, crg, st, sp, mp, h1)
  +g2 : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))) == True{} : Bool} =
    %Equal.sym(U32, Lg.St.reg(st0, Mc.R.sp()), sp, hsp) : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), _)) == True{} : Bool}
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)) : {Hp.V.nodup(Hp.Frs.nodes(fs, _, sp)) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.Frs.nodes(fs, StripCells(Lg.St.cells(st)), sp), Hp.Frs.nodes(fs, Lg.St.cells(st), sp), vm.strip_frs_nodes(fs, Lg.St.cells(st), sp)) : {Hp.V.nodup(_) == True{} : Bool}
    h2
  vm.and_i(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), g1, g2)

def vm.frs.from_strip(+fs: List<&2, A.AF>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +sp: U32, +st: Cr.Cir.State,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32},
  +h: {Hp.Frs(fs, x, StripStateRegs(crg, st)) == True{} : Bool}) ->
  {SS.Frs(fs, x, meta, st, sp) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +h1 = vm.and_l(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), h)
  +h2 = vm.and_r(Hp.Frs.go(fs, x, st0, Lg.St.reg(st0, Mc.R.sp())), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), Lg.St.reg(st0, Mc.R.sp()))), h)
  +g1 = vm.frs_go.from_strip(fs, x, meta, crg, st, sp, rm,
    (%hsp : {Hp.Frs.go(fs, x, st0, _) == True{} : Bool}; h1))
  +g2 : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)) == True{} : Bool} =
    %vm.strip_frs_nodes(fs, Lg.St.cells(st), sp) : {Hp.V.nodup(_) == True{} : Bool}
    %vm.strip_st_cells(crg, st) : {Hp.V.nodup(Hp.Frs.nodes(fs, _, sp)) == True{} : Bool}
    %hsp : {Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st0), _)) == True{} : Bool}
    h2
  vm.and_i(SS.Frs.go(fs, x, meta, st, sp), Hp.V.nodup(Hp.Frs.nodes(fs, Lg.St.cells(st), sp)), g1, g2)

def vm.chs_go.to_strip(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.Chs.go(as, x, meta, st, c) == True{} : Bool}) ->
  {Hp.Chs.go(as, x, StripStateRegs(crg, st), c) == True{} : Bool}:
  match as:
    case Nil{}:
      h
    case Con{+ag, +rest}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vm.strip_st_cells(crg, st)
      +p1 = Hp.V.own(x, st, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +p3 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m, c), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag))
      +p8 = SS.Chs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +h7 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h8 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h7b = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h6b = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +h5b = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
      +h4b = vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = vm.and_l(p1 && p2, p3, h3)
      +h3b = vm.and_r(p1 && p2, p3, h3)
      +h1b = vm.and_l(p1, p2, h2)
      +h2b = vm.and_r(p1, p2, h2)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, StripCells(m), em), vm.strip_fd1(m, c))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, StripCells(m), em), vm.strip_fd2(m, c))
      +q1 = Hp.V.own(x, st0, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +q3 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +q4 = U32.is_eq(Hp.Tg(m0, c), Mc.K.arg())
      +q5 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +q6 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), Hp.V.ag.k(ag))
      +q7 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), 0n, Hp.V.ag.t(ag))
      +q8 = Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +g1 : {q1 == True{} : Bool} = (%Equal.sym(Bool, q1, p1, vm.strip_v_own(x, crg, st, c)) : {_ == True{} : Bool}; h1b)
      +g2 : {q2 == True{} : Bool} = (%Equal.sym(Bool, q2, p2, vm.strip_st_is_cell(crg, st, c)) : {_ == True{} : Bool}; h2b)
      +g3 : {q3 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.static()), Hp.Fl(m, c, Mc.F.static()), vm.strip_fl(m, c, Mc.F.static())) : {Bool.not(_) == True{} : Bool}; h3b)
      +g4 : {q4 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) == True{} : Bool}
        %Equal.sym(U32, Hp.Tg(StripCells(m), c), Hp.Tg(m, c), vm.strip_tg(m, c)) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}; h4b)
      +g5 : {q5 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}
        %Equal.sym(U32, Hp.Qn(StripCells(m), c), Hp.Qn(m, c), vm.strip_qn(m, c)) : {U32.is_eq(_, Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}; h5b)
      +g6 : {q6 == True{} : Bool} = (%Equal.sym(Cr.Cir.Cells, m0, StripCells(m), em) : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}
        %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.known()), Hp.Fl(m, c, Mc.F.known()), vm.strip_fl(m, c, Mc.F.known())) : {Hp.V.beq(_, Hp.V.ag.k(ag)) == True{} : Bool}; h6b)
      +g7 : {q7 == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, m, c), ef2) : {Hp.V.held.at(x, st0, _, 0n, Hp.V.ag.t(ag)) == True{} : Bool}
        vm.v_held_at.to_strip(x, meta, crg, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), mp, h7b))
      +g8 : {q8 == True{} : Bool} = (%Equal.sym(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, m, c), ef1) : {Hp.Chs.go(rest, x, st0, _) == True{} : Bool}
        vm.chs_go.to_strip(rest, x, meta, crg, st, Hp.Fd(1n, m, c), mp, h8))
      +r2 = vm.and_i(q1, q2, g1, g2)
      +r3 = vm.and_i(q1 && q2, q3, r2, g3)
      +r4 = vm.and_i(q1 && q2 && q3, q4, r3, g4)
      +r5 = vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
      +r6 = vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
      +r7 = vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)
      vm.and_i(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, r7, g8)

def vm.chs_go.from_strip(as: List<&2, A.Ag>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State, +c: U32,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs.go(as, x, StripStateRegs(crg, st), c) == True{} : Bool}) ->
  {SS.Chs.go(as, x, meta, st, c) == True{} : Bool}:
  match as:
    case Nil{}:
      h
    case Con{+ag, +rest}:
      +st0 = StripStateRegs(crg, st)
      +m = Lg.St.cells(st)
      +m0 = Lg.St.cells(st0)
      +em = vm.strip_st_cells(crg, st)
      +p1 = Hp.V.own(x, st0, c)
      +p2 = Cr.Cir.is_cell(c, Lg.St.image(st0), Lg.St.first(st0), Lg.St.next(st0))
      +p3 = Bool.not(Hp.Fl(m0, c, Mc.F.static()))
      +p4 = U32.is_eq(Hp.Tg(m0, c), Mc.K.arg())
      +p5 = U32.is_eq(Hp.Qn(m0, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +p6 = Hp.V.beq(Hp.Fl(m0, c, Mc.F.known()), Hp.V.ag.k(ag))
      +p7 = Hp.V.held.at(x, st0, Hp.Fd(2n, m0, c), 0n, Hp.V.ag.t(ag))
      +p8 = Hp.Chs.go(rest, x, st0, Hp.Fd(1n, m0, c))
      +h7 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h8 = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6 && p7, p8, h)
      +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h7b = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h7)
      +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h6b = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
      +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
      +h5b = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
      +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
      +h4b = vm.and_r(p1 && p2 && p3, p4, h4)
      +h2 = vm.and_l(p1 && p2, p3, h3)
      +h3b = vm.and_r(p1 && p2, p3, h3)
      +h1b = vm.and_l(p1, p2, h2)
      +h2b = vm.and_r(p1, p2, h2)
      +ef1 = Equal.trans(U32, Hp.Fd(1n, m0, c), Hp.Fd(1n, StripCells(m), c), Hp.Fd(1n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(1n, z, c), m0, StripCells(m), em), vm.strip_fd1(m, c))
      +ef2 = Equal.trans(U32, Hp.Fd(2n, m0, c), Hp.Fd(2n, StripCells(m), c), Hp.Fd(2n, m, c),
        Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, c), m0, StripCells(m), em), vm.strip_fd2(m, c))
      +q1 = Hp.V.own(x, st, c)
      +q2 = Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
      +q3 = Bool.not(Hp.Fl(m, c, Mc.F.static()))
      +q4 = U32.is_eq(Hp.Tg(m, c), Mc.K.arg())
      +q5 = U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(Hp.V.ag.q(ag)))
      +q6 = Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), Hp.V.ag.k(ag))
      +q7 = SS.V.held.at(x, meta, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag))
      +q8 = SS.Chs.go(rest, x, meta, st, Hp.Fd(1n, m, c))
      +g1 : {q1 == True{} : Bool} = (%vm.strip_v_own(x, crg, st, c) : {_ == True{} : Bool}; h1b)
      +g2 : {q2 == True{} : Bool} = (%vm.strip_st_is_cell(crg, st, c) : {_ == True{} : Bool}; h2b)
      +g3 : {q3 == True{} : Bool} = (%vm.strip_fl(m, c, Mc.F.static()) : {Bool.not(_) == True{} : Bool}
        %em : {Bool.not(Hp.Fl(_, c, Mc.F.static())) == True{} : Bool}; h3b)
      +g4 : {q4 == True{} : Bool} = (%vm.strip_tg(m, c) : {U32.is_eq(_, Mc.K.arg()) == True{} : Bool}
        %em : {U32.is_eq(Hp.Tg(_, c), Mc.K.arg()) == True{} : Bool}; h4b)
      +g5 : {q5 == True{} : Bool} = (%vm.strip_qn(m, c) : {U32.is_eq(_, Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}
        %em : {U32.is_eq(Hp.Qn(_, c), Mc.Img.quan(Hp.V.ag.q(ag))) == True{} : Bool}; h5b)
      +g6 : {q6 == True{} : Bool} = (%vm.strip_fl(m, c, Mc.F.known()) : {Hp.V.beq(_, Hp.V.ag.k(ag)) == True{} : Bool}
        %em : {Hp.V.beq(Hp.Fl(_, c, Mc.F.known()), Hp.V.ag.k(ag)) == True{} : Bool}; h6b)
      +g7 = vm.v_held_at.from_strip(x, meta, crg, st, Hp.Fd(2n, m, c), 0n, Hp.V.ag.t(ag), rm,
        (%ef2 : {Hp.V.held.at(x, st0, _, 0n, Hp.V.ag.t(ag)) == True{} : Bool}; h7b))
      +g8 = vm.chs_go.from_strip(rest, x, meta, crg, st, Hp.Fd(1n, m, c), rm,
        (%ef1 : {Hp.Chs.go(rest, x, st0, _) == True{} : Bool}; h8))
      +r2 = vm.and_i(q1, q2, g1, g2)
      +r3 = vm.and_i(q1 && q2, q3, r2, g3)
      +r4 = vm.and_i(q1 && q2 && q3, q4, r3, g4)
      +r5 = vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
      +r6 = vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
      +r7 = vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)
      vm.and_i(q1 && q2 && q3 && q4 && q5 && q6 && q7, q8, r7, g8)

def vm.chs_all.to_strip(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.Chs.all(chs, x, meta, st) == True{} : Bool}) ->
  {Hp.Chs.all(chs, x, StripStateRegs(crg, st)) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      vm.and_i(Hp.Chs.go(as, x, StripStateRegs(crg, st), c), Hp.Chs.all(rest, x, StripStateRegs(crg, st)),
        vm.chs_go.to_strip(as, x, meta, crg, st, c, mp, vm.and_l(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st), h)),
        vm.chs_all.to_strip(rest, x, meta, crg, st, mp, vm.and_r(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st), h)))

def vm.chs_all.from_strip(chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs.all(chs, x, StripStateRegs(crg, st)) == True{} : Bool}) ->
  {SS.Chs.all(chs, x, meta, st) == True{} : Bool}:
  match chs:
    case Nil{}:
      {==}
    case Con{Hp.Ch{+c, +as}, +rest}:
      vm.and_i(SS.Chs.go(as, x, meta, st, c), SS.Chs.all(rest, x, meta, st),
        vm.chs_go.from_strip(as, x, meta, crg, st, c, rm, vm.and_l(Hp.Chs.go(as, x, StripStateRegs(crg, st), c), Hp.Chs.all(rest, x, StripStateRegs(crg, st)), h)),
        vm.chs_all.from_strip(rest, x, meta, crg, st, rm, vm.and_r(Hp.Chs.go(as, x, StripStateRegs(crg, st), c), Hp.Chs.all(rest, x, StripStateRegs(crg, st)), h)))

def vm.chs.to_strip(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +mp: MetaPrimOk(x, meta),
  +h: {SS.Chs(chs, x, meta, st) == True{} : Bool}) ->
  {Hp.Chs(chs, x, StripStateRegs(crg, st)) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +h1 = vm.and_l(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), h)
  +h2 = vm.and_r(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), h)
  +g2 : {Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))) == True{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)) : {Hp.V.nodup(Hp.Chs.nodes(chs, _)) == True{} : Bool}
    %Equal.sym(List<&2, U32>, Hp.Chs.nodes(chs, StripCells(Lg.St.cells(st))), Hp.Chs.nodes(chs, Lg.St.cells(st)), vm.strip_chs_nodes(chs, Lg.St.cells(st))) : {Hp.V.nodup(_) == True{} : Bool}
    h2
  vm.and_i(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), vm.chs_all.to_strip(chs, x, meta, crg, st, mp, h1), g2)

def vm.chs.from_strip(+chs: List<&2, Hp.Ch>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {Hp.Chs(chs, x, StripStateRegs(crg, st)) == True{} : Bool}) ->
  {SS.Chs(chs, x, meta, st) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +h1 = vm.and_l(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), h)
  +h2 = vm.and_r(Hp.Chs.all(chs, x, st0), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st0))), h)
  +g2 : {Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))) == True{} : Bool} =
    %vm.strip_chs_nodes(chs, Lg.St.cells(st)) : {Hp.V.nodup(_) == True{} : Bool}
    %vm.strip_st_cells(crg, st) : {Hp.V.nodup(Hp.Chs.nodes(chs, _)) == True{} : Bool}
    h2
  vm.and_i(SS.Chs.all(chs, x, meta, st), Hp.V.nodup(Hp.Chs.nodes(chs, Lg.St.cells(st))), vm.chs_all.from_strip(chs, x, meta, crg, st, rm, h1), g2)

# Main CgH <-> Hp.H bidirectional bridge (general regs + sp, and VM-regs specialization)
def vm.cgh.to_hp_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +mp: MetaPrimOk(x, meta),
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32},
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, StripStateRegs(crg, st), L, rs, fs, chs) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs(chs, x, meta, st)
  +p7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h7b = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h6b = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h5b = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
  +h4b = vm.and_r(p1 && p2 && p3, p4, h4)
  +h2 = vm.and_l(p1 && p2, p3, h3)
  +h3b = vm.and_r(p1 && p2, p3, h3)
  +h1b = vm.and_l(p1, p2, h2)
  +h2b = vm.and_r(p1, p2, h2)
  +hp_part = vm.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1b)
  +hp_fix = vm.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1b)
  +q1 = Hp.Room(x, st0, L)
  +q2 = Hp.Cnt(Lg.St.cells(st0), L, rs)
  +q3 = Hp.Clo(x, st0, L)
  +q4 = Hp.Rts(rs, x, st0)
  +q5 = Hp.Frs(fs, x, st0)
  +q6 = Hp.Chs(chs, x, st0)
  +q7 = Hp.Cov(x, st0, L, rs, fs, chs)
  +g1 = vm.and_i(Hp.Part(x, st0, L), Hp.Fix(x, st0),
    (%Equal.sym(Bool, Hp.Part(x, st0, L), Hp.Part(x, st, L), vm.strip_part(x, crg, st, L)) : {_ == True{} : Bool}; hp_part),
    vm.fix.to_strip(x, meta, nregs, crg, st, mp, hlen, hp_fix))
  +g2 : {q2 == True{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(st0), StripCells(Lg.St.cells(st)), vm.strip_st_cells(crg, st)) : {Hp.Cnt(_, L, rs) == True{} : Bool}
    %Equal.sym(Bool, Hp.Cnt(StripCells(Lg.St.cells(st)), L, rs), p2, vm.strip_cnt(Lg.St.cells(st), L, rs)) : {_ == True{} : Bool}
    h2b
  +g3 : {q3 == True{} : Bool} = (%Equal.sym(Bool, q3, p3, vm.strip_clo(x, crg, st, L)) : {_ == True{} : Bool}; h3b)
  +g4 = vm.rts.to_strip(rs, x, meta, crg, st, mp, h4b)
  +g5 = vm.frs.to_strip(fs, x, meta, crg, sp, st, mp, hsp, h5b)
  +g6 = vm.chs.to_strip(chs, x, meta, crg, st, mp, h6b)
  +g7 : {q7 == True{} : Bool} = (%Equal.sym(Bool, q7, p7, vm.strip_cov(x, crg, sp, st, L, rs, fs, chs, hsp)) : {_ == True{} : Bool}; h7b)
  +r2 = vm.and_i(q1, q2, g1, g2)
  +r3 = vm.and_i(q1 && q2, q3, r2, g3)
  +r4 = vm.and_i(q1 && q2 && q3, q4, r3, g4)
  +r5 = vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
  +r6 = vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
  vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)

def vm.cgh.from_hp_regs(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32},
  +h: {Hp.H(x, StripStateRegs(crg, st), L, rs, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}:
  +st0 = StripStateRegs(crg, st)
  +p1 = Hp.Room(x, st0, L)
  +p2 = Hp.Cnt(Lg.St.cells(st0), L, rs)
  +p3 = Hp.Clo(x, st0, L)
  +p4 = Hp.Rts(rs, x, st0)
  +p5 = Hp.Frs(fs, x, st0)
  +p6 = Hp.Chs(chs, x, st0)
  +p7 = Hp.Cov(x, st0, L, rs, fs, chs)
  +h6 = vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h7b = vm.and_r(p1 && p2 && p3 && p4 && p5 && p6, p7, h)
  +h5 = vm.and_l(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h6b = vm.and_r(p1 && p2 && p3 && p4 && p5, p6, h6)
  +h4 = vm.and_l(p1 && p2 && p3 && p4, p5, h5)
  +h5b = vm.and_r(p1 && p2 && p3 && p4, p5, h5)
  +h3 = vm.and_l(p1 && p2 && p3, p4, h4)
  +h4b = vm.and_r(p1 && p2 && p3, p4, h4)
  +h2 = vm.and_l(p1 && p2, p3, h3)
  +h3b = vm.and_r(p1 && p2, p3, h3)
  +h1b = vm.and_l(p1, p2, h2)
  +h2b = vm.and_r(p1, p2, h2)
  +hp_part = vm.and_l(Hp.Part(x, st0, L), Hp.Fix(x, st0), h1b)
  +hp_fix = vm.and_r(Hp.Part(x, st0, L), Hp.Fix(x, st0), h1b)
  +q1 = SS.Room(x, meta, nregs, st, L)
  +q2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +q3 = Hp.Clo(x, st, L)
  +q4 = SS.Rts(rs, x, meta, st)
  +q5 = SS.Frs(fs, x, meta, st, sp)
  +q6 = SS.Chs(chs, x, meta, st)
  +q7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +g1 = vm.and_i(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st),
    (%vm.strip_part(x, crg, st, L) : {_ == True{} : Bool}; hp_part),
    vm.fix.from_strip(x, meta, nregs, crg, st, rm, hnr, hp_fix))
  +g2 : {q2 == True{} : Bool} =
    %vm.strip_cnt(Lg.St.cells(st), L, rs) : {_ == True{} : Bool}
    %vm.strip_st_cells(crg, st) : {Hp.Cnt(_, L, rs) == True{} : Bool}
    h2b
  +g3 : {q3 == True{} : Bool} = (%vm.strip_clo(x, crg, st, L) : {_ == True{} : Bool}; h3b)
  +g4 = vm.rts.from_strip(rs, x, meta, crg, st, rm, h4b)
  +g5 = vm.frs.from_strip(fs, x, meta, crg, sp, st, rm, hsp, h5b)
  +g6 = vm.chs.from_strip(chs, x, meta, crg, st, rm, h6b)
  +g7 : {q7 == True{} : Bool} = (%vm.strip_cov(x, crg, sp, st, L, rs, fs, chs, hsp) : {_ == True{} : Bool}; h7b)
  +r2 = vm.and_i(q1, q2, g1, g2)
  +r3 = vm.and_i(q1 && q2, q3, r2, g3)
  +r4 = vm.and_i(q1 && q2 && q3, q4, r3, g4)
  +r5 = vm.and_i(q1 && q2 && q3 && q4, q5, r4, g5)
  +r6 = vm.and_i(q1 && q2 && q3 && q4 && q5, q6, r5, g6)
  vm.and_i(q1 && q2 && q3 && q4 && q5 && q6, q7, r6, g7)

def vm.strip_cell_idemp_state(st: Cr.Cir.State) -> {StripState(StripState(st)) == StripState(st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{regs, z, free, next, first, image, pages, limit, input, out, outn},
        StripCells(StripCells(cells)), StripCells(cells), vm.strip_cells_idemp(cells))

def vm.strip_state_regs_idemp(+crg: List<&2, U32>, st: Cr.Cir.State) ->
  {StripState(StripStateRegs(crg, st)) == StripStateRegs(crg, st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      Equal.cong(Cr.Cir.Cells, Cr.Cir.State, z => Cr.Cir.State{crg, z, free, next, first, image, pages, limit, input, out, outn},
        StripCells(StripCells(cells)), StripCells(cells), vm.strip_cells_idemp(cells))

def vm.strip_state_eq(st: Cr.Cir.State) ->
  {StripState(st) == StripStateRegs(Lg.St.regs(st), st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.cgh.to_hp(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +mp: MetaPrimOk(x, meta),
  +hlen: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h: {SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, Lg.St.reg(st, Mc.R.sp()), fs, chs) == True{} : Bool}) ->
  {Hp.H(x, StripState(st), L, rs, fs, chs) == True{} : Bool}:
  +es = vm.strip_state_eq(st)
  +hsp : {Lg.St.reg(StripStateRegs(Lg.St.regs(st), st), Mc.R.sp()) == Lg.St.reg(st, Mc.R.sp()) : U32} =
    Equal.trans(U32, Lg.St.reg(StripStateRegs(Lg.St.regs(st), st), Mc.R.sp()),
      Lg.St.reg(StripState(st), Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()),
      Equal.cong(Cr.Cir.State, U32, z => Lg.St.reg(z, Mc.R.sp()), StripStateRegs(Lg.St.regs(st), st), StripState(st),
        Equal.sym(Cr.Cir.State, StripState(st), StripStateRegs(Lg.St.regs(st), st), es)),
      vm.strip_state_reg(st, Mc.R.sp()))
  %Equal.sym(Cr.Cir.State, StripState(st), StripStateRegs(Lg.St.regs(st), st), es) : {Hp.H(x, _, L, rs, fs, chs) == True{} : Bool}
  vm.cgh.to_hp_regs(x, meta, Mc.Mach.regs(), Lg.St.regs(st), st, L, rs, Lg.St.reg(st, Mc.R.sp()), fs, chs, mp, hlen, hsp, h)

def vm.cgh.from_hp(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hlen: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h: {Hp.H(x, StripState(st), L, rs, fs, chs) == True{} : Bool}) ->
  {SS.CgH(x, meta, Mc.Mach.regs(), st, L, rs, Lg.St.reg(st, Mc.R.sp()), fs, chs) == True{} : Bool}:
  +es = vm.strip_state_eq(st)
  +hsp : {Lg.St.reg(StripStateRegs(Lg.St.regs(st), st), Mc.R.sp()) == Lg.St.reg(st, Mc.R.sp()) : U32} =
    Equal.trans(U32, Lg.St.reg(StripStateRegs(Lg.St.regs(st), st), Mc.R.sp()),
      Lg.St.reg(StripState(st), Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()),
      Equal.cong(Cr.Cir.State, U32, z => Lg.St.reg(z, Mc.R.sp()), StripStateRegs(Lg.St.regs(st), st), StripState(st),
        Equal.sym(Cr.Cir.State, StripState(st), StripStateRegs(Lg.St.regs(st), st), es)),
      vm.strip_state_reg(st, Mc.R.sp()))
  +hnr : {Nat.is_le(Mc.Mach.regs(), Lg.St.nregs(st)) == True{} : Bool} =
    (%Equal.sym(Nat, Lg.St.nregs(st), Mc.Mach.regs(), hlen) : {Nat.is_le(Mc.Mach.regs(), _) == True{} : Bool}; {==})
  vm.cgh.from_hp_regs(x, meta, Mc.Mach.regs(), Lg.St.regs(st), st, L, rs, Lg.St.reg(st, Mc.R.sp()), fs, chs, rm, hnr, hsp,
    (%es : {Hp.H(x, _, L, rs, fs, chs) == True{} : Bool}; h))

# Codegen-aware machine invariant (matches Codegen/runs_as_eval.bend's CgMInv)
def CgMInv(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS) -> Bool:
  match s:
    case A.AS{ret, t, fs}:
      R.MInv.mode(st, ret) &&
        SS.CgH(x, meta, Mc.Mach.regs(), st, Hp.V.Live(st),
          [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], Lg.St.reg(st, Mc.R.sp()), fs, [])

def vm.nat_eq_ok(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+ap 1n+bp:
      Equal.cong(Nat, Nat, z => 1n+z, ap, bp, vm.nat_eq_ok(ap, bp, h))
    case 0n 1n+bp:
      K.bool.ff({0n == 1n+bp : Nat}, h)
    case 1n+ap 0n:
      K.bool.ff({1n+ap == 0n : Nat}, h)

def vm.cgminv.to_minv(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS,
  +mp: MetaPrimOk(x, meta),
  +hlen: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +h: {CgMInv(x, meta, st, s) == True{} : Bool}) ->
  {R.MInv(x, StripState(st), s) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +p1 = R.MInv.mode(st, ret)
      +p3 = SS.CgH(x, meta, Mc.Mach.regs(), st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], Lg.St.reg(st, Mc.R.sp()), fs, [])
      +h1 = vm.and_l(p1, p3, h)
      +h3 = vm.and_r(p1, p3, h)
      +sts = StripState(st)
      +es = vm.strip_state_eq(st)
      +el = Equal.trans(List<&2, U32>, Hp.V.Live(sts), Hp.V.Live(StripStateRegs(Lg.St.regs(st), st)), Hp.V.Live(st),
        Equal.cong(Cr.Cir.State, List<&2, U32>, z => Hp.V.Live(z), sts, StripStateRegs(Lg.St.regs(st), st), es),
        vm.strip_live(Lg.St.regs(st), st))
      +em : {R.MInv.mode(sts, ret) == True{} : Bool} =
        (%Equal.sym(Bool, R.MInv.mode(sts, ret), R.MInv.mode(st, ret), vm.strip_state_mode(st, ret)) : {_ == True{} : Bool}; h1)
      +ef = vm.strip_state_reg(st, Mc.R.focus())
      +gh : {Hp.H(x, sts, Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool} =
        %Equal.sym(List<&2, U32>, Hp.V.Live(sts), Hp.V.Live(st), el) : {Hp.H(x, sts, _, [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}
        %Equal.sym(U32, Lg.St.reg(sts, Mc.R.focus()), Lg.St.reg(st, Mc.R.focus()), ef) : {Hp.H(x, sts, Hp.V.Live(st), [Hp.Rt{_, 0n, t}], fs, []) == True{} : Bool}
        vm.cgh.to_hp(x, meta, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, [], mp, hlen, h3)
      vm.and_i(R.MInv.mode(sts, ret), Hp.H(x, sts, Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []), em, gh)

def vm.cgminv.from_minv(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, s: A.AS,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +h: {R.MInv(x, StripState(st), s) == True{} : Bool}) ->
  {CgMInv(x, meta, st, s) == True{} : Bool}:
  match s:
    case A.AS{+ret, +t, +fs}:
      +sts = StripState(st)
      +h1 = vm.and_l(R.MInv.mode(sts, ret), Hp.H(x, sts, Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []), h)
      +h2 = vm.and_r(R.MInv.mode(sts, ret), Hp.H(x, sts, Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []), h)
      +es = vm.strip_state_eq(st)
      +el = Equal.trans(List<&2, U32>, Hp.V.Live(sts), Hp.V.Live(StripStateRegs(Lg.St.regs(st), st)), Hp.V.Live(st),
        Equal.cong(Cr.Cir.State, List<&2, U32>, z => Hp.V.Live(z), sts, StripStateRegs(Lg.St.regs(st), st), es),
        vm.strip_live(Lg.St.regs(st), st))
      +hroom = vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)), Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]),
        vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)) && Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]),
          Hp.Clo(x, sts, Hp.V.Live(sts)),
          vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)) && Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]) && Hp.Clo(x, sts, Hp.V.Live(sts)),
            Hp.Rts([Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], x, sts),
            vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)) && Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]) && Hp.Clo(x, sts, Hp.V.Live(sts)) && Hp.Rts([Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], x, sts),
              Hp.Frs(fs, x, sts),
              vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)) && Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]) && Hp.Clo(x, sts, Hp.V.Live(sts)) && Hp.Rts([Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], x, sts) && Hp.Frs(fs, x, sts),
                Hp.Chs([], x, sts),
                vm.and_l(Hp.Room(x, sts, Hp.V.Live(sts)) && Hp.Cnt(Lg.St.cells(sts), Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}]) && Hp.Clo(x, sts, Hp.V.Live(sts)) && Hp.Rts([Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], x, sts) && Hp.Frs(fs, x, sts) && Hp.Chs([], x, sts),
                  Hp.Cov(x, sts, Hp.V.Live(sts), [Hp.Rt{Lg.St.reg(sts, Mc.R.focus()), 0n, t}], fs, []), h2))))))
      +hfix = vm.and_r(Hp.Part(x, sts, Hp.V.Live(sts)), Hp.Fix(x, sts), hroom)
      +f1 = Hp.ImgOK(x, Lg.St.cells(sts))
      +f2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(sts))
      +f3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(sts))
      +f4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
      +f5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(sts))
      +f6 = U32.is_le(Lg.St.next(sts), 268435456)
      +f7 = Nat.is_eq(Lg.St.nregs(sts), Mc.Mach.regs())
      +f8 = U32.is_zero(Lg.St.outn(sts))
      +f9 = Hp.V.no_out(Lg.St.out(sts))
      +f10 = U32.is_zero(Lg.St.free(sts)) || Cr.Cir.is_cell(Lg.St.free(sts), Lg.St.image(sts), Lg.St.first(sts), Lg.St.next(sts))
      +hf7 = vm.and_r(f1 && f2 && f3 && f4 && f5 && f6, f7,
        vm.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7, f8,
          vm.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8, f9,
            vm.and_l(f1 && f2 && f3 && f4 && f5 && f6 && f7 && f8 && f9, f10, hfix))))
      +hnregs_eq : {Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool} =
        (%vm.strip_state_nregs(st) : {Nat.is_eq(_, Mc.Mach.regs()) == True{} : Bool}; hf7)
      +hlen = vm.nat_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hnregs_eq)
      +em : {R.MInv.mode(st, ret) == True{} : Bool} = (%vm.strip_state_mode(st, ret) : {_ == True{} : Bool}; h1)
      +ef = vm.strip_state_reg(st, Mc.R.focus())
      +h2a : {Hp.H(x, sts, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool} =
        %el : {Hp.H(x, sts, _, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, []) == True{} : Bool}
        %ef : {Hp.H(x, sts, Hp.V.Live(sts), [Hp.Rt{_, 0n, t}], fs, []) == True{} : Bool}
        h2
      +gc = vm.cgh.from_hp(x, meta, st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], fs, [], rm, hlen, h2a)
      vm.and_i(R.MInv.mode(st, ret),
        SS.CgH(x, meta, Mc.Mach.regs(), st, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, t}], Lg.St.reg(st, Mc.R.sp()), fs, []),
        em, gc)

# =============================================================================
# Section 3.1: StripOut, Tot Lifting, State Invariance, and SafeExpr/SafeStmt
# =============================================================================

def StripOut(o: Cr.Cir.Out) -> Cr.Cir.Out:
  match o:
    case Cr.Cir.Out.next{st}:
      Cr.Cir.Out.next{StripState(st)}
    case Cr.Cir.Out.br{d, st}:
      Cr.Cir.Out.br{d, StripState(st)}
    case Cr.Cir.Out.halt{s, st}:
      Cr.Cir.Out.halt{s, StripState(st)}
    case Cr.Cir.Out.out_of_memory{}:
      Cr.Cir.Out.out_of_memory{}
    case Cr.Cir.Out.trap{}:
      Cr.Cir.Out.trap{}
    case Cr.Cir.Out.not_done{}:
      Cr.Cir.Out.not_done{}

def OutNext(o: Cr.Cir.Out, Q: Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{st}:
      Q(st)
    case Cr.Cir.Out.br{_, _}:
      Unit
    case Cr.Cir.Out.halt{_, _}:
      Unit
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Unit
    case Cr.Cir.Out.not_done{}:
      Unit

def OutInv(o: Cr.Cir.Out, Q: Cr.Cir.State -> Type) -> Type:
  match o:
    case Cr.Cir.Out.next{st}:
      Q(st)
    case Cr.Cir.Out.br{_, st}:
      Q(st)
    case Cr.Cir.Out.halt{_, st}:
      Q(st)
    case Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{}:
      Unit
    case Cr.Cir.Out.not_done{}:
      Unit

def vm.out_inv_to_next(o: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, h: OutInv(o, Q)) -> OutNext(o, Q):
  match o:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

# StripState field invariance lemmas
def vm.strip_state_regs(st: Cr.Cir.State) -> {Lg.St.regs(StripState(st)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_cells(st: Cr.Cir.State) -> {Lg.St.cells(StripState(st)) == StripCells(Lg.St.cells(st)) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_free(st: Cr.Cir.State) -> {Lg.St.free(StripState(st)) == Lg.St.free(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_next(st: Cr.Cir.State) -> {Lg.St.next(StripState(st)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_first(st: Cr.Cir.State) -> {Lg.St.first(StripState(st)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_image(st: Cr.Cir.State) -> {Lg.St.image(StripState(st)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_pages(st: Cr.Cir.State) -> {Lg.St.pages(StripState(st)) == Lg.St.pages(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_limit(st: Cr.Cir.State) -> {Lg.St.limit(StripState(st)) == Lg.St.limit(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_input(st: Cr.Cir.State) -> {Lg.St.input(StripState(st)) == Lg.St.input(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_out(st: Cr.Cir.State) -> {Lg.St.out(StripState(st)) == Lg.St.out(st) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_outn(st: Cr.Cir.State) -> {Lg.St.outn(StripState(st)) == Lg.St.outn(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_lim(st: Cr.Cir.State) -> {Lg.Lim(StripState(st)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_mem_cells(st: Cr.Cir.State) -> {R.Mem.cells(StripState(st)) == R.Mem.cells(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_stat(st: Cr.Cir.State) -> {R.Stat(StripState(st)) == R.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, +m, _, +nx, +fi, _, _, _, _, _, _}:
      vm.strip_stat_go(Nat.sub(U32.to_nat(nx), U32.to_nat(fi)), m, fi)

def vm.strip_state_set(st: Cr.Cir.State, +r: Nat, +v: U32) ->
  {StripState(Lg.St.set(st, r, v)) == Lg.St.set(StripState(st), r, v) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_mode0(st: Cr.Cir.State) ->
  {StripState(R.Mode0(st)) == R.Mode0(StripState(st)) : Cr.Cir.State}:
  vm.strip_state_set(st, Mc.R.mode(), 0)

def vm.strip_state_same(st: Cr.Cir.State, st2: Cr.Cir.State, +ws: List<&2, Nat>) ->
  {R.Same(StripState(st), StripState(st2), ws) == R.Same(st, st2, ws) : Bool}:
  match st st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_hw(st: Cr.Cir.State, st2: Cr.Cir.State, +fi: U32, +n: Nat) ->
  {R.Hw(StripState(st), StripState(st2), fi, n) == R.Hw(st, st2, fi, n) : Bool}:
  match st st2:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_out_end_of(r: Maybe<&2, List<&2, Word(8n)>>, +k: U32, st2: Cr.Cir.State) ->
  {R.Out.end.of(r, k, StripState(st2)) == R.Out.end.of(r, k, st2) : Bool}:
  match r st2:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_out_end(+v: Bk.Term, +k: U32, st2: Cr.Cir.State) ->
  {R.Out.end(v, k, StripState(st2)) == R.Out.end(v, k, st2) : Bool}:
  vm.strip_state_out_end_of(Pg.Program.unbytes(v), k, st2)

def vm.strip_state_out_budget(st: Cr.Cir.State, +v: Bk.Term) ->
  {R.Out.budget(StripState(st), v) == R.Out.budget(st, v) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_halt_is(o: A.AO, +k: U32, st2: Cr.Cir.State) ->
  {Mv.Halt.is(o, k, StripState(st2)) == Mv.Halt.is(o, k, st2) : Bool}:
  match o st2:
    case A.AO.next{_} _:
      {==}
    case A.AO.halt{_, _} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_state_vb(st: Cr.Cir.State) -> {Mv.Vb(StripState(st)) == Mv.Vb(st) : Bool}:
  match st:
    case Cr.Cir.State{rg, +m, _, _, _, _, _, _, _, _, _}:
      vm.strip_fl(m, Maybe.default(&2, U32, List.get(&2, U32, rg, Mc.R.focus()), 0), Mc.F.value())

def vm.strip_state_val(st: Cr.Cir.State) -> {Mv.Val(StripState(st)) == Mv.Val(st) : Bool}:
  match st:
    case Cr.Cir.State{+rg, +m, _, _, _, _, _, _, _, _, _}:
      +c = Maybe.default(&2, U32, List.get(&2, U32, rg, Mc.R.focus()), 0)
      +e1 = vm.strip_fl(m, c, Mc.F.value())
      +e2 = vm.strip_tg(m, c)
      %Equal.sym(Bool, Hp.Fl(StripCells(m), c, Mc.F.value()), Hp.Fl(m, c, Mc.F.value()), e1) :
        {Bool.or(_, Hs.Tbl.former(Hp.Tg(StripCells(m), c))) == Bool.or(Hp.Fl(m, c, Mc.F.value()), Hs.Tbl.former(Hp.Tg(m, c))) : Bool}
      Equal.cong(U32, Bool, z => Bool.or(Hp.Fl(m, c, Mc.F.value()), Hs.Tbl.former(z)),
        Hp.Tg(StripCells(m), c), Hp.Tg(m, c), e2)

def vm.strip_state_need(+ds: List<&2, Bk.Def>, st: Cr.Cir.State, +s: A.AS) ->
  {Me.Need(ds, StripState(st), s) == Me.Need(ds, st, s) : Nat}:
  +M = Nat.max(Pg.Term.size(A.AS.term(s)), Me.StepSize(ds, A.AS.term(s)))
  Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(16n, Nat.add(Nat.add(Nat.mul(3n, M), Me.Half(M)), Nat.mul(4n, Me.Defs.big(ds))))),
    R.Stat(StripState(st)), R.Stat(st), vm.strip_state_stat(st))

def vm.strip_state_budget(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS) ->
  {Me.Budget(x, StripState(st), s) == Me.Budget(x, st, s) : Nat}:
  +n = Pg.Term.size(A.AS.term(s))
  +e1 = vm.strip_state_need(Hp.Cx.ds(x), st, s)
  +e2 = vm.strip_state_next(st)
  %Equal.sym(Nat, Me.Need(Hp.Cx.ds(x), StripState(st), s), Me.Need(Hp.Cx.ds(x), st, s), e1) :
    {Nat.max(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), _), n), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(StripState(st)))), n)) ==
      Me.Budget(x, st, s) : Nat}
  %Equal.sym(U32, Lg.St.next(StripState(st)), Lg.St.next(st), e2) :
    {Nat.max(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s)), n), Nat.add(Nat.mul(16n, U32.to_nat(_)), n)) ==
      Me.Budget(x, st, s) : Nat}
  {==}

def vm.strip_state_next_mem(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st2: Cr.Cir.State) ->
  {Mv.Next.mem(x, StripState(st), s, StripState(st2)) == Mv.Next.mem(x, st, s, st2) : Bool}:
  +es1 = vm.strip_state_stat(st)
  +es2 = vm.strip_state_stat(st2)
  +em1 = vm.strip_state_mem_cells(st)
  +em2 = vm.strip_state_mem_cells(st2)
  +en = vm.strip_state_need(Hp.Cx.ds(x), st, s)
  %Equal.sym(Nat, R.Stat(StripState(st2)), R.Stat(st2), es2) :
    {Nat.is_le(_, R.Stat(StripState(st))) &&
      Nat.is_le(R.Mem.cells(StripState(st2)), Nat.max(R.Mem.cells(StripState(st)), Me.Need(Hp.Cx.ds(x), StripState(st), s))) ==
      Mv.Next.mem(x, st, s, st2) : Bool}
  %Equal.sym(Nat, R.Stat(StripState(st)), R.Stat(st), es1) :
    {Nat.is_le(R.Stat(st2), _) &&
      Nat.is_le(R.Mem.cells(StripState(st2)), Nat.max(R.Mem.cells(StripState(st)), Me.Need(Hp.Cx.ds(x), StripState(st), s))) ==
      Mv.Next.mem(x, st, s, st2) : Bool}
  %Equal.sym(Nat, R.Mem.cells(StripState(st2)), R.Mem.cells(st2), em2) :
    {Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      Nat.is_le(_, Nat.max(R.Mem.cells(StripState(st)), Me.Need(Hp.Cx.ds(x), StripState(st), s))) ==
      Mv.Next.mem(x, st, s, st2) : Bool}
  %Equal.sym(Nat, R.Mem.cells(StripState(st)), R.Mem.cells(st), em1) :
    {Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      Nat.is_le(R.Mem.cells(st2), Nat.max(_, Me.Need(Hp.Cx.ds(x), StripState(st), s))) ==
      Mv.Next.mem(x, st, s, st2) : Bool}
  %Equal.sym(Nat, Me.Need(Hp.Cx.ds(x), StripState(st), s), Me.Need(Hp.Cx.ds(x), st, s), en) :
    {Nat.is_le(R.Stat(st2), R.Stat(st)) &&
      Nat.is_le(R.Mem.cells(st2), Nat.max(R.Mem.cells(st), _)) ==
      Mv.Next.mem(x, st, s, st2) : Bool}
  {==}

# Generic Ok / Tot lifting across StripOut
def vm.ok_lift_strip(o: Cr.Cir.Out, +lim: Nat, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ho: Lg.Ok(StripOut(o), lim, b, P, H),
  hq: OutNext(o, Q)) ->
  Lg.Ok(o, lim, b, st2 => P(StripState(st2)) & Q(st2), k => st2 => H(k, StripState(st2))):
  match o:
    case Cr.Cir.Out.next{st2}:
      (ho, hq)
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.halt{k, st2}:
      ho
    case Cr.Cir.Out.out_of_memory{}:
      ho
    case Cr.Cir.Out.trap{}:
      ho
    case Cr.Cir.Out.not_done{}:
      ho

def vm.tot_lift_strip(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  ht: Lg.Tot.go(funcs, in_func, s, StripState(st), b, P, H),
  hcomm: @+f:Nat -> {StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)) == Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st)) : Cr.Cir.Out},
  hinv: @+f:Nat -> OutNext(Cr.Cir.exec.go(f, funcs, in_func, s, st), Q)) ->
  Lg.Tot.go(funcs, in_func, s, st, b, st2 => P(StripState(st2)) & Q(st2), k => st2 => H(k, StripState(st2))):
  match ht:
    case (+f, ho):
      ho1 : Lg.Ok(StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)), Lg.Lim(st), b, P, H) =
        %Equal.sym(Cr.Cir.Out, StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)), Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st)), hcomm(f)) :
          Lg.Ok(_, Lg.Lim(st), b, P, H)
        %vm.strip_state_lim(st) : Lg.Ok(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st)), _, b, P, H)
        ho
      (f, vm.ok_lift_strip(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, P, Q, H, ho1, hinv(f)))

def vm.ok_strip_inv(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -P: Cr.Cir.State -> Type,
  hp: @+z:Cr.Cir.State -> P(z) -> P(StripState(z)),
  ho: Lg.Ok(o, lim, b, P, Lg.No)) -> Lg.Ok(StripOut(o), lim, b, P, Lg.No):
  match o:
    case Cr.Cir.Out.next{+st}:
      hp(st, ho)
    case Cr.Cir.Out.br{_, _}:
      ho
    case Cr.Cir.Out.halt{_, _}:
      ho
    case Cr.Cir.Out.out_of_memory{}:
      ho
    case Cr.Cir.Out.trap{}:
      ho
    case Cr.Cir.Out.not_done{}:
      ho

def vm.tot_lift_strip_n(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -P: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type,
  hp: @+z:Cr.Cir.State -> P(z) -> P(StripState(z)),
  ht: Lg.Tot.go(funcs, in_func, s, StripState(st), b, P, Lg.No),
  hcomm: @+f:Nat -> {StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)) == StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st))) : Cr.Cir.Out},
  hinv: @+f:Nat -> OutNext(Cr.Cir.exec.go(f, funcs, in_func, s, st), Q)) ->
  Lg.Tot.go(funcs, in_func, s, st, b, st2 => P(StripState(st2)) & Q(st2), k => st2 => Lg.No(k, StripState(st2))):
  match ht:
    case (+f, ho):
      hoN : Lg.Ok(StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st))), Lg.Lim(StripState(st)), b, P, Lg.No) =
        vm.ok_strip_inv(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st)), Lg.Lim(StripState(st)), b, P, hp, ho)
      ho1 : Lg.Ok(StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)), Lg.Lim(st), b, P, Lg.No) =
        %Equal.sym(Cr.Cir.Out, StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, st)),
          StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st))), hcomm(f)) :
          Lg.Ok(_, Lg.Lim(st), b, P, Lg.No)
        %vm.strip_state_lim(st) : Lg.Ok(StripOut(Cr.Cir.exec.go(f, funcs, in_func, s, StripState(st))), _, b, P, Lg.No)
        hoN
      (f, vm.ok_lift_strip(Cr.Cir.exec.go(f, funcs, in_func, s, st), Lg.Lim(st), b, P, Q, Lg.No, ho1, hinv(f)))

# StripOut distributivity over Cir.exec combinators
def vm.strip_out_no_br(r: Cr.Cir.Out) ->
  {StripOut(Cr.Cir.exec.no_br(r)) == Cr.Cir.exec.no_br(StripOut(r)) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.strip_out_exit_block(r: Cr.Cir.Out) ->
  {StripOut(Cr.Cir.exec.exit_block(r)) == Cr.Cir.exec.exit_block(StripOut(r)) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{_}:
      {==}
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.strip_out_br_depth(d: Nat, +st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.br_depth(d, st)) == Cr.Cir.exec.br_depth(d, StripState(st)) : Cr.Cir.Out}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def vm.strip_out_br_table(v: Maybe<&2, U32>, +n: Nat, +st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.br_table(v, n, st)) == Cr.Cir.exec.br_table(v, n, StripState(st)) : Cr.Cir.Out}:
  match v:
    case Some{+x}:
      vm.strip_out_br_depth(Cr.Cir.br_table.target(n, x, 0n), st)
    case None{}:
      {==}

def vm.strip_out_arm_after(r: Cr.Cir.Out, +rem: Nat) ->
  {StripOut(Cr.Cir.exec.arm.after(r, rem)) == Cr.Cir.exec.arm.after(StripOut(r), rem) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{+st}:
      vm.strip_out_br_depth(rem, st)
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.strip_out_then(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type,
  k1: Cr.Cir.State -> Cr.Cir.Out, k2: Cr.Cir.State -> Cr.Cir.Out,
  hq: OutNext(r, Q),
  hk: @+st:Cr.Cir.State -> Q(st) -> {StripOut(k1(st)) == k2(StripState(st)) : Cr.Cir.Out}) ->
  {StripOut(Cr.Cir.exec.then(r, k1)) == Cr.Cir.exec.then(StripOut(r), k2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{+st}:
      hk(st, hq)
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.out_inv_no_br(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, h: OutInv(r, Q)) ->
  OutInv(Cr.Cir.exec.no_br(r), Q):
  match r:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.out_inv_exit_block(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, h: OutInv(r, Q)) ->
  OutInv(Cr.Cir.exec.exit_block(r), Q):
  match r:
    case Cr.Cir.Out.next{_}:
      h
    case Cr.Cir.Out.br{0n, _}:
      h
    case Cr.Cir.Out.br{1n+_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.out_inv_br_depth(d: Nat, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, hq: Q(st)) ->
  OutInv(Cr.Cir.exec.br_depth(d, st), Q):
  match d:
    case 0n:
      hq
    case 1n+_:
      hq

def vm.out_inv_br_table(v: Maybe<&2, U32>, +n: Nat, +st: Cr.Cir.State, -Q: Cr.Cir.State -> Type, hq: Q(st)) ->
  OutInv(Cr.Cir.exec.br_table(v, n, st), Q):
  match v:
    case Some{+x}:
      vm.out_inv_br_depth(Cr.Cir.br_table.target(n, x, 0n), st, Q, hq)
    case None{}:
      Unit{}

def vm.out_inv_arm_after(r: Cr.Cir.Out, +rem: Nat, -Q: Cr.Cir.State -> Type, h: OutInv(r, Q)) ->
  OutInv(Cr.Cir.exec.arm.after(r, rem), Q):
  match r:
    case Cr.Cir.Out.next{+st}:
      vm.out_inv_br_depth(rem, st, Q, h)
    case Cr.Cir.Out.br{0n, _}:
      h
    case Cr.Cir.Out.br{1n+_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.out_inv_then(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type, k: Cr.Cir.State -> Cr.Cir.Out,
  hr: OutInv(r, Q), hk: @+st:Cr.Cir.State -> Q(st) -> OutInv(k(st), Q)) ->
  OutInv(Cr.Cir.exec.then(r, k), Q):
  match r:
    case Cr.Cir.Out.next{+st}:
      hk(st, hr)
    case Cr.Cir.Out.br{_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.strip_out_arm(r: Cr.Cir.Out, +rem: Nat, -Q: Cr.Cir.State -> Type,
  k1: Cr.Cir.State -> Cr.Cir.Out, k2: Cr.Cir.State -> Cr.Cir.Out,
  hq: OutNext(r, Q),
  hk: @+st:Cr.Cir.State -> Q(st) -> {StripOut(k1(st)) == k2(StripState(st)) : Cr.Cir.Out}) ->
  {StripOut(Cr.Cir.exec.arm(r, rem, k1)) == Cr.Cir.exec.arm(StripOut(r), rem, k2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{+st}:
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.arm.after(k1(st), rem)),
        Cr.Cir.exec.arm.after(StripOut(k1(st)), rem),
        Cr.Cir.exec.arm.after(k2(StripState(st)), rem),
        vm.strip_out_arm_after(k1(st), rem),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem),
          StripOut(k1(st)), k2(StripState(st)), hk(st, hq)))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.out_inv_arm(r: Cr.Cir.Out, +rem: Nat, -Q: Cr.Cir.State -> Type,
  k: Cr.Cir.State -> Cr.Cir.Out, hr: OutInv(r, Q),
  hk: @+st:Cr.Cir.State -> Q(st) -> OutInv(k(st), Q)) ->
  OutInv(Cr.Cir.exec.arm(r, rem, k), Q):
  match r:
    case Cr.Cir.Out.next{+st}:
      vm.out_inv_arm_after(k(st), rem, Q, hk(st, hr))
    case Cr.Cir.Out.br{0n, _}:
      hr
    case Cr.Cir.Out.br{1n+_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.strip_out_switch_end(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type,
  k1: Cr.Cir.State -> Cr.Cir.Out, k2: Cr.Cir.State -> Cr.Cir.Out,
  hq: OutNext(r, Q),
  hk: @+st:Cr.Cir.State -> Q(st) -> {StripOut(k1(st)) == k2(StripState(st)) : Cr.Cir.Out}) ->
  {StripOut(Cr.Cir.exec.switch_end(r, k1)) == Cr.Cir.exec.switch_end(StripOut(r), k2) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{+st}:
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.exit_block(k1(st))),
        Cr.Cir.exec.exit_block(StripOut(k1(st))),
        Cr.Cir.exec.exit_block(k2(StripState(st))),
        vm.strip_out_exit_block(k1(st)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.exit_block(z),
          StripOut(k1(st)), k2(StripState(st)), hk(st, hq)))
    case Cr.Cir.Out.br{0n, _}:
      {==}
    case Cr.Cir.Out.br{1n+_, _}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.out_of_memory{}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}
    case Cr.Cir.Out.not_done{}:
      {==}

def vm.out_inv_switch_end(r: Cr.Cir.Out, -Q: Cr.Cir.State -> Type,
  k: Cr.Cir.State -> Cr.Cir.Out, hr: OutInv(r, Q),
  hk: @+st:Cr.Cir.State -> Q(st) -> OutInv(k(st), Q)) ->
  OutInv(Cr.Cir.exec.switch_end(r, k), Q):
  match r:
    case Cr.Cir.Out.next{+st}:
      vm.out_inv_exit_block(k(st), Q, hk(st, hr))
    case Cr.Cir.Out.br{0n, _}:
      hr
    case Cr.Cir.Out.br{1n+_, _}:
      hr
    case Cr.Cir.Out.halt{_, _}:
      hr
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.strip_out_if_of(z: Bool, y1: Unit -> Cr.Cir.Out, y2: Unit -> Cr.Cir.Out,
  n1: Unit -> Cr.Cir.Out, n2: Unit -> Cr.Cir.Out,
  hy: {z == False{} : Bool} -> {StripOut(y1(Unit{})) == y2(Unit{}) : Cr.Cir.Out},
  hn: {z == True{} : Bool} -> {StripOut(n1(Unit{})) == n2(Unit{}) : Cr.Cir.Out}) ->
  {StripOut(Cr.Cir.exec.if.of(z, y1, n1)) == Cr.Cir.exec.if.of(z, y2, n2) : Cr.Cir.Out}:
  match z:
    case False{}:
      hy({==})
    case True{}:
      hn({==})

def vm.strip_out_if(c: Maybe<&2, U32>, y1: Unit -> Cr.Cir.Out, y2: Unit -> Cr.Cir.Out,
  n1: Unit -> Cr.Cir.Out, n2: Unit -> Cr.Cir.Out,
  hy: @+x:U32 -> {c == Some{x} : Maybe<&2, U32>} -> {U32.is_zero(x) == False{} : Bool} -> {StripOut(y1(Unit{})) == y2(Unit{}) : Cr.Cir.Out},
  hn: @+x:U32 -> {c == Some{x} : Maybe<&2, U32>} -> {U32.is_zero(x) == True{} : Bool} -> {StripOut(n1(Unit{})) == n2(Unit{}) : Cr.Cir.Out}) ->
  {StripOut(Cr.Cir.exec.if(c, y1, n1)) == Cr.Cir.exec.if(c, y2, n2) : Cr.Cir.Out}:
  match c:
    case Some{+x}:
      vm.strip_out_if_of(U32.is_zero(x), y1, y2, n1, n2, h => hy(x, {==}, h), h => hn(x, {==}, h))
    case None{}:
      {==}

def vm.out_inv_if_of(z: Bool, -Q: Cr.Cir.State -> Type, y: Unit -> Cr.Cir.Out, n: Unit -> Cr.Cir.Out,
  hy: {z == False{} : Bool} -> OutInv(y(Unit{}), Q),
  hn: {z == True{} : Bool} -> OutInv(n(Unit{}), Q)) ->
  OutInv(Cr.Cir.exec.if.of(z, y, n), Q):
  match z:
    case False{}:
      hy({==})
    case True{}:
      hn({==})

def vm.out_inv_if(c: Maybe<&2, U32>, -Q: Cr.Cir.State -> Type, y: Unit -> Cr.Cir.Out, n: Unit -> Cr.Cir.Out,
  hy: @+x:U32 -> {c == Some{x} : Maybe<&2, U32>} -> {U32.is_zero(x) == False{} : Bool} -> OutInv(y(Unit{}), Q),
  hn: @+x:U32 -> {c == Some{x} : Maybe<&2, U32>} -> {U32.is_zero(x) == True{} : Bool} -> OutInv(n(Unit{}), Q)) ->
  OutInv(Cr.Cir.exec.if(c, y, n), Q):
  match c:
    case Some{+x}:
      vm.out_inv_if_of(U32.is_zero(x), Q, y, n, h => hy(x, {==}, h), h => hn(x, {==}, h))
    case None{}:
      Unit{}

def vm.strip_out_call_oom_check(is_oom: Bool, +st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.call.oom_check(is_oom, st)) == Cr.Cir.exec.call.oom_check(is_oom, StripState(st)) : Cr.Cir.Out}:
  match is_oom:
    case True{}:
      {==}
    case False{}:
      {==}

def vm.strip_out_call_store(rs: Maybe<&2, List<&2, U32>>, +oom_zero: Bool, +rvals: List<&2, U32>, st2: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.call.store(rs, oom_zero, rvals, st2)) ==
    Cr.Cir.exec.call.store(rs, oom_zero, rvals, StripState(st2)) : Cr.Cir.Out}:
  match rs st2:
    case Some{+regs2} Cr.Cir.State{_, +cells2, +free2, +next2, +first2, +image2, +pages2, +limit2, +input2, +out2, +outn2}:
      vm.strip_out_call_oom_check(Cr.Cir.call.is_oom_vals(oom_zero, rvals),
        Cr.Cir.State{regs2, cells2, free2, next2, first2, image2, pages2, limit2, input2, out2, outn2})
    case None{} _:
      {==}

def vm.strip_out_call_ret(rvals: Maybe<&2, List<&2, U32>>, +crg: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool, st2: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.call.ret(rvals, crg, dsts, oom_zero, st2)) ==
    Cr.Cir.exec.call.ret(rvals, crg, dsts, oom_zero, StripState(st2)) : Cr.Cir.Out}:
  match rvals:
    case Some{+vs}:
      vm.strip_out_call_store(Cr.Cir.regs.set_many(crg, dsts, vs), oom_zero, vs, st2)
    case None{}:
      {==}

def vm.strip_out_call_oom_ok(ok: Bool) ->
  {StripOut(Cr.Cir.exec.call.oom_ok(ok)) == Cr.Cir.exec.call.oom_ok(ok) : Cr.Cir.Out}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def vm.strip_out_call_done(r: Cr.Cir.Out, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +crg: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool, -Q: Cr.Cir.State -> Type,
  hq: OutNext(r, Q),
  hret: @+st2:Cr.Cir.State -> Q(st2) ->
    {Cr.Cir.eval.many(True{}, ret, st2) == Cr.Cir.eval.many(True{}, ret, StripState(st2)) : Maybe<&2, List<&2, U32>>}) ->
  {StripOut(Cr.Cir.exec.call.done(r, ret, oom, crg, dsts, oom_zero)) ==
    Cr.Cir.exec.call.done(StripOut(r), ret, oom, crg, dsts, oom_zero) : Cr.Cir.Out}:
  match r:
    case Cr.Cir.Out.next{+st2}:
      +er = hret(st2, hq)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, st2), crg, dsts, oom_zero, st2)),
        Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, st2), crg, dsts, oom_zero, StripState(st2)),
        Cr.Cir.exec.call.ret(Cr.Cir.eval.many(True{}, ret, StripState(st2)), crg, dsts, oom_zero, StripState(st2)),
        vm.strip_out_call_ret(Cr.Cir.eval.many(True{}, ret, st2), crg, dsts, oom_zero, st2),
        Equal.cong(Maybe<&2, List<&2, U32>>, Cr.Cir.Out, z => Cr.Cir.exec.call.ret(z, crg, dsts, oom_zero, StripState(st2)),
          Cr.Cir.eval.many(True{}, ret, st2), Cr.Cir.eval.many(True{}, ret, StripState(st2)), er))
    case Cr.Cir.Out.out_of_memory{}:
      vm.strip_out_call_oom_ok(
        oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, crg), dsts))
    case Cr.Cir.Out.not_done{}:
      {==}
    case Cr.Cir.Out.halt{_, _}:
      {==}
    case Cr.Cir.Out.br{_, _}:
      {==}
    case Cr.Cir.Out.trap{}:
      {==}

# Primitive Cir.exec commutation lemmas
def vm.strip_exec_set_of(regs: Maybe<&2, List<&2, U32>>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.set.of(regs, st)) == Cr.Cir.exec.set.of(regs, StripState(st)) : Cr.Cir.Out}:
  match regs st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def vm.strip_exec_set(+r: Nat, v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.set(r, v, st)) == Cr.Cir.exec.set(r, v, StripState(st)) : Cr.Cir.Out}:
  match v st:
    case Some{x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_set_of(Cr.Cir.regs.set(rg, r, x), Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})
    case None{} _:
      {==}

def vm.strip_exec_emit_of(pages: Maybe<&2, U32>, +v: U32, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.emit.of(pages, v, st)) == Cr.Cir.exec.emit.of(pages, v, StripState(st)) : Cr.Cir.Out}:
  match pages st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def vm.strip_exec_emit_if(ok: Bool, +b: U32, +v: U32, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.emit.if(ok, b, v, st)) == Cr.Cir.exec.emit.if(ok, b, v, StripState(st)) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_emit_of(Cr.Cir.room(b, pg, lm), v, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})
    case False{} _:
      {==}

def vm.strip_exec_emit(v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.emit(v, st)) == Cr.Cir.exec.emit(v, StripState(st)) : Cr.Cir.Out}:
  match v st:
    case Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +b = U32.add(Cr.Cir.at(nx), on)
      vm.strip_exec_emit_if(U32.is_lt(nx, 268435456) && U32.is_ge(b, on), b, x,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})
    case None{} _:
      {==}

def vm.strip_exec_emit_in(in_func: Bool, +e: Cr.Cir.Expr, +st: Cr.Cir.State,
  +he: {Cr.Cir.eval.in(False{}, e, st) == Cr.Cir.eval.in(False{}, e, StripState(st)) : Maybe<&2, U32>}) ->
  {StripOut(Cr.Cir.exec.emit.in(in_func, e, st)) == Cr.Cir.exec.emit.in(in_func, e, StripState(st)) : Cr.Cir.Out}:
  match in_func:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, e, st), st)),
        Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, e, st), StripState(st)),
        Cr.Cir.exec.emit(Cr.Cir.eval.in(False{}, e, StripState(st)), StripState(st)),
        vm.strip_exec_emit(Cr.Cir.eval.in(False{}, e, st), st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.emit(z, StripState(st)),
          Cr.Cir.eval.in(False{}, e, st), Cr.Cir.eval.in(False{}, e, StripState(st)), he))

def vm.strip_exec_halt_in(in_func: Bool, +s: U32, +st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.halt.in(in_func, s, st)) == Cr.Cir.exec.halt.in(in_func, s, StripState(st)) : Cr.Cir.Out}:
  match in_func:
    case True{}:
      {==}
    case False{}:
      {==}

# StripCell commutes with Cell.set for k = 1n, 2n unconditionally; and for k = 0n/3n when tag != T.ref
def vm.strip_cell_set1(c: Cr.Cir.Cell, +v: U32) ->
  {StripCell(Cr.Cir.Cell.set(1n, c, v)) == Cr.Cir.Cell.set(1n, StripCell(c), v) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {StripCell(Cr.Cir.Cell{f0, v, f2, f3}) == Cr.Cir.Cell.set(1n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, v, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, v, f2, f3}) ==
              Cr.Cir.Cell.set(1n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, v, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, v, f2, f3}) ==
              Cr.Cir.Cell.set(1n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
          {==})

def vm.strip_cell_set2(c: Cr.Cir.Cell, +v: U32) ->
  {StripCell(Cr.Cir.Cell.set(2n, c, v)) == Cr.Cir.Cell.set(2n, StripCell(c), v) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      K.bool.case(U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()),
        {StripCell(Cr.Cir.Cell{f0, f1, v, f3}) == Cr.Cir.Cell.set(2n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell},
        +ht =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), True{}, ht) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, v, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, v, f3}) ==
              Cr.Cir.Cell.set(2n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
          {==},
        +hf =>
          %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hf) :
            {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, v, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, v, f3}) ==
              Cr.Cir.Cell.set(2n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
          {==})

def vm.strip_cell_non_ref(c: Cr.Cir.Cell,
  +hnr: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == False{} : Bool},
  +hnf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool}) ->
  {StripCell(c) == c : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hp = K.bool.or_f(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hnr, hnf)
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hp) :
        {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}) ==
          Cr.Cir.Cell{f0, f1, f2, f3} : Cr.Cir.Cell}
      {==}

def vm.strip_cell_set0_non_ref(c: Cr.Cir.Cell, +v: U32,
  +hcr: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == False{} : Bool},
  +hcf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool},
  +hvr: {U32.is_eq(U32.and(v, 63), Mc.T.ref()) == False{} : Bool},
  +hvf: {U32.is_eq(U32.and(v, 63), Mc.K.free()) == False{} : Bool}) ->
  {StripCell(Cr.Cir.Cell.set(0n, c, v)) == Cr.Cir.Cell.set(0n, StripCell(c), v) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hpv = K.bool.or_f(U32.is_eq(U32.and(v, 63), Mc.T.ref()), U32.is_eq(U32.and(v, 63), Mc.K.free()), hvr, hvf)
      +hpc = K.bool.or_f(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hcr, hcf)
      %Equal.sym(Bool, U32.is_eq(U32.and(v, 63), Mc.T.ref()) || U32.is_eq(U32.and(v, 63), Mc.K.free()), False{}, hpv) :
        {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{v, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{v, f1, f2, f3}) ==
          Cr.Cir.Cell.set(0n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hpc) :
        {Cr.Cir.Cell{v, f1, f2, f3} ==
          Cr.Cir.Cell.set(0n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
      {==}

def vm.strip_cell_set3_non_ref(c: Cr.Cir.Cell, +v: U32,
  +hcr: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.T.ref()) == False{} : Bool},
  +hcf: {U32.is_eq(U32.and(Cr.Cir.Cell.get(0n, c), 63), Mc.K.free()) == False{} : Bool}) ->
  {StripCell(Cr.Cir.Cell.set(3n, c, v)) == Cr.Cir.Cell.set(3n, StripCell(c), v) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +hpc = K.bool.or_f(U32.is_eq(U32.and(f0, 63), Mc.T.ref()), U32.is_eq(U32.and(f0, 63), Mc.K.free()), hcr, hcf)
      %Equal.sym(Bool, U32.is_eq(U32.and(f0, 63), Mc.T.ref()) || U32.is_eq(U32.and(f0, 63), Mc.K.free()), False{}, hpc) :
        {Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(v, 255)}, Cr.Cir.Cell{f0, f1, f2, v}) ==
          Cr.Cir.Cell.set(3n, Bool.pick(Cr.Cir.Cell, _, Cr.Cir.Cell{f0, f1, f2, U32.and(f3, 255)}, Cr.Cir.Cell{f0, f1, f2, f3}), v) : Cr.Cir.Cell}
      {==}

def vm.strip_exec_store_if(ok: Bool, +k: Nat, +i: U32, +v: U32, st: Cr.Cir.State,
  +hcell: {StripCell(Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(Lg.St.cells(st), i), v)) ==
            Cr.Cir.Cell.set(k, StripCell(Cr.Cir.Cells.get(Lg.St.cells(st), i)), v) : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.store.if(ok, k, i, v, st)) == Cr.Cir.exec.store.if(ok, k, i, v, StripState(st)) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +ec1 = vm.strip_cells_set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v))
      +ec2 = Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(StripCells(cl), i, z),
        StripCell(Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v)),
        Cr.Cir.Cell.set(k, StripCell(Cr.Cir.Cells.get(cl, i)), v), hcell)
      +ec3 = Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(StripCells(cl), i, Cr.Cir.Cell.set(k, z, v)),
        StripCell(Cr.Cir.Cells.get(cl, i)), Cr.Cir.Cells.get(StripCells(cl), i),
        Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(StripCells(cl), i), StripCell(Cr.Cir.Cells.get(cl, i)), vm.strip_cells_get(cl, i)))
      +ec = Equal.trans(Cr.Cir.Cells,
        StripCells(Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v))),
        Cr.Cir.Cells.set(StripCells(cl), i, Cr.Cir.Cell.set(k, StripCell(Cr.Cir.Cells.get(cl, i)), v)),
        Cr.Cir.Cells.set(StripCells(cl), i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(StripCells(cl), i), v)),
        Equal.trans(Cr.Cir.Cells,
          StripCells(Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v))),
          Cr.Cir.Cells.set(StripCells(cl), i, StripCell(Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v))),
          Cr.Cir.Cells.set(StripCells(cl), i, Cr.Cir.Cell.set(k, StripCell(Cr.Cir.Cells.get(cl, i)), v)),
          ec1, ec2),
        ec3)
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Out,
        z => Cr.Cir.Out.next{Cr.Cir.State{rg, z, fr, nx, fi, im, pg, lm, in0, ou, on}},
        StripCells(Cr.Cir.Cells.set(cl, i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(cl, i), v))),
        Cr.Cir.Cells.set(StripCells(cl), i, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(StripCells(cl), i), v)), ec)
    case False{} _:
      {==}

def vm.strip_exec_store1(c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.store(1n, c, v, st)) == Cr.Cir.exec.store(1n, c, v, StripState(st)) : Cr.Cir.Out}:
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_store_if(Cr.Cir.is_cell(i, im, fi, nx), 1n, i, x,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on},
        vm.strip_cell_set1(Cr.Cir.Cells.get(cl, i), x))
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_exec_store2(c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.store(2n, c, v, st)) == Cr.Cir.exec.store(2n, c, v, StripState(st)) : Cr.Cir.Out}:
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_store_if(Cr.Cir.is_cell(i, im, fi, nx), 2n, i, x,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on},
        vm.strip_cell_set2(Cr.Cir.Cells.get(cl, i), x))
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.out_next_unit(o: Cr.Cir.Out) -> OutNext(o, _ => Unit):
  match o:
    case Cr.Cir.Out.next{_}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.not_done{}:
      Unit{}

def vm.strip_exec_store0(c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State,
  hnc: @+i:U32 -> {c == Some{i} : Maybe<&2, U32>} -> {U32.is_eq(Hp.Tg(Lg.St.cells(st), i), Mc.T.ref()) == False{} : Bool},
  hnc2: @+i:U32 -> {c == Some{i} : Maybe<&2, U32>} -> {U32.is_eq(Hp.Tg(Lg.St.cells(st), i), Mc.K.free()) == False{} : Bool},
  hnv: @+x:U32 -> {v == Some{x} : Maybe<&2, U32>} -> {U32.is_eq(U32.and(x, 63), Mc.T.ref()) == False{} : Bool},
  hnv2: @+x:U32 -> {v == Some{x} : Maybe<&2, U32>} -> {U32.is_eq(U32.and(x, 63), Mc.K.free()) == False{} : Bool}) ->
  {StripOut(Cr.Cir.exec.store(0n, c, v, st)) == Cr.Cir.exec.store(0n, c, v, StripState(st)) : Cr.Cir.Out}:
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_store_if(Cr.Cir.is_cell(i, im, fi, nx), 0n, i, x,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on},
        vm.strip_cell_set0_non_ref(Cr.Cir.Cells.get(cl, i), x, hnc(i, {==}), hnc2(i, {==}), hnv(x, {==}), hnv2(x, {==})))
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_exec_store3(c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State,
  hn: @+i:U32 -> {c == Some{i} : Maybe<&2, U32>} -> {U32.is_eq(Hp.Tg(Lg.St.cells(st), i), Mc.T.ref()) == False{} : Bool},
  hn2: @+i:U32 -> {c == Some{i} : Maybe<&2, U32>} -> {U32.is_eq(Hp.Tg(Lg.St.cells(st), i), Mc.K.free()) == False{} : Bool}) ->
  {StripOut(Cr.Cir.exec.store(3n, c, v, st)) == Cr.Cir.exec.store(3n, c, v, StripState(st)) : Cr.Cir.Out}:
  match c v st:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_store_if(Cr.Cir.is_cell(i, im, fi, nx), 3n, i, x,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on},
        vm.strip_cell_set3_non_ref(Cr.Cir.Cells.get(cl, i), x, hn(i, {==}), hn2(i, {==})))
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_release_g(g: Cr.Cir.Cell, +f2: U32, +f3: U32, +fr: U32,
  +e2: {Cr.Cir.Cell.get(2n, g) == f2 : U32},
  +e3: {U32.and(Cr.Cir.Cell.get(3n, g), 255) == U32.and(f3, 255) : U32}) ->
  {StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, g, 46), fr)) ==
    Cr.Cir.Cell{46, fr, f2, U32.and(f3, 255)} : Cr.Cir.Cell}:
  match g:
    case Cr.Cir.Cell{+g0, +g1, +g2, +g3}:
      Equal.trans(Cr.Cir.Cell,
        StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cell{g0, g1, g2, g3}, 46), fr)),
        Cr.Cir.Cell{46, fr, f2, U32.and(g3, 255)},
        Cr.Cir.Cell{46, fr, f2, U32.and(f3, 255)},
        Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cell{46, fr, z, U32.and(g3, 255)}, g2, f2, e2),
        Equal.cong(U32, Cr.Cir.Cell, z => Cr.Cir.Cell{46, fr, f2, z},
          U32.and(g3, 255), U32.and(f3, 255), e3))

def vm.strip_release_cell(c: Cr.Cir.Cell, +fr: U32) ->
  {StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, c, 46), fr)) ==
    StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, StripCell(c), 46), fr)) : Cr.Cir.Cell}:
  match c:
    case Cr.Cir.Cell{+f0, +f1, +f2, +f3}:
      +er = vm.strip_release_g(StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), f2, f3, fr,
        vm.strip_cell_get2(Cr.Cir.Cell{f0, f1, f2, f3}),
        vm.strip_cell_get3_and255(Cr.Cir.Cell{f0, f1, f2, f3}))
      Equal.trans(Cr.Cir.Cell,
        StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cell{f0, f1, f2, f3}, 46), fr)),
        Cr.Cir.Cell{46, fr, f2, U32.and(f3, 255)},
        StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), 46), fr)),
        {==}, Equal.sym(Cr.Cir.Cell, StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n,
          StripCell(Cr.Cir.Cell{f0, f1, f2, f3}), 46), fr)),
          Cr.Cir.Cell{46, fr, f2, U32.and(f3, 255)}, er))

def vm.strip_exec_release_if(ok: Bool, +i: U32, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.release.if(ok, i, st)) == StripOut(Cr.Cir.exec.release.if(ok, i, StripState(st))) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +c0 = Cr.Cir.Cells.get(cl, i)
      +c2 = Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, c0, 46), fr)
      +c2g = Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(StripCells(cl), i), 46), fr)
      +c2s = Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, StripCell(c0), 46), fr)
      +ecid = vm.strip_cells_idemp(cl)
      +ecL = vm.strip_cells_set(cl, i, c2)
      +ec1 = Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(StripCells(cl), i, z),
        StripCell(c2), StripCell(c2s), vm.strip_release_cell(c0, fr))
      +eget = Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(StripCells(cl), i), StripCell(c0), vm.strip_cells_get(cl, i))
      +ecc : {StripCell(c2s) == StripCell(c2g) : Cr.Cir.Cell} =
        Equal.cong(Cr.Cir.Cell, Cr.Cir.Cell, z => StripCell(Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, z, 46), fr)),
          StripCell(c0), Cr.Cir.Cells.get(StripCells(cl), i), eget)
      +ec2 = Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(StripCells(cl), i, z),
        StripCell(c2s), StripCell(c2g), ecc)
      +ec3 = Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, i, StripCell(c2g)),
        StripCells(cl), StripCells(StripCells(cl)), Equal.sym(Cr.Cir.Cells, StripCells(StripCells(cl)), StripCells(cl), ecid))
      +ec4 = vm.strip_cells_set(StripCells(cl), i, c2g)
      +ec = Equal.trans(Cr.Cir.Cells,
        StripCells(Cr.Cir.Cells.set(cl, i, c2)),
        Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2g)),
        StripCells(Cr.Cir.Cells.set(StripCells(cl), i, c2g)),
        Equal.trans(Cr.Cir.Cells,
          StripCells(Cr.Cir.Cells.set(cl, i, c2)),
          Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2)),
          Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2g)),
          ecL,
          Equal.trans(Cr.Cir.Cells,
            Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2)),
            Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2s)),
            Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2g)),
            ec1, ec2)),
        Equal.trans(Cr.Cir.Cells,
          Cr.Cir.Cells.set(StripCells(cl), i, StripCell(c2g)),
          Cr.Cir.Cells.set(StripCells(StripCells(cl)), i, StripCell(c2g)),
          StripCells(Cr.Cir.Cells.set(StripCells(cl), i, c2g)),
          ec3, Equal.sym(Cr.Cir.Cells, StripCells(Cr.Cir.Cells.set(StripCells(cl), i, c2g)),
            Cr.Cir.Cells.set(StripCells(StripCells(cl)), i, StripCell(c2g)), ec4)))
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Out,
        z => Cr.Cir.Out.next{Cr.Cir.State{rg, z, i, nx, fi, im, pg, lm, in0, ou, on}},
        StripCells(Cr.Cir.Cells.set(cl, i, c2)),
        StripCells(Cr.Cir.Cells.set(StripCells(cl), i, c2g)), ec)
    case False{} _:
      {==}

def vm.strip_exec_release(c: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.release(c, st)) == StripOut(Cr.Cir.exec.release(c, StripState(st))) : Cr.Cir.Out}:
  match c st:
    case Some{+i} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_release_if(Bool.not(U32.is_zero(i)) && Cr.Cir.is_cell(i, im, fi, nx), i,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})
    case None{} _:
      {==}

def vm.strip_exec_took(+r: Nat, +i: U32, init: Maybe<&2, Cr.Cir.Cell>, st: Cr.Cir.State,
  +fr: U32, +nx: U32, +pg: U32,
  hi: @+v:Cr.Cir.Cell -> {init == Some{v} : Maybe<&2, Cr.Cir.Cell>} -> {StripCell(v) == v : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.took(r, i, init, st, fr, nx, pg)) == Cr.Cir.exec.took(r, i, init, StripState(st), fr, nx, pg) : Cr.Cir.Out}:
  match init st:
    case Some{+val} Cr.Cir.State{+rg, +cl, _, _, +fi, +im, _, +lm, +in0, +ou, +on}:
      +ev = hi(val, {==})
      +ec : {StripCells(Cr.Cir.Cells.set(cl, i, val)) == Cr.Cir.Cells.set(StripCells(cl), i, val) : Cr.Cir.Cells} =
        Equal.trans(Cr.Cir.Cells,
          StripCells(Cr.Cir.Cells.set(cl, i, val)),
          Cr.Cir.Cells.set(StripCells(cl), i, StripCell(val)),
          Cr.Cir.Cells.set(StripCells(cl), i, val),
          vm.strip_cells_set(cl, i, val),
          Equal.cong(Cr.Cir.Cell, Cr.Cir.Cells, z => Cr.Cir.Cells.set(StripCells(cl), i, z), StripCell(val), val, ev))
      +s1 : Cr.Cir.State = Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, val), fr, nx, fi, im, pg, lm, in0, ou, on}
      +s2 : Cr.Cir.State = Cr.Cir.State{rg, Cr.Cir.Cells.set(StripCells(cl), i, val), fr, nx, fi, im, pg, lm, in0, ou, on}
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.set(r, Some{i}, s1)),
        Cr.Cir.exec.set(r, Some{i}, StripState(s1)),
        Cr.Cir.exec.set(r, Some{i}, s2),
        vm.strip_exec_set(r, Some{i}, s1),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Out,
          z => Cr.Cir.exec.set(r, Some{i}, Cr.Cir.State{rg, z, fr, nx, fi, im, pg, lm, in0, ou, on}),
          StripCells(Cr.Cir.Cells.set(cl, i, val)), Cr.Cir.Cells.set(StripCells(cl), i, val), ec))
    case None{} Cr.Cir.State{+rg, +cl, _, _, +fi, +im, _, +lm, +in0, +ou, +on}:
      vm.strip_exec_set(r, Some{i}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})

def vm.strip_cell_some_fix(+init: Cr.Cir.Cell, +hi: {StripCell(init) == init : Cr.Cir.Cell}, +v: Cr.Cir.Cell,
  +eq: {Some{init} == Some{v} : Maybe<&2, Cr.Cir.Cell>}) -> {StripCell(v) == v : Cr.Cir.Cell}:
  +ev : {init == v : Cr.Cir.Cell} =
    Equal.cong(Maybe<&2, Cr.Cir.Cell>, Cr.Cir.Cell, mb => Maybe.default(&2, Cr.Cir.Cell, mb, init), Some{init}, Some{v}, eq)
  %ev : {StripCell(_) == _ : Cr.Cir.Cell}
  hi

def vm.strip_exec_bump_of(+r: Nat, +init: Cr.Cir.Cell, +nx: U32, st: Cr.Cir.State, pages: Maybe<&2, U32>,
  +hi: {StripCell(init) == init : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.bump.of(r, init, nx, st, pages)) == Cr.Cir.exec.bump.of(r, init, nx, StripState(st), pages) : Cr.Cir.Out}:
  match pages:
    case Some{+p}:
      vm.strip_exec_took(r, nx, Some{init}, st, 0, U32.inc(nx), p,
        v => eq => vm.strip_cell_some_fix(init, hi, v, eq))
    case None{}:
      {==}

def vm.strip_exec_bump_if(fits: Bool, +r: Nat, +init: Cr.Cir.Cell, +nx: U32, +pg: U32, +lm: U32, st: Cr.Cir.State,
  +hi: {StripCell(init) == init : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.bump.if(fits, r, init, nx, pg, lm, st)) == Cr.Cir.exec.bump.if(fits, r, init, nx, pg, lm, StripState(st)) : Cr.Cir.Out}:
  match fits:
    case True{}:
      vm.strip_exec_bump_of(r, init, nx, st, Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm), hi)
    case False{}:
      {==}

def vm.strip_exec_bump(ok: Bool, +r: Nat, +init: Cr.Cir.Cell, st: Cr.Cir.State,
  +hi: {StripCell(init) == init : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.bump(ok, r, init, st)) == Cr.Cir.exec.bump(ok, r, init, StripState(st)) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_bump_if(U32.is_lt(nx, 268435456), r, init, nx, pg, lm,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, hi)
    case False{} _:
      {==}

def vm.strip_exec_pop_if(ok: Bool, +r: Nat, init: Maybe<&2, Cr.Cir.Cell>, +fr: U32, st: Cr.Cir.State,
  hi: @+v:Cr.Cir.Cell -> {init == Some{v} : Maybe<&2, Cr.Cir.Cell>} -> {StripCell(v) == v : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.pop.if(ok, r, init, fr, st)) == Cr.Cir.exec.pop.if(ok, r, init, fr, StripState(st)) : Cr.Cir.Out}:
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +f0, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +s0 : Cr.Cir.State = Cr.Cir.State{rg, cl, f0, nx, fi, im, pg, lm, in0, ou, on}
      +ef = vm.strip_fd1(cl, fr)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.took(r, fr, init, s0, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, pg)),
        Cr.Cir.exec.took(r, fr, init, StripState(s0), Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, pg),
        Cr.Cir.exec.took(r, fr, init, StripState(s0), Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(StripCells(cl), fr)), nx, pg),
        vm.strip_exec_took(r, fr, init, s0, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, pg, hi),
        Equal.cong(U32, Cr.Cir.Out, z => Cr.Cir.exec.took(r, fr, init, StripState(s0), z, nx, pg),
          Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(StripCells(cl), fr)),
          Equal.sym(U32, Hp.Fd(1n, StripCells(cl), fr), Hp.Fd(1n, cl, fr), ef)))
    case False{} _:
      {==}

def vm.strip_exec_take(is_empty: Bool, +r: Nat, +binit: Cr.Cir.Cell, rinit: Maybe<&2, Cr.Cir.Cell>, st: Cr.Cir.State,
  +hb: {StripCell(binit) == binit : Cr.Cir.Cell},
  hr: @+v:Cr.Cir.Cell -> {rinit == Some{v} : Maybe<&2, Cr.Cir.Cell>} -> {StripCell(v) == v : Cr.Cir.Cell}) ->
  {StripOut(Cr.Cir.exec.take(is_empty, r, binit, rinit, st)) == Cr.Cir.exec.take(is_empty, r, binit, rinit, StripState(st)) : Cr.Cir.Out}:
  match is_empty st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_bump(U32.is_zero(on) && Bool.not(U32.is_zero(nx)), r, binit,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, hb)
    case False{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_pop_if(Cr.Cir.is_cell(fr, im, fi, nx), r, rinit, fr,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, hr)

def vm.strip_exec_alloc(+r: Nat, st: Cr.Cir.State) ->
  {StripOut(Cr.Cir.exec.alloc(r, st)) == Cr.Cir.exec.alloc(r, StripState(st)) : Cr.Cir.Out}:
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.strip_exec_take(U32.is_zero(fr), r, Cr.Cir.Cell.zero(), None{},
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, {==},
        v => eq => K.bool.ff({StripCell(v) == v : Cr.Cir.Cell},
          Equal.cong(Maybe<&2, Cr.Cir.Cell>, Bool, mb => Maybe.is_some(&2, Cr.Cir.Cell, mb), None{}, Some{v}, eq)))

def vm.strip_exec_make(+r: Nat, f0: Maybe<&2, U32>, f1: Maybe<&2, U32>, f2: Maybe<&2, U32>, f3: Maybe<&2, U32>, st: Cr.Cir.State,
  hn: @+v0:U32 -> {f0 == Some{v0} : Maybe<&2, U32>} -> {U32.is_eq(U32.and(v0, 63), Mc.T.ref()) == False{} : Bool},
  hnf: @+v0:U32 -> {f0 == Some{v0} : Maybe<&2, U32>} -> {U32.is_eq(U32.and(v0, 63), Mc.K.free()) == False{} : Bool}) ->
  {StripOut(Cr.Cir.exec.make(r, f0, f1, f2, f3, st)) == Cr.Cir.exec.make(r, f0, f1, f2, f3, StripState(st)) : Cr.Cir.Out}:
  match f0 f1 f2 f3 st:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      +hs : {StripCell(cell) == cell : Cr.Cir.Cell} = vm.strip_cell_non_ref(cell, hn(v0, {==}), hnf(v0, {==}))
      vm.strip_exec_take(U32.is_zero(fr), r, cell, Some{cell},
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, hs,
        v => eq => vm.strip_cell_some_fix(cell, hs, v, eq))
    case None{} _ _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Some{_} None{} _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Some{_} Some{_} None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case Some{_} Some{_} Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# RefMetaOk preservation under Cir cell writes
# Modifying field 1 or field 2 of ANY cell preserves RefMetaOk unconditionally (RefMetaOk only reads f0 and f3)
def vm.cell_get0_set12(k: Nat, c: Cr.Cir.Cell, +v: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(k, c, v)) == Cr.Cir.Cell.get(0n, c) : U32}:
  match k c:
    case 0n _:
      K.bool.ff({Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(0n, c, v)) == Cr.Cir.Cell.get(0n, c) : U32}, hk)
    case 1n Cr.Cir.Cell{_, _, _, _}:
      {==}
    case 2n Cr.Cir.Cell{_, _, _, _}:
      {==}
    case 3n+j _:
      K.bool.ff({Cr.Cir.Cell.get(0n, Cr.Cir.Cell.set(3n+j, c, v)) == Cr.Cir.Cell.get(0n, c) : U32}, hk)

def vm.cell_get3_set12(k: Nat, c: Cr.Cir.Cell, +v: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {Cr.Cir.Cell.get(3n, Cr.Cir.Cell.set(k, c, v)) == Cr.Cir.Cell.get(3n, c) : U32}:
  match k c:
    case 0n _:
      K.bool.ff({Cr.Cir.Cell.get(3n, Cr.Cir.Cell.set(0n, c, v)) == Cr.Cir.Cell.get(3n, c) : U32}, hk)
    case 1n Cr.Cir.Cell{_, _, _, _}:
      {==}
    case 2n Cr.Cir.Cell{_, _, _, _}:
      {==}
    case 3n+j _:
      K.bool.ff({Cr.Cir.Cell.get(3n, Cr.Cir.Cell.set(3n+j, c, v)) == Cr.Cir.Cell.get(3n, c) : U32}, hk)

def vm.cells_set_same(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, o), v, Cr.Cir.Cells.get(m, o)), v,
    Lg.cells.get_set(m, o, v, o),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, o)),
      U32.is_eq(o, o), True{}, vm.u32_eq_refl(o)))

def vm.cells_set_other(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +q: U32, +hne: {U32.is_eq(o, q) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), q) == Cr.Cir.Cells.get(m, q) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), q),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, q), v, Cr.Cir.Cells.get(m, q)), Cr.Cir.Cells.get(m, q),
    Lg.cells.get_set(m, o, v, q),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, q)),
      U32.is_eq(o, q), False{}, hne))

def vm.cells_get_set_f0(+m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32, +c: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {Hp.Fd(0n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == Hp.Fd(0n, m, c) : U32}:
  +vcell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)
  K.bool.case(U32.is_eq(o, c),
    {Hp.Fd(0n, Cr.Cir.Cells.set(m, o, vcell), c) == Hp.Fd(0n, m, c) : U32},
    +heq =>
      +ec = vm.u32_eq_ok(o, c, heq)
      +eg = vm.cells_set_same(m, o, vcell)
      %ec : {Hp.Fd(0n, Cr.Cir.Cells.set(m, o, vcell), _) == Hp.Fd(0n, m, _) : U32}
      Equal.trans(U32, Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), o)),
        Cr.Cir.Cell.get(0n, vcell), Cr.Cir.Cell.get(0n, Cr.Cir.Cells.get(m, o)),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z),
          Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), o), vcell, eg),
        vm.cell_get0_set12(k, Cr.Cir.Cells.get(m, o), v, hk)),
    +hne =>
      +eg = vm.cells_set_other(m, o, vcell, c, hne)
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), c), Cr.Cir.Cells.get(m, c), eg))

def vm.cells_get_set_f3(+m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32, +c: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {Hp.Fd(3n, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c) == Hp.Fd(3n, m, c) : U32}:
  +vcell = Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)
  K.bool.case(U32.is_eq(o, c),
    {Hp.Fd(3n, Cr.Cir.Cells.set(m, o, vcell), c) == Hp.Fd(3n, m, c) : U32},
    +heq =>
      +ec = vm.u32_eq_ok(o, c, heq)
      +eg = vm.cells_set_same(m, o, vcell)
      %ec : {Hp.Fd(3n, Cr.Cir.Cells.set(m, o, vcell), _) == Hp.Fd(3n, m, _) : U32}
      Equal.trans(U32, Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), o)),
        Cr.Cir.Cell.get(3n, vcell), Cr.Cir.Cell.get(3n, Cr.Cir.Cells.get(m, o)),
        Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z),
          Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), o), vcell, eg),
        vm.cell_get3_set12(k, Cr.Cir.Cells.get(m, o), v, hk)),
    +hne =>
      +eg = vm.cells_set_other(m, o, vcell, c, hne)
      Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z),
        Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, vcell), c), Cr.Cir.Cells.get(m, c), eg))

def vm.tbl_f3_low_set12(n: Nat, +at: U32, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {TblF3Low(n, at, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))) == TblF3Low(n, at, m) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +e3 = vm.cells_get_set_f3(m, o, k, v, at, hk)
      +er = vm.tbl_f3_low_set12(j, U32.inc(at), m, o, k, v, hk)
      %Equal.sym(U32, Hp.Fd(3n, m2, at), Hp.Fd(3n, m, at), e3) :
        {U32.is_eq(U32.and(_, 255), _) && TblF3Low(j, U32.inc(at), m2) ==
          U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)) && TblF3Low(j, U32.inc(at), m) : Bool}
      Equal.cong(Bool, Bool, z => U32.is_eq(U32.and(Hp.Fd(3n, m, at), 255), Hp.Fd(3n, m, at)) && z,
        TblF3Low(j, U32.inc(at), m2), TblF3Low(j, U32.inc(at), m), er)

def vm.ref_meta_entry_set12(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +c: U32, t: Bk.Term, +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {RefMetaOk.entry(x, meta, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), c, t) ==
    RefMetaOk.entry(x, meta, m, c, t) : Bool}:
  match t:
    case Bk.Term.Ref{+nm}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +e0 = vm.cells_get_set_f0(m, o, k, v, c, hk)
      +e3 = vm.cells_get_set_f3(m, o, k, v, c, hk)
      +et = Equal.cong(U32, U32, z => U32.and(z, 63), Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
      %Equal.sym(U32, Hp.Tg(m2, c), Hp.Tg(m, c), et) :
        {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
          ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
           (Bool.not(U32.is_eq(_, Mc.T.ref())) || SS.V.ref.meta(meta, Hp.Fd(3n, m2, c), nm))) ==
          RefMetaOk.entry(x, meta, m, c, Bk.Term.Ref{nm}) : Bool}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Bool.not(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))) ||
          ((U32.is_le(c, 282) || U32.is_le(308, c)) &&
           (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.ref())) || SS.V.ref.meta(meta, _, nm))) ==
          RefMetaOk.entry(x, meta, m, c, Bk.Term.Ref{nm}) : Bool}
      {==}
    case Bk.Term.Var{_}:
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

def vm.ref_meta_go_set12(ts: List<&2, Bk.Term>, +x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells,
  +o: U32, +k: Nat, +v: U32, +i: Nat, +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}) ->
  {RefMetaOk.go(ts, x, meta, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v)), i) ==
    RefMetaOk.go(ts, x, meta, m, i) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
      +e1 = vm.ref_meta_entry_set12(x, meta, m, o, k, v, U32.inc(U32.from_nat(i)), t, hk)
      +e2 = vm.ref_meta_go_set12(rest, x, meta, m, o, k, v, 1n+i, hk)
      %Equal.sym(Bool, RefMetaOk.entry(x, meta, m2, U32.inc(U32.from_nat(i)), t),
        RefMetaOk.entry(x, meta, m, U32.inc(U32.from_nat(i)), t), e1) :
        {Bool.and(_, RefMetaOk.go(rest, x, meta, m2, 1n+i)) ==
          Bool.and(RefMetaOk.entry(x, meta, m, U32.inc(U32.from_nat(i)), t), RefMetaOk.go(rest, x, meta, m, 1n+i)) : Bool}
      Equal.cong(Bool, Bool, z => Bool.and(RefMetaOk.entry(x, meta, m, U32.inc(U32.from_nat(i)), t), z),
        RefMetaOk.go(rest, x, meta, m2, 1n+i), RefMetaOk.go(rest, x, meta, m, 1n+i), e2)

def vm.ref_meta.store12(+x: Hp.Cx, +meta: Mc.Img.Trie, +m: Cr.Cir.Cells, +o: U32, +k: Nat, +v: U32,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}, +rm: RefMetaOk(x, meta, m)) ->
  RefMetaOk(x, meta, Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))):
  +m2 = Cr.Cir.Cells.set(m, o, Cr.Cir.Cell.set(k, Cr.Cir.Cells.get(m, o), v))
  +et = vm.tbl_f3_low_set12(25n, Mc.I.table(), m, o, k, v, hk)
  +eg = vm.ref_meta_go_set12(Hp.Cx.img(x), x, meta, m, o, k, v, 0n, hk)
  %Equal.sym(Bool, TblF3Low(25n, Mc.I.table(), m2), TblF3Low(25n, Mc.I.table(), m), et) :
    {U32.is_le(307, Hp.Cx.im(x)) && _ && RefMetaOk.go(Hp.Cx.img(x), x, meta, m2, 0n) == True{} : Bool}
  %Equal.sym(Bool, RefMetaOk.go(Hp.Cx.img(x), x, meta, m2, 0n), RefMetaOk.go(Hp.Cx.img(x), x, meta, m, 0n), eg) :
    {U32.is_le(307, Hp.Cx.im(x)) && TblF3Low(25n, Mc.I.table(), m) && _ == True{} : Bool}
  rm

# Generic SafeExpr / SafeHead / PureSafeStmt lockstep engine
def SafeExpr(e: Cr.Cir.Expr) -> Bool:
  match e:
    case Cr.Cir.Expr.const{_}:
      True{}
    case Cr.Cir.Expr.get{_}:
      True{}
    case Cr.Cir.Expr.size{}:
      True{}
    case Cr.Cir.Expr.byte{i}:
      SafeExpr(i)
    case Cr.Cir.Expr.eqz{a}:
      SafeExpr(a)
    case Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c}, Cr.Cir.Expr.const{w}}:
      U32.is_eq(w, 255) && SafeExpr(c)
    case Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.const{w}, Cr.Cir.Expr.field{3n, c}}:
      U32.is_eq(w, 255) && SafeExpr(c)
    case Cr.Cir.Expr.op{_, a, b}:
      SafeExpr(a) && SafeExpr(b)
    case Cr.Cir.Expr.field{0n, c}:
      SafeExpr(c)
    case Cr.Cir.Expr.field{1n, c}:
      SafeExpr(c)
    case Cr.Cir.Expr.field{2n, c}:
      SafeExpr(c)
    case Cr.Cir.Expr.field{3n+_, _}:
      False{}

def SafeExprs(es: List<&2, Cr.Cir.Expr>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      SafeExpr(e) && SafeExprs(rest)

def vm.strip_eval_field_if(ok: Bool, +k: Nat, +m: Cr.Cir.Cells, +i: U32,
  +hf: {Hp.Fd(k, StripCells(m), i) == Hp.Fd(k, m, i) : U32}) ->
  {Cr.Cir.eval.field.if(ok, k, m, i) == Cr.Cir.eval.field.if(ok, k, StripCells(m), i) : Maybe<&2, U32>}:
  match ok:
    case True{}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Fd(k, m, i), Hp.Fd(k, StripCells(m), i),
        Equal.sym(U32, Hp.Fd(k, StripCells(m), i), Hp.Fd(k, m, i), hf))
    case False{}:
      {==}

def vm.strip_eval_field(+k: Nat, c: Maybe<&2, U32>, st: Cr.Cir.State,
  hf: @+i:U32 -> {c == Some{i} : Maybe<&2, U32>} -> {Hp.Fd(k, StripCells(Lg.St.cells(st)), i) == Hp.Fd(k, Lg.St.cells(st), i) : U32}) ->
  {Cr.Cir.eval.field(k, c, st) == Cr.Cir.eval.field(k, c, StripState(st)) : Maybe<&2, U32>}:
  match c st:
    case Some{+i} Cr.Cir.State{_, +cl, _, +nx, +fi, +im, _, _, _, _, _}:
      vm.strip_eval_field_if(Cr.Cir.is_cell(i, im, fi, nx), k, cl, i, hf(i, {==}))
    case None{} _:
      {==}

def vm.strip_eval_field3_and255_if(ok: Bool, +m: Cr.Cir.Cells, +i: U32) ->
  {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(ok, 3n, m, i), Some{255}) ==
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(ok, 3n, StripCells(m), i), Some{255}) : Maybe<&2, U32>}:
  match ok:
    case True{}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Hp.Fd(3n, m, i), 255), U32.and(Hp.Fd(3n, StripCells(m), i), 255),
        Equal.sym(U32, U32.and(Hp.Fd(3n, StripCells(m), i), 255), U32.and(Hp.Fd(3n, m, i), 255), vm.strip_fd3_and255(m, i)))
    case False{}:
      {==}

def vm.strip_eval_field3_and255(c: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, c, st), Some{255}) ==
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, c, StripState(st)), Some{255}) : Maybe<&2, U32>}:
  match c st:
    case Some{+i} Cr.Cir.State{_, +cl, _, +nx, +fi, +im, _, _, _, _, _}:
      vm.strip_eval_field3_and255_if(Cr.Cir.is_cell(i, im, fi, nx), cl, i)
    case None{} _:
      {==}

def vm.word_and_comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, bt), Word.and(p, bt, at), vm.word_and_comm(p, at, bt))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, bt), Word.and(p, bt, at), vm.word_and_comm(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, at, bt), Word.and(p, bt, at), vm.word_and_comm(p, at, bt))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, at, bt), Word.and(p, bt, at), vm.word_and_comm(p, at, bt))

def vm.u32_and_comm(a: U32, b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{aw} U32{bw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), vm.word_and_comm(32n, aw, bw))

def vm.strip_eval_255_and_field3_if(ok: Bool, +m: Cr.Cir.Cells, +i: U32) ->
  {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field.if(ok, 3n, m, i)) ==
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field.if(ok, 3n, StripCells(m), i)) : Maybe<&2, U32>}:
  match ok:
    case True{}:
      +e1 = vm.u32_and_comm(255, Hp.Fd(3n, m, i))
      +e2 = Equal.sym(U32, U32.and(Hp.Fd(3n, StripCells(m), i), 255), U32.and(Hp.Fd(3n, m, i), 255), vm.strip_fd3_and255(m, i))
      +e3 = vm.u32_and_comm(Hp.Fd(3n, StripCells(m), i), 255)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(255, Hp.Fd(3n, m, i)), U32.and(255, Hp.Fd(3n, StripCells(m), i)),
        Equal.trans(U32, U32.and(255, Hp.Fd(3n, m, i)), U32.and(Hp.Fd(3n, StripCells(m), i), 255), U32.and(255, Hp.Fd(3n, StripCells(m), i)),
          Equal.trans(U32, U32.and(255, Hp.Fd(3n, m, i)), U32.and(Hp.Fd(3n, m, i), 255), U32.and(Hp.Fd(3n, StripCells(m), i), 255), e1, e2), e3))
    case False{}:
      {==}

def vm.strip_eval_255_and_field3(c: Maybe<&2, U32>, st: Cr.Cir.State) ->
  {Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, c, st)) ==
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, c, StripState(st))) : Maybe<&2, U32>}:
  match c st:
    case Some{+i} Cr.Cir.State{_, +cl, _, +nx, +fi, +im, _, _, _, _, _}:
      vm.strip_eval_255_and_field3_if(Cr.Cir.is_cell(i, im, fi, nx), cl, i)
    case None{} _:
      {==}

def vm.strip_eval_get(+r: Nat, st: Cr.Cir.State) ->
  {Cr.Cir.eval.get(r, st) == Cr.Cir.eval.get(r, StripState(st)) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_eval_input(st: Cr.Cir.State) ->
  {Cr.Cir.eval.input(st) == Cr.Cir.eval.input(StripState(st)) : List<&2, Word(8n)>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_eval_size(st: Cr.Cir.State) ->
  {Cr.Cir.eval.size(st) == Cr.Cir.eval.size(StripState(st)) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.eval_safe_size(in_func: Bool, +st: Cr.Cir.State) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.size{}, st) == Cr.Cir.eval.in(in_func, Cr.Cir.Expr.size{}, StripState(st)) : Maybe<&2, U32>}:
  match in_func:
    case True{}:
      {==}
    case False{}:
      vm.strip_eval_size(st)

def vm.eval_safe_byte(in_func: Bool, +i: Cr.Cir.Expr, +st: Cr.Cir.State,
  +ei: {Cr.Cir.eval.in(in_func, i, st) == Cr.Cir.eval.in(in_func, i, StripState(st)) : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.byte{i}, st) == Cr.Cir.eval.in(in_func, Cr.Cir.Expr.byte{i}, StripState(st)) : Maybe<&2, U32>}:
  match in_func:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, i, st), Cr.Cir.eval.in(False{}, i, StripState(st)), ei) :
        {Cr.Cir.eval.byte(_, Cr.Cir.eval.input(st)) == Cr.Cir.eval.byte(Cr.Cir.eval.in(False{}, i, StripState(st)), Cr.Cir.eval.input(StripState(st))) : Maybe<&2, U32>}
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, U32>, z => Cr.Cir.eval.byte(Cr.Cir.eval.in(False{}, i, StripState(st)), z),
        Cr.Cir.eval.input(st), Cr.Cir.eval.input(StripState(st)), vm.strip_eval_input(st))

def vm.eval_safe_op_gen(+in_func: Bool, +o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State,
  +ea: {Cr.Cir.eval.in(in_func, a, st) == Cr.Cir.eval.in(in_func, a, StripState(st)) : Maybe<&2, U32>},
  +eb: {Cr.Cir.eval.in(in_func, b, st) == Cr.Cir.eval.in(in_func, b, StripState(st)) : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{o, a, b}, st) == Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{o, a, b}, StripState(st)) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, a, st), Cr.Cir.eval.in(in_func, a, StripState(st)), ea) :
    {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(in_func, b, st)) ==
      Cr.Cir.eval.op(o, Cr.Cir.eval.in(in_func, a, StripState(st)), Cr.Cir.eval.in(in_func, b, StripState(st))) : Maybe<&2, U32>}
  Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(o, Cr.Cir.eval.in(in_func, a, StripState(st)), z),
    Cr.Cir.eval.in(in_func, b, st), Cr.Cir.eval.in(in_func, b, StripState(st)), eb)

def vm.eval_safe_mask_l(+in_func: Bool, +c: Cr.Cir.Expr, +w: U32, +st: Cr.Cir.State, +hw: {w == 255 : U32},
  +ec: {Cr.Cir.eval.in(in_func, c, st) == Cr.Cir.eval.in(in_func, c, StripState(st)) : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c}, Cr.Cir.Expr.const{w}}, st) ==
    Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c}, Cr.Cir.Expr.const{w}}, StripState(st)) : Maybe<&2, U32>}:
  %Equal.sym(U32, w, 255, hw) :
    {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c}, Cr.Cir.Expr.const{_}}, st) ==
      Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c}, Cr.Cir.Expr.const{_}}, StripState(st)) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, st), st), Some{255}),
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, st), StripState(st)), Some{255}),
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)), Some{255}),
    vm.strip_eval_field3_and255(Cr.Cir.eval.in(in_func, c, st), st),
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field(3n, z, StripState(st)), Some{255}),
      Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))

def vm.eval_safe_mask_r(+in_func: Bool, +c: Cr.Cir.Expr, +w: U32, +st: Cr.Cir.State, +hw: {w == 255 : U32},
  +ec: {Cr.Cir.eval.in(in_func, c, st) == Cr.Cir.eval.in(in_func, c, StripState(st)) : Maybe<&2, U32>}) ->
  {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.const{w}, Cr.Cir.Expr.field{3n, c}}, st) ==
    Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.const{w}, Cr.Cir.Expr.field{3n, c}}, StripState(st)) : Maybe<&2, U32>}:
  %Equal.sym(U32, w, 255, hw) :
    {Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.const{_}, Cr.Cir.Expr.field{3n, c}}, st) ==
      Cr.Cir.eval.in(in_func, Cr.Cir.Expr.op{Cr.Cir.Op.and{}, Cr.Cir.Expr.const{_}, Cr.Cir.Expr.field{3n, c}}, StripState(st)) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, st), st)),
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, st), StripState(st))),
    Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st))),
    vm.strip_eval_255_and_field3(Cr.Cir.eval.in(in_func, c, st), st),
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{255}, Cr.Cir.eval.field(3n, z, StripState(st))),
      Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))

def vm.eval_safe(+in_func: Bool, e: Cr.Cir.Expr, +st: Cr.Cir.State,
  +hs: {SafeExpr(e) == True{} : Bool}) ->
  {Cr.Cir.eval.in(in_func, e, st) == Cr.Cir.eval.in(in_func, e, StripState(st)) : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{+r}:
      vm.strip_eval_get(r, st)
    case Cr.Cir.Expr.size{}:
      vm.eval_safe_size(in_func, st)
    case Cr.Cir.Expr.byte{+i}:
      vm.eval_safe_byte(in_func, i, st, vm.eval_safe(in_func, i, st, hs))
    case Cr.Cir.Expr.eqz{+a}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.eqz(z),
        Cr.Cir.eval.in(in_func, a, st), Cr.Cir.eval.in(in_func, a, StripState(st)),
        vm.eval_safe(in_func, a, st, hs))
    case Cr.Cir.Expr.op{+o, +a, +b}:
      match o:
        case Cr.Cir.Op.add{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.add{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.sub{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.sub{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.and{}:
          match a:
            case Cr.Cir.Expr.const{+n1}:
              match b:
                case Cr.Cir.Expr.const{+n2}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.const{n2}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.const{n2}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.const{n2}), hs)))
                case Cr.Cir.Expr.get{+r2}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.get{r2}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.get{r2}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.get{r2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.get{r2}), hs)))
                case Cr.Cir.Expr.op{+o2, +a2, +b2}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.op{o2, a2, b2}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.op{o2, a2, b2}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.op{o2, a2, b2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.op{o2, a2, b2}), hs)))
                case Cr.Cir.Expr.eqz{+x2}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.eqz{x2}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.eqz{x2}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.eqz{x2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.eqz{x2}), hs)))
                case Cr.Cir.Expr.field{+k2, +c2}:
                  match k2:
                    case 0n:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.field{0n, c2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{0n, c2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{0n, c2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{0n, c2}), hs)))
                    case 1n:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.field{1n, c2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{1n, c2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{1n, c2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{1n, c2}), hs)))
                    case 2n:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.field{2n, c2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{2n, c2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{2n, c2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{2n, c2}), hs)))
                    case 3n:
                      +hw = vm.u32_eq_ok(n1, 255, vm.and_l(U32.is_eq(n1, 255), SafeExpr(c2), hs))
                      vm.eval_safe_mask_r(in_func, c2, n1, st, hw, vm.eval_safe(in_func, c2, st, vm.and_r(U32.is_eq(n1, 255), SafeExpr(c2), hs)))
                    case 4n+j:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.field{4n+j, c2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{4n+j, c2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{4n+j, c2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.field{4n+j, c2}), hs)))
                case Cr.Cir.Expr.byte{+i2}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.byte{i2}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.byte{i2}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.byte{i2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.byte{i2}), hs)))
                case Cr.Cir.Expr.size{}:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.const{n1}, Cr.Cir.Expr.size{}, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.const{n1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.size{}), hs)),
                    vm.eval_safe(in_func, Cr.Cir.Expr.size{}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.const{n1}), SafeExpr(Cr.Cir.Expr.size{}), hs)))
            case Cr.Cir.Expr.get{+r1}:
              vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.get{r1}, b, st,
                vm.eval_safe(in_func, Cr.Cir.Expr.get{r1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.get{r1}), SafeExpr(b), hs)),
                vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.get{r1}), SafeExpr(b), hs)))
            case Cr.Cir.Expr.op{+o1, +a1, +b1}:
              vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.op{o1, a1, b1}, b, st,
                vm.eval_safe(in_func, Cr.Cir.Expr.op{o1, a1, b1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.op{o1, a1, b1}), SafeExpr(b), hs)),
                vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.op{o1, a1, b1}), SafeExpr(b), hs)))
            case Cr.Cir.Expr.eqz{+x1}:
              vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.eqz{x1}, b, st,
                vm.eval_safe(in_func, Cr.Cir.Expr.eqz{x1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.eqz{x1}), SafeExpr(b), hs)),
                vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.eqz{x1}), SafeExpr(b), hs)))
            case Cr.Cir.Expr.field{+k1, +c1}:
              match k1:
                case 0n:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{0n, c1}, b, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.field{0n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{0n, c1}), SafeExpr(b), hs)),
                    vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{0n, c1}), SafeExpr(b), hs)))
                case 1n:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{1n, c1}, b, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.field{1n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{1n, c1}), SafeExpr(b), hs)),
                    vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{1n, c1}), SafeExpr(b), hs)))
                case 2n:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{2n, c1}, b, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.field{2n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{2n, c1}), SafeExpr(b), hs)),
                    vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{2n, c1}), SafeExpr(b), hs)))
                case 3n:
                  match b:
                    case Cr.Cir.Expr.const{+n2}:
                      +hw = vm.u32_eq_ok(n2, 255, vm.and_l(U32.is_eq(n2, 255), SafeExpr(c1), hs))
                      vm.eval_safe_mask_l(in_func, c1, n2, st, hw, vm.eval_safe(in_func, c1, st, vm.and_r(U32.is_eq(n2, 255), SafeExpr(c1), hs)))
                    case Cr.Cir.Expr.get{+r2}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.get{r2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.get{r2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.get{r2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.get{r2}), hs)))
                    case Cr.Cir.Expr.op{+o2, +a2, +b2}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.op{o2, a2, b2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.op{o2, a2, b2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.op{o2, a2, b2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.op{o2, a2, b2}), hs)))
                    case Cr.Cir.Expr.eqz{+x2}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.eqz{x2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.eqz{x2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.eqz{x2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.eqz{x2}), hs)))
                    case Cr.Cir.Expr.field{+k2, +c2}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.field{k2, c2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.field{k2, c2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{k2, c2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.field{k2, c2}), hs)))
                    case Cr.Cir.Expr.byte{+i2}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.byte{i2}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.byte{i2}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.byte{i2}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.byte{i2}), hs)))
                    case Cr.Cir.Expr.size{}:
                      vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{3n, c1}, Cr.Cir.Expr.size{}, st,
                        vm.eval_safe(in_func, Cr.Cir.Expr.field{3n, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.size{}), hs)),
                        vm.eval_safe(in_func, Cr.Cir.Expr.size{}, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{3n, c1}), SafeExpr(Cr.Cir.Expr.size{}), hs)))
                case 4n+j:
                  vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.field{4n+j, c1}, b, st,
                    vm.eval_safe(in_func, Cr.Cir.Expr.field{4n+j, c1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.field{4n+j, c1}), SafeExpr(b), hs)),
                    vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.field{4n+j, c1}), SafeExpr(b), hs)))
            case Cr.Cir.Expr.byte{+i1}:
              vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.byte{i1}, b, st,
                vm.eval_safe(in_func, Cr.Cir.Expr.byte{i1}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.byte{i1}), SafeExpr(b), hs)),
                vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.byte{i1}), SafeExpr(b), hs)))
            case Cr.Cir.Expr.size{}:
              vm.eval_safe_op_gen(in_func, Cr.Cir.Op.and{}, Cr.Cir.Expr.size{}, b, st,
                vm.eval_safe(in_func, Cr.Cir.Expr.size{}, st, vm.and_l(SafeExpr(Cr.Cir.Expr.size{}), SafeExpr(b), hs)),
                vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(Cr.Cir.Expr.size{}), SafeExpr(b), hs)))
        case Cr.Cir.Op.or{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.or{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.shl{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.shl{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.shr_u{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.shr_u{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.eq{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.eq{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.ne{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.ne{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.lt_u{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.lt_u{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.gt_u{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.gt_u{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.le_u{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.le_u{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
        case Cr.Cir.Op.ge_u{}:
          vm.eval_safe_op_gen(in_func, Cr.Cir.Op.ge_u{}, a, b, st,
            vm.eval_safe(in_func, a, st, vm.and_l(SafeExpr(a), SafeExpr(b), hs)),
            vm.eval_safe(in_func, b, st, vm.and_r(SafeExpr(a), SafeExpr(b), hs)))
    case Cr.Cir.Expr.field{+k, +c}:
      match k:
        case 0n:
          +ec = vm.eval_safe(in_func, c, st, hs)
          Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval.field(0n, Cr.Cir.eval.in(in_func, c, st), st),
            Cr.Cir.eval.field(0n, Cr.Cir.eval.in(in_func, c, st), StripState(st)),
            Cr.Cir.eval.field(0n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)),
            vm.strip_eval_field(0n, Cr.Cir.eval.in(in_func, c, st), st, i => _ => vm.strip_fd0(Lg.St.cells(st), i)),
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.field(0n, z, StripState(st)),
              Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))
        case 1n:
          +ec = vm.eval_safe(in_func, c, st, hs)
          Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval.field(1n, Cr.Cir.eval.in(in_func, c, st), st),
            Cr.Cir.eval.field(1n, Cr.Cir.eval.in(in_func, c, st), StripState(st)),
            Cr.Cir.eval.field(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)),
            vm.strip_eval_field(1n, Cr.Cir.eval.in(in_func, c, st), st, i => _ => vm.strip_fd1(Lg.St.cells(st), i)),
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.field(1n, z, StripState(st)),
              Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))
        case 2n:
          +ec = vm.eval_safe(in_func, c, st, hs)
          Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval.field(2n, Cr.Cir.eval.in(in_func, c, st), st),
            Cr.Cir.eval.field(2n, Cr.Cir.eval.in(in_func, c, st), StripState(st)),
            Cr.Cir.eval.field(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)),
            vm.strip_eval_field(2n, Cr.Cir.eval.in(in_func, c, st), st, i => _ => vm.strip_fd2(Lg.St.cells(st), i)),
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.field(2n, z, StripState(st)),
              Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))
        case 3n:
          K.bool.ff({Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, st), st) ==
            Cr.Cir.eval.field(3n, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)) : Maybe<&2, U32>}, hs)
        case 4n+kp:
          K.bool.ff({Cr.Cir.eval.field(4n+kp, Cr.Cir.eval.in(in_func, c, st), st) ==
            Cr.Cir.eval.field(4n+kp, Cr.Cir.eval.in(in_func, c, StripState(st)), StripState(st)) : Maybe<&2, U32>}, hs)

def vm.eval_many_safe(+in_func: Bool, es: List<&2, Cr.Cir.Expr>, +st: Cr.Cir.State,
  +hs: {SafeExprs(es) == True{} : Bool}) ->
  {Cr.Cir.eval.many(in_func, es, st) == Cr.Cir.eval.many(in_func, es, StripState(st)) : Maybe<&2, List<&2, U32>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +ee = vm.eval_safe(in_func, e, st, vm.and_l(SafeExpr(e), SafeExprs(rest), hs))
      +er = vm.eval_many_safe(in_func, rest, st, vm.and_r(SafeExpr(e), SafeExprs(rest), hs))
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(in_func, e, st), Cr.Cir.eval.in(in_func, e, StripState(st)), ee) :
        {Cr.Cir.eval.many.cons(_, Cr.Cir.eval.many(in_func, rest, st)) ==
          Cr.Cir.eval.many.cons(Cr.Cir.eval.in(in_func, e, StripState(st)), Cr.Cir.eval.many(in_func, rest, StripState(st))) : Maybe<&2, List<&2, U32>>}
      Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>,
        z => Cr.Cir.eval.many.cons(Cr.Cir.eval.in(in_func, e, StripState(st)), z),
        Cr.Cir.eval.many(in_func, rest, st), Cr.Cir.eval.many(in_func, rest, StripState(st)), er)

# PureSafeStmt: statements that only use SafeExpr, set, store{1n/2n}, alloc, emit, halt, control flow (no f3/store0/store3/make/release/call)
# Unconditionally commutes with StripState AND unconditionally preserves RefMetaOk!
def PureSafeStmt(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{_, e}:
      SafeExpr(e)
    case Cr.Cir.Stmt.store{1n, c, v}:
      SafeExpr(c) && SafeExpr(v)
    case Cr.Cir.Stmt.store{2n, c, v}:
      SafeExpr(c) && SafeExpr(v)
    case Cr.Cir.Stmt.store{_, _, _}:
      False{}
    case Cr.Cir.Stmt.alloc{_}:
      True{}
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      False{}
    case Cr.Cir.Stmt.release{_}:
      False{}
    case Cr.Cir.Stmt.emit{v}:
      SafeExpr(v)
    case Cr.Cir.Stmt.seq{a, b}:
      PureSafeStmt(a) && PureSafeStmt(b)
    case Cr.Cir.Stmt.if{c, t, e}:
      SafeExpr(c) && PureSafeStmt(t) && PureSafeStmt(e)
    case Cr.Cir.Stmt.br_table{e, _}:
      SafeExpr(e)
    case Cr.Cir.Stmt.arm{inner, body, _}:
      PureSafeStmt(inner) && PureSafeStmt(body)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      PureSafeStmt(inner) && PureSafeStmt(other)
    case Cr.Cir.Stmt.while{c, body}:
      SafeExpr(c) && PureSafeStmt(body)
    case Cr.Cir.Stmt.call{_, _, _, _}:
      False{}
    case Cr.Cir.Stmt.halt{_}:
      True{}

def vm.out_inv_set_of(regs: Maybe<&2, List<&2, U32>>, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.set.of(regs, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match regs st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      rm
    case None{} _:
      Unit{}

def vm.out_inv_set(+r: Nat, v: Maybe<&2, U32>, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.set(r, v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match v st:
    case Some{w} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.out_inv_set_of(Cr.Cir.regs.set(rg, r, w), Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, x, meta, rm)
    case None{} _:
      Unit{}

def vm.out_inv_emit_of(pages: Maybe<&2, U32>, +v: U32, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.emit.of(pages, v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match pages st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      rm
    case None{} _:
      Unit{}

def vm.out_inv_emit_if(ok: Bool, +b: U32, +v: U32, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.emit.if(ok, b, v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.out_inv_emit_of(Cr.Cir.room(b, pg, lm), v, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, x, meta, rm)
    case False{} _:
      Unit{}

def vm.out_inv_emit(v: Maybe<&2, U32>, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.emit(v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match v st:
    case Some{+w} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +b = U32.add(Cr.Cir.at(nx), on)
      vm.out_inv_emit_if(U32.is_lt(nx, 268435456) && U32.is_ge(b, on), b, w,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, x, meta, rm)
    case None{} _:
      Unit{}

def vm.out_inv_emit_in(in_func: Bool, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.emit.in(in_func, e, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      vm.out_inv_emit(Cr.Cir.eval.in(False{}, e, st), st, x, meta, rm)

def vm.out_inv_halt_in(in_func: Bool, +s: U32, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.halt.in(in_func, s, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match in_func:
    case True{}:
      Unit{}
    case False{}:
      rm

def vm.out_inv_store12_if(ok: Bool, +k: Nat, +i: U32, +v: U32, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}, +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.store.if(ok, k, i, v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match ok st:
    case True{} Cr.Cir.State{_, +cl, _, _, _, _, _, _, _, _, _}:
      vm.ref_meta.store12(x, meta, cl, i, k, v, hk, rm)
    case False{} _:
      Unit{}

def vm.out_inv_store12(+k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +hk: {Nat.is_eq(k, 1n) || Nat.is_eq(k, 2n) == True{} : Bool}, +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.store(k, c, v, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match c v st:
    case Some{+i} Some{+w} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.out_inv_store12_if(Cr.Cir.is_cell(i, im, fi, nx), k, i, w,
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, x, meta, hk, rm)
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

# PureSafeStmt lockstep commutation (unconditional!)
def vm.exec_pure_safe(+fuel: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +st: Cr.Cir.State,
  +hs: {PureSafeStmt(s) == True{} : Bool}) ->
  {StripOut(Cr.Cir.exec.go(fuel, funcs, in_func, s, st)) == Cr.Cir.exec.go(fuel, funcs, in_func, s, StripState(st)) : Cr.Cir.Out}:
  match fuel s:
    case 0n Cr.Cir.Stmt.nop{}:
      {==}
    case 0n Cr.Cir.Stmt.set{+r, +e}:
      +ee = vm.eval_safe(in_func, e, st, hs)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, st), st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, st), StripState(st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, StripState(st)), StripState(st)),
        vm.strip_exec_set(r, Cr.Cir.eval.in(in_func, e, st), st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.set(r, z, StripState(st)),
          Cr.Cir.eval.in(in_func, e, st), Cr.Cir.eval.in(in_func, e, StripState(st)), ee))
    case 0n Cr.Cir.Stmt.store{+k, +c, +v}:
      match k:
        case 1n:
          +ec = vm.eval_safe(in_func, c, st, vm.and_l(SafeExpr(c), SafeExpr(v), hs))
          +ev = vm.eval_safe(in_func, v, st, vm.and_r(SafeExpr(c), SafeExpr(v), hs))
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)),
            Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
            Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
            vm.strip_exec_store1(Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st),
            Equal.trans(Cr.Cir.Out,
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(1n, z, Cr.Cir.eval.in(in_func, v, st), StripState(st)),
                Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), z, StripState(st)),
                Cr.Cir.eval.in(in_func, v, st), Cr.Cir.eval.in(in_func, v, StripState(st)), ev)))
        case 2n:
          +ec = vm.eval_safe(in_func, c, st, vm.and_l(SafeExpr(c), SafeExpr(v), hs))
          +ev = vm.eval_safe(in_func, v, st, vm.and_r(SafeExpr(c), SafeExpr(v), hs))
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)),
            Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
            Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
            vm.strip_exec_store2(Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st),
            Equal.trans(Cr.Cir.Out,
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(2n, z, Cr.Cir.eval.in(in_func, v, st), StripState(st)),
                Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), z, StripState(st)),
                Cr.Cir.eval.in(in_func, v, st), Cr.Cir.eval.in(in_func, v, StripState(st)), ev)))
        case 0n:
          K.bool.ff({StripOut(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, st)) ==
            Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, StripState(st)) : Cr.Cir.Out}, hs)
        case 3n+kp:
          K.bool.ff({StripOut(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, st)) ==
            Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, StripState(st)) : Cr.Cir.Out}, hs)
    case 0n Cr.Cir.Stmt.alloc{+r}:
      vm.strip_exec_alloc(r, st)
    case 0n Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, StripState(st)) : Cr.Cir.Out}, hs)
    case 0n Cr.Cir.Stmt.release{c}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.release{c}, st)) ==
        Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.release{c}, StripState(st)) : Cr.Cir.Out}, hs)
    case 0n Cr.Cir.Stmt.emit{+v}:
      vm.strip_exec_emit_in(in_func, v, st, vm.eval_safe(False{}, v, st, hs))
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(PureSafeStmt(a), PureSafeStmt(b), hs)
      +hb = vm.and_r(PureSafeStmt(a), PureSafeStmt(b), hs)
      +ea = vm.exec_pure_safe(0n, a, funcs, in_func, st, ha)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.then(Cr.Cir.exec.go(0n, funcs, in_func, a, st), t => Cr.Cir.exec.go(0n, funcs, in_func, b, t))),
        Cr.Cir.exec.then(StripOut(Cr.Cir.exec.go(0n, funcs, in_func, a, st)), t => Cr.Cir.exec.go(0n, funcs, in_func, b, t)),
        Cr.Cir.exec.then(Cr.Cir.exec.go(0n, funcs, in_func, a, StripState(st)), t => Cr.Cir.exec.go(0n, funcs, in_func, b, t)),
        vm.strip_out_then(Cr.Cir.exec.go(0n, funcs, in_func, a, st), _ => Unit,
          t => Cr.Cir.exec.go(0n, funcs, in_func, b, t), t => Cr.Cir.exec.go(0n, funcs, in_func, b, t),
          vm.out_next_unit(Cr.Cir.exec.go(0n, funcs, in_func, a, st)),
          t => _ => vm.exec_pure_safe(0n, b, funcs, in_func, t, hb)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, t => Cr.Cir.exec.go(0n, funcs, in_func, b, t)),
          StripOut(Cr.Cir.exec.go(0n, funcs, in_func, a, st)), Cr.Cir.exec.go(0n, funcs, in_func, a, StripState(st)), ea))
    case 0n Cr.Cir.Stmt.if{+c, +t, +e}:
      +hc = vm.and_l(SafeExpr(c), PureSafeStmt(t), vm.and_l(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs))
      +ht = vm.and_r(SafeExpr(c), PureSafeStmt(t), vm.and_l(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs))
      +he = vm.and_r(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs)
      +ec = vm.eval_safe(in_func, c, st, hc)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st)))),
        Cr.Cir.exec.no_br(StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st)))),
        Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st)))),
        vm.strip_out_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st))),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.no_br(z),
          StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
            u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st))),
          Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
            u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st))),
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st))),
            Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st))),
            Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
              u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st))),
            vm.strip_out_if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)),
              u => Cr.Cir.exec.go(0n, funcs, in_func, e, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st)),
              _ => _ => _ => vm.exec_pure_safe(0n, t, funcs, in_func, st, ht),
              _ => _ => _ => vm.exec_pure_safe(0n, e, funcs, in_func, st, he)),
            Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
              z => Cr.Cir.exec.if(z, u => Cr.Cir.exec.go(0n, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(0n, funcs, in_func, e, StripState(st))),
              Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))))
    case 0n Cr.Cir.Stmt.br_table{+e, +n}:
      +ee = vm.eval_safe(in_func, e, st, hs)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, st)),
        Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, StripState(st)),
        Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, StripState(st)), n, StripState(st)),
        vm.strip_out_br_table(Cr.Cir.eval.in(in_func, e, st), n, st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.br_table(z, n, StripState(st)),
          Cr.Cir.eval.in(in_func, e, st), Cr.Cir.eval.in(in_func, e, StripState(st)), ee))
    case 0n Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +hi = vm.and_l(PureSafeStmt(inner), PureSafeStmt(body), hs)
      +hb = vm.and_r(PureSafeStmt(inner), PureSafeStmt(body), hs)
      +ei = vm.exec_pure_safe(0n, inner, funcs, in_func, st, hi)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.arm(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(0n, funcs, in_func, body, t))),
        Cr.Cir.exec.arm(StripOut(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)), rem, t => Cr.Cir.exec.go(0n, funcs, in_func, body, t)),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(0n, funcs, in_func, inner, StripState(st)), rem, t => Cr.Cir.exec.go(0n, funcs, in_func, body, t)),
        vm.strip_out_arm(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), rem, _ => Unit,
          t => Cr.Cir.exec.go(0n, funcs, in_func, body, t), t => Cr.Cir.exec.go(0n, funcs, in_func, body, t),
          vm.out_next_unit(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)),
          t => _ => vm.exec_pure_safe(0n, body, funcs, in_func, t, hb)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(0n, funcs, in_func, body, t)),
          StripOut(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)), Cr.Cir.exec.go(0n, funcs, in_func, inner, StripState(st)), ei))
    case 0n Cr.Cir.Stmt.switch_end{+inner, +other}:
      +hi = vm.and_l(PureSafeStmt(inner), PureSafeStmt(other), hs)
      +ho = vm.and_r(PureSafeStmt(inner), PureSafeStmt(other), hs)
      +ei = vm.exec_pure_safe(0n, inner, funcs, in_func, st, hi)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.switch_end(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), t => Cr.Cir.exec.go(0n, funcs, in_func, other, t))),
        Cr.Cir.exec.switch_end(StripOut(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)), t => Cr.Cir.exec.go(0n, funcs, in_func, other, t)),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(0n, funcs, in_func, inner, StripState(st)), t => Cr.Cir.exec.go(0n, funcs, in_func, other, t)),
        vm.strip_out_switch_end(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), _ => Unit,
          t => Cr.Cir.exec.go(0n, funcs, in_func, other, t), t => Cr.Cir.exec.go(0n, funcs, in_func, other, t),
          vm.out_next_unit(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)),
          t => _ => vm.exec_pure_safe(0n, other, funcs, in_func, t, ho)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(0n, funcs, in_func, other, t)),
          StripOut(Cr.Cir.exec.go(0n, funcs, in_func, inner, st)), Cr.Cir.exec.go(0n, funcs, in_func, inner, StripState(st)), ei))
    case 0n Cr.Cir.Stmt.while{+c, +body}:
      {==}
    case 0n Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st)) ==
        Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, StripState(st)) : Cr.Cir.Out}, hs)
    case 0n Cr.Cir.Stmt.halt{+k}:
      vm.strip_exec_halt_in(in_func, k, st)
    case 1n+f Cr.Cir.Stmt.nop{}:
      {==}
    case 1n+f Cr.Cir.Stmt.set{+r, +e}:
      +ee = vm.eval_safe(in_func, e, st, hs)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, st), st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, st), StripState(st)),
        Cr.Cir.exec.set(r, Cr.Cir.eval.in(in_func, e, StripState(st)), StripState(st)),
        vm.strip_exec_set(r, Cr.Cir.eval.in(in_func, e, st), st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.set(r, z, StripState(st)),
          Cr.Cir.eval.in(in_func, e, st), Cr.Cir.eval.in(in_func, e, StripState(st)), ee))
    case 1n+f Cr.Cir.Stmt.store{+k, +c, +v}:
      match k:
        case 1n:
          +ec = vm.eval_safe(in_func, c, st, vm.and_l(SafeExpr(c), SafeExpr(v), hs))
          +ev = vm.eval_safe(in_func, v, st, vm.and_r(SafeExpr(c), SafeExpr(v), hs))
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)),
            Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
            Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
            vm.strip_exec_store1(Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st),
            Equal.trans(Cr.Cir.Out,
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(1n, z, Cr.Cir.eval.in(in_func, v, st), StripState(st)),
                Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(1n, Cr.Cir.eval.in(in_func, c, StripState(st)), z, StripState(st)),
                Cr.Cir.eval.in(in_func, v, st), Cr.Cir.eval.in(in_func, v, StripState(st)), ev)))
        case 2n:
          +ec = vm.eval_safe(in_func, c, st, vm.and_l(SafeExpr(c), SafeExpr(v), hs))
          +ev = vm.eval_safe(in_func, v, st, vm.and_r(SafeExpr(c), SafeExpr(v), hs))
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st)),
            Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
            Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
            vm.strip_exec_store2(Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st),
            Equal.trans(Cr.Cir.Out,
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, st), StripState(st)),
              Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), Cr.Cir.eval.in(in_func, v, StripState(st)), StripState(st)),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(2n, z, Cr.Cir.eval.in(in_func, v, st), StripState(st)),
                Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec),
              Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.store(2n, Cr.Cir.eval.in(in_func, c, StripState(st)), z, StripState(st)),
                Cr.Cir.eval.in(in_func, v, st), Cr.Cir.eval.in(in_func, v, StripState(st)), ev)))
        case 0n:
          K.bool.ff({StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, st)) ==
            Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, StripState(st)) : Cr.Cir.Out}, hs)
        case 3n+kp:
          K.bool.ff({StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, st)) ==
            Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, StripState(st)) : Cr.Cir.Out}, hs)
    case 1n+f Cr.Cir.Stmt.alloc{+r}:
      vm.strip_exec_alloc(r, st)
    case 1n+f Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st)) ==
        Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, StripState(st)) : Cr.Cir.Out}, hs)
    case 1n+f Cr.Cir.Stmt.release{c}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.release{c}, st)) ==
        Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.release{c}, StripState(st)) : Cr.Cir.Out}, hs)
    case 1n+f Cr.Cir.Stmt.emit{+v}:
      vm.strip_exec_emit_in(in_func, v, st, vm.eval_safe(False{}, v, st, hs))
    case 1n+f Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(PureSafeStmt(a), PureSafeStmt(b), hs)
      +hb = vm.and_r(PureSafeStmt(a), PureSafeStmt(b), hs)
      +ea = vm.exec_pure_safe(1n+f, a, funcs, in_func, st, ha)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.then(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st), t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t))),
        Cr.Cir.exec.then(StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st)), t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t)),
        Cr.Cir.exec.then(Cr.Cir.exec.go(1n+f, funcs, in_func, a, StripState(st)), t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t)),
        vm.strip_out_then(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st), _ => Unit,
          t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t), t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t),
          vm.out_next_unit(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st)),
          t => _ => vm.exec_pure_safe(1n+f, b, funcs, in_func, t, hb)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t)),
          StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st)), Cr.Cir.exec.go(1n+f, funcs, in_func, a, StripState(st)), ea))
    case 1n+f Cr.Cir.Stmt.if{+c, +t, +e}:
      +hc = vm.and_l(SafeExpr(c), PureSafeStmt(t), vm.and_l(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs))
      +ht = vm.and_r(SafeExpr(c), PureSafeStmt(t), vm.and_l(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs))
      +he = vm.and_r(SafeExpr(c) && PureSafeStmt(t), PureSafeStmt(e), hs)
      +ec = vm.eval_safe(in_func, c, st, hc)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st)))),
        Cr.Cir.exec.no_br(StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st)))),
        Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
          u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st)))),
        vm.strip_out_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st))),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.no_br(z),
          StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
            u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st))),
          Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
            u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st))),
          Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st))),
            Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st))),
            Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
              u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st))),
            vm.strip_out_if(Cr.Cir.eval.in(in_func, c, st),
              u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)),
              u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st)),
              _ => _ => _ => vm.exec_pure_safe(1n+f, t, funcs, in_func, st, ht),
              _ => _ => _ => vm.exec_pure_safe(1n+f, e, funcs, in_func, st, he)),
            Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
              z => Cr.Cir.exec.if(z, u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, StripState(st)), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, StripState(st))),
              Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))))
    case 1n+f Cr.Cir.Stmt.br_table{+e, +n}:
      +ee = vm.eval_safe(in_func, e, st, hs)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, st)),
        Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, st), n, StripState(st)),
        Cr.Cir.exec.br_table(Cr.Cir.eval.in(in_func, e, StripState(st)), n, StripState(st)),
        vm.strip_out_br_table(Cr.Cir.eval.in(in_func, e, st), n, st),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.br_table(z, n, StripState(st)),
          Cr.Cir.eval.in(in_func, e, st), Cr.Cir.eval.in(in_func, e, StripState(st)), ee))
    case 1n+f Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +hi = vm.and_l(PureSafeStmt(inner), PureSafeStmt(body), hs)
      +hb = vm.and_r(PureSafeStmt(inner), PureSafeStmt(body), hs)
      +ei = vm.exec_pure_safe(1n+f, inner, funcs, in_func, st, hi)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.arm(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), rem, t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t))),
        Cr.Cir.exec.arm(StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)), rem, t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t)),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, StripState(st)), rem, t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t)),
        vm.strip_out_arm(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), rem, _ => Unit,
          t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t), t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t),
          vm.out_next_unit(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)),
          t => _ => vm.exec_pure_safe(1n+f, body, funcs, in_func, t, hb)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t)),
          StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)), Cr.Cir.exec.go(1n+f, funcs, in_func, inner, StripState(st)), ei))
    case 1n+f Cr.Cir.Stmt.switch_end{+inner, +other}:
      +hi = vm.and_l(PureSafeStmt(inner), PureSafeStmt(other), hs)
      +ho = vm.and_r(PureSafeStmt(inner), PureSafeStmt(other), hs)
      +ei = vm.exec_pure_safe(1n+f, inner, funcs, in_func, st, hi)
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.switch_end(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t))),
        Cr.Cir.exec.switch_end(StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)), t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t)),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, StripState(st)), t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t)),
        vm.strip_out_switch_end(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), _ => Unit,
          t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t), t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t),
          vm.out_next_unit(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)),
          t => _ => vm.exec_pure_safe(1n+f, other, funcs, in_func, t, ho)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.switch_end(z, t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t)),
          StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st)), Cr.Cir.exec.go(1n+f, funcs, in_func, inner, StripState(st)), ei))
    case 1n+f Cr.Cir.Stmt.while{+c, +body}:
      +hc = vm.and_l(SafeExpr(c), PureSafeStmt(body), hs)
      +hb = vm.and_r(SafeExpr(c), PureSafeStmt(body), hs)
      +ec = vm.eval_safe(in_func, c, st, hc)
      +eb = vm.exec_pure_safe(f, body, funcs, in_func, st, hb)
      +rbody = Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st))
      +ebn = Equal.trans(Cr.Cir.Out, StripOut(rbody),
        Cr.Cir.exec.no_br(StripOut(Cr.Cir.exec.go(f, funcs, in_func, body, st))),
        Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
        vm.strip_out_no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.no_br(z),
          StripOut(Cr.Cir.exec.go(f, funcs, in_func, body, st)), Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st)), eb))
      Equal.trans(Cr.Cir.Out,
        StripOut(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{st})),
        Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{StripState(st)}),
        Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, StripState(st)),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{StripState(st)}),
        vm.strip_out_if(Cr.Cir.eval.in(in_func, c, st),
          u => Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
            t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
          u => Cr.Cir.Out.next{st}, u => Cr.Cir.Out.next{StripState(st)},
          _ => _ => _ => Equal.trans(Cr.Cir.Out,
            StripOut(Cr.Cir.exec.then(rbody, t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t))),
            Cr.Cir.exec.then(StripOut(rbody), t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
            Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
              t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
            vm.strip_out_then(rbody, _ => Unit,
              t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
              t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
              vm.out_next_unit(rbody),
              t => _ => vm.exec_pure_safe(f, Cr.Cir.Stmt.while{c, body}, funcs, in_func, t, hs)),
            Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.then(z, t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
              StripOut(rbody), Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))), ebn)),
          _ => _ => _ => {==}),
        Equal.cong(Maybe<&2, U32>, Cr.Cir.Out,
          z => Cr.Cir.exec.if(z,
            u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, StripState(st))),
              t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
            u => Cr.Cir.Out.next{StripState(st)}),
          Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, c, StripState(st)), ec))
    case 1n+f Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      K.bool.ff({StripOut(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st)) ==
        Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, StripState(st)) : Cr.Cir.Out}, hs)
    case 1n+f Cr.Cir.Stmt.halt{+k}:
      vm.strip_exec_halt_in(in_func, k, st)

# NoAllocSafeStmt (PureSafeStmt without alloc): preserves RefMetaOk unconditionally!
def NoAllocSafeStmt(s: Cr.Cir.Stmt) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{_, e}:
      SafeExpr(e)
    case Cr.Cir.Stmt.store{1n, c, v}:
      SafeExpr(c) && SafeExpr(v)
    case Cr.Cir.Stmt.store{2n, c, v}:
      SafeExpr(c) && SafeExpr(v)
    case Cr.Cir.Stmt.store{_, _, _}:
      False{}
    case Cr.Cir.Stmt.alloc{_}:
      False{}
    case Cr.Cir.Stmt.make{_, _, _, _, _}:
      False{}
    case Cr.Cir.Stmt.release{_}:
      False{}
    case Cr.Cir.Stmt.emit{v}:
      SafeExpr(v)
    case Cr.Cir.Stmt.seq{a, b}:
      NoAllocSafeStmt(a) && NoAllocSafeStmt(b)
    case Cr.Cir.Stmt.if{c, t, e}:
      SafeExpr(c) && NoAllocSafeStmt(t) && NoAllocSafeStmt(e)
    case Cr.Cir.Stmt.br_table{e, _}:
      SafeExpr(e)
    case Cr.Cir.Stmt.arm{inner, body, _}:
      NoAllocSafeStmt(inner) && NoAllocSafeStmt(body)
    case Cr.Cir.Stmt.switch_end{inner, other}:
      NoAllocSafeStmt(inner) && NoAllocSafeStmt(other)
    case Cr.Cir.Stmt.while{c, body}:
      SafeExpr(c) && NoAllocSafeStmt(body)
    case Cr.Cir.Stmt.call{_, _, _, _}:
      False{}
    case Cr.Cir.Stmt.halt{_}:
      True{}

def vm.exec_noalloc_ref_meta(+fuel: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool,
  +st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie,
  +hs: {NoAllocSafeStmt(s) == True{} : Bool}, +rm: RefMetaOk(x, meta, Lg.St.cells(st))) ->
  OutInv(Cr.Cir.exec.go(fuel, funcs, in_func, s, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))):
  match fuel s:
    case 0n Cr.Cir.Stmt.nop{}:
      rm
    case 0n Cr.Cir.Stmt.set{+r, +e}:
      vm.out_inv_set(r, Cr.Cir.eval.in(in_func, e, st), st, x, meta, rm)
    case 0n Cr.Cir.Stmt.store{+k, +c, +v}:
      match k:
        case 1n:
          vm.out_inv_store12(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, x, meta, {==}, rm)
        case 2n:
          vm.out_inv_store12(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, x, meta, {==}, rm)
        case 0n:
          K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
        case 3n+kp:
          K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 0n Cr.Cir.Stmt.alloc{r}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.alloc{r}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 0n Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 0n Cr.Cir.Stmt.release{c}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.release{c}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 0n Cr.Cir.Stmt.emit{+v}:
      vm.out_inv_emit_in(in_func, v, st, x, meta, rm)
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(NoAllocSafeStmt(a), NoAllocSafeStmt(b), hs)
      +hb = vm.and_r(NoAllocSafeStmt(a), NoAllocSafeStmt(b), hs)
      vm.out_inv_then(Cr.Cir.exec.go(0n, funcs, in_func, a, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(0n, funcs, in_func, b, t),
        vm.exec_noalloc_ref_meta(0n, a, funcs, in_func, st, x, meta, ha, rm),
        t => rmt => vm.exec_noalloc_ref_meta(0n, b, funcs, in_func, t, x, meta, hb, rmt))
    case 0n Cr.Cir.Stmt.if{+c, +t, +e}:
      +ht = vm.and_r(SafeExpr(c), NoAllocSafeStmt(t), vm.and_l(SafeExpr(c) && NoAllocSafeStmt(t), NoAllocSafeStmt(e), hs))
      +he = vm.and_r(SafeExpr(c) && NoAllocSafeStmt(t), NoAllocSafeStmt(e), hs)
      vm.out_inv_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st)),
        st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        vm.out_inv_if(Cr.Cir.eval.in(in_func, c, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
          u => Cr.Cir.exec.go(0n, funcs, in_func, t, st), u => Cr.Cir.exec.go(0n, funcs, in_func, e, st),
          _ => _ => _ => vm.exec_noalloc_ref_meta(0n, t, funcs, in_func, st, x, meta, ht, rm),
          _ => _ => _ => vm.exec_noalloc_ref_meta(0n, e, funcs, in_func, st, x, meta, he, rm)))
    case 0n Cr.Cir.Stmt.br_table{+e, +n}:
      vm.out_inv_br_table(Cr.Cir.eval.in(in_func, e, st), n, st, st2 => RefMetaOk(x, meta, Lg.St.cells(st2)), rm)
    case 0n Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +hi = vm.and_l(NoAllocSafeStmt(inner), NoAllocSafeStmt(body), hs)
      +hb = vm.and_r(NoAllocSafeStmt(inner), NoAllocSafeStmt(body), hs)
      vm.out_inv_arm(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), rem, st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(0n, funcs, in_func, body, t),
        vm.exec_noalloc_ref_meta(0n, inner, funcs, in_func, st, x, meta, hi, rm),
        t => rmt => vm.exec_noalloc_ref_meta(0n, body, funcs, in_func, t, x, meta, hb, rmt))
    case 0n Cr.Cir.Stmt.switch_end{+inner, +other}:
      +hi = vm.and_l(NoAllocSafeStmt(inner), NoAllocSafeStmt(other), hs)
      +ho = vm.and_r(NoAllocSafeStmt(inner), NoAllocSafeStmt(other), hs)
      vm.out_inv_switch_end(Cr.Cir.exec.go(0n, funcs, in_func, inner, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(0n, funcs, in_func, other, t),
        vm.exec_noalloc_ref_meta(0n, inner, funcs, in_func, st, x, meta, hi, rm),
        t => rmt => vm.exec_noalloc_ref_meta(0n, other, funcs, in_func, t, x, meta, ho, rmt))
    case 0n Cr.Cir.Stmt.while{+c, +body}:
      Unit{}
    case 0n Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(0n, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 0n Cr.Cir.Stmt.halt{+k}:
      vm.out_inv_halt_in(in_func, k, st, x, meta, rm)
    case 1n+f Cr.Cir.Stmt.nop{}:
      rm
    case 1n+f Cr.Cir.Stmt.set{+r, +e}:
      vm.out_inv_set(r, Cr.Cir.eval.in(in_func, e, st), st, x, meta, rm)
    case 1n+f Cr.Cir.Stmt.store{+k, +c, +v}:
      match k:
        case 1n:
          vm.out_inv_store12(1n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, x, meta, {==}, rm)
        case 2n:
          vm.out_inv_store12(2n, Cr.Cir.eval.in(in_func, c, st), Cr.Cir.eval.in(in_func, v, st), st, x, meta, {==}, rm)
        case 0n:
          K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{0n, c, v}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
        case 3n+kp:
          K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.store{3n+kp, c, v}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 1n+f Cr.Cir.Stmt.alloc{r}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.alloc{r}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 1n+f Cr.Cir.Stmt.make{r, f0, f1, f2, f3}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 1n+f Cr.Cir.Stmt.release{c}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.release{c}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 1n+f Cr.Cir.Stmt.emit{+v}:
      vm.out_inv_emit_in(in_func, v, st, x, meta, rm)
    case 1n+f Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(NoAllocSafeStmt(a), NoAllocSafeStmt(b), hs)
      +hb = vm.and_r(NoAllocSafeStmt(a), NoAllocSafeStmt(b), hs)
      vm.out_inv_then(Cr.Cir.exec.go(1n+f, funcs, in_func, a, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(1n+f, funcs, in_func, b, t),
        vm.exec_noalloc_ref_meta(1n+f, a, funcs, in_func, st, x, meta, ha, rm),
        t => rmt => vm.exec_noalloc_ref_meta(1n+f, b, funcs, in_func, t, x, meta, hb, rmt))
    case 1n+f Cr.Cir.Stmt.if{+c, +t, +e}:
      +ht = vm.and_r(SafeExpr(c), NoAllocSafeStmt(t), vm.and_l(SafeExpr(c) && NoAllocSafeStmt(t), NoAllocSafeStmt(e), hs))
      +he = vm.and_r(SafeExpr(c) && NoAllocSafeStmt(t), NoAllocSafeStmt(e), hs)
      vm.out_inv_no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(in_func, c, st),
        u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st)),
        st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        vm.out_inv_if(Cr.Cir.eval.in(in_func, c, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
          u => Cr.Cir.exec.go(1n+f, funcs, in_func, t, st), u => Cr.Cir.exec.go(1n+f, funcs, in_func, e, st),
          _ => _ => _ => vm.exec_noalloc_ref_meta(1n+f, t, funcs, in_func, st, x, meta, ht, rm),
          _ => _ => _ => vm.exec_noalloc_ref_meta(1n+f, e, funcs, in_func, st, x, meta, he, rm)))
    case 1n+f Cr.Cir.Stmt.br_table{+e, +n}:
      vm.out_inv_br_table(Cr.Cir.eval.in(in_func, e, st), n, st, st2 => RefMetaOk(x, meta, Lg.St.cells(st2)), rm)
    case 1n+f Cr.Cir.Stmt.arm{+inner, +body, +rem}:
      +hi = vm.and_l(NoAllocSafeStmt(inner), NoAllocSafeStmt(body), hs)
      +hb = vm.and_r(NoAllocSafeStmt(inner), NoAllocSafeStmt(body), hs)
      vm.out_inv_arm(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), rem, st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(1n+f, funcs, in_func, body, t),
        vm.exec_noalloc_ref_meta(1n+f, inner, funcs, in_func, st, x, meta, hi, rm),
        t => rmt => vm.exec_noalloc_ref_meta(1n+f, body, funcs, in_func, t, x, meta, hb, rmt))
    case 1n+f Cr.Cir.Stmt.switch_end{+inner, +other}:
      +hi = vm.and_l(NoAllocSafeStmt(inner), NoAllocSafeStmt(other), hs)
      +ho = vm.and_r(NoAllocSafeStmt(inner), NoAllocSafeStmt(other), hs)
      vm.out_inv_switch_end(Cr.Cir.exec.go(1n+f, funcs, in_func, inner, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        t => Cr.Cir.exec.go(1n+f, funcs, in_func, other, t),
        vm.exec_noalloc_ref_meta(1n+f, inner, funcs, in_func, st, x, meta, hi, rm),
        t => rmt => vm.exec_noalloc_ref_meta(1n+f, other, funcs, in_func, t, x, meta, ho, rmt))
    case 1n+f Cr.Cir.Stmt.while{+c, +body}:
      +hb = vm.and_r(SafeExpr(c), NoAllocSafeStmt(body), hs)
      vm.out_inv_if(Cr.Cir.eval.in(in_func, c, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
        u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
          t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t)),
        u => Cr.Cir.Out.next{st},
        _ => _ => _ => vm.out_inv_then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st)),
          st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
          t => Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.while{c, body}, t),
          vm.out_inv_no_br(Cr.Cir.exec.go(f, funcs, in_func, body, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2)),
            vm.exec_noalloc_ref_meta(f, body, funcs, in_func, st, x, meta, hb, rm)),
          t => rmt => vm.exec_noalloc_ref_meta(f, Cr.Cir.Stmt.while{c, body}, funcs, in_func, t, x, meta, hs, rmt)),
        _ => _ => _ => rm)
    case 1n+f Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      K.bool.ff(OutInv(Cr.Cir.exec.go(1n+f, funcs, in_func, Cr.Cir.Stmt.call{fn, args, dsts, oz}, st), st2 => RefMetaOk(x, meta, Lg.St.cells(st2))), hs)
    case 1n+f Cr.Cir.Stmt.halt{+k}:
      vm.out_inv_halt_in(in_func, k, st, x, meta, rm)

# =============================================================================
# Section 4: CgH-level VM routine specs (Part A)
# =============================================================================
#
# A VM routine law (Machine/routines/spec.bend) speaks of a run at in_func =
# False, on a state with the machine's register file (Mach.regs registers, sp
# in R.sp) and stripped cells (Hp.H). Compiled code runs the same routine at
# in_func = True, on its own register file, with meta in Ref cells (SS.CgH).
# Three steps join them: a register transfer (a run of s on st gives what the
# renamed run of s gives on st with another register file, at any in_func),
# the strip commutation (Section 3), and the CgH <-> Hp.H bridge (Section 2).

# 4.0 The lifted routine specs (premises of sem_expr)
# ----------------------------------------------------

# the VM post of R.inc.spec, from S0
def IncB(+x: Hp.Cx, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +d: Nat, +t: Bk.Term, +S0: Cr.Cir.State, +st2: Cr.Cir.State) -> Bool:
  Hp.H(x, st2, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) && R.Kept(S0, st2, L, []) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(S0)) && Nat.is_le(R.Stat(st2), R.Stat(S0)) &&
    I.ImgOK.agree(x, Lg.St.cells(S0), Lg.St.cells(st2))

# the post of vm.inc.cg on the function's state s1
def IncPost(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +d: Nat, +t: Bk.Term, s1: Cr.Cir.State) -> Type:
  ({SS.CgH(x, meta, nregs, s1, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, chs) == True{} : Bool} &
    ({IncB(x, L, rs, fs, chs, c, d, t, StripStateRegs(crg, st), StripStateRegs(crg, s1)) == True{} : Bool} &
      RefMetaOk(x, meta, Lg.St.cells(s1)))) &
  {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

# R.inc.spec, as a premise (its proof is in Machine/routines/prims.bend)
def VmIncLaw(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> ->
  @+chs:List<&2, Hp.Ch> -> @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+hs:{Hp.H(x, st, L, rs, fs, chs) == True{} : Bool} ->
  @+hr:{Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  @+hn:{Hp.V.Held(x, st, L, c, d, t) && Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool} ->
  @+hb:{Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  Lg.Tot.with(funcs, Mc.M.inc(r), st, 0n, z => {IncB(x, L, rs, fs, chs, c, d, t, st, z) == True{} : Bool}, Lg.No)

# the lift of R.inc.spec: what sem_expr takes as a premise for M.inc
def CgIncOk(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+crg:List<&2, U32> ->
  @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+dst:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+mp:MetaPrimOk(x, meta) ->
  @+rm:RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hnr:{Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hcg:{SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool} ->
  @+hlen:{List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} ->
  @+hsp:{List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>} ->
  @+hc0:{List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>} ->
  @+hr:{Lg.Reg(st, dst) == Some{c} : Maybe<&2, U32>} ->
  @+hn:{Hp.V.Held(x, StripStateRegs(crg, st), L, c, d, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c),
      x, StripStateRegs(crg, st), L) == True{} : Bool} ->
  @+hb:{Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool} ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(dst), st, 0n, s1 => IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, s1), Lg.No)

# I.img.put, as a premise (Machine/image/impl.bend proves it)
def ImgPutLaw() -> Type:
  @+x:Hp.Cx -> @+m:Cr.Cir.Cells -> @+o:U32 -> @+v:Cr.Cir.Cell ->
  @+n:{U32.is_lt(Hp.Cx.im(x), o) == True{} : Bool} ->
  {I.ImgOK.agree(x, m, Cr.Cir.Cells.set(m, o, v)) == True{} : Bool}

# R.release.spec, as a premise
def VmReleaseLaw(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+st:Cr.Cir.State -> @+r:Nat -> @+c:U32 ->
  @+hr:{Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  @+hc:{Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool} ->
  Lg.Tot.with(funcs, Mc.M.release(r), st, 0n, st2 => {st2 == R.Release.st(st, c) : Cr.Cir.State}, Lg.No)

# the post of the lift of M.release
def ReleasePost(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +crg: List<&2, U32>, +c: U32, s1: Cr.Cir.State) -> Type:
  ({StripStateRegs(crg, s1) == StripState(R.Release.st(StripStateRegs(crg, st), c)) : Cr.Cir.State} &
    RefMetaOk(x, meta, Lg.St.cells(s1))) &
  {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

# the lift of R.release.spec: M.release(dst) of a cell c past the image, not Ref-tagged
def CgReleaseOk(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+st:Cr.Cir.State -> @+crg:List<&2, U32> -> @+dst:Nat -> @+c:U32 ->
  @+rm:RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hc0:{List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>} ->
  @+hr:{Lg.Reg(st, dst) == Some{c} : Maybe<&2, U32>} ->
  @+hc:{Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool} ->
  @+him:{U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool} ->
  @+hn:{U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.ref()) == False{} : Bool} ->
  Lg.Tot.go(funcs, True{}, Mc.M.release(dst), st, 0n, s1 => ReleasePost(x, meta, st, crg, c, s1), Lg.No)

# 4.1 Register renaming and transfer
# ----------------------------------

# a register renaming: the pair (a, b) sends a to b; a register in no pair is itself
type RnPair is Data:
  RnPair{a: Nat, b: Nat}

def Rn(sg: List<&2, RnPair>, +r: Nat) -> Nat:
  match sg:
    case Nil{}:
      r
    case Con{RnPair{+a, +b}, rest}:
      Bool.pick(Nat, Nat.is_eq(a, r), b, Rn(rest, r))

def RnE(+sg: List<&2, RnPair>, e: Cr.Cir.Expr) -> Cr.Cir.Expr:
  match e:
    case Cr.Cir.Expr.const{n}:
      Cr.Cir.Expr.const{n}
    case Cr.Cir.Expr.get{+r}:
      Cr.Cir.Expr.get{Rn(sg, r)}
    case Cr.Cir.Expr.op{o, a, b}:
      Cr.Cir.Expr.op{o, RnE(sg, a), RnE(sg, b)}
    case Cr.Cir.Expr.eqz{a}:
      Cr.Cir.Expr.eqz{RnE(sg, a)}
    case Cr.Cir.Expr.field{k, c}:
      Cr.Cir.Expr.field{k, RnE(sg, c)}
    case Cr.Cir.Expr.byte{i}:
      Cr.Cir.Expr.byte{RnE(sg, i)}
    case Cr.Cir.Expr.size{}:
      Cr.Cir.Expr.size{}

def RnEs(+sg: List<&2, RnPair>, es: List<&2, Cr.Cir.Expr>) -> List<&2, Cr.Cir.Expr>:
  match es:
    case Nil{}:
      Nil{}
    case Con{+e, +rest}:
      Con{RnE(sg, e), RnEs(sg, rest)}

def RnD(+sg: List<&2, RnPair>, ds: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+r, +rest}:
      Con{Rn(sg, r), RnD(sg, rest)}

def RnS(+sg: List<&2, RnPair>, s: Cr.Cir.Stmt) -> Cr.Cir.Stmt:
  match s:
    case Cr.Cir.Stmt.nop{}:
      Cr.Cir.Stmt.nop{}
    case Cr.Cir.Stmt.set{+r, e}:
      Cr.Cir.Stmt.set{Rn(sg, r), RnE(sg, e)}
    case Cr.Cir.Stmt.store{k, c, v}:
      Cr.Cir.Stmt.store{k, RnE(sg, c), RnE(sg, v)}
    case Cr.Cir.Stmt.alloc{+r}:
      Cr.Cir.Stmt.alloc{Rn(sg, r)}
    case Cr.Cir.Stmt.make{+r, f0, f1, f2, f3}:
      Cr.Cir.Stmt.make{Rn(sg, r), RnE(sg, f0), RnE(sg, f1), RnE(sg, f2), RnE(sg, f3)}
    case Cr.Cir.Stmt.release{c}:
      Cr.Cir.Stmt.release{RnE(sg, c)}
    case Cr.Cir.Stmt.emit{v}:
      Cr.Cir.Stmt.emit{RnE(sg, v)}
    case Cr.Cir.Stmt.seq{a, b}:
      Cr.Cir.Stmt.seq{RnS(sg, a), RnS(sg, b)}
    case Cr.Cir.Stmt.if{c, t, e}:
      Cr.Cir.Stmt.if{RnE(sg, c), RnS(sg, t), RnS(sg, e)}
    case Cr.Cir.Stmt.br_table{e, n}:
      Cr.Cir.Stmt.br_table{RnE(sg, e), n}
    case Cr.Cir.Stmt.arm{i, b, n}:
      Cr.Cir.Stmt.arm{RnS(sg, i), RnS(sg, b), n}
    case Cr.Cir.Stmt.switch_end{i, o}:
      Cr.Cir.Stmt.switch_end{RnS(sg, i), RnS(sg, o)}
    case Cr.Cir.Stmt.while{c, b}:
      Cr.Cir.Stmt.while{RnE(sg, c), RnS(sg, b)}
    case Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      Cr.Cir.Stmt.call{fn, RnEs(sg, args), RnD(sg, dsts), oz}
    case Cr.Cir.Stmt.halt{k}:
      Cr.Cir.Stmt.halt{k}

# e reads only registers of U, and neither the input nor its size
def UsesE(e: Cr.Cir.Expr, +U: List<&2, Nat>) -> Bool:
  match e:
    case Cr.Cir.Expr.const{_}:
      True{}
    case Cr.Cir.Expr.get{+r}:
      K.Has(U, r)
    case Cr.Cir.Expr.op{_, a, b}:
      UsesE(a, U) && UsesE(b, U)
    case Cr.Cir.Expr.eqz{a}:
      UsesE(a, U)
    case Cr.Cir.Expr.field{_, c}:
      UsesE(c, U)
    case Cr.Cir.Expr.byte{_}:
      False{}
    case Cr.Cir.Expr.size{}:
      False{}

def UsesEs(es: List<&2, Cr.Cir.Expr>, +U: List<&2, Nat>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      UsesE(e, U) && UsesEs(rest, U)

def UsesDs(ds: List<&2, Nat>, +U: List<&2, Nat>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      K.Has(U, r) && UsesDs(rest, U)

# s reads and writes only registers of U, and makes no emit, halt, br_table,
# arm, switch_end or call (a call may read and write only registers of U)
def UsesS(s: Cr.Cir.Stmt, +U: List<&2, Nat>) -> Bool:
  match s:
    case Cr.Cir.Stmt.nop{}:
      True{}
    case Cr.Cir.Stmt.set{+r, e}:
      K.Has(U, r) && UsesE(e, U)
    case Cr.Cir.Stmt.store{_, c, v}:
      UsesE(c, U) && UsesE(v, U)
    case Cr.Cir.Stmt.alloc{+r}:
      K.Has(U, r)
    case Cr.Cir.Stmt.make{+r, f0, f1, f2, f3}:
      K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U) && UsesE(f2, U) && UsesE(f3, U)
    case Cr.Cir.Stmt.release{c}:
      UsesE(c, U)
    case Cr.Cir.Stmt.emit{_}:
      False{}
    case Cr.Cir.Stmt.seq{a, b}:
      UsesS(a, U) && UsesS(b, U)
    case Cr.Cir.Stmt.if{c, t, e}:
      UsesE(c, U) && UsesS(t, U) && UsesS(e, U)
    case Cr.Cir.Stmt.br_table{_, _}:
      False{}
    case Cr.Cir.Stmt.arm{_, _, _}:
      False{}
    case Cr.Cir.Stmt.switch_end{_, _}:
      False{}
    case Cr.Cir.Stmt.while{c, b}:
      UsesE(c, U) && UsesS(b, U)
    case Cr.Cir.Stmt.call{_, args, dsts, _}:
      UsesEs(args, U) && UsesDs(dsts, U)
    case Cr.Cir.Stmt.halt{_}:
      False{}

def MEq(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{+x} Some{+y}:
      U32.is_eq(x, y)
    case None{} None{}:
      True{}
    case Some{_} None{}:
      False{}
    case None{} Some{_}:
      False{}

# the register r of ra is the register Rn(sg, r) of rb, for each r of U
def AgB(+sg: List<&2, RnPair>, U: List<&2, Nat>, +ra: List<&2, U32>, +rb: List<&2, U32>) -> Bool:
  match U:
    case Nil{}:
      True{}
    case Con{+r, rest}:
      MEq(List.get(&2, U32, ra, r), List.get(&2, U32, rb, Rn(sg, r))) && AgB(sg, rest, ra, rb)

def BEq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case True{} False{}:
      False{}
    case False{} True{}:
      False{}

def InjB1(+sg: List<&2, RnPair>, +a: Nat, V: List<&2, Nat>) -> Bool:
  match V:
    case Nil{}:
      True{}
    case Con{+b, rest}:
      BEq(Nat.is_eq(Rn(sg, a), Rn(sg, b)), Nat.is_eq(a, b)) && InjB1(sg, a, rest)

# sg is one-to-one on U: Rn(sg, a) and Rn(sg, b) are equal just when a and b are
def InjB(+sg: List<&2, RnPair>, U: List<&2, Nat>, +V: List<&2, Nat>) -> Bool:
  match U:
    case Nil{}:
      True{}
    case Con{+a, rest}:
      InjB1(sg, a, V) && InjB(sg, rest, V)

# the state st with the registers rg
def WR(+rg: List<&2, U32>, st: Cr.Cir.State) -> Cr.Cir.State:
  match st:
    case Cr.Cir.State{_, cells, free, next, first, image, pages, limit, input, out, outn}:
      Cr.Cir.State{rg, cells, free, next, first, image, pages, limit, input, out, outn}

# s2 is s1 with other registers, that agree on U
def StR(+sg: List<&2, RnPair>, +U: List<&2, Nat>, s1: Cr.Cir.State, s2: Cr.Cir.State) -> Type:
  {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State} & {AgB(sg, U, Lg.St.regs(s1), Lg.St.regs(s2)) == True{} : Bool}

# two outcomes of the same kind, with related states
def OutR(+sg: List<&2, RnPair>, +U: List<&2, Nat>, o1: Cr.Cir.Out, o2: Cr.Cir.Out) -> Type:
  match o1 o2:
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.next{s2}:
      StR(sg, U, s1, s2)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.br{d2, s2}:
      {d1 == d2 : Nat} & StR(sg, U, s1, s2)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.out_of_memory{}:
      Unit
    case Cr.Cir.Out.trap{} Cr.Cir.Out.trap{}:
      Unit
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.not_done{}:
      Unit
    case _ _:
      Empty

def vm.meq_ok(a: Maybe<&2, U32>, b: Maybe<&2, U32>, +h: {MEq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, U32>}:
  match a b:
    case Some{+x} Some{+y}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, y, vm.u32_eq_ok(x, y, h))
    case None{} None{}:
      {==}
    case Some{x} None{}:
      K.bool.ff({Some{x} == None{} : Maybe<&2, U32>}, h)
    case None{} Some{y}:
      K.bool.ff({None{} == Some{y} : Maybe<&2, U32>}, h)

def vm.meq_refl(a: Maybe<&2, U32>) -> {MEq(a, a) == True{} : Bool}:
  match a:
    case Some{x}:
      vm.u32_eq_refl(x)
    case None{}:
      {==}

def vm.ag_get(+sg: List<&2, RnPair>, U: List<&2, Nat>, +ra: List<&2, U32>, +rb: List<&2, U32>, +r: Nat,
  +hag: {AgB(sg, U, ra, rb) == True{} : Bool}, +hu: {K.Has(U, r) == True{} : Bool}) ->
  {List.get(&2, U32, ra, r) == List.get(&2, U32, rb, Rn(sg, r)) : Maybe<&2, U32>}:
  match U:
    case Nil{}:
      K.bool.ff({List.get(&2, U32, ra, r) == List.get(&2, U32, rb, Rn(sg, r)) : Maybe<&2, U32>}, hu)
    case Con{+x, +rest}:
      +h1 = vm.and_l(MEq(List.get(&2, U32, ra, x), List.get(&2, U32, rb, Rn(sg, x))), AgB(sg, rest, ra, rb), hag)
      +h2 = vm.and_r(MEq(List.get(&2, U32, ra, x), List.get(&2, U32, rb, Rn(sg, x))), AgB(sg, rest, ra, rb), hag)
      K.bool.case(Nat.is_eq(x, r),
        {List.get(&2, U32, ra, r) == List.get(&2, U32, rb, Rn(sg, r)) : Maybe<&2, U32>},
        +ht =>
          +ex = K.nat.is_eq_ok(x, r, ht)
          %ex : {List.get(&2, U32, ra, _) == List.get(&2, U32, rb, Rn(sg, _)) : Maybe<&2, U32>}
          vm.meq_ok(List.get(&2, U32, ra, x), List.get(&2, U32, rb, Rn(sg, x)), h1),
        +hf =>
          vm.ag_get(sg, rest, ra, rb, r, h2,
            (%hf : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hu)))

def vm.rr_field(+k: Nat, v: Maybe<&2, U32>, st: Cr.Cir.State, +rb: List<&2, U32>) ->
  {Cr.Cir.eval.field(k, v, st) == Cr.Cir.eval.field(k, v, WR(rb, st)) : Maybe<&2, U32>}:
  match v st:
    case Some{_} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.rr_get(+r: Nat, +sg: List<&2, RnPair>, +U: List<&2, Nat>, st: Cr.Cir.State, +rb: List<&2, U32>,
  +hu: {K.Has(U, r) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(st), rb) == True{} : Bool}) ->
  {Cr.Cir.eval.get(r, st) == Cr.Cir.eval.get(Rn(sg, r), WR(rb, st)) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{+rg, _, _, _, _, _, _, _, _, _, _}:
      vm.ag_get(sg, U, rg, rb, r, hag, hu)

def vm.rr_eval(+ia: Bool, +ib: Bool, e: Cr.Cir.Expr, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +sa: Cr.Cir.State,
  +rb: List<&2, U32>,
  +hu: {UsesE(e, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  {Cr.Cir.eval.in(ia, e, sa) == Cr.Cir.eval.in(ib, RnE(sg, e), WR(rb, sa)) : Maybe<&2, U32>}:
  match e:
    case Cr.Cir.Expr.const{_}:
      {==}
    case Cr.Cir.Expr.get{+r}:
      vm.rr_get(r, sg, U, sa, rb, hu, hag)
    case Cr.Cir.Expr.op{+o, +a, +b}:
      +ea = vm.rr_eval(ia, ib, a, sg, U, sa, rb, vm.and_l(UsesE(a, U), UsesE(b, U), hu), hag)
      +eb = vm.rr_eval(ia, ib, b, sg, U, sa, rb, vm.and_r(UsesE(a, U), UsesE(b, U), hu), hag)
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(ia, a, sa), Cr.Cir.eval.in(ib, RnE(sg, a), WR(rb, sa)), ea) :
        {Cr.Cir.eval.op(o, _, Cr.Cir.eval.in(ia, b, sa)) ==
          Cr.Cir.eval.op(o, Cr.Cir.eval.in(ib, RnE(sg, a), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, b), WR(rb, sa))) : Maybe<&2, U32>}
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.op(o, Cr.Cir.eval.in(ib, RnE(sg, a), WR(rb, sa)), z),
        Cr.Cir.eval.in(ia, b, sa), Cr.Cir.eval.in(ib, RnE(sg, b), WR(rb, sa)), eb)
    case Cr.Cir.Expr.eqz{+a}:
      Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.eqz(z),
        Cr.Cir.eval.in(ia, a, sa), Cr.Cir.eval.in(ib, RnE(sg, a), WR(rb, sa)),
        vm.rr_eval(ia, ib, a, sg, U, sa, rb, hu, hag))
    case Cr.Cir.Expr.field{+k, +c}:
      +ec = vm.rr_eval(ia, ib, c, sg, U, sa, rb, hu, hag)
      Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval.field(k, Cr.Cir.eval.in(ia, c, sa), sa),
        Cr.Cir.eval.field(k, Cr.Cir.eval.in(ia, c, sa), WR(rb, sa)),
        Cr.Cir.eval.field(k, Cr.Cir.eval.in(ib, RnE(sg, c), WR(rb, sa)), WR(rb, sa)),
        vm.rr_field(k, Cr.Cir.eval.in(ia, c, sa), sa, rb),
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Cr.Cir.eval.field(k, z, WR(rb, sa)),
          Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ib, RnE(sg, c), WR(rb, sa)), ec))
    case Cr.Cir.Expr.byte{i}:
      K.bool.ff({Cr.Cir.eval.in(ia, Cr.Cir.Expr.byte{i}, sa) == Cr.Cir.eval.in(ib, RnE(sg, Cr.Cir.Expr.byte{i}), WR(rb, sa)) : Maybe<&2, U32>}, hu)
    case Cr.Cir.Expr.size{}:
      K.bool.ff({Cr.Cir.eval.in(ia, Cr.Cir.Expr.size{}, sa) == Cr.Cir.eval.in(ib, RnE(sg, Cr.Cir.Expr.size{}), WR(rb, sa)) : Maybe<&2, U32>}, hu)

def vm.rr_eval_many(+ia: Bool, +ib: Bool, es: List<&2, Cr.Cir.Expr>, +sg: List<&2, RnPair>,
  +U: List<&2, Nat>, +sa: Cr.Cir.State, +rb: List<&2, U32>,
  +hu: {UsesEs(es, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  {Cr.Cir.eval.many(ia, es, sa) == Cr.Cir.eval.many(ib, RnEs(sg, es), WR(rb, sa)) : Maybe<&2, List<&2, U32>>}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      +h1 = vm.and_l(UsesE(e, U), UsesEs(rest, U), hu)
      +h2 = vm.and_r(UsesE(e, U), UsesEs(rest, U), hu)
      +he = vm.rr_eval(ia, ib, e, sg, U, sa, rb, h1, hag)
      +hr = vm.rr_eval_many(ia, ib, rest, sg, U, sa, rb, h2, hag)
      +c1 = Equal.cong(Maybe<&2, U32>, Maybe<&2, List<&2, U32>>,
        z => Cr.Cir.eval.many.cons(z, Cr.Cir.eval.many(ia, rest, sa)),
        Cr.Cir.eval.in(ia, e, sa), Cr.Cir.eval.in(ib, RnE(sg, e), WR(rb, sa)), he)
      +c2 = Equal.cong(Maybe<&2, List<&2, U32>>, Maybe<&2, List<&2, U32>>,
        z => Cr.Cir.eval.many.cons(Cr.Cir.eval.in(ib, RnE(sg, e), WR(rb, sa)), z),
        Cr.Cir.eval.many(ia, rest, sa), Cr.Cir.eval.many(ib, RnEs(sg, rest), WR(rb, sa)), hr)
      Equal.trans(Maybe<&2, List<&2, U32>>,
        Cr.Cir.eval.many.cons(Cr.Cir.eval.in(ia, e, sa), Cr.Cir.eval.many(ia, rest, sa)),
        Cr.Cir.eval.many.cons(Cr.Cir.eval.in(ib, RnE(sg, e), WR(rb, sa)), Cr.Cir.eval.many(ia, rest, sa)),
        Cr.Cir.eval.many.cons(Cr.Cir.eval.in(ib, RnE(sg, e), WR(rb, sa)),
          Cr.Cir.eval.many(ib, RnEs(sg, rest), WR(rb, sa))), c1, c2)

def vm.get_is_some(xs: List<&2, U32>, n: Nat) ->
  {Maybe.is_some(&2, U32, List.get(&2, U32, xs, n)) == Nat.is_lt(n, List.length(&2, U32, xs)) : Bool}:
  match xs n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, t} 1n+m:
      vm.get_is_some(t, m)

def vm.lt_eq_of_get_eq(+xs: List<&2, U32>, +n: Nat, +ys: List<&2, U32>, +m: Nat,
  +e: {List.get(&2, U32, xs, n) == List.get(&2, U32, ys, m) : Maybe<&2, U32>}) ->
  {Nat.is_lt(n, List.length(&2, U32, xs)) == Nat.is_lt(m, List.length(&2, U32, ys)) : Bool}:
  Equal.trans(Bool, Nat.is_lt(n, List.length(&2, U32, xs)), Maybe.is_some(&2, U32, List.get(&2, U32, ys, m)),
    Nat.is_lt(m, List.length(&2, U32, ys)),
    Equal.trans(Bool, Nat.is_lt(n, List.length(&2, U32, xs)), Maybe.is_some(&2, U32, List.get(&2, U32, xs, n)),
      Maybe.is_some(&2, U32, List.get(&2, U32, ys, m)),
      Equal.sym(Bool, Maybe.is_some(&2, U32, List.get(&2, U32, xs, n)), Nat.is_lt(n, List.length(&2, U32, xs)), vm.get_is_some(xs, n)),
      Equal.cong(Maybe<&2, U32>, Bool, z => Maybe.is_some(&2, U32, z), List.get(&2, U32, xs, n), List.get(&2, U32, ys, m), e)),
    vm.get_is_some(ys, m))

def vm.beq_ok(a: Bool, b: Bool, +h: {BEq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def vm.injb_get(+sg: List<&2, RnPair>, U: List<&2, Nat>, +V: List<&2, Nat>, +r: Nat,
  +hinj: {InjB(sg, U, V) == True{} : Bool}, +hu: {K.Has(U, r) == True{} : Bool}) ->
  {InjB1(sg, r, V) == True{} : Bool}:
  match U:
    case Nil{}:
      K.bool.ff({InjB1(sg, r, V) == True{} : Bool}, hu)
    case Con{+x, +rest}:
      +h1 = vm.and_l(InjB1(sg, x, V), InjB(sg, rest, V), hinj)
      +h2 = vm.and_r(InjB1(sg, x, V), InjB(sg, rest, V), hinj)
      K.bool.case(Nat.is_eq(x, r), {InjB1(sg, r, V) == True{} : Bool},
        +ht =>
          +ex = K.nat.is_eq_ok(x, r, ht)
          %ex : {InjB1(sg, _, V) == True{} : Bool}
          h1,
        +hf =>
          vm.injb_get(sg, rest, V, r, h2, (%hf : {Bool.or(_, K.Has(rest, r)) == True{} : Bool}; hu)))

def vm.meq_pick(+c: Bool, +w: U32, +a: Maybe<&2, U32>, +b: Maybe<&2, U32>, +h: {MEq(a, b) == True{} : Bool}) ->
  {MEq(Bool.pick(Maybe<&2, U32>, c, Some{w}, a), Bool.pick(Maybe<&2, U32>, c, Some{w}, b)) == True{} : Bool}:
  match c:
    case True{}:
      vm.u32_eq_refl(w)
    case False{}:
      h

# setting r in ra and Rn(sg, r) in rb keeps the agreement on U2, when sg sends
# no other register of U2 to Rn(sg, r)
def vm.ag_set(+sg: List<&2, RnPair>, U2: List<&2, Nat>, +ra: List<&2, U32>, +rb: List<&2, U32>, +r: Nat, +w: U32,
  +hla: {Nat.is_lt(r, List.length(&2, U32, ra)) == True{} : Bool},
  +hlb: {Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb)) == True{} : Bool},
  +hinj: {InjB1(sg, r, U2) == True{} : Bool},
  +hag: {AgB(sg, U2, ra, rb) == True{} : Bool}) ->
  {AgB(sg, U2, List.set(&2, U32, ra, r, w), List.set(&2, U32, rb, Rn(sg, r), w)) == True{} : Bool}:
  match U2:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +ga = List.get(&2, U32, ra, x)
      +gb = List.get(&2, U32, rb, Rn(sg, x))
      +h1 = vm.and_l(MEq(ga, gb), AgB(sg, rest, ra, rb), hag)
      +h2 = vm.and_r(MEq(ga, gb), AgB(sg, rest, ra, rb), hag)
      +i1 = vm.and_l(BEq(Nat.is_eq(Rn(sg, r), Rn(sg, x)), Nat.is_eq(r, x)), InjB1(sg, r, rest), hinj)
      +i2 = vm.and_r(BEq(Nat.is_eq(Rn(sg, r), Rn(sg, x)), Nat.is_eq(r, x)), InjB1(sg, r, rest), hinj)
      +eq = vm.beq_ok(Nat.is_eq(Rn(sg, r), Rn(sg, x)), Nat.is_eq(r, x), i1)
      +esa = K.list.get_set(U32, ra, r, w, x, hla)
      +esb = K.list.get_set(U32, rb, Rn(sg, r), w, Rn(sg, x), hlb)
      +hx : {MEq(List.get(&2, U32, List.set(&2, U32, ra, r, w), x),
        List.get(&2, U32, List.set(&2, U32, rb, Rn(sg, r), w), Rn(sg, x))) == True{} : Bool} =
        %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, ra, r, w), x),
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, x), Some{w}, ga), esa) :
          {MEq(_, List.get(&2, U32, List.set(&2, U32, rb, Rn(sg, r), w), Rn(sg, x))) == True{} : Bool}
        %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, rb, Rn(sg, r), w), Rn(sg, x)),
          Bool.pick(Maybe<&2, U32>, Nat.is_eq(Rn(sg, r), Rn(sg, x)), Some{w}, gb), esb) :
          {MEq(Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, x), Some{w}, ga), _) == True{} : Bool}
        %Equal.sym(Bool, Nat.is_eq(Rn(sg, r), Rn(sg, x)), Nat.is_eq(r, x), eq) :
          {MEq(Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, x), Some{w}, ga), Bool.pick(Maybe<&2, U32>, _, Some{w}, gb)) == True{} : Bool}
        vm.meq_pick(Nat.is_eq(r, x), w, ga, gb, h1)
      vm.and_i(MEq(List.get(&2, U32, List.set(&2, U32, ra, r, w), x),
          List.get(&2, U32, List.set(&2, U32, rb, Rn(sg, r), w), Rn(sg, x))),
        AgB(sg, rest, List.set(&2, U32, ra, r, w), List.set(&2, U32, rb, Rn(sg, r), w)),
        hx, vm.ag_set(sg, rest, ra, rb, r, w, hla, hlb, i2, h2))

def vm.rr_set(+r: Nat, v: Maybe<&2, U32>, +sg: List<&2, RnPair>, +U: List<&2, Nat>, sa: Cr.Cir.State, +rb: List<&2, U32>,
  +hu: {K.Has(U, r) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.set(r, v, sa), Cr.Cir.exec.set(Rn(sg, r), v, WR(rb, sa))):
  match v sa:
    case Some{+x} Cr.Cir.State{+rg, +c, +f, +n, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +la = Nat.is_lt(r, List.length(&2, U32, rg))
      +lb = Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb))
      +el : {la == lb : Bool} = vm.lt_eq_of_get_eq(rg, r, rb, Rn(sg, r), vm.ag_get(sg, U, rg, rb, r, hag, hu))
      K.bool.case(la,
        OutR(sg, U, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(la, rg, r, x), Cr.Cir.State{rg, c, f, n, fi, im, pg, lm, inp, ou, on}),
          Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(lb, rb, Rn(sg, r), x), Cr.Cir.State{rb, c, f, n, fi, im, pg, lm, inp, ou, on})),
        +ht =>
          +hb : {lb == True{} : Bool} = Equal.trans(Bool, lb, la, True{}, Equal.sym(Bool, la, lb, el), ht)
          %Equal.sym(Bool, la, True{}, ht) :
            OutR(sg, U, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rg, r, x), Cr.Cir.State{rg, c, f, n, fi, im, pg, lm, inp, ou, on}),
              Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(lb, rb, Rn(sg, r), x), Cr.Cir.State{rb, c, f, n, fi, im, pg, lm, inp, ou, on}))
          %Equal.sym(Bool, lb, True{}, hb) :
            OutR(sg, U, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(True{}, rg, r, x), Cr.Cir.State{rg, c, f, n, fi, im, pg, lm, inp, ou, on}),
              Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rb, Rn(sg, r), x), Cr.Cir.State{rb, c, f, n, fi, im, pg, lm, inp, ou, on}))
          ({==}, vm.ag_set(sg, U, rg, rb, r, x, ht, hb, vm.injb_get(sg, U, U, r, hinj, hu), hag)),
        +hf =>
          +hb : {lb == False{} : Bool} = Equal.trans(Bool, lb, la, False{}, Equal.sym(Bool, la, lb, el), hf)
          %Equal.sym(Bool, la, False{}, hf) :
            OutR(sg, U, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rg, r, x), Cr.Cir.State{rg, c, f, n, fi, im, pg, lm, inp, ou, on}),
              Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(lb, rb, Rn(sg, r), x), Cr.Cir.State{rb, c, f, n, fi, im, pg, lm, inp, ou, on}))
          %Equal.sym(Bool, lb, False{}, hb) :
            OutR(sg, U, Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(False{}, rg, r, x), Cr.Cir.State{rg, c, f, n, fi, im, pg, lm, inp, ou, on}),
              Cr.Cir.exec.set.of(Cr.Cir.regs.set.if(_, rb, Rn(sg, r), x), Cr.Cir.State{rb, c, f, n, fi, im, pg, lm, inp, ou, on}))
          Unit{})
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_store_if(ok: Bool, +k: Nat, +i: U32, +x: U32, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.store.if(ok, k, i, x, sa), Cr.Cir.exec.store.if(ok, k, i, x, WR(rb, sa))):
  match ok sa:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      ({==}, hag)
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_store(+k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.store(k, c, v, sa), Cr.Cir.exec.store(k, c, v, WR(rb, sa))):
  match c v sa:
    case Some{+i} Some{+x} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_store_if(Cr.Cir.is_cell(i, im, fi, nx), k, i, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hag)
    case Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_release_if(ok: Bool, +i: U32, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.release.if(ok, i, sa), Cr.Cir.exec.release.if(ok, i, WR(rb, sa))):
  match ok sa:
    case True{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      ({==}, hag)
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_release(c: Maybe<&2, U32>, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.release(c, sa), Cr.Cir.exec.release(c, WR(rb, sa))):
  match c sa:
    case Some{+i} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_release_if(Bool.not(U32.is_zero(i)) && Cr.Cir.is_cell(i, im, fi, nx), i, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hag)
    case None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_took(+r: Nat, +i: U32, init: Maybe<&2, Cr.Cir.Cell>, sa: Cr.Cir.State, +fr2: U32, +nx2: U32, +pg2: U32,
  +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.took(r, i, init, sa, fr2, nx2, pg2), Cr.Cir.exec.took(Rn(sg, r), i, init, WR(rb, sa), fr2, nx2, pg2)):
  match init sa:
    case Some{+val} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_set(r, Some{i}, sg, U, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, val), fr2, nx2, fi, im, pg2, lm, inp, ou, on}, rb, hu, hinj, hag)
    case None{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_set(r, Some{i}, sg, U, Cr.Cir.State{rg, cl, fr2, nx2, fi, im, pg2, lm, inp, ou, on}, rb, hu, hinj, hag)

def vm.rr_bump_of(+r: Nat, +init: Cr.Cir.Cell, +nx2: U32, +sa: Cr.Cir.State, pages: Maybe<&2, U32>, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.bump.of(r, init, nx2, sa, pages), Cr.Cir.exec.bump.of(Rn(sg, r), init, nx2, WR(rb, sa), pages)):
  match pages:
    case Some{+p}:
      vm.rr_took(r, nx2, Some{init}, sa, 0, U32.inc(nx2), p, sg, U, rb, hu, hinj, hag)
    case None{}:
      Unit{}

def vm.rr_bump_if(fits: Bool, +r: Nat, +init: Cr.Cir.Cell, +nx2: U32, +pg2: U32, +lm2: U32, +sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.bump.if(fits, r, init, nx2, pg2, lm2, sa), Cr.Cir.exec.bump.if(fits, Rn(sg, r), init, nx2, pg2, lm2, WR(rb, sa))):
  match fits:
    case True{}:
      vm.rr_bump_of(r, init, nx2, sa, Cr.Cir.room(U32.add(Cr.Cir.at(nx2), 15), pg2, lm2), sg, U, rb, hu, hinj, hag)
    case False{}:
      Unit{}

def vm.rr_bump(ok: Bool, +r: Nat, +init: Cr.Cir.Cell, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.bump(ok, r, init, sa), Cr.Cir.exec.bump(ok, Rn(sg, r), init, WR(rb, sa))):
  match ok sa:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_bump_if(U32.is_lt(nx, 268435456), r, init, nx, pg, lm, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hu, hinj, hag)
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_pop_if(ok: Bool, +r: Nat, init: Maybe<&2, Cr.Cir.Cell>, +f0: U32, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.pop.if(ok, r, init, f0, sa), Cr.Cir.exec.pop.if(ok, Rn(sg, r), init, f0, WR(rb, sa))):
  match ok sa:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_took(r, f0, init, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, f0)), nx, pg, sg, U, rb, hu, hinj, hag)
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_take(e: Bool, +r: Nat, +bi: Cr.Cir.Cell, ri: Maybe<&2, Cr.Cir.Cell>, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.take(e, r, bi, ri, sa), Cr.Cir.exec.take(e, Rn(sg, r), bi, ri, WR(rb, sa))):
  match e sa:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_bump(U32.is_zero(on) && Bool.not(U32.is_zero(nx)), r, bi, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hu, hinj, hag)
    case False{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_pop_if(Cr.Cir.is_cell(fr, im, fi, nx), r, ri, fr, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hu, hinj, hag)

def vm.rr_alloc(+r: Nat, sa: Cr.Cir.State, +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.alloc(r, sa), Cr.Cir.exec.alloc(Rn(sg, r), WR(rb, sa))):
  match sa:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      vm.rr_take(U32.is_zero(fr), r, Cr.Cir.Cell.zero(), None{}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hu, hinj, hag)

def vm.rr_make(+r: Nat, f0: Maybe<&2, U32>, f1: Maybe<&2, U32>, f2: Maybe<&2, U32>, f3: Maybe<&2, U32>, sa: Cr.Cir.State,
  +sg: List<&2, RnPair>, +U: List<&2, Nat>, +rb: List<&2, U32>, +hu: {K.Has(U, r) == True{} : Bool}, +hinj: {InjB(sg, U, U) == True{} : Bool}, +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.make(r, f0, f1, f2, f3, sa), Cr.Cir.exec.make(Rn(sg, r), f0, f1, f2, f3, WR(rb, sa))):
  match f0 f1 f2 f3 sa:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +inp, +ou, +on}:
      +cell : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      vm.rr_take(U32.is_zero(fr), r, cell, Some{cell}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, inp, ou, on}, sg, U, rb, hu, hinj, hag)
    case None{} _ _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} None{} _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} Some{_} None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} Some{_} Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.rr_nop(+sg: List<&2, RnPair>, +U: List<&2, Nat>, sa: Cr.Cir.State, +rb: List<&2, U32>,
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) -> StR(sg, U, sa, WR(rb, sa)):
  match sa:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      ({==}, hag)

def vm.rr_k(+sg: List<&2, RnPair>, +U: List<&2, Nat>, -K1: Cr.Cir.State -> Cr.Cir.Out, -K2: Cr.Cir.State -> Cr.Cir.Out, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  h: StR(sg, U, s1, s2),
  ih: @+rb2:List<&2, U32> -> @+hag2:{AgB(sg, U, Lg.St.regs(s1), rb2) == True{} : Bool} -> OutR(sg, U, K1(s1), K2(WR(rb2, s1)))) ->
  OutR(sg, U, K1(s1), K2(s2)):
  match h:
    case (+e, +ag):
      %Equal.sym(Cr.Cir.State, s2, WR(Lg.St.regs(s2), s1), e) : OutR(sg, U, K1(s1), K2(_))
      ih(Lg.St.regs(s2), ag)

def vm.rr_then(+sg: List<&2, RnPair>, +U: List<&2, Nat>, o1: Cr.Cir.Out, o2: Cr.Cir.Out, k1: Cr.Cir.State -> Cr.Cir.Out, k2: Cr.Cir.State -> Cr.Cir.Out,
  hr: OutR(sg, U, o1, o2),
  hk: @+s1:Cr.Cir.State -> @+s2:Cr.Cir.State -> StR(sg, U, s1, s2) -> OutR(sg, U, k1(s1), k2(s2))) ->
  OutR(sg, U, Cr.Cir.exec.then(o1, k1), Cr.Cir.exec.then(o2, k2)):
  match o1 o2:
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.next{s2}:
      hk(s1, s2, hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.next{s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.br{d2, s2}, k2)), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.next{s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.halt{h2, s2}, k2)), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.next{s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k2)), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.next{s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k2)), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.next{s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k2)), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.br{d1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.next{s2}, k2)), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.br{d2, s2}:
      hr
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.br{d1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.halt{h2, s2}, k2)), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.br{d1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k2)), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.br{d1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k2)), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.br{d1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k2)), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.halt{h1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.next{s2}, k2)), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.halt{h1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.br{d2, s2}, k2)), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.halt{h2, s2}:
      hr
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.halt{h1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k2)), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.halt{h1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k2)), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.halt{h1, s1}, k1), Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k2)), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.next{s2}, k2)), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.br{d2, s2}, k2)), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.halt{h2, s2}, k2)), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k2)), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k2)), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.next{s2}, k2)), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.br{d2, s2}, k2)), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.halt{h2, s2}, k2)), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k2)), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.trap{} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.next{s2}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.br{d2, s2}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.halt{h2, s2}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.out_of_memory{}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.then(Cr.Cir.Out.not_done{}, k1), Cr.Cir.exec.then(Cr.Cir.Out.trap{}, k2)), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.not_done{}:
      Unit{}

def vm.rr_no_br(+sg: List<&2, RnPair>, +U: List<&2, Nat>, o1: Cr.Cir.Out, o2: Cr.Cir.Out, hr: OutR(sg, U, o1, o2)) ->
  OutR(sg, U, Cr.Cir.exec.no_br(o1), Cr.Cir.exec.no_br(o2)):
  match o1 o2:
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.next{s2}:
      hr
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.next{s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.br{d2, s2})), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.halt{k2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.next{s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k2, s2})), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.next{s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{})), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.next{s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.trap{})), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.next{s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{})), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.br{d1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.next{s2})), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.br{d2, s2}:
      Unit{}
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.halt{k2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.br{d1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k2, s2})), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.br{d1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{})), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.br{d1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.trap{})), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.br{d1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{})), hr)
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.next{s2})), hr)
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.br{d2, s2})), hr)
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.halt{k2, s2}:
      hr
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{})), hr)
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.trap{})), hr)
    case Cr.Cir.Out.halt{k1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k1, s1}), Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{})), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{}), Cr.Cir.exec.no_br(Cr.Cir.Out.next{s2})), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{}), Cr.Cir.exec.no_br(Cr.Cir.Out.br{d2, s2})), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.halt{k2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{}), Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k2, s2})), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.out_of_memory{}:
      Unit{}
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{}), Cr.Cir.exec.no_br(Cr.Cir.Out.trap{})), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{}), Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{})), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.trap{}), Cr.Cir.exec.no_br(Cr.Cir.Out.next{s2})), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.trap{}), Cr.Cir.exec.no_br(Cr.Cir.Out.br{d2, s2})), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.halt{k2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.trap{}), Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k2, s2})), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.trap{}), Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{})), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.trap{}:
      Unit{}
    case Cr.Cir.Out.trap{} Cr.Cir.Out.not_done{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.trap{}), Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.next{s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{}), Cr.Cir.exec.no_br(Cr.Cir.Out.next{s2})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{}), Cr.Cir.exec.no_br(Cr.Cir.Out.br{d2, s2})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.halt{k2, s2}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{}), Cr.Cir.exec.no_br(Cr.Cir.Out.halt{k2, s2})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{}), Cr.Cir.exec.no_br(Cr.Cir.Out.out_of_memory{})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.trap{}:
      Empty.absurd(OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.Out.not_done{}), Cr.Cir.exec.no_br(Cr.Cir.Out.trap{})), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.not_done{}:
      Unit{}

def vm.rr_if_of(+sg: List<&2, RnPair>, +U: List<&2, Nat>, z: Bool, y1: Unit -> Cr.Cir.Out, y2: Unit -> Cr.Cir.Out, n1: Unit -> Cr.Cir.Out, n2: Unit -> Cr.Cir.Out,
  hy: OutR(sg, U, y1(Unit{}), y2(Unit{})), hn: OutR(sg, U, n1(Unit{}), n2(Unit{}))) ->
  OutR(sg, U, Cr.Cir.exec.if.of(z, y1, n1), Cr.Cir.exec.if.of(z, y2, n2)):
  match z:
    case False{}:
      hy
    case True{}:
      hn

def vm.rr_if(+sg: List<&2, RnPair>, +U: List<&2, Nat>, c: Maybe<&2, U32>, y1: Unit -> Cr.Cir.Out, y2: Unit -> Cr.Cir.Out, n1: Unit -> Cr.Cir.Out, n2: Unit -> Cr.Cir.Out,
  hy: OutR(sg, U, y1(Unit{}), y2(Unit{})), hn: OutR(sg, U, n1(Unit{}), n2(Unit{}))) ->
  OutR(sg, U, Cr.Cir.exec.if(c, y1, n1), Cr.Cir.exec.if(c, y2, n2)):
  match c:
    case Some{x}:
      vm.rr_if_of(sg, U, U32.is_zero(x), y1, y2, n1, n2, hy, hn)
    case None{}:
      Unit{}


# =============================================================================
# 4.1b Register renaming for helper calls (Stmt.call)
# =============================================================================

# two register lists agree on U, or both set_many failed
def AgM(sg: List<&2, RnPair>, U: List<&2, Nat>, m1: Maybe<&2, List<&2, U32>>, m2: Maybe<&2, List<&2, U32>>) -> Bool:
  match m1 m2:
    case Some{+a} Some{+b}:
      AgB(sg, U, a, b)
    case None{} None{}:
      True{}
    case Some{_} None{}:
      False{}
    case None{} Some{_}:
      False{}

def vm.rnd_len(+sg: List<&2, RnPair>, ds: List<&2, Nat>) ->
  {List.length(&2, Nat, RnD(sg, ds)) == List.length(&2, Nat, ds) : Nat}:
  match ds:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nat, RnD(sg, rest)), List.length(&2, Nat, rest),
        vm.rnd_len(sg, rest))

def vm.rnes_len(+sg: List<&2, RnPair>, es: List<&2, Cr.Cir.Expr>) ->
  {List.length(&2, Cr.Cir.Expr, RnEs(sg, es)) == List.length(&2, Cr.Cir.Expr, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Cr.Cir.Expr, RnEs(sg, rest)),
        List.length(&2, Cr.Cir.Expr, rest), vm.rnes_len(sg, rest))

# regs.all_in is the same on both sides for the destinations of a call
def vm.all_in_ag(ds: List<&2, Nat>, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +ra: List<&2, U32>, +rb: List<&2, U32>,
  +hu: {UsesDs(ds, U) == True{} : Bool},
  +hag: {AgB(sg, U, ra, rb) == True{} : Bool}) ->
  {Cr.Cir.regs.all_in(List.length(&2, U32, ra), ds) ==
    Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, ds)) : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+r, +rest}:
      +h1 = vm.and_l(K.Has(U, r), UsesDs(rest, U), hu)
      +h2 = vm.and_r(K.Has(U, r), UsesDs(rest, U), hu)
      +hreg = vm.ag_get(sg, U, ra, rb, r, hag, h1)
      +elt = vm.lt_eq_of_get_eq(ra, r, rb, Rn(sg, r), hreg)
      +hrec = vm.all_in_ag(rest, sg, U, ra, rb, h2, hag)
      +e1 = Equal.cong(Bool, Bool,
        z => Bool.and(z, Cr.Cir.regs.all_in(List.length(&2, U32, ra), rest)),
        Nat.is_lt(r, List.length(&2, U32, ra)), Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb)), elt)
      +e2 = Equal.cong(Bool, Bool,
        z => Bool.and(Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb)), z),
        Cr.Cir.regs.all_in(List.length(&2, U32, ra), rest),
        Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, rest)), hrec)
      Equal.trans(Bool,
        Bool.and(Nat.is_lt(r, List.length(&2, U32, ra)), Cr.Cir.regs.all_in(List.length(&2, U32, ra), rest)),
        Bool.and(Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb)),
          Cr.Cir.regs.all_in(List.length(&2, U32, ra), rest)),
        Bool.and(Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb)),
          Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, rest))), e1, e2)

# setting one register of two agreeing lists keeps agreement (or both fail)
def vm.set_then_ag(+r: Nat, +v: U32, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  m1: Maybe<&2, List<&2, U32>>, m2: Maybe<&2, List<&2, U32>>,
  +h: {AgM(sg, U, m1, m2) == True{} : Bool},
  +hu: {K.Has(U, r) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool}) ->
  {AgM(sg, U, Cr.Cir.regs.set_many.then(m1, r, v),
    Cr.Cir.regs.set_many.then(m2, Rn(sg, r), v)) == True{} : Bool}:
  match m1 m2:
    case Some{+ra1} Some{+rb1}:
      +hag1 : {AgB(sg, U, ra1, rb1) == True{} : Bool} = h
      +la = Nat.is_lt(r, List.length(&2, U32, ra1))
      +lb = Nat.is_lt(Rn(sg, r), List.length(&2, U32, rb1))
      +hlt = vm.ag_get(sg, U, ra1, rb1, r, hag1, hu)
      +el = vm.lt_eq_of_get_eq(ra1, r, rb1, Rn(sg, r), hlt)
      K.bool.case(la,
        {AgM(sg, U, Cr.Cir.regs.set_many.then(Some{ra1}, r, v),
          Cr.Cir.regs.set_many.then(Some{rb1}, Rn(sg, r), v)) == True{} : Bool},
        +ht =>
          +hb : {lb == True{} : Bool} = Equal.trans(Bool, lb, la, True{}, Equal.sym(Bool, la, lb, el), ht)
          +hset = vm.ag_set(sg, U, ra1, rb1, r, v, ht, hb, vm.injb_get(sg, U, U, r, hinj, hu), hag1)
          %Equal.sym(Bool, la, True{}, ht) :
            {AgM(sg, U, Cr.Cir.regs.set.if(_, ra1, r, v),
              Cr.Cir.regs.set.if(lb, rb1, Rn(sg, r), v)) == True{} : Bool}
          %Equal.sym(Bool, lb, True{}, hb) :
            {AgM(sg, U, Cr.Cir.regs.set.if(True{}, ra1, r, v),
              Cr.Cir.regs.set.if(_, rb1, Rn(sg, r), v)) == True{} : Bool}
          hset,
        +hf =>
          +hb : {lb == False{} : Bool} = Equal.trans(Bool, lb, la, False{}, Equal.sym(Bool, la, lb, el), hf)
          %Equal.sym(Bool, la, False{}, hf) :
            {AgM(sg, U, Cr.Cir.regs.set.if(_, ra1, r, v),
              Cr.Cir.regs.set.if(lb, rb1, Rn(sg, r), v)) == True{} : Bool}
          %Equal.sym(Bool, lb, False{}, hb) :
            {AgM(sg, U, Cr.Cir.regs.set.if(False{}, ra1, r, v),
              Cr.Cir.regs.set.if(_, rb1, Rn(sg, r), v)) == True{} : Bool}
          {==})
    case None{} None{}:
      {==}
    case Some{+ra1} None{}:
      K.bool.ff({AgM(sg, U, Cr.Cir.regs.set_many.then(Some{ra1}, r, v),
        Cr.Cir.regs.set_many.then(None{}, Rn(sg, r), v)) == True{} : Bool}, h)
    case None{} Some{+rb1}:
      K.bool.ff({AgM(sg, U, Cr.Cir.regs.set_many.then(None{}, r, v),
        Cr.Cir.regs.set_many.then(Some{rb1}, Rn(sg, r), v)) == True{} : Bool}, h)

# the store after a call writes the same result kinds
def vm.rr_call_store(rsA: Maybe<&2, List<&2, U32>>, rsB: Maybe<&2, List<&2, U32>>,
  +sg: List<&2, RnPair>, +U: List<&2, Nat>, +oom_zero: Bool, +vs: List<&2, U32>, st2: Cr.Cir.State,
  +h: {AgM(sg, U, rsA, rsB) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.call.store(rsA, oom_zero, vs, st2),
    Cr.Cir.exec.call.store(rsB, oom_zero, vs, st2)):
  match rsA rsB st2:
    case Some{+ra2} Some{+rb2} Cr.Cir.State{_, +c2, +f2, +n2, +fi2, +im2, +pg2, +lm2, +in2, +ou2, +on2}:
      +ha : {AgB(sg, U, ra2, rb2) == True{} : Bool} = h
      +sA : Cr.Cir.State = Cr.Cir.State{ra2, c2, f2, n2, fi2, im2, pg2, lm2, in2, ou2, on2}
      +sB : Cr.Cir.State = Cr.Cir.State{rb2, c2, f2, n2, fi2, im2, pg2, lm2, in2, ou2, on2}
      K.bool.case(Cr.Cir.call.is_oom_vals(oom_zero, vs),
        OutR(sg, U, Cr.Cir.exec.call.store(Some{ra2}, oom_zero, vs,
            Cr.Cir.State{ra2, c2, f2, n2, fi2, im2, pg2, lm2, in2, ou2, on2}),
          Cr.Cir.exec.call.store(Some{rb2}, oom_zero, vs,
            Cr.Cir.State{rb2, c2, f2, n2, fi2, im2, pg2, lm2, in2, ou2, on2})),
        +ht =>
          %Equal.sym(Bool, Cr.Cir.call.is_oom_vals(oom_zero, vs), True{}, ht) :
            OutR(sg, U, Cr.Cir.exec.call.oom_check(_, sA), Cr.Cir.exec.call.oom_check(_, sB))
          Unit{},
        +hf =>
          %Equal.sym(Bool, Cr.Cir.call.is_oom_vals(oom_zero, vs), False{}, hf) :
            OutR(sg, U, Cr.Cir.exec.call.oom_check(_, sA), Cr.Cir.exec.call.oom_check(_, sB))
          ({==}, ha))
    case Some{+ra2} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.call.store(Some{ra2}, oom_zero, vs, st2),
        Cr.Cir.exec.call.store(None{}, oom_zero, vs, st2)), h)
    case None{} Some{+rb2} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.call.store(None{}, oom_zero, vs, st2),
        Cr.Cir.exec.call.store(Some{rb2}, oom_zero, vs, st2)), h)
    case None{} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

# writing all destinations keeps agreement (or both fail)
def vm.set_many_ag(ds: List<&2, Nat>, vs: List<&2, U32>, +ra: List<&2, U32>, +rb: List<&2, U32>,
  +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +hu: {UsesDs(ds, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, ra, rb) == True{} : Bool}) ->
  {AgM(sg, U, Cr.Cir.regs.set_many(ra, ds, vs),
    Cr.Cir.regs.set_many(rb, RnD(sg, ds), vs)) == True{} : Bool}:
  match ds vs:
    case Nil{} Nil{}:
      hag
    case Con{+r, +dr} Con{+v, +vr}:
      +h1 = vm.and_l(K.Has(U, r), UsesDs(dr, U), hu)
      +h2 = vm.and_r(K.Has(U, r), UsesDs(dr, U), hu)
      +ht = vm.set_many_ag(dr, vr, ra, rb, sg, U, h2, hinj, hag)
      vm.set_then_ag(r, v, sg, U, Cr.Cir.regs.set_many(ra, dr, vr),
        Cr.Cir.regs.set_many(rb, RnD(sg, dr), vr), ht, h1, hinj)
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}

def vm.call_oom_cond_ag(+sg: List<&2, RnPair>, +U: List<&2, Nat>, +oom: List<&2, U32>,
  +ra: List<&2, U32>, +rb: List<&2, U32>, +dsts: List<&2, Nat>, +oz: Bool,
  +hu: {UsesDs(dsts, U) == True{} : Bool},
  +hag: {AgB(sg, U, ra, rb) == True{} : Bool}) ->
  {(oz && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
      Cr.Cir.call.is_oom_vals(True{}, oom) &&
      Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts)) ==
    (oz && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts))) &&
      Cr.Cir.call.is_oom_vals(True{}, oom) &&
      Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, dsts))) : Bool}:
  +rl = vm.rnd_len(sg, dsts)
  +elen0 = Equal.cong(Nat, Bool, z => Nat.is_eq(List.length(&2, U32, oom), z),
    List.length(&2, Nat, RnD(sg, dsts)), List.length(&2, Nat, dsts), rl)
  +elen = Equal.sym(Bool,
    Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts))),
    Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)), elen0)
  +e1 = Equal.cong(Bool, Bool, z => Bool.and(oz, z),
    Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)),
    Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts))), elen)
  +e2 = Equal.cong(Bool, Bool, z => Bool.and(z, Cr.Cir.call.is_oom_vals(True{}, oom)),
    Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts))),
    Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts)))), e1)
  +eina = vm.all_in_ag(dsts, sg, U, ra, rb, hu, hag)
  +e2x = Equal.cong(Bool, Bool,
    z => Bool.and(z, Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts)),
    Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts))),
      Cr.Cir.call.is_oom_vals(True{}, oom)),
    Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts)))),
      Cr.Cir.call.is_oom_vals(True{}, oom)), e2)
  +e3 = Equal.cong(Bool, Bool,
    z => Bool.and(Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts)))),
      Cr.Cir.call.is_oom_vals(True{}, oom)), z),
    Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts),
    Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, dsts)), eina)
  Equal.trans(Bool,
    Bool.and(Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts))),
      Cr.Cir.call.is_oom_vals(True{}, oom)), Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts)),
    Bool.and(Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts)))),
      Cr.Cir.call.is_oom_vals(True{}, oom)), Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts)),
    Bool.and(Bool.and(Bool.and(oz, Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, RnD(sg, dsts)))),
      Cr.Cir.call.is_oom_vals(True{}, oom)), Cr.Cir.regs.all_in(List.length(&2, U32, rb), RnD(sg, dsts))),
    e2x, e3)

# the return of a call writes the returned values (or traps, both sides alike)
def vm.rr_call_ret(rvals: Maybe<&2, List<&2, U32>>, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +ra_orig: List<&2, U32>, +rb_orig: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  st2: Cr.Cir.State,
  +hu: {UsesDs(dsts, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, ra_orig, rb_orig) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.call.ret(rvals, ra_orig, dsts, oom_zero, st2),
    Cr.Cir.exec.call.ret(rvals, rb_orig, RnD(sg, dsts), oom_zero, st2)):
  match rvals:
    case None{}:
      Unit{}
    case Some{+vs}:
      +hm = vm.set_many_ag(dsts, vs, ra_orig, rb_orig, sg, U, hu, hinj, hag)
      vm.rr_call_store(Cr.Cir.regs.set_many(ra_orig, dsts, vs),
        Cr.Cir.regs.set_many(rb_orig, RnD(sg, dsts), vs), sg, U, oom_zero, vs, st2, hm)

def vm.rr_call_done(r: Cr.Cir.Out, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>,
  +ra: List<&2, U32>, +rb: List<&2, U32>, +dsts: List<&2, Nat>, +oom_zero: Bool,
  +hu: {UsesDs(dsts, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, ra, rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.call.done(r, ret, oom, ra, dsts, oom_zero),
    Cr.Cir.exec.call.done(r, ret, oom, rb, RnD(sg, dsts), oom_zero)):
  match r:
    case Cr.Cir.Out.next{+st2}:
      vm.rr_call_ret(Cr.Cir.eval.many(True{}, ret, st2), sg, U, ra, rb, dsts, oom_zero, st2, hu, hinj, hag)
    case Cr.Cir.Out.out_of_memory{}:
      +econd = vm.call_oom_cond_ag(sg, U, oom, ra, rb, dsts, oom_zero, hu, hag)
      +condA = oom_zero && Nat.is_eq(List.length(&2, U32, oom), List.length(&2, Nat, dsts)) &&
        Cr.Cir.call.is_oom_vals(True{}, oom) && Cr.Cir.regs.all_in(List.length(&2, U32, ra), dsts)
      %econd :
        OutR(sg, U, Cr.Cir.exec.call.oom_ok(condA), Cr.Cir.exec.call.oom_ok(_))
      K.bool.case(condA,
        OutR(sg, U, Cr.Cir.exec.call.oom_ok(condA), Cr.Cir.exec.call.oom_ok(condA)),
        +ht =>
          %Equal.sym(Bool, condA, True{}, ht) :
            OutR(sg, U, Cr.Cir.exec.call.oom_ok(_), Cr.Cir.exec.call.oom_ok(_))
          Unit{},
        +hf =>
          %Equal.sym(Bool, condA, False{}, hf) :
            OutR(sg, U, Cr.Cir.exec.call.oom_ok(_), Cr.Cir.exec.call.oom_ok(_))
          Unit{})
    case Cr.Cir.Out.not_done{}:
      Unit{}
    case Cr.Cir.Out.halt{_, _}:
      Unit{}
    case Cr.Cir.Out.br{_, _}:
      Unit{}
    case Cr.Cir.Out.trap{}:
      Unit{}

def vm.rr_call_run(ok: Bool, +g: Nat, +funcs: List<&2, Cr.Cir.Func>, +p: Nat, +nrF: Nat,
  +body: Cr.Cir.Stmt, +ret: List<&2, Cr.Cir.Expr>, +oom: List<&2, U32>, +vals: List<&2, U32>,
  +dsts: List<&2, Nat>, +oz: Bool, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +ra: List<&2, U32>, +cA: Cr.Cir.Cells, +fA: U32, +nA: U32, +fiA: U32, +imA: U32,
  +pgA: U32, +lmA: U32, +inA: List<&2, Word(8n)>, +ouA: List<&2, Word(8n)>, +onA: U32,
  +rb: List<&2, U32>,
  +huD: {UsesDs(dsts, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hagA: {AgB(sg, U, ra, rb) == True{} : Bool}) ->
  OutR(sg, U,
    Cr.Cir.exec.call.run(ok, p, nrF, body, ret, oom, vals, dsts, oz,
      Cr.Cir.State{ra, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)),
    Cr.Cir.exec.call.run(ok, p, nrF, body, ret, oom, vals, RnD(sg, dsts), oz,
      Cr.Cir.State{rb, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))):
  match ok:
    case True{}:
      vm.rr_call_done(Cr.Cir.exec.go(g, funcs, True{}, body,
        Cr.Cir.State{List.append(&2, U32, vals, List.replicate(U32, Nat.sub(nrF, p), 0)),
          cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA}),
        sg, U, ret, oom, ra, rb, dsts, oz, huD, hinj, hagA)
    case False{}:
      Unit{}

def vm.rr_call_mv(+g: Nat, +funcs: List<&2, Cr.Cir.Func>, +dsts: List<&2, Nat>, +oz: Bool,
  +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +rgA: List<&2, U32>, +cA: Cr.Cir.Cells, +fA: U32, +nA: U32, +fiA: U32, +imA: U32,
  +pgA: U32, +lmA: U32, +inA: List<&2, Word(8n)>, +ouA: List<&2, Word(8n)>, +onA: U32,
  +rb: List<&2, U32>,
  +huD: {UsesDs(dsts, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hagA: {AgB(sg, U, rgA, rb) == True{} : Bool},
  mf: Maybe<&2, Cr.Cir.Func>, mv: Maybe<&2, List<&2, U32>>) ->
  OutR(sg, U,
    Cr.Cir.exec.call.of(mf, mv, dsts, oz, Cr.Cir.State{rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)),
    Cr.Cir.exec.call.of(mf, mv, RnD(sg, dsts), oz, Cr.Cir.State{rb, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))):
  match mf mv:
    case Some{Cr.Cir.Func{+p, +nrF, +body, +ret, +oom}} Some{+vals}:
      +pre = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, nrF)
      +lenA = Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      +lenB = Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, RnD(sg, dsts)))
      +rl = vm.rnd_len(sg, dsts)
      +elen0 = Equal.cong(Nat, Bool, z => Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), z),
        List.length(&2, Nat, RnD(sg, dsts)), List.length(&2, Nat, dsts), rl)
      +elen = Equal.sym(Bool, lenB, lenA, elen0)
      +eok = Equal.cong(Bool, Bool, z => Bool.and(pre, z), lenA, lenB, elen)
      +okA = Nat.is_eq(List.length(&2, U32, vals), p) && Nat.is_le(p, nrF) &&
        Nat.is_eq(List.length(&2, Cr.Cir.Expr, ret), List.length(&2, Nat, dsts))
      %eok :
        OutR(sg, U,
          Cr.Cir.exec.call.run(okA, p, nrF, body, ret, oom, vals, dsts, oz,
            Cr.Cir.State{rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
            b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)),
          Cr.Cir.exec.call.run(_, p, nrF, body, ret, oom, vals, RnD(sg, dsts), oz,
            Cr.Cir.State{rb, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
            b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)))
      vm.rr_call_run(okA, g, funcs, p, nrF, body, ret, oom, vals, dsts, oz, sg, U,
        rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA, rb, huD, hinj, hagA)
    case Some{_} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case None{} None{}: Unit{}

def vm.rr_call_of(+g: Nat, +funcs: List<&2, Cr.Cir.Func>, +fn: U32, +args: List<&2, Cr.Cir.Expr>,
  +dsts: List<&2, Nat>, +oz: Bool, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +ia: Bool, +ib: Bool, sa: Cr.Cir.State, +rb: List<&2, U32>,
  +hvals: {Cr.Cir.eval.many(ia, args, sa) == Cr.Cir.eval.many(ib, RnEs(sg, args), WR(rb, sa)) : Maybe<&2, List<&2, U32>>},
  +huD: {UsesDs(dsts, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U,
    Cr.Cir.exec.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), Cr.Cir.eval.many(ia, args, sa), dsts, oz, sa,
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)),
    Cr.Cir.exec.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)),
      Cr.Cir.eval.many(ib, RnEs(sg, args), WR(rb, sa)), RnD(sg, dsts), oz, WR(rb, sa),
      b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst))):
  match sa:
    case Cr.Cir.State{+rgA, +cA, +fA, +nA, +fiA, +imA, +pgA, +lmA, +inA, +ouA, +onA}:
      %hvals :
        OutR(sg, U,
          Cr.Cir.exec.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)),
            Cr.Cir.eval.many(ia, args, Cr.Cir.State{rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA}), dsts, oz,
            Cr.Cir.State{rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
            b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)),
          Cr.Cir.exec.call.of(List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)), _,
            RnD(sg, dsts), oz,
            Cr.Cir.State{rb, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA},
            b => cst => Cr.Cir.exec.go(g, funcs, True{}, b, cst)))
      vm.rr_call_mv(g, funcs, dsts, oz, sg, U, rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA,
        rb, huD, hinj, hag,
        List.get(&2, Cr.Cir.Func, funcs, U32.to_nat(fn)),
        Cr.Cir.eval.many(ia, args, Cr.Cir.State{rgA, cA, fA, nA, fiA, imA, pgA, lmA, inA, ouA, onA}))

# the register transfer: a run of s from sa, and the run of s renamed by sg
# from sa with the registers rb (agreeing on U), end alike, at any in_func
def vm.rr_exec(+f: Nat, s: Cr.Cir.Stmt, +funcs: List<&2, Cr.Cir.Func>, +ia: Bool, +ib: Bool, +sg: List<&2, RnPair>,
  +U: List<&2, Nat>, +sa: Cr.Cir.State, +rb: List<&2, U32>,
  +hu: {UsesS(s, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(sa), rb) == True{} : Bool}) ->
  OutR(sg, U, Cr.Cir.exec.go(f, funcs, ia, s, sa), Cr.Cir.exec.go(f, funcs, ib, RnS(sg, s), WR(rb, sa))):
  match f s:
    case 0n Cr.Cir.Stmt.nop{}:
      vm.rr_nop(sg, U, sa, rb, hag)
    case 0n Cr.Cir.Stmt.set{+r, +e}:
      +hr = vm.and_l(K.Has(U, r), UsesE(e, U), hu)
      +he = vm.and_r(K.Has(U, r), UsesE(e, U), hu)
      %vm.rr_eval(ia, ib, e, sg, U, sa, rb, he, hag) :
        OutR(sg, U, Cr.Cir.exec.set(r, Cr.Cir.eval.in(ia, e, sa), sa), Cr.Cir.exec.set(Rn(sg, r), _, WR(rb, sa)))
      vm.rr_set(r, Cr.Cir.eval.in(ia, e, sa), sg, U, sa, rb, hr, hinj, hag)
    case 0n Cr.Cir.Stmt.store{+k, +c, +v}:
      +hc = vm.and_l(UsesE(c, U), UsesE(v, U), hu)
      +hv = vm.and_r(UsesE(c, U), UsesE(v, U), hu)
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hc, hag) :
        OutR(sg, U, Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa), Cr.Cir.exec.store(k, _, Cr.Cir.eval.in(ib, RnE(sg, v), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, v, sg, U, sa, rb, hv, hag) :
        OutR(sg, U, Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa), Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), _, WR(rb, sa)))
      vm.rr_store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa, sg, U, rb, hag)
    case 0n Cr.Cir.Stmt.alloc{+r}:
      vm.rr_alloc(r, sa, sg, U, rb, hu, hinj, hag)
    case 0n Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +h4 = vm.and_l(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U) && UsesE(f2, U), UsesE(f3, U), hu)
      +u3 = vm.and_r(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U) && UsesE(f2, U), UsesE(f3, U), hu)
      +h3 = vm.and_l(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U), UsesE(f2, U), h4)
      +u2 = vm.and_r(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U), UsesE(f2, U), h4)
      +h2 = vm.and_l(K.Has(U, r) && UsesE(f0, U), UsesE(f1, U), h3)
      +u1 = vm.and_r(K.Has(U, r) && UsesE(f0, U), UsesE(f1, U), h3)
      +hr = vm.and_l(K.Has(U, r), UsesE(f0, U), h2)
      +u0 = vm.and_r(K.Has(U, r), UsesE(f0, U), h2)
      %vm.rr_eval(ia, ib, f0, sg, U, sa, rb, u0, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), _, Cr.Cir.eval.in(ib, RnE(sg, f1), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f2), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f1, sg, U, sa, rb, u1, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), _, Cr.Cir.eval.in(ib, RnE(sg, f2), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f2, sg, U, sa, rb, u2, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), _, Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f3, sg, U, sa, rb, u3, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), _, WR(rb, sa)))
      vm.rr_make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa, sg, U, rb, hr, hinj, hag)
    case 0n Cr.Cir.Stmt.release{+c}:
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hu, hag) :
        OutR(sg, U, Cr.Cir.exec.release(Cr.Cir.eval.in(ia, c, sa), sa), Cr.Cir.exec.release(_, WR(rb, sa)))
      vm.rr_release(Cr.Cir.eval.in(ia, c, sa), sa, sg, U, rb, hag)
    case 0n Cr.Cir.Stmt.emit{v}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(0n, funcs, ia, Cr.Cir.Stmt.emit{v}, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, Cr.Cir.Stmt.emit{v}), WR(rb, sa))), hu)
    case 0n Cr.Cir.Stmt.br_table{x, n}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(0n, funcs, ia, Cr.Cir.Stmt.br_table{x, n}, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, Cr.Cir.Stmt.br_table{x, n}), WR(rb, sa))), hu)
    case 0n Cr.Cir.Stmt.arm{i, b, n}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(0n, funcs, ia, Cr.Cir.Stmt.arm{i, b, n}, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, Cr.Cir.Stmt.arm{i, b, n}), WR(rb, sa))), hu)
    case 0n Cr.Cir.Stmt.switch_end{i, o}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(0n, funcs, ia, Cr.Cir.Stmt.switch_end{i, o}, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, Cr.Cir.Stmt.switch_end{i, o}), WR(rb, sa))), hu)
    case 0n Cr.Cir.Stmt.call{fn, args, dsts, oz}:
      Unit{}
    case 0n Cr.Cir.Stmt.halt{k}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(0n, funcs, ia, Cr.Cir.Stmt.halt{k}, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, Cr.Cir.Stmt.halt{k}), WR(rb, sa))), hu)
    case 0n Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(UsesS(a, U), UsesS(b, U), hu)
      +hb = vm.and_r(UsesS(a, U), UsesS(b, U), hu)
      vm.rr_then(sg, U, Cr.Cir.exec.go(0n, funcs, ia, a, sa), Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, a), WR(rb, sa)),
        t => Cr.Cir.exec.go(0n, funcs, ia, b, t), t => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, b), t),
        vm.rr_exec(0n, a, funcs, ia, ib, sg, U, sa, rb, ha, hinj, hag),
        s1 => s2 => h => vm.rr_k(sg, U, t => Cr.Cir.exec.go(0n, funcs, ia, b, t), t => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, b), t), s1, s2, h,
          rb2 => hag2 => vm.rr_exec(0n, b, funcs, ia, ib, sg, U, s1, rb2, hb, hinj, hag2)))
    case 0n Cr.Cir.Stmt.if{+c, +t, +el}:
      +h12 = vm.and_l(UsesE(c, U) && UsesS(t, U), UsesS(el, U), hu)
      +hel = vm.and_r(UsesE(c, U) && UsesS(t, U), UsesS(el, U), hu)
      +hc = vm.and_l(UsesE(c, U), UsesS(t, U), h12)
      +ht = vm.and_r(UsesE(c, U), UsesS(t, U), h12)
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hc, hag) :
        OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(0n, funcs, ia, t, sa), u => Cr.Cir.exec.go(0n, funcs, ia, el, sa))), Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, el), WR(rb, sa)))))
      vm.rr_no_br(sg, U, Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(0n, funcs, ia, t, sa), u => Cr.Cir.exec.go(0n, funcs, ia, el, sa)), Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, el), WR(rb, sa))),
        vm.rr_if(sg, U, Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(0n, funcs, ia, t, sa), u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(0n, funcs, ia, el, sa), u => Cr.Cir.exec.go(0n, funcs, ib, RnS(sg, el), WR(rb, sa)),
          vm.rr_exec(0n, t, funcs, ia, ib, sg, U, sa, rb, ht, hinj, hag),
          vm.rr_exec(0n, el, funcs, ia, ib, sg, U, sa, rb, hel, hinj, hag)))
    case 0n Cr.Cir.Stmt.while{c, body}:
      Unit{}
    case 1n+g Cr.Cir.Stmt.nop{}:
      vm.rr_nop(sg, U, sa, rb, hag)
    case 1n+g Cr.Cir.Stmt.set{+r, +e}:
      +hr = vm.and_l(K.Has(U, r), UsesE(e, U), hu)
      +he = vm.and_r(K.Has(U, r), UsesE(e, U), hu)
      %vm.rr_eval(ia, ib, e, sg, U, sa, rb, he, hag) :
        OutR(sg, U, Cr.Cir.exec.set(r, Cr.Cir.eval.in(ia, e, sa), sa), Cr.Cir.exec.set(Rn(sg, r), _, WR(rb, sa)))
      vm.rr_set(r, Cr.Cir.eval.in(ia, e, sa), sg, U, sa, rb, hr, hinj, hag)
    case 1n+g Cr.Cir.Stmt.store{+k, +c, +v}:
      +hc = vm.and_l(UsesE(c, U), UsesE(v, U), hu)
      +hv = vm.and_r(UsesE(c, U), UsesE(v, U), hu)
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hc, hag) :
        OutR(sg, U, Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa), Cr.Cir.exec.store(k, _, Cr.Cir.eval.in(ib, RnE(sg, v), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, v, sg, U, sa, rb, hv, hag) :
        OutR(sg, U, Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa), Cr.Cir.exec.store(k, Cr.Cir.eval.in(ia, c, sa), _, WR(rb, sa)))
      vm.rr_store(k, Cr.Cir.eval.in(ia, c, sa), Cr.Cir.eval.in(ia, v, sa), sa, sg, U, rb, hag)
    case 1n+g Cr.Cir.Stmt.alloc{+r}:
      vm.rr_alloc(r, sa, sg, U, rb, hu, hinj, hag)
    case 1n+g Cr.Cir.Stmt.make{+r, +f0, +f1, +f2, +f3}:
      +h4 = vm.and_l(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U) && UsesE(f2, U), UsesE(f3, U), hu)
      +u3 = vm.and_r(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U) && UsesE(f2, U), UsesE(f3, U), hu)
      +h3 = vm.and_l(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U), UsesE(f2, U), h4)
      +u2 = vm.and_r(K.Has(U, r) && UsesE(f0, U) && UsesE(f1, U), UsesE(f2, U), h4)
      +h2 = vm.and_l(K.Has(U, r) && UsesE(f0, U), UsesE(f1, U), h3)
      +u1 = vm.and_r(K.Has(U, r) && UsesE(f0, U), UsesE(f1, U), h3)
      +hr = vm.and_l(K.Has(U, r), UsesE(f0, U), h2)
      +u0 = vm.and_r(K.Has(U, r), UsesE(f0, U), h2)
      %vm.rr_eval(ia, ib, f0, sg, U, sa, rb, u0, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), _, Cr.Cir.eval.in(ib, RnE(sg, f1), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f2), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f1, sg, U, sa, rb, u1, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), _, Cr.Cir.eval.in(ib, RnE(sg, f2), WR(rb, sa)), Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f2, sg, U, sa, rb, u2, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), _, Cr.Cir.eval.in(ib, RnE(sg, f3), WR(rb, sa)), WR(rb, sa)))
      %vm.rr_eval(ia, ib, f3, sg, U, sa, rb, u3, hag) :
        OutR(sg, U, Cr.Cir.exec.make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa), Cr.Cir.exec.make(Rn(sg, r), Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), _, WR(rb, sa)))
      vm.rr_make(r, Cr.Cir.eval.in(ia, f0, sa), Cr.Cir.eval.in(ia, f1, sa), Cr.Cir.eval.in(ia, f2, sa), Cr.Cir.eval.in(ia, f3, sa), sa, sg, U, rb, hr, hinj, hag)
    case 1n+g Cr.Cir.Stmt.release{+c}:
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hu, hag) :
        OutR(sg, U, Cr.Cir.exec.release(Cr.Cir.eval.in(ia, c, sa), sa), Cr.Cir.exec.release(_, WR(rb, sa)))
      vm.rr_release(Cr.Cir.eval.in(ia, c, sa), sa, sg, U, rb, hag)
    case 1n+g Cr.Cir.Stmt.emit{v}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, Cr.Cir.Stmt.emit{v}, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, Cr.Cir.Stmt.emit{v}), WR(rb, sa))), hu)
    case 1n+g Cr.Cir.Stmt.br_table{x, n}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, Cr.Cir.Stmt.br_table{x, n}, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, Cr.Cir.Stmt.br_table{x, n}), WR(rb, sa))), hu)
    case 1n+g Cr.Cir.Stmt.arm{i, b, n}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, Cr.Cir.Stmt.arm{i, b, n}, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, Cr.Cir.Stmt.arm{i, b, n}), WR(rb, sa))), hu)
    case 1n+g Cr.Cir.Stmt.switch_end{i, o}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, Cr.Cir.Stmt.switch_end{i, o}, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, Cr.Cir.Stmt.switch_end{i, o}), WR(rb, sa))), hu)
    case 1n+g Cr.Cir.Stmt.call{+fn, +args, +dsts, +oz}:
      +huA = vm.and_l(UsesEs(args, U), UsesDs(dsts, U), hu)
      +huD = vm.and_r(UsesEs(args, U), UsesDs(dsts, U), hu)
      +hvals = vm.rr_eval_many(ia, ib, args, sg, U, sa, rb, huA, hag)
      vm.rr_call_of(g, funcs, fn, args, dsts, oz, sg, U, ia, ib, sa, rb, hvals, huD, hinj, hag)
    case 1n+g Cr.Cir.Stmt.halt{k}:
      K.bool.ff(OutR(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, Cr.Cir.Stmt.halt{k}, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, Cr.Cir.Stmt.halt{k}), WR(rb, sa))), hu)
    case 1n+g Cr.Cir.Stmt.seq{+a, +b}:
      +ha = vm.and_l(UsesS(a, U), UsesS(b, U), hu)
      +hb = vm.and_r(UsesS(a, U), UsesS(b, U), hu)
      vm.rr_then(sg, U, Cr.Cir.exec.go(1n+g, funcs, ia, a, sa), Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, a), WR(rb, sa)),
        t => Cr.Cir.exec.go(1n+g, funcs, ia, b, t), t => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, b), t),
        vm.rr_exec(1n+g, a, funcs, ia, ib, sg, U, sa, rb, ha, hinj, hag),
        s1 => s2 => h => vm.rr_k(sg, U, t => Cr.Cir.exec.go(1n+g, funcs, ia, b, t), t => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, b), t), s1, s2, h,
          rb2 => hag2 => vm.rr_exec(1n+g, b, funcs, ia, ib, sg, U, s1, rb2, hb, hinj, hag2)))
    case 1n+g Cr.Cir.Stmt.if{+c, +t, +el}:
      +h12 = vm.and_l(UsesE(c, U) && UsesS(t, U), UsesS(el, U), hu)
      +hel = vm.and_r(UsesE(c, U) && UsesS(t, U), UsesS(el, U), hu)
      +hc = vm.and_l(UsesE(c, U), UsesS(t, U), h12)
      +ht = vm.and_r(UsesE(c, U), UsesS(t, U), h12)
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hc, hag) :
        OutR(sg, U, Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(1n+g, funcs, ia, t, sa), u => Cr.Cir.exec.go(1n+g, funcs, ia, el, sa))), Cr.Cir.exec.no_br(Cr.Cir.exec.if(_, u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, el), WR(rb, sa)))))
      vm.rr_no_br(sg, U, Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(1n+g, funcs, ia, t, sa), u => Cr.Cir.exec.go(1n+g, funcs, ia, el, sa)), Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, el), WR(rb, sa))),
        vm.rr_if(sg, U, Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.go(1n+g, funcs, ia, t, sa), u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, t), WR(rb, sa)), u => Cr.Cir.exec.go(1n+g, funcs, ia, el, sa), u => Cr.Cir.exec.go(1n+g, funcs, ib, RnS(sg, el), WR(rb, sa)),
          vm.rr_exec(1n+g, t, funcs, ia, ib, sg, U, sa, rb, ht, hinj, hag),
          vm.rr_exec(1n+g, el, funcs, ia, ib, sg, U, sa, rb, hel, hinj, hag)))
    case 1n+g Cr.Cir.Stmt.while{+c, +body}:
      +hc = vm.and_l(UsesE(c, U), UsesS(body, U), hu)
      +hb = vm.and_r(UsesE(c, U), UsesS(body, U), hu)
      %vm.rr_eval(ia, ib, c, sg, U, sa, rb, hc, hag) :
        OutR(sg, U, Cr.Cir.exec.if(Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ia, body, sa)), t => Cr.Cir.exec.go(g, funcs, ia, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.Out.next{sa}), Cr.Cir.exec.if(_, u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ib, RnS(sg, body), WR(rb, sa))), t => Cr.Cir.exec.go(g, funcs, ib, RnS(sg, Cr.Cir.Stmt.while{c, body}), t)), u => Cr.Cir.Out.next{WR(rb, sa)}))
      vm.rr_if(sg, U, Cr.Cir.eval.in(ia, c, sa), u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ia, body, sa)), t => Cr.Cir.exec.go(g, funcs, ia, Cr.Cir.Stmt.while{c, body}, t)), u => Cr.Cir.exec.then(Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ib, RnS(sg, body), WR(rb, sa))), t => Cr.Cir.exec.go(g, funcs, ib, RnS(sg, Cr.Cir.Stmt.while{c, body}), t)), u => Cr.Cir.Out.next{sa}, u => Cr.Cir.Out.next{WR(rb, sa)},
        vm.rr_then(sg, U, Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ia, body, sa)), Cr.Cir.exec.no_br(Cr.Cir.exec.go(g, funcs, ib, RnS(sg, body), WR(rb, sa))),
          t => Cr.Cir.exec.go(g, funcs, ia, Cr.Cir.Stmt.while{c, body}, t), t => Cr.Cir.exec.go(g, funcs, ib, RnS(sg, Cr.Cir.Stmt.while{c, body}), t),
          vm.rr_no_br(sg, U, Cr.Cir.exec.go(g, funcs, ia, body, sa), Cr.Cir.exec.go(g, funcs, ib, RnS(sg, body), WR(rb, sa)),
            vm.rr_exec(g, body, funcs, ia, ib, sg, U, sa, rb, hb, hinj, hag)),
          s1 => s2 => h => vm.rr_k(sg, U, t => Cr.Cir.exec.go(g, funcs, ia, Cr.Cir.Stmt.while{c, body}, t), t => Cr.Cir.exec.go(g, funcs, ib, RnS(sg, Cr.Cir.Stmt.while{c, body}), t), s1, s2, h,
            rb2 => hag2 => vm.rr_exec(g, Cr.Cir.Stmt.while{c, body}, funcs, ia, ib, sg, U, s1, rb2, hu, hinj, hag2))),
        vm.rr_nop(sg, U, sa, rb, hag))

# a related run on the right: the left run ends as Ok, with a related state
def RnPost(+sg: List<&2, RnPair>, +U: List<&2, Nat>, -Q: Cr.Cir.State -> Type, s1: Cr.Cir.State) -> Type:
  &s2:Cr.Cir.State -> StR(sg, U, s1, s2) & Q(s2)

def vm.ok_of_outr(+sg: List<&2, RnPair>, +U: List<&2, Nat>, o1: Cr.Cir.Out, o2: Cr.Cir.Out, +lim: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type, hr: OutR(sg, U, o1, o2), ho: Lg.Ok(o2, lim, b, Q, H2)) ->
  Lg.Ok(o1, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No):
  match o1 o2:
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.next{s2}:
      (s2, (hr, ho))
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.next{s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.next{s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.next{s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.next{s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.next{s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.next{s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), ho)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.br{d1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.br{d1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.next{s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.halt{h1, s1} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.halt{h1, s1}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.next{s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.out_of_memory{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.out_of_memory{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.out_of_memory{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.out_of_memory{}:
      ho
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.out_of_memory{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.out_of_memory{} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.out_of_memory{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.next{s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), ho)
    case Cr.Cir.Out.trap{} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.trap{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.next{s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.br{d2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.halt{h2, s2}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.out_of_memory{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.trap{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), hr)
    case Cr.Cir.Out.not_done{} Cr.Cir.Out.not_done{}:
      Empty.absurd(Lg.Ok(Cr.Cir.Out.not_done{}, lim, b, s1 => RnPost(sg, U, Q, s1), Lg.No), ho)

def vm.lim_wr(+crg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.Lim(WR(crg, st)) == Lg.Lim(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.strip_wr(+crg: List<&2, U32>, st: Cr.Cir.State) -> {StripState(WR(crg, st)) == StripStateRegs(crg, st) : Cr.Cir.State}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the frame of a VM run from WR(crg, st), on its next state s2
def VmFrame(+crg: List<&2, U32>, +st: Cr.Cir.State, s: Cr.Cir.Stmt, s2: Cr.Cir.State) -> Type:
  {Lg.St.kept(WR(crg, st), s2, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(s2) == Lg.St.fixed(WR(crg, st)) : Lg.St.Fixed}

def vm.cg_lift.fin(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat, -Q: Cr.Cir.State -> Type, -H2: U32 -> Cr.Cir.State -> Type,
  +hu: {UsesS(s, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(st), crg) == True{} : Bool},
  t2: Lg.Tot.go(funcs, False{}, RnS(sg, s), WR(crg, st), b, Q, H2)) ->
  Lg.Tot.go(funcs, True{}, s, st, b, s1 => RnPost(sg, U, Q, s1), Lg.No):
  match t2:
    case (+f, ho):
      ho1 : Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st)), Lg.Lim(st), b, Q, H2) =
        %vm.lim_wr(crg, st) :
          Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st)), _, b, Q, H2)
        ho
      (f, vm.ok_of_outr(sg, U, Cr.Cir.exec.go(f, funcs, True{}, s, st), Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st)),
        Lg.Lim(st), b, Q, H2, vm.rr_exec(f, s, funcs, True{}, False{}, sg, U, st, crg, hu, hinj, hag), ho1))

# the lift of a VM fact to a function's run: s runs in a function (in_func) from
# st; RnS(sg, s) runs in the VM from the stripped state with the registers crg,
# that agree with those of st on U, to P; its strip commutes (hcomm) and keeps
# Qm (hinv): then s ends at a state s1 whose VM twin s2 (s1 with other
# registers) has P stripped, Qm and the frame
def vm.cg_lift(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat, -P: Cr.Cir.State -> Type, -Qm: Cr.Cir.State -> Type,
  +hu: {UsesS(s, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(st), crg) == True{} : Bool},
  ht: Lg.Tot.go(funcs, False{}, RnS(sg, s), StripStateRegs(crg, st), b, P, Lg.No),
  hcomm: @+f:Nat -> {StripOut(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st))) ==
    Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), StripState(WR(crg, st))) : Cr.Cir.Out},
  hinv: @+f:Nat -> OutNext(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st)), Qm)) ->
  Lg.Tot.go(funcs, True{}, s, st, b,
    s1 => RnPost(sg, U, s2 => (P(StripState(s2)) & Qm(s2)) & VmFrame(crg, st, RnS(sg, s), s2), s1), Lg.No):
  ht1 : Lg.Tot.go(funcs, False{}, RnS(sg, s), StripState(WR(crg, st)), b, P, Lg.No) =
    %Equal.sym(Cr.Cir.State, StripState(WR(crg, st)), StripStateRegs(crg, st), vm.strip_wr(crg, st)) :
      Lg.Tot.go(funcs, False{}, RnS(sg, s), _, b, P, Lg.No)
    ht
  vm.cg_lift.fin(funcs, s, sg, U, st, crg, b, s2 => (P(StripState(s2)) & Qm(s2)) & VmFrame(crg, st, RnS(sg, s), s2),
    k => s2 => Lg.No(k, StripState(s2)), hu, hinj, hag,
    Lg.tot.frame.go(funcs, False{}, RnS(sg, s), WR(crg, st), b, s2 => P(StripState(s2)) & Qm(s2),
      k => s2 => Lg.No(k, StripState(s2)),
      vm.tot_lift_strip(funcs, False{}, RnS(sg, s), WR(crg, st), b, P, Qm, Lg.No, ht1, hcomm, hinv)))

def vm.cg_lift_n(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +sg: List<&2, RnPair>, +U: List<&2, Nat>,
  +st: Cr.Cir.State, +crg: List<&2, U32>, +b: Nat, -P: Cr.Cir.State -> Type, -Qm: Cr.Cir.State -> Type,
  +hu: {UsesS(s, U) == True{} : Bool},
  +hinj: {InjB(sg, U, U) == True{} : Bool},
  +hag: {AgB(sg, U, Lg.St.regs(st), crg) == True{} : Bool},
  hp: @+z:Cr.Cir.State -> P(z) -> P(StripState(z)),
  ht: Lg.Tot.go(funcs, False{}, RnS(sg, s), StripStateRegs(crg, st), b, P, Lg.No),
  hcomm: @+f:Nat -> {StripOut(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st))) ==
    StripOut(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), StripState(WR(crg, st)))) : Cr.Cir.Out},
  hinv: @+f:Nat -> OutNext(Cr.Cir.exec.go(f, funcs, False{}, RnS(sg, s), WR(crg, st)), Qm)) ->
  Lg.Tot.go(funcs, True{}, s, st, b,
    s1 => RnPost(sg, U, s2 => (P(StripState(s2)) & Qm(s2)) & VmFrame(crg, st, RnS(sg, s), s2), s1), Lg.No):
  ht1 : Lg.Tot.go(funcs, False{}, RnS(sg, s), StripState(WR(crg, st)), b, P, Lg.No) =
    %Equal.sym(Cr.Cir.State, StripState(WR(crg, st)), StripStateRegs(crg, st), vm.strip_wr(crg, st)) :
      Lg.Tot.go(funcs, False{}, RnS(sg, s), _, b, P, Lg.No)
    ht
  vm.cg_lift.fin(funcs, s, sg, U, st, crg, b, s2 => (P(StripState(s2)) & Qm(s2)) & VmFrame(crg, st, RnS(sg, s), s2),
    k => s2 => Lg.No(k, StripState(s2)), hu, hinj, hag,
    Lg.tot.frame.go(funcs, False{}, RnS(sg, s), WR(crg, st), b, s2 => P(StripState(s2)) & Qm(s2),
      k => s2 => Lg.No(k, StripState(s2)),
      vm.tot_lift_strip_n(funcs, False{}, RnS(sg, s), WR(crg, st), b, P, Qm, hp, ht1, hcomm, hinv)))

# 4.2 Small facts for the lifts
# -----------------------------

def vm.rn1(+a: Nat, +b: Nat) -> {Rn([RnPair{a, b}], a) == b : Nat}:
  %Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.nat.is_eq_refl(a)) : {Bool.pick(Nat, _, b, a) == b : Nat}
  {==}

def vm.has1(+a: Nat) -> {K.Has([a], a) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.nat.is_eq_refl(a)) : {Bool.or(_, False{}) == True{} : Bool}
  {==}

def vm.beq_refl_eq(+a: Nat, +b: Nat) -> {BEq(Nat.is_eq(a, a), Nat.is_eq(b, b)) == True{} : Bool}:
  %Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.nat.is_eq_refl(a)) : {BEq(_, Nat.is_eq(b, b)) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.nat.is_eq_refl(b)) : {BEq(True{}, _) == True{} : Bool}
  {==}

def vm.injb1(+a: Nat, +b: Nat) -> {InjB([RnPair{a, b}], [a], [a]) == True{} : Bool}:
  vm.and_i(InjB1([RnPair{a, b}], a, [a]), True{},
    vm.and_i(BEq(Nat.is_eq(Rn([RnPair{a, b}], a), Rn([RnPair{a, b}], a)), Nat.is_eq(a, a)), True{},
      vm.beq_refl_eq(Rn([RnPair{a, b}], a), a), {==}),
    {==})

def vm.reg_regs(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.reg_ssr(+crg: List<&2, U32>, st: Cr.Cir.State, +r: Nat) ->
  {Lg.Reg(StripStateRegs(crg, st), r) == List.get(&2, U32, crg, r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.sp_ssr(+crg: List<&2, U32>, +st: Cr.Cir.State, +sp: U32,
  +h: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>}) ->
  {Lg.St.reg(StripStateRegs(crg, st), Mc.R.sp()) == sp : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Lg.Reg(StripStateRegs(crg, st), Mc.R.sp()), Some{sp},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(StripStateRegs(crg, st), Mc.R.sp()), List.get(&2, U32, crg, Mc.R.sp()), Some{sp},
      vm.reg_ssr(crg, st, Mc.R.sp()), h))

def vm.cells_wr(+rg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.cells(WR(rg, st)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.regs_wr(+rg: List<&2, U32>, st: Cr.Cir.State) -> {Lg.St.regs(WR(rg, st)) == rg : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.regs_kept_len(a: List<&2, U32>, b: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat,
  +h: {Lg.Regs.kept(a, b, ws, i) == True{} : Bool}) ->
  {List.length(&2, U32, a) == List.length(&2, U32, b) : Nat}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, U32, xr), List.length(&2, U32, yr),
        vm.regs_kept_len(xr, yr, ws, 1n+i, vm.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), h)))
    case Nil{} Con{y, yr}:
      K.bool.ff({List.length(&2, U32, Nil{}) == List.length(&2, U32, Con{y, yr}) : Nat}, h)
    case Con{x, xr} Nil{}:
      K.bool.ff({List.length(&2, U32, Con{x, xr}) == List.length(&2, U32, Nil{}) : Nat}, h)

def vm.regs_kept_nil_eq(a: List<&2, U32>, b: List<&2, U32>, +i: Nat,
  +h: {Lg.Regs.kept(a, b, [], i) == True{} : Bool}) -> {a == b : List<&2, U32>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xr} Con{+y, +yr}:
      +ex = vm.u32_eq_ok(x, y, vm.and_l(U32.is_eq(x, y), Lg.Regs.kept(xr, yr, [], 1n+i), h))
      +er = vm.regs_kept_nil_eq(xr, yr, 1n+i, vm.and_r(U32.is_eq(x, y), Lg.Regs.kept(xr, yr, [], 1n+i), h))
      %ex : {Con{x, xr} == Con{_, yr} : List<&2, U32>}
      %er : {Con{x, xr} == Con{x, _} : List<&2, U32>}
      {==}
    case Nil{} Con{y, yr}:
      K.bool.ff({Nil{} == Con{y, yr} : List<&2, U32>}, h)
    case Con{x, xr} Nil{}:
      K.bool.ff({Con{x, xr} == Nil{} : List<&2, U32>}, h)

def vm.ok_mono(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, h: Lg.Ok(o, lim, b, Q1, H), f: @+s:Cr.Cir.State -> Q1(s) -> Q2(s)) ->
  Lg.Ok(o, lim, b, Q2, H):
  match o:
    case Cr.Cir.Out.next{+s}:
      f(s, h)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

def vm.tot_mono(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q1: Cr.Cir.State -> Type, -Q2: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, s, st, b, Q1, H), f: @+s:Cr.Cir.State -> Q1(s) -> Q2(s)) ->
  Lg.Tot.go(funcs, in_func, s, st, b, Q2, H):
  match t:
    case (+g, h):
      (g, vm.ok_mono(Cr.Cir.exec.go(g, funcs, in_func, s, st), Lg.Lim(st), b, Q1, Q2, H, h, f))

# the post of a lift, back on the function's state s1: s2 is s1 with the VM
# registers crg (sp at R.sp); a VM post B of the stripped s2 that gives H turns
# into CgH of s1, B of s1 stripped with crg, and RefMetaOk of s1
def vm.cg_post0(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +crg: List<&2, U32>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +L: List<&2, U32>, +rs2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  -B: Cr.Cir.State -> Bool,
  +heq: {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State},
  +hreg: {Lg.St.regs(s2) == crg : List<&2, U32>},
  +rm2: RefMetaOk(x, meta, Lg.St.cells(s2)),
  +hnr1: {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  hH: @+z:Cr.Cir.State -> {B(z) == True{} : Bool} -> {Hp.H(x, z, L, rs2, fs, chs) == True{} : Bool},
  +pp: {B(StripState(s2)) == True{} : Bool}) ->
  {SS.CgH(x, meta, nregs, s1, L, rs2, sp, fs, chs) == True{} : Bool} &
    ({B(StripStateRegs(crg, s1)) == True{} : Bool} & RefMetaOk(x, meta, Lg.St.cells(s1))):
  +e1 : {StripState(s2) == StripStateRegs(crg, s1) : Cr.Cir.State} =
    Equal.trans(Cr.Cir.State, StripState(s2), StripState(WR(Lg.St.regs(s2), s1)), StripStateRegs(crg, s1),
      Equal.cong(Cr.Cir.State, Cr.Cir.State, z => StripState(z), s2, WR(Lg.St.regs(s2), s1), heq),
      Equal.trans(Cr.Cir.State, StripState(WR(Lg.St.regs(s2), s1)), StripStateRegs(Lg.St.regs(s2), s1), StripStateRegs(crg, s1),
        vm.strip_wr(Lg.St.regs(s2), s1),
        Equal.cong(List<&2, U32>, Cr.Cir.State, z => StripStateRegs(z, s1), Lg.St.regs(s2), crg, hreg)))
  +pp1 : {B(StripStateRegs(crg, s1)) == True{} : Bool} =
    %e1 : {B(_) == True{} : Bool}
    pp
  +ec : {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells} =
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(WR(Lg.St.regs(s2), s1)), Lg.St.cells(s1),
      Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), s2, WR(Lg.St.regs(s2), s1), heq),
      vm.cells_wr(Lg.St.regs(s2), s1))
  +rm1 : RefMetaOk(x, meta, Lg.St.cells(s1)) =
    %ec : RefMetaOk(x, meta, _)
    rm2
  (vm.cgh.from_hp_regs(x, meta, nregs, crg, s1, L, rs2, sp, fs, chs, rm1, hnr1, vm.sp_ssr(crg, s1, sp, hsp),
    hH(StripStateRegs(crg, s1), pp1)), (pp1, rm1))

# 4.3 M.inc
# ---------

def vm.and5_1(+a: Bool, +b: Bool, +c: Bool, +d: Bool, -e: Bool,
  +h: {a && b && c && d && e == True{} : Bool}) -> {a == True{} : Bool}:
  vm.and_l(a, b, vm.and_l(a && b, c, vm.and_l(a && b && c, d, vm.and_l(a && b && c && d, e, h))))

def vm.inc.rn(+r: Nat, +b: Nat) -> {RnS([RnPair{r, b}], Mc.M.inc(r)) == Mc.M.inc(b) : Cr.Cir.Stmt}:
  Equal.cong(Nat, Cr.Cir.Stmt, z => Mc.M.inc(z), Rn([RnPair{r, b}], r), b, vm.rn1(r, b))

def vm.inc.uses(+r: Nat) -> {UsesS(Mc.M.inc(r), [r]) == True{} : Bool}:
  %Equal.sym(Bool, K.Has([r], r), True{}, vm.has1(r)) :
    {Bool.and(Bool.and(Bool.and(_, True{}), Bool.and(Bool.and(Bool.and(Bool.and(_, True{}), True{}),
      Bool.and(_, Bool.and(_, True{}))), True{})), True{}) == True{} : Bool}
  {==}

# one register r of st, sent to the VM register b of crg, with the same value
def vm.ag1(+r: Nat, +b: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>, +v: U32,
  +hr: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>},
  +hb: {List.get(&2, U32, crg, b) == Some{v} : Maybe<&2, U32>}) ->
  {AgB([RnPair{r, b}], [r], Lg.St.regs(st), crg) == True{} : Bool}:
  +ea : {List.get(&2, U32, Lg.St.regs(st), r) == Some{v} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r), Some{v},
      Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), vm.reg_regs(st, r)), hr)
  +eb : {List.get(&2, U32, crg, Rn([RnPair{r, b}], r)) == Some{v} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, crg, Rn([RnPair{r, b}], r)), List.get(&2, U32, crg, b), Some{v},
      Equal.cong(Nat, Maybe<&2, U32>, z => List.get(&2, U32, crg, z), Rn([RnPair{r, b}], r), b, vm.rn1(r, b)), hb)
  +h1 : {MEq(List.get(&2, U32, Lg.St.regs(st), r), List.get(&2, U32, crg, Rn([RnPair{r, b}], r))) == True{} : Bool} =
    %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st), r), Some{v}, ea) :
      {MEq(_, List.get(&2, U32, crg, Rn([RnPair{r, b}], r))) == True{} : Bool}
    %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, crg, Rn([RnPair{r, b}], r)), Some{v}, eb) :
      {MEq(Some{v}, _) == True{} : Bool}
    vm.meq_refl(Some{v})
  vm.and_i(MEq(List.get(&2, U32, Lg.St.regs(st), r), List.get(&2, U32, crg, Rn([RnPair{r, b}], r))), True{}, h1, {==})

def vm.inc.cg.post2(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +d: Nat, +t: Bk.Term, +dst: Nat,
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +heq: {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State},
  +pp: {IncB(x, L, rs, fs, chs, c, d, t, StripStateRegs(crg, st), StripState(s2)) == True{} : Bool},
  +rm2: RefMetaOk(x, meta, Lg.St.cells(s2)),
  +hk: {Lg.St.kept(WR(crg, st), s2, Lg.Cir.writes(RnS([RnPair{dst, 0n}], Mc.M.inc(dst)))) == True{} : Bool},
  +hk1: {Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.inc(dst))) == True{} : Bool}) ->
  IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, s1):
      +ew : {Lg.St.regs(WR(crg, st)) == Lg.St.regs(s2) : List<&2, U32>} =
    vm.regs_kept_nil_eq(Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), 0n,
      vm.and_l(Lg.Regs.kept(Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), [], 0n),
        U32.is_le(Lg.St.next(WR(crg, st)), Lg.St.next(s2)), hk))
  +hreg : {Lg.St.regs(s2) == crg : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(WR(crg, st)), crg,
      Equal.sym(List<&2, U32>, Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), ew), vm.regs_wr(crg, st))
  +e1 : {Lg.St.regs(st) == Lg.St.regs(s1) : List<&2, U32>} =
    vm.regs_kept_nil_eq(Lg.St.regs(st), Lg.St.regs(s1), 0n,
      vm.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk1))
  +hnr1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
    %e1 : {Nat.is_le(nregs, List.length(&2, U32, _)) == True{} : Bool}
    hnr
  (vm.cg_post0(x, meta, nregs, crg, s1, s2, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, chs,
    z => IncB(x, L, rs, fs, chs, c, d, t, StripStateRegs(crg, st), z), heq, hreg, rm2, hnr1, hsp,
    z => hz => vm.and5_1(Hp.H(x, z, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs), R.Kept(StripStateRegs(crg, st), z, L, []),
      U32.is_eq(Lg.St.next(z), Lg.St.next(StripStateRegs(crg, st))), Nat.is_le(R.Stat(z), R.Stat(StripStateRegs(crg, st))),
      I.ImgOK.agree(x, Lg.St.cells(StripStateRegs(crg, st)), Lg.St.cells(z)), hz),
    pp),
   Equal.sym(List<&2, U32>, Lg.St.regs(st), Lg.St.regs(s1), e1))

def vm.inc.cg.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +c: U32, +d: Nat, +t: Bk.Term, +dst: Nat,
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +s1: Cr.Cir.State,
  h: RnPost([RnPair{dst, 0n}], [dst],
      s2 => ({IncB(x, L, rs, fs, chs, c, d, t, StripStateRegs(crg, st), StripState(s2)) == True{} : Bool} &
        RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS([RnPair{dst, 0n}], Mc.M.inc(dst)), s2), s1) &
    ({Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.inc(dst))) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed})) ->
  IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, s1):
  match h:
    case ((s2, ((heq, hag2), ((pp, rm2), (hk, hfx)))), (hk1, hfx1)):
      vm.inc.cg.post2(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, dst, hnr, hsp, s1, s2, heq, pp, rm2, hk, hk1)


# R.inc.spec in a function: M.inc(dst) runs at in_func with the function's
# registers; the VM registers crg (55 of them, sp at R.sp, c at 0) stand in for
# them in the VM law, stated on the stripped state
def vm.inc.cg(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +crg: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +dst: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +mp: MetaPrimOk(x, meta),
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool},
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +hc0: {List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>},
  +hr: {Lg.Reg(st, dst) == Some{c} : Maybe<&2, U32>},
  +hn: {Hp.V.Held(x, StripStateRegs(crg, st), L, c, d, t) &&
    Hp.V.rc(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c, d) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(StripStateRegs(crg, st))), Lg.St.cells(StripStateRegs(crg, st)), c),
      x, StripStateRegs(crg, st), L) == True{} : Bool},
  +hb: {Nat.is_le(List.length(&2, Hp.Rt, rs), 64n) == True{} : Bool},
  hlaw: VmIncLaw(funcs)) ->
  Lg.Tot.go(funcs, True{}, Mc.M.inc(dst), st, 0n, s1 => IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, s1), Lg.No):
  +sg : List<&2, RnPair> = [RnPair{dst, 0n}]
  +S : Cr.Cir.State = StripStateRegs(crg, st)
  +hrn = vm.inc.rn(dst, 0n)
  +hs = vm.cgh.to_hp_regs(x, meta, nregs, crg, st, L, rs, sp, fs, chs, mp, hlen, vm.sp_ssr(crg, st, sp, hsp), hcg)
  +hrv : {Lg.Reg(S, 0n) == Some{c} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S, 0n), List.get(&2, U32, crg, 0n), Some{c}, vm.reg_ssr(crg, st, 0n), hc0)
  ht0 = hlaw(x, S, L, rs, fs, chs, 0n, c, d, t, hs, hrv, hn, hb)
  ht : Lg.Tot.go(funcs, False{}, RnS(sg, Mc.M.inc(dst)), S, 0n,
      z => {IncB(x, L, rs, fs, chs, c, d, t, S, z) == True{} : Bool}, Lg.No) =
    %Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.inc(dst)), Mc.M.inc(0n), hrn) :
      Lg.Tot.go(funcs, False{}, _, S, 0n, z => {IncB(x, L, rs, fs, chs, c, d, t, S, z) == True{} : Bool}, Lg.No)
    ht0
  +rmw : RefMetaOk(x, meta, Lg.St.cells(WR(crg, st))) =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(WR(crg, st)), Lg.St.cells(st), vm.cells_wr(crg, st)) : RefMetaOk(x, meta, _)
    rm
  lift = vm.cg_lift(funcs, Mc.M.inc(dst), sg, [dst], st, crg, 0n,
    z => {IncB(x, L, rs, fs, chs, c, d, t, S, z) == True{} : Bool}, z => RefMetaOk(x, meta, Lg.St.cells(z)),
    vm.inc.uses(dst), vm.injb1(dst, 0n), vm.ag1(dst, 0n, st, crg, c, hr, hc0), ht,
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.inc(dst)), Mc.M.inc(0n), hrn) :
        {StripOut(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st))) == Cr.Cir.exec.go(f, funcs, False{}, _, StripState(WR(crg, st))) : Cr.Cir.Out}
      vm.exec_pure_safe(f, Mc.M.inc(0n), funcs, False{}, WR(crg, st), {==})),
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.inc(dst)), Mc.M.inc(0n), hrn) :
        OutNext(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st)), z => RefMetaOk(x, meta, Lg.St.cells(z)))
      vm.out_inv_to_next(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.inc(0n), WR(crg, st)), z => RefMetaOk(x, meta, Lg.St.cells(z)),
        vm.exec_noalloc_ref_meta(f, Mc.M.inc(0n), funcs, False{}, WR(crg, st), x, meta, {==}, rmw))))
  vm.tot_mono(funcs, True{}, Mc.M.inc(dst), st, 0n,
    s1 => RnPost(sg, [dst], s2 => ({IncB(x, L, rs, fs, chs, c, d, t, S, StripState(s2)) == True{} : Bool} & RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS(sg, Mc.M.inc(dst)), s2), s1) & ({Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.inc(dst))) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed}),
    s1 => IncPost(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, s1), Lg.No,
    Lg.tot.frame.go(funcs, True{}, Mc.M.inc(dst), st, 0n,
      s1 => RnPost(sg, [dst], s2 => ({IncB(x, L, rs, fs, chs, c, d, t, S, StripState(s2)) == True{} : Bool} & RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS(sg, Mc.M.inc(dst)), s2), s1), Lg.No, lift),
    s1 => h => vm.inc.cg.post(x, meta, nregs, st, crg, L, rs, sp, fs, chs, c, d, t, dst, hnr, hsp, s1, h))

def vm.inc.cg_ok(+funcs: List<&2, Cr.Cir.Func>, hlaw: VmIncLaw(funcs)) -> CgIncOk(funcs):
  x => meta => nregs => st => crg => L => rs => sp => fs => chs => dst => c => d => t =>
  mp => rm => hnr => hcg => hlen => hsp => hc0 => hr => hn => hb =>
  vm.inc.cg(funcs, x, meta, nregs, st, crg, L, rs, sp, fs, chs, dst, c, d, t, mp, rm, hnr, hcg, hlen, hsp, hc0, hr, hn, hb, hlaw)

# 4.4 M.release
# -------------

def vm.twin_strip(+crg: List<&2, U32>, +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +heq: {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State},
  +hreg: {Lg.St.regs(s2) == crg : List<&2, U32>}) ->
  {StripState(s2) == StripStateRegs(crg, s1) : Cr.Cir.State}:
  Equal.trans(Cr.Cir.State, StripState(s2), StripState(WR(Lg.St.regs(s2), s1)), StripStateRegs(crg, s1),
    Equal.cong(Cr.Cir.State, Cr.Cir.State, z => StripState(z), s2, WR(Lg.St.regs(s2), s1), heq),
    Equal.trans(Cr.Cir.State, StripState(WR(Lg.St.regs(s2), s1)), StripStateRegs(Lg.St.regs(s2), s1), StripStateRegs(crg, s1),
      vm.strip_wr(Lg.St.regs(s2), s1),
      Equal.cong(List<&2, U32>, Cr.Cir.State, z => StripStateRegs(z, s1), Lg.St.regs(s2), crg, hreg)))

def vm.twin_cells(+s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +heq: {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State}) -> {Lg.St.cells(s2) == Lg.St.cells(s1) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(s2), Lg.St.cells(WR(Lg.St.regs(s2), s1)), Lg.St.cells(s1),
    Equal.cong(Cr.Cir.State, Cr.Cir.Cells, z => Lg.St.cells(z), s2, WR(Lg.St.regs(s2), s1), heq),
    vm.cells_wr(Lg.St.regs(s2), s1))

# a VM run that writes no register keeps crg
def vm.twin_regs(+crg: List<&2, U32>, +st: Cr.Cir.State, +s2: Cr.Cir.State,
  +hk: {Lg.St.kept(WR(crg, st), s2, []) == True{} : Bool}) -> {Lg.St.regs(s2) == crg : List<&2, U32>}:
  +ew = vm.regs_kept_nil_eq(Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), 0n,
    vm.and_l(Lg.Regs.kept(Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), [], 0n),
      U32.is_le(Lg.St.next(WR(crg, st)), Lg.St.next(s2)), hk))
  Equal.trans(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(WR(crg, st)), crg,
    Equal.sym(List<&2, U32>, Lg.St.regs(WR(crg, st)), Lg.St.regs(s2), ew), vm.regs_wr(crg, st))

# a function run that writes no register keeps the registers
def vm.fn_regs(+st: Cr.Cir.State, +s1: Cr.Cir.State,
  +hk: {Lg.St.kept(st, s1, []) == True{} : Bool}) -> {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}:
  Equal.sym(List<&2, U32>, Lg.St.regs(st), Lg.St.regs(s1),
    vm.regs_kept_nil_eq(Lg.St.regs(st), Lg.St.regs(s1), 0n,
      vm.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk)))

def vm.release.rn(+r: Nat, +b: Nat) -> {RnS([RnPair{r, b}], Mc.M.release(r)) == Mc.M.release(b) : Cr.Cir.Stmt}:
  Equal.cong(Nat, Cr.Cir.Stmt, z => Mc.M.release(z), Rn([RnPair{r, b}], r), b, vm.rn1(r, b))

def vm.some_inj(+a: U32, +b: U32, +e: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), Some{a}, Some{b}, e)

def vm.release.comm(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +crg: List<&2, U32>, st: Cr.Cir.State, +c: U32,
  +hc0: {List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>},
  +hn: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.ref()) == False{} : Bool}) ->
  {StripOut(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.release(0n), WR(crg, st))) ==
    StripOut(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.release(0n), StripState(WR(crg, st)))) : Cr.Cir.Out}:
  match f st:
    case 0n Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, crg, 0n), Some{c}, hc0) :
        {StripOut(Cr.Cir.exec.release(_, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})) ==
          StripOut(Cr.Cir.exec.release(_, StripState(Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}))) : Cr.Cir.Out}
      vm.strip_exec_release(Some{c}, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})
    case 1n+g Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, crg, 0n), Some{c}, hc0) :
        {StripOut(Cr.Cir.exec.release(_, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})) ==
          StripOut(Cr.Cir.exec.release(_, StripState(Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}))) : Cr.Cir.Out}
      vm.strip_exec_release(Some{c}, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on})

def vm.release.inv_if(ok: Bool, +x: Hp.Cx, +meta: Mc.Img.Trie, +c: U32, st: Cr.Cir.State,
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool},
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)), hput: ImgPutLaw()) ->
  OutNext(Cr.Cir.exec.release.if(ok, c, st), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match ok st:
    case True{} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      +c2 = Cr.Cir.Cell.set(1n, Cr.Cir.Cell.set(0n, Cr.Cir.Cells.get(cl, c), 46), fr)
      vm.ref_meta.agree(x, meta, cl, Cr.Cir.Cells.set(cl, c, c2), rm, hput(x, cl, c, c2, him))
    case False{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

def vm.release.inv(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +crg: List<&2, U32>,
  st: Cr.Cir.State, +c: U32,
  +hc0: {List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>},
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool},
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)), hput: ImgPutLaw()) ->
  OutNext(Cr.Cir.exec.go(f, funcs, False{}, Mc.M.release(0n), WR(crg, st)), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match f st:
    case 0n Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, crg, 0n), Some{c}, hc0) :
        OutNext(Cr.Cir.exec.release(_, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z)))
      vm.release.inv_if(Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, im, fi, nx), x, meta, c,
        Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, him, rm, hput)
    case 1n+g Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, crg, 0n), Some{c}, hc0) :
        OutNext(Cr.Cir.exec.release(_, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z)))
      vm.release.inv_if(Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, im, fi, nx), x, meta, c,
        Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, him, rm, hput)

def vm.release.cg.post2(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +crg: List<&2, U32>, +c: U32, +dst: Nat,
  +s1: Cr.Cir.State, +s2: Cr.Cir.State,
  +heq: {s2 == WR(Lg.St.regs(s2), s1) : Cr.Cir.State},
  +pp: {StripState(StripState(s2)) == StripState(R.Release.st(StripStateRegs(crg, st), c)) : Cr.Cir.State},
  +rm2: RefMetaOk(x, meta, Lg.St.cells(s2)),
  +hk: {Lg.St.kept(WR(crg, st), s2, Lg.Cir.writes(RnS([RnPair{dst, 0n}], Mc.M.release(dst)))) == True{} : Bool},
  +hk1: {Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.release(dst))) == True{} : Bool}) ->
  ReleasePost(x, meta, st, crg, c, s1):
  +hreg = vm.twin_regs(crg, st, s2, hk)
  +e1 = vm.twin_strip(crg, s1, s2, heq, hreg)
  +e1s = Equal.cong(Cr.Cir.State, Cr.Cir.State, z => StripState(z), StripState(s2), StripStateRegs(crg, s1), e1)
  +idemA = vm.strip_state_regs_idemp(crg, s1)
  +step1 : {StripStateRegs(crg, s1) == StripState(s2) : Cr.Cir.State} =
    Equal.trans(Cr.Cir.State, StripStateRegs(crg, s1), StripState(StripState(s2)), StripState(s2),
      Equal.trans(Cr.Cir.State, StripStateRegs(crg, s1), StripState(StripStateRegs(crg, s1)), StripState(StripState(s2)),
        Equal.sym(Cr.Cir.State, StripState(StripStateRegs(crg, s1)), StripStateRegs(crg, s1), idemA),
        Equal.sym(Cr.Cir.State, StripState(StripState(s2)), StripState(StripStateRegs(crg, s1)), e1s)),
      vm.strip_cell_idemp_state(s2))
  +pp1 : {StripState(s2) == StripState(R.Release.st(StripStateRegs(crg, st), c)) : Cr.Cir.State} =
    Equal.trans(Cr.Cir.State, StripState(s2), StripState(StripState(s2)), StripState(R.Release.st(StripStateRegs(crg, st), c)),
      Equal.sym(Cr.Cir.State, StripState(StripState(s2)), StripState(s2), vm.strip_cell_idemp_state(s2)), pp)
  +rm1 : RefMetaOk(x, meta, Lg.St.cells(s1)) =
    %vm.twin_cells(s1, s2, heq) : RefMetaOk(x, meta, _)
    rm2
  ((Equal.trans(Cr.Cir.State, StripStateRegs(crg, s1), StripState(s2), StripState(R.Release.st(StripStateRegs(crg, st), c)),
      step1, pp1), rm1),
    vm.fn_regs(st, s1, hk1))

def vm.release.cg.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State, +crg: List<&2, U32>, +c: U32, +dst: Nat,
  +s1: Cr.Cir.State,
  h: RnPost([RnPair{dst, 0n}], [dst],
      s2 => ({StripState(StripState(s2)) == StripState(R.Release.st(StripStateRegs(crg, st), c)) : Cr.Cir.State} &
        RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS([RnPair{dst, 0n}], Mc.M.release(dst)), s2), s1) &
    ({Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.release(dst))) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed})) ->
  ReleasePost(x, meta, st, crg, c, s1):
  match h:
    case ((s2, ((heq, hag2), ((pp, rm2), (hk, hfx)))), (hk1, hfx1)):
      vm.release.cg.post2(x, meta, st, crg, c, dst, s1, s2, heq, pp, rm2, hk, hk1)

def vm.release.hc_wr(+crg: List<&2, U32>, st: Cr.Cir.State, +c: U32,
  +hc: {Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(StripState(WR(crg, st))), Lg.St.first(StripState(WR(crg, st))),
    Lg.St.next(StripState(WR(crg, st)))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      hc
def vm.release.cg(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +st: Cr.Cir.State,
  +crg: List<&2, U32>, +dst: Nat, +c: U32,
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hc0: {List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>},
  +hr: {Lg.Reg(st, dst) == Some{c} : Maybe<&2, U32>},
  +hc: {Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)) == True{} : Bool},
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool},
  +hn: {U32.is_eq(Hp.Tg(Lg.St.cells(st), c), Mc.T.ref()) == False{} : Bool},
  hlaw: VmReleaseLaw(funcs), hput: ImgPutLaw()) ->
  Lg.Tot.go(funcs, True{}, Mc.M.release(dst), st, 0n, s1 => ReleasePost(x, meta, st, crg, c, s1), Lg.No):
  +sg : List<&2, RnPair> = [RnPair{dst, 0n}]
  +S : Cr.Cir.State = StripStateRegs(crg, st)
  +hrn = vm.release.rn(dst, 0n)
  +hrv : {Lg.Reg(S, 0n) == Some{c} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Lg.Reg(S, 0n), List.get(&2, U32, crg, 0n), Some{c}, vm.reg_ssr(crg, st, 0n), hc0)
  +hcs : {Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(S), Lg.St.first(S), Lg.St.next(S)) == True{} : Bool} =
    %vm.strip_wr(crg, st) :
      {Bool.not(U32.is_zero(c)) && Cr.Cir.is_cell(c, Lg.St.image(_), Lg.St.first(_), Lg.St.next(_)) == True{} : Bool}
    vm.release.hc_wr(crg, st, c, hc)
  ht0 = hlaw(S, 0n, c, hrv, hcs)
  htE : Lg.Tot.go(funcs, False{}, RnS(sg, Mc.M.release(dst)), S, 0n, z => {z == R.Release.st(S, c) : Cr.Cir.State}, Lg.No) =
    %Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.release(dst)), Mc.M.release(0n), hrn) :
      Lg.Tot.go(funcs, False{}, _, S, 0n, z => {z == R.Release.st(S, c) : Cr.Cir.State}, Lg.No)
    ht0
  hp : @+z:Cr.Cir.State -> {StripState(z) == StripState(R.Release.st(S, c)) : Cr.Cir.State} ->
    {StripState(StripState(z)) == StripState(R.Release.st(S, c)) : Cr.Cir.State} =
    z => hz => Equal.trans(Cr.Cir.State, StripState(StripState(z)), StripState(z), StripState(R.Release.st(S, c)),
      vm.strip_cell_idemp_state(z), hz)
  ht : Lg.Tot.go(funcs, False{}, RnS(sg, Mc.M.release(dst)), S, 0n,
    z => {StripState(z) == StripState(R.Release.st(S, c)) : Cr.Cir.State}, Lg.No) =
    vm.tot_mono(funcs, False{}, RnS(sg, Mc.M.release(dst)), S, 0n,
      z => {z == R.Release.st(S, c) : Cr.Cir.State},
      z => {StripState(z) == StripState(R.Release.st(S, c)) : Cr.Cir.State}, Lg.No, htE,
      z => hz => Equal.cong(Cr.Cir.State, Cr.Cir.State, StripState, z, R.Release.st(S, c), hz))
  +rmw : RefMetaOk(x, meta, Lg.St.cells(WR(crg, st))) =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(WR(crg, st)), Lg.St.cells(st), vm.cells_wr(crg, st)) : RefMetaOk(x, meta, _)
    rm
  +hnw : {U32.is_eq(Hp.Tg(Lg.St.cells(WR(crg, st)), c), Mc.T.ref()) == False{} : Bool} =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(WR(crg, st)), Lg.St.cells(st), vm.cells_wr(crg, st)) :
      {U32.is_eq(Hp.Tg(_, c), Mc.T.ref()) == False{} : Bool}
    hn
  lift = vm.cg_lift_n(funcs, Mc.M.release(dst), sg, [dst], st, crg, 0n,
    z => {StripState(z) == StripState(R.Release.st(S, c)) : Cr.Cir.State}, z => RefMetaOk(x, meta, Lg.St.cells(z)),
    vm.has1(dst), vm.injb1(dst, 0n), vm.ag1(dst, 0n, st, crg, c, hr, hc0), hp, ht,
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.release(dst)), Mc.M.release(0n), hrn) :
        {StripOut(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st))) == StripOut(Cr.Cir.exec.go(f, funcs, False{}, _, StripState(WR(crg, st)))) : Cr.Cir.Out}
      vm.release.comm(f, funcs, crg, st, c, hc0, hn)),
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, Mc.M.release(dst)), Mc.M.release(0n), hrn) :
        OutNext(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st)), z => RefMetaOk(x, meta, Lg.St.cells(z)))
      vm.release.inv(f, funcs, x, meta, crg, st, c, hc0, him, rm, hput)))
  vm.tot_mono(funcs, True{}, Mc.M.release(dst), st, 0n,
    s1 => RnPost(sg, [dst], s2 => ({StripState(StripState(s2)) == StripState(R.Release.st(S, c)) : Cr.Cir.State} & RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS(sg, Mc.M.release(dst)), s2), s1) & ({Lg.St.kept(st, s1, Lg.Cir.writes(Mc.M.release(dst))) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed}),
    s1 => ReleasePost(x, meta, st, crg, c, s1), Lg.No,
    Lg.tot.frame.go(funcs, True{}, Mc.M.release(dst), st, 0n, s1 => RnPost(sg, [dst], s2 => ({StripState(StripState(s2)) == StripState(R.Release.st(S, c)) : Cr.Cir.State} & RefMetaOk(x, meta, Lg.St.cells(s2))) & VmFrame(crg, st, RnS(sg, Mc.M.release(dst)), s2), s1), Lg.No, lift),
    s1 => h => vm.release.cg.post(x, meta, st, crg, c, dst, s1, h))

def vm.release.cg_ok(+funcs: List<&2, Cr.Cir.Func>, hlaw: VmReleaseLaw(funcs), hput: ImgPutLaw()) -> CgReleaseOk(funcs):
  x => meta => st => crg => dst => c => rm => hc0 => hr => hc => him => hn =>
  vm.release.cg(funcs, x, meta, st, crg, dst, c, rm, hc0, hr, hc, him, hn, hlaw, hput)

# 4.5 M.make
# ----------

def vm.or_f(a: Bool, +h: {Bool.or(a, False{}) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def vm.make_inv_put(+r: Nat, +i: U32, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(), +him: {U32.is_lt(Hp.Cx.im(x), i) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.set(r, Some{i}, Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, cell), fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  +st2 : Cr.Cir.State = Cr.Cir.State{rg, Cr.Cir.Cells.set(cl, i, cell), fr, nx, fi, im, pg, lm, in0, ou, on}
  vm.out_inv_to_next(Cr.Cir.exec.set(r, Some{i}, st2), z => RefMetaOk(x, meta, Lg.St.cells(z)),
    vm.out_inv_set(r, Some{i}, st2, x, meta,
      vm.ref_meta.agree(x, meta, cl, Cr.Cir.Cells.set(cl, i, cell), rm, hput(x, cl, i, cell, him))))

def vm.make_inv_bump_of(pages: Maybe<&2, U32>, +r: Nat, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(),
  +him: {U32.is_lt(Hp.Cx.im(x), nx) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.bump.of(r, cell, nx, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, pages), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match pages:
    case Some{+p}:
      vm.make_inv_put(r, nx, cell, rg, cl, 0, U32.inc(nx), fi, im, p, lm, in0, ou, on, x, meta, rm, hput, him)
    case None{}:
      Unit{}

def vm.make_inv_bump_if(fits: Bool, +r: Nat, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(),
  +him: {U32.is_lt(Hp.Cx.im(x), nx) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.bump.if(fits, r, cell, nx, pg, lm, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match fits:
    case True{}:
      vm.make_inv_bump_of(Cr.Cir.room(U32.add(Cr.Cir.at(nx), 15), pg, lm), r, cell, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, x, meta, rm, hput, him)
    case False{}:
      Unit{}

def vm.make_inv_bump(ok: Bool, +r: Nat, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(),
  +him: {U32.is_lt(Hp.Cx.im(x), nx) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.bump(ok, r, cell, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match ok:
    case True{}:
      vm.make_inv_bump_if(U32.is_lt(nx, 268435456), r, cell, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, x, meta, rm, hput, him)
    case False{}:
      Unit{}

def vm.make_inv_pop(ok: Bool, +r: Nat, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(),
  +him: {U32.is_lt(Hp.Cx.im(x), fr) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.pop.if(ok, r, Some{cell}, fr, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match ok:
    case True{}:
      vm.make_inv_put(r, fr, cell, rg, cl, Cr.Cir.Cell.get(1n, Cr.Cir.Cells.get(cl, fr)), nx, fi, im, pg, lm, in0, ou, on,
        x, meta, rm, hput, him)
    case False{}:
      Unit{}

def vm.make_inv_take(z: Bool, +r: Nat, +cell: Cr.Cir.Cell, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, cl), hput: ImgPutLaw(),
  +hz: {U32.is_zero(fr) == z : Bool},
  +himn: {U32.is_lt(Hp.Cx.im(x), nx) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), fr) || U32.is_zero(fr) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.take(z, r, cell, Some{cell}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match z:
    case True{}:
      vm.make_inv_bump(U32.is_zero(on) && Bool.not(U32.is_zero(nx)), r, cell, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, x, meta, rm, hput, himn)
    case False{}:
      +h2 : {U32.is_lt(Hp.Cx.im(x), fr) || False{} == True{} : Bool} =
        %hz : {U32.is_lt(Hp.Cx.im(x), fr) || _ == True{} : Bool}
        himf
      vm.make_inv_pop(Cr.Cir.is_cell(fr, im, fi, nx), r, cell, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, x, meta, rm, hput,
        vm.or_f(U32.is_lt(Hp.Cx.im(x), fr), h2))

def vm.make_inv_exec(+r: Nat, m0: Maybe<&2, U32>, m1: Maybe<&2, U32>, m2: Maybe<&2, U32>, m3: Maybe<&2, U32>,
  st: Cr.Cir.State, +x: Hp.Cx, +meta: Mc.Img.Trie, +rm: RefMetaOk(x, meta, Lg.St.cells(st)), hput: ImgPutLaw(),
  +himn: {U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) == True{} : Bool},
  +himf: {U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.make(r, m0, m1, m2, m3, st), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match m0 m1 m2 m3 st:
    case Some{+v0} Some{+v1} Some{+v2} Some{+v3} Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.make_inv_take(U32.is_zero(fr), r, Cr.Cir.Cell{v0, v1, v2, v3}, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, x, meta, rm, hput, {==}, himn, himf)
    case None{} _ _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} None{} _ _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} Some{_} None{} _ Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}
    case Some{_} Some{_} Some{_} None{} Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      Unit{}

# the room facts that make needs: the image is below next, and below the free
# list's head when there is one

def vm.cmp_of_lt(c: Cmp, +x: Nat, +y: Nat, hr: N.Rel(c, x, y), hl: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, hr), hl)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, hr, N.weaken(x, y, hl))))

def vm.u32_lt_le(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  +l1 = vm.u32_le_to_nat(U32.inc(a), b, vm.u32_inc_le_lt(a, b, h1))
  +l2 = vm.u32_le_to_nat(b, c, h2)
  +l3 : {Nat.is_le(1n+U32.to_nat(a), U32.to_nat(c)) == True{} : Bool} =
    %vm.u32_inc_nat_lt(a, b, h1) : {Nat.is_le(_, U32.to_nat(c)) == True{} : Bool}
    vm.nat_le_trans(U32.to_nat(U32.inc(a)), U32.to_nat(b), U32.to_nat(c), l1, l2)
  vm.cmp_of_lt(U32.cmp(a, c), U32.to_nat(a), U32.to_nat(c), N.U32.rel(a, c), N.toLe(1n+U32.to_nat(a), U32.to_nat(c), l3))

def vm.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +p1 = Hp.Room(x, st, L)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = Hp.Rts(rs, x, st)
  +p5 = Hp.Frs(fs, x, st)
  +p6 = Hp.Chs(chs, x, st)
  +p7 = Hp.Cov(x, st, L, rs, fs, chs)
  vm.and_l(p1, p2, vm.and_l(p1 && p2, p3, vm.and_l(p1 && p2 && p3, p4, vm.and_l(p1 && p2 && p3 && p4, p5,
    vm.and_l(p1 && p2 && p3 && p4 && p5, p6, vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h))))))

def vm.free_cons_mem(r: Maybe<&2, List<&2, U32>>, +f: U32, +F: List<&2, U32>,
  +h: {Hp.V.cons(f, r) == Some{F} : Maybe<&2, List<&2, U32>>}) -> {K.Mem(F, f) == True{} : Bool}:
  match r:
    case Some{+l}:
      +e : {Con{f, l} == F : List<&2, U32>} =
        Equal.cong(Maybe<&2, List<&2, U32>>, List<&2, U32>, mb => Maybe.default(&2, List<&2, U32>, mb, []), Some{Con{f, l}}, Some{F}, h)
      %e : {K.Mem(_, f) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(f, f), True{}, vm.u32_eq_refl(f)) : {Bool.or(_, K.Mem(l, f)) == True{} : Bool}
      {==}
    case None{}:
      K.bool.ff({K.Mem(F, f) == True{} : Bool},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, mb => Maybe.is_some(&2, List<&2, U32>, mb), None{}, Some{F}, h))

def vm.free_step_mem(b: Bool, +f: U32, r: Maybe<&2, List<&2, U32>>, +F: List<&2, U32>,
  +h: {Hp.V.free.step(False{}, b, f, r) == Some{F} : Maybe<&2, List<&2, U32>>}) -> {K.Mem(F, f) == True{} : Bool}:
  match b:
    case True{}:
      vm.free_cons_mem(r, f, F, h)
    case False{}:
      K.bool.ff({K.Mem(F, f) == True{} : Bool},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, mb => Maybe.is_some(&2, List<&2, U32>, mb), None{}, Some{F}, h))

def vm.free_head_mem(n: Nat, +m: Cr.Cir.Cells, +f: U32, +F: List<&2, U32>,
  +hz: {U32.is_zero(f) == False{} : Bool},
  +hf: {Hp.Free.list(n, m, f) == Some{F} : Maybe<&2, List<&2, U32>>}) -> {K.Mem(F, f) == True{} : Bool}:
  match n:
    case 0n:
      +h0 : {Bool.pick(Maybe<&2, List<&2, U32>>, False{}, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>} =
        %hz :
          {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}
        hf
      K.bool.ff({K.Mem(F, f) == True{} : Bool},
        Equal.cong(Maybe<&2, List<&2, U32>>, Bool, mb => Maybe.is_some(&2, List<&2, U32>, mb), None{}, Some{F}, h0))
    case 1n+k:
      +h1 : {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>} =
        %hz :
          {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f))) == Some{F} : Maybe<&2, List<&2, U32>>}
        hf
      vm.free_step_mem(U32.is_eq(Hp.Tg(m, f), Mc.K.free()), f, Hp.Free.list(k, m, Hp.Fd(1n, m, f)), F, h1)

def vm.all_own_mem(xs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +q: U32,
  +ho: {Hp.V.all.own(xs, x, st) == True{} : Bool}, +hm: {K.Mem(xs, q) == True{} : Bool}) ->
  {Hp.V.own(x, st, q) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, q) == True{} : Bool}, hm)
    case Con{+a, +rest}:
      +ha = vm.and_l(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      +hr = vm.and_r(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st), ho)
      K.bool.case(U32.is_eq(a, q), {Hp.V.own(x, st, q) == True{} : Bool},
        he => (%vm.u32_eq_ok(a, q, he) : {Hp.V.own(x, st, _) == True{} : Bool}; ha),
        hne =>
          +hm2 : {Bool.or(False{}, K.Mem(rest, q)) == True{} : Bool} =
            %hne : {Bool.or(_, K.Mem(rest, q)) == True{} : Bool}
            hm
          vm.all_own_mem(rest, x, st, q, hr, hm2))

def vm.all_own_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(ys, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+a, +rest}:
      vm.all_own_app_r(rest, ys, x, st, vm.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h))

def vm.part_free.go(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +er: {Hp.V.free(st) == r : Maybe<&2, List<&2, U32>>},
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = vm.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      +hown = vm.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12)
      K.bool.case(U32.is_zero(Lg.St.free(st)),
        {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool},
        hz => K.bool.or_r(U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)), U32.is_zero(Lg.St.free(st)), hz),
        hnz =>
          +hm = vm.free_head_mem(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.free(st), F, hnz, er)
          +ho = vm.all_own_mem(F, x, st, Lg.St.free(st), vm.all_own_app_r(L, F, x, st, hown), hm)
          K.bool.or_l(U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)), U32.is_zero(Lg.St.free(st)),
            vm.and_l(U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)), U32.is_lt(Lg.St.free(st), Lg.St.next(st)), ho)))

def vm.fix_im_fi(+x: Hp.Cx, +st: Cr.Cir.State, +h: {Hp.Fix(x, st) == True{} : Bool}, -G: Type,
  k: @+himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} -> @+hfinx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool} -> G) -> G:
  +c1 = Hp.ImgOK(x, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs())
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, h)
  +h8 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h9)
  +h7 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h8)
  +h6 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)
  +h5 = vm.and_l(c1 && c2 && c3 && c4 && c5, c6, h6)
  +h4 = vm.and_l(c1 && c2 && c3 && c4, c5, h5)
  k(vm.and_r(c1 && c2 && c3, c4, h4), vm.and_r(c1 && c2 && c3 && c4, c5, h5))

# the image is below next and below a nonzero free head
def vm.make_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +h: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) == True{} : Bool} &
  {U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool}:
  +hp = vm.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), h)
  +hf = vm.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), h)
  vm.fix_im_fi(x, st, hf, {U32.is_lt(Hp.Cx.im(x), Lg.St.next(st)) == True{} : Bool} &
    {U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool},
    himfi => hfinx =>
      +hfr = vm.part_free.go(Hp.V.free(st), x, st, L, {==}, hp)
      (vm.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(st), himfi, hfinx),
       K.bool.case(U32.is_zero(Lg.St.free(st)),
         {U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)) || U32.is_zero(Lg.St.free(st)) == True{} : Bool},
         hz => K.bool.or_r(U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)), U32.is_zero(Lg.St.free(st)), hz),
         hnz =>
           +hle : {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) || False{} == True{} : Bool} =
             %hnz : {U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)) || _ == True{} : Bool}
             hfr
           K.bool.or_l(U32.is_lt(Hp.Cx.im(x), Lg.St.free(st)), U32.is_zero(Lg.St.free(st)),
             vm.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.free(st), himfi, vm.or_f(U32.is_le(Hp.Cx.fi(x), Lg.St.free(st)), hle))))))

# the same, moved from the stripped state to WR(crg, st)
def vm.make_room_wr(+x: Hp.Cx, +crg: List<&2, U32>, st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.Room(x, StripStateRegs(crg, st), L) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Lg.St.next(WR(crg, st))) == True{} : Bool} &
  {U32.is_lt(Hp.Cx.im(x), Lg.St.free(WR(crg, st))) || U32.is_zero(Lg.St.free(WR(crg, st))) == True{} : Bool}:
  match st:
    case Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.make_room(x, Cr.Cir.State{crg, StripCells(cl), fr, nx, fi, im, pg, lm, in0, ou, on}, L, h)

# R.make4.spec, as a premise
def VmMake4Law(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+r:Nat ->
  @+f0:Cr.Cir.Expr -> @+f1:Cr.Cir.Expr -> @+f2:Cr.Cir.Expr -> @+f3:Cr.Cir.Expr ->
  @+v0:U32 -> @+v1:U32 -> @+v2:U32 -> @+v3:U32 ->
  @+hs:{Hp.Room(x, st, L) == True{} : Bool} ->
  @+hr:{Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool} ->
  @+he:{R.Evs([f0, f1, f2, f3], x, st, L, []) == Some{[v0, v1, v2, v3]} : Maybe<&2, List<&2, U32>>} ->
  Lg.Tot.with(funcs, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    st2 => {st2 == R.Make.st(st, r, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} &
      {U32.is_le(Lg.St.next(st2), 268435456) == True{} : Bool}, Lg.No)

# R.h.node, as a premise
def VmNodeLaw() -> Type:
  @+x:Hp.Cx -> @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> ->
  @+chs:List<&2, Hp.Ch> -> @+r:Nat -> @+v:Cr.Cir.Cell -> @+ps:List<&2, Hp.Rt> -> @+t:Bk.Term ->
  @+hs:{Hp.H(x, st, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool} ->
  @+hr:{Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool} ->
  @+hn:{U32.is_le(Lg.St.next(R.Make.st(st, r, v)), 268435456) == True{} : Bool} ->
  @+hc:{U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), v), R.Alloc.cell(st)) &&
    R.Node.ok(x, R.Make.st(st, r, v), R.Alloc.cell(st), ps, t) == True{} : Bool} ->
  {Hp.H(x, R.Make.st(st, r, v), Con{R.Alloc.cell(st), L}, Con{Hp.Rt{R.Alloc.cell(st), 0n, t}, rs}, fs, chs) == True{} : Bool}

# the post of the lift of Cir.Stmt.make{dst, ..} of the cell v (VM register
# 0 for dst): CgH of s1 with L2, rs2, chs2 (that the VM post of the stripped
# state gives), s1 is the VM's Make.st stripped, dst holds the new cell and
# the other registers are kept
def Make4Post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L2: List<&2, U32>, +rs2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs2: List<&2, Hp.Ch>,
  +dst: Nat, +v: Cr.Cir.Cell, s1: Cr.Cir.State) -> Type:
  ({SS.CgH(x, meta, nregs, s1, L2, rs2, sp, fs, chs2) == True{} : Bool} &
    ({StripStateRegs(Lg.St.regs(R.Make.st(StripStateRegs(crg, st), 0n, v)), s1) == R.Make.st(StripStateRegs(crg, st), 0n, v) : Cr.Cir.State} &
      RefMetaOk(x, meta, Lg.St.cells(s1)))) &
  ({Lg.St.kept(st, s1, [dst]) == True{} : Bool} &
    {Lg.Reg(s1, dst) == Some{R.Alloc.cell(StripStateRegs(crg, st))} : Maybe<&2, U32>})

# the lift of R.make4.spec: Cir.Stmt.make{dst, f0, f1, f2, f3}, whose fields
# read v0..v3 in the function and v0 is not Ref-tagged; hB turns the VM state
# after the make into the VM heap invariant that the caller wants
def CgMake4Ok(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+crg:List<&2, U32> ->
  @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+L2:List<&2, U32> -> @+rs2:List<&2, Hp.Rt> -> @+chs2:List<&2, Hp.Ch> ->
  @+dst:Nat -> @+f0:Cr.Cir.Expr -> @+f1:Cr.Cir.Expr -> @+f2:Cr.Cir.Expr -> @+f3:Cr.Cir.Expr ->
  @+v0:U32 -> @+v1:U32 -> @+v2:U32 -> @+v3:U32 -> @+c0:U32 ->
  @+mp:MetaPrimOk(x, meta) ->
  @+rm:RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hnr:{Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hcg:{SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool} ->
  @+hlen:{List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} ->
  @+hsp:{List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>} ->
  @+hc0:{List.get(&2, U32, crg, 0n) == Some{c0} : Maybe<&2, U32>} ->
  @+hr:{Lg.Reg(st, dst) == Some{c0} : Maybe<&2, U32>} ->
  @+e0:{Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>} ->
  @+e1:{Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>} ->
  @+e2:{Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>} ->
  @+e3:{Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>} ->
  @+hnref:{U32.is_eq(U32.and(v0, 63), Mc.T.ref()) == False{} : Bool} ->
  @+hnfree:{U32.is_eq(U32.and(v0, 63), Mc.K.free()) == False{} : Bool} ->
  @hB:(@+z:Cr.Cir.State -> @+ez:{z == R.Make.st(StripStateRegs(crg, st), 0n, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} ->
    @+hn:{U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool} -> {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool}) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => Make4Post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, Cr.Cir.Cell{v0, v1, v2, v3}, s1), Lg.No)

def vm.go_make(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +r: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, in_func, Cr.Cir.Stmt.make{r, f0, f1, f2, f3}, st) ==
    Cr.Cir.exec.make(r, Cr.Cir.eval.in(in_func, f0, st), Cr.Cir.eval.in(in_func, f1, st), Cr.Cir.eval.in(in_func, f2, st),
      Cr.Cir.eval.in(in_func, f3, st), st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def vm.tot_eqv(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s1: Cr.Cir.Stmt, +s2: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  e: @+f:Nat -> {Cr.Cir.exec.go(f, funcs, in_func, s1, st) == Cr.Cir.exec.go(f, funcs, in_func, s2, st) : Cr.Cir.Out},
  t: Lg.Tot.go(funcs, in_func, s2, st, b, Q, H)) -> Lg.Tot.go(funcs, in_func, s1, st, b, Q, H):
  match t:
    case (+g, h):
      (g, (%Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(g, funcs, in_func, s1, st), Cr.Cir.exec.go(g, funcs, in_func, s2, st), e(g)) :
        Lg.Ok(_, Lg.Lim(st), b, Q, H); h))

def vm.make4.const_eq(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +dst: Nat,
  +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +st: Cr.Cir.State,
  +e0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +e1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +e2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +e3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>}) ->
  {Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, st) ==
    Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, st) : Cr.Cir.Out}:
  +g1 = vm.go_make(f, funcs, True{}, dst, f0, f1, f2, f3, st)
  +g2 = vm.go_make(f, funcs, True{}, dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}, st)
  +m0 = Cr.Cir.eval.in(True{}, f0, st)
  +m1 = Cr.Cir.eval.in(True{}, f1, st)
  +m2 = Cr.Cir.eval.in(True{}, f2, st)
  +m3 = Cr.Cir.eval.in(True{}, f3, st)
  +k : {Cr.Cir.exec.make(dst, m0, m1, m2, m3, st) == Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) : Cr.Cir.Out} =
    %Equal.sym(Maybe<&2, U32>, m0, Some{v0}, e0) :
      {Cr.Cir.exec.make(dst, _, m1, m2, m3, st) == Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) : Cr.Cir.Out}
    %Equal.sym(Maybe<&2, U32>, m1, Some{v1}, e1) :
      {Cr.Cir.exec.make(dst, Some{v0}, _, m2, m3, st) == Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) : Cr.Cir.Out}
    %Equal.sym(Maybe<&2, U32>, m2, Some{v2}, e2) :
      {Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, _, m3, st) == Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) : Cr.Cir.Out}
    %Equal.sym(Maybe<&2, U32>, m3, Some{v3}, e3) :
      {Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, _, st) == Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st) : Cr.Cir.Out}
    {==}
  Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, st),
    Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st),
    Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, st),
    Equal.trans(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, st),
      Cr.Cir.exec.make(dst, m0, m1, m2, m3, st), Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st), g1, k),
    Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, True{}, Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, st),
      Cr.Cir.exec.make(dst, Some{v0}, Some{v1}, Some{v2}, Some{v3}, st), g2))

def vm.make4.uses(+dst: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32) ->
  {UsesS(Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, [dst]) == True{} : Bool}:
  %Equal.sym(Bool, K.Has([dst], dst), True{}, vm.has1(dst)) :
    {Bool.and(Bool.and(Bool.and(Bool.and(_, True{}), True{}), True{}), True{}) == True{} : Bool}
  {==}

def vm.make4.rn(+dst: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32) ->
  {RnS([RnPair{dst, 0n}], Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}) ==
    Cr.Cir.Stmt.make{0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}} : Cr.Cir.Stmt}:
  Equal.cong(Nat, Cr.Cir.Stmt, z => Cr.Cir.Stmt.make{z, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}},
    Rn([RnPair{dst, 0n}], dst), 0n, vm.rn1(dst, 0n))

def vm.make4.comm(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +W: Cr.Cir.State, +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hnref: {U32.is_eq(U32.and(v0, 63), Mc.T.ref()) == False{} : Bool},
  +hnfree: {U32.is_eq(U32.and(v0, 63), Mc.K.free()) == False{} : Bool}) ->
  {StripOut(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.make{0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, W)) ==
    Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.make{0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}, StripState(W)) : Cr.Cir.Out}:
  match f:
    case 0n:
      vm.strip_exec_make(0n, Some{v0}, Some{v1}, Some{v2}, Some{v3}, W,
        w => e => (%vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}; hnref),
        w => e => (%vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == False{} : Bool}; hnfree))
    case 1n+_:
      vm.strip_exec_make(0n, Some{v0}, Some{v1}, Some{v2}, Some{v3}, W,
        w => e => (%vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.T.ref()) == False{} : Bool}; hnref),
        w => e => (%vm.some_inj(v0, w, e) : {U32.is_eq(U32.and(_, 63), Mc.K.free()) == False{} : Bool}; hnfree))

def vm.make4.inv(+x: Hp.Cx, +meta: Mc.Img.Trie, +W: Cr.Cir.State,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +rm: RefMetaOk(x, meta, Lg.St.cells(W)), hput: ImgPutLaw(),
  hw: {U32.is_lt(Hp.Cx.im(x), Lg.St.next(W)) == True{} : Bool} &
    {U32.is_lt(Hp.Cx.im(x), Lg.St.free(W)) || U32.is_zero(Lg.St.free(W)) == True{} : Bool}) ->
  OutNext(Cr.Cir.exec.make(0n, Some{v0}, Some{v1}, Some{v2}, Some{v3}, W), z => RefMetaOk(x, meta, Lg.St.cells(z))):
  match hw:
    case (+himn, +himf):
      vm.make_inv_exec(0n, Some{v0}, Some{v1}, Some{v2}, Some{v3}, W, x, meta, rm, hput, himn, himf)

def vm.list_set0_get0(crg: List<&2, U32>, +v: U32, +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat}) ->
  {List.get(&2, U32, List.set(&2, U32, crg, 0n, v), 0n) == Some{v} : Maybe<&2, U32>}:
  match crg:
    case Nil{}:
      K.bool.ff({List.get(&2, U32, List.set(&2, U32, Nil{}, 0n, v), 0n) == Some{v} : Maybe<&2, U32>},
        Equal.cong(Nat, Bool, n => Nat.is_eq(n, 55n), 0n, 55n, hlen))
    case Con{_, _}:
      {==}

def vm.list_set0_get_succ(crg: List<&2, U32>, +v: U32, +k: Nat) ->
  {List.get(&2, U32, List.set(&2, U32, crg, 0n, v), 1n+k) == List.get(&2, U32, crg, 1n+k) : Maybe<&2, U32>}:
  match crg:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def vm.make_st_regs.of(z: Bool, +crg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32, +fi: U32, +im: U32, +pg: U32,
  +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32, +v: Cr.Cir.Cell) ->
  {Lg.St.regs(R.Make.st.of(z, Cr.Cir.State{crg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, 0n, v)) ==
    List.set(&2, U32, crg, 0n, Bool.pick(U32, z, nx, fr)) : List<&2, U32>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

# the registers after the VM's make into register 0
def vm.make_st_regs(+crg: List<&2, U32>, st: Cr.Cir.State, +v: Cr.Cir.Cell) ->
  {Lg.St.regs(R.Make.st(StripStateRegs(crg, st), 0n, v)) == List.set(&2, U32, crg, 0n, R.Alloc.cell(StripStateRegs(crg, st))) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.make_st_regs.of(U32.is_zero(fr), crg, StripCells(cl), fr, nx, fi, im, pg, lm, in0, ou, on, v)

def vm.regs_strip(st: Cr.Cir.State) -> {Lg.St.regs(StripState(st)) == Lg.St.regs(st) : List<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def vm.make4.vm_post(+x: Hp.Cx, +S: Cr.Cir.State, +v: Cr.Cir.Cell, +L2: List<&2, U32>, +rs2: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs2: List<&2, Hp.Ch>,
  hB: @+z:Cr.Cir.State -> @+ez:{z == R.Make.st(S, 0n, v) : Cr.Cir.State} ->
    @+hn:{U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool} -> {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool},
  +z: Cr.Cir.State,
  hz: {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool}) ->
  {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool}:
  match hz:
    case (+ez, +hn):
      (ez, hB(z, ez, hn))

def vm.make4.cg.post(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +crg: List<&2, U32>,
  +L2: List<&2, U32>, +rs2: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs2: List<&2, Hp.Ch>,
  +dst: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32,
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +s1: Cr.Cir.State,
  h: RnPost([RnPair{dst, 0n}], [dst],
      s2 => (({StripState(s2) == R.Make.st(StripStateRegs(crg, st), 0n, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} &
          {Hp.H(x, StripState(s2), L2, rs2, fs, chs2) == True{} : Bool}) & RefMetaOk(x, meta, Lg.St.cells(s2))) &
        VmFrame(crg, st, RnS([RnPair{dst, 0n}], Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}), s2), s1) &
    ({Lg.St.kept(st, s1, [dst]) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed})) ->
  Make4Post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, Cr.Cir.Cell{v0, v1, v2, v3}, s1):
  match h:
    case ((+s2, ((+heq, hag2), (((+ep, hH), rm2), (hk, hfx)))), (+hk1, hfx1)):
      +S : Cr.Cir.State = StripStateRegs(crg, st)
      +v : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
      +A : U32 = R.Alloc.cell(S)
      +crg2 : List<&2, U32> = Lg.St.regs(R.Make.st(S, 0n, v))
      +emr = vm.make_st_regs(crg, st, v)
      +hreg : {Lg.St.regs(s2) == crg2 : List<&2, U32>} =
        Equal.trans(List<&2, U32>, Lg.St.regs(s2), Lg.St.regs(StripState(s2)), crg2,
          Equal.sym(List<&2, U32>, Lg.St.regs(StripState(s2)), Lg.St.regs(s2), vm.regs_strip(s2)),
          Equal.cong(Cr.Cir.State, List<&2, U32>, z => Lg.St.regs(z), StripState(s2), R.Make.st(S, 0n, v), ep))
      +hsp2 : {List.get(&2, U32, crg2, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, List.get(&2, U32, crg2, 2n), List.get(&2, U32, List.set(&2, U32, crg, 0n, A), 2n), Some{sp},
          Equal.cong(List<&2, U32>, Maybe<&2, U32>, z => List.get(&2, U32, z, 2n), crg2, List.set(&2, U32, crg, 0n, A), emr),
          Equal.trans(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, crg, 0n, A), 2n), List.get(&2, U32, crg, 2n), Some{sp},
            vm.list_set0_get_succ(crg, A, 1n), hsp))
      +elen = vm.regs_kept_len(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n,
        vm.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(s1), [dst], 0n), U32.is_le(Lg.St.next(st), Lg.St.next(s1)), hk1))
      +hnr1 : {Nat.is_le(nregs, Lg.St.nregs(s1)) == True{} : Bool} =
        %elen : {Nat.is_le(nregs, _) == True{} : Bool}
        hnr
      +e1 = vm.twin_strip(crg2, s1, s2, heq, hreg)
      +hH1 : {Hp.H(x, StripStateRegs(crg2, s1), L2, rs2, fs, chs2) == True{} : Bool} =
        %e1 : {Hp.H(x, _, L2, rs2, fs, chs2) == True{} : Bool}
        hH
      +rm1 : RefMetaOk(x, meta, Lg.St.cells(s1)) =
        %vm.twin_cells(s1, s2, heq) : RefMetaOk(x, meta, _)
        rm2
      +hcgh = vm.cgh.from_hp_regs(x, meta, nregs, crg2, s1, L2, rs2, sp, fs, chs2, rm1, hnr1, vm.sp_ssr(crg2, s1, sp, hsp2), hH1)
      +eex = Equal.trans(Cr.Cir.State, StripStateRegs(crg2, s1), StripState(s2), R.Make.st(S, 0n, v),
        Equal.sym(Cr.Cir.State, StripState(s2), StripStateRegs(crg2, s1), e1), ep)
      +m1 = vm.and_l(MEq(List.get(&2, U32, Lg.St.regs(s1), dst), List.get(&2, U32, Lg.St.regs(s2), Rn([RnPair{dst, 0n}], dst))), True{}, hag2)
      +eg = vm.meq_ok(List.get(&2, U32, Lg.St.regs(s1), dst), List.get(&2, U32, Lg.St.regs(s2), Rn([RnPair{dst, 0n}], dst)), m1)
      +eg2 : {List.get(&2, U32, Lg.St.regs(s2), Rn([RnPair{dst, 0n}], dst)) == Some{A} : Maybe<&2, U32>} =
        %Equal.sym(Nat, Rn([RnPair{dst, 0n}], dst), 0n, vm.rn1(dst, 0n)) : {List.get(&2, U32, Lg.St.regs(s2), _) == Some{A} : Maybe<&2, U32>}
        %Equal.sym(List<&2, U32>, Lg.St.regs(s2), crg2, hreg) : {List.get(&2, U32, _, 0n) == Some{A} : Maybe<&2, U32>}
        %Equal.sym(List<&2, U32>, crg2, List.set(&2, U32, crg, 0n, A), emr) : {List.get(&2, U32, _, 0n) == Some{A} : Maybe<&2, U32>}
        vm.list_set0_get0(crg, A, hlen)
      +hdst : {Lg.Reg(s1, dst) == Some{A} : Maybe<&2, U32>} =
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, dst), List.get(&2, U32, Lg.St.regs(s1), dst), Some{A}, vm.reg_regs(s1, dst),
          Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(s1), dst), List.get(&2, U32, Lg.St.regs(s2), Rn([RnPair{dst, 0n}], dst)), Some{A}, eg, eg2))
      ((hcgh, (eex, rm1)), (hk1, hdst))

def vm.make4.cg(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +crg: List<&2, U32>, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +L2: List<&2, U32>, +rs2: List<&2, Hp.Rt>, +chs2: List<&2, Hp.Ch>,
  +dst: Nat, +f0: Cr.Cir.Expr, +f1: Cr.Cir.Expr, +f2: Cr.Cir.Expr, +f3: Cr.Cir.Expr,
  +v0: U32, +v1: U32, +v2: U32, +v3: U32, +c0: U32,
  +mp: MetaPrimOk(x, meta),
  +rm: RefMetaOk(x, meta, Lg.St.cells(st)),
  +hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool},
  +hcg: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool},
  +hlen: {List.length(&2, U32, crg) == Mc.Mach.regs() : Nat},
  +hsp: {List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>},
  +hc0: {List.get(&2, U32, crg, 0n) == Some{c0} : Maybe<&2, U32>},
  +hr: {Lg.Reg(st, dst) == Some{c0} : Maybe<&2, U32>},
  +e0: {Cr.Cir.eval.in(True{}, f0, st) == Some{v0} : Maybe<&2, U32>},
  +e1: {Cr.Cir.eval.in(True{}, f1, st) == Some{v1} : Maybe<&2, U32>},
  +e2: {Cr.Cir.eval.in(True{}, f2, st) == Some{v2} : Maybe<&2, U32>},
  +e3: {Cr.Cir.eval.in(True{}, f3, st) == Some{v3} : Maybe<&2, U32>},
  +hnref: {U32.is_eq(U32.and(v0, 63), Mc.T.ref()) == False{} : Bool},
  +hnfree: {U32.is_eq(U32.and(v0, 63), Mc.K.free()) == False{} : Bool},
  hB: @+z:Cr.Cir.State -> @+ez:{z == R.Make.st(StripStateRegs(crg, st), 0n, Cr.Cir.Cell{v0, v1, v2, v3}) : Cr.Cir.State} ->
    @+hn:{U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool} -> {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool},
  hlaw: VmMake4Law(funcs), hput: ImgPutLaw()) ->
  Lg.Tot.go(funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => Make4Post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, Cr.Cir.Cell{v0, v1, v2, v3}, s1), Lg.No):
  +sg : List<&2, RnPair> = [RnPair{dst, 0n}]
  +S : Cr.Cir.State = StripStateRegs(crg, st)
  +v : Cr.Cir.Cell = Cr.Cir.Cell{v0, v1, v2, v3}
  +bud : Nat = I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L))
  +sc : Cr.Cir.Stmt = Cr.Cir.Stmt.make{dst, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}
  +s0 : Cr.Cir.Stmt = Cr.Cir.Stmt.make{0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}}
  +hrn = vm.make4.rn(dst, v0, v1, v2, v3)
  +hs = vm.cgh.to_hp_regs(x, meta, nregs, crg, st, L, rs, sp, fs, chs, mp, hlen, vm.sp_ssr(crg, st, sp, hsp), hcg)
  +hroom = vm.h_room(x, S, L, rs, fs, chs, hs)
  ht0 = hlaw(x, S, L, 0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3},
    v0, v1, v2, v3, hroom, {==}, {==})
  ht1 = vm.tot_mono(funcs, False{}, s0, S, bud,
    z => {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool},
    z => {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool}, Lg.No, ht0,
    z => hz => vm.make4.vm_post(x, S, v, L2, rs2, fs, chs2, hB, z, hz))
  ht : Lg.Tot.go(funcs, False{}, RnS(sg, sc), S, bud,
      z => {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool}, Lg.No) =
    %Equal.sym(Cr.Cir.Stmt, RnS(sg, sc), s0, hrn) :
      Lg.Tot.go(funcs, False{}, _, S, bud, z => {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool}, Lg.No)
    ht1
  +rmw : RefMetaOk(x, meta, Lg.St.cells(WR(crg, st))) =
    %Equal.sym(Cr.Cir.Cells, Lg.St.cells(WR(crg, st)), Lg.St.cells(st), vm.cells_wr(crg, st)) : RefMetaOk(x, meta, _)
    rm
  lift = vm.cg_lift(funcs, sc, sg, [dst], st, crg, bud,
    z => {z == R.Make.st(S, 0n, v) : Cr.Cir.State} & {Hp.H(x, z, L2, rs2, fs, chs2) == True{} : Bool},
    z => RefMetaOk(x, meta, Lg.St.cells(z)),
    vm.make4.uses(dst, v0, v1, v2, v3), vm.injb1(dst, 0n), vm.ag1(dst, 0n, st, crg, c0, hr, hc0), ht,
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, sc), s0, hrn) :
        {StripOut(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st))) == Cr.Cir.exec.go(f, funcs, False{}, _, StripState(WR(crg, st))) : Cr.Cir.Out}
      vm.make4.comm(f, funcs, WR(crg, st), v0, v1, v2, v3, hnref, hnfree)),
    f => (%Equal.sym(Cr.Cir.Stmt, RnS(sg, sc), s0, hrn) :
        OutNext(Cr.Cir.exec.go(f, funcs, False{}, _, WR(crg, st)), z => RefMetaOk(x, meta, Lg.St.cells(z)))
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, s0, WR(crg, st)),
          Cr.Cir.exec.make(0n, Some{v0}, Some{v1}, Some{v2}, Some{v3}, WR(crg, st)),
          vm.go_make(f, funcs, False{}, 0n, Cr.Cir.Expr.const{v0}, Cr.Cir.Expr.const{v1}, Cr.Cir.Expr.const{v2}, Cr.Cir.Expr.const{v3}, WR(crg, st))) :
        OutNext(_, z => RefMetaOk(x, meta, Lg.St.cells(z)))
      vm.make4.inv(x, meta, WR(crg, st), v0, v1, v2, v3, rmw, hput, vm.make_room_wr(x, crg, st, L, hroom))))
  fr = Lg.tot.frame.go(funcs, True{}, sc, st, bud,
    s1 => RnPost(sg, [dst], s2 => (({StripState(s2) == R.Make.st(S, 0n, v) : Cr.Cir.State} &
        {Hp.H(x, StripState(s2), L2, rs2, fs, chs2) == True{} : Bool}) & RefMetaOk(x, meta, Lg.St.cells(s2))) &
      VmFrame(crg, st, RnS(sg, sc), s2), s1), Lg.No, lift)
  tc = vm.tot_mono(funcs, True{}, sc, st, bud,
    s1 => RnPost(sg, [dst], s2 => (({StripState(s2) == R.Make.st(S, 0n, v) : Cr.Cir.State} &
        {Hp.H(x, StripState(s2), L2, rs2, fs, chs2) == True{} : Bool}) & RefMetaOk(x, meta, Lg.St.cells(s2))) &
      VmFrame(crg, st, RnS(sg, sc), s2), s1) &
      ({Lg.St.kept(st, s1, Lg.Cir.writes(sc)) == True{} : Bool} & {Lg.St.fixed(s1) == Lg.St.fixed(st) : Lg.St.Fixed}),
    s1 => Make4Post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, v, s1), Lg.No, fr,
    s1 => h => vm.make4.cg.post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, v0, v1, v2, v3, hnr, hlen, hsp, s1, h))
  vm.tot_eqv(funcs, True{}, Cr.Cir.Stmt.make{dst, f0, f1, f2, f3}, sc, st, bud,
    s1 => Make4Post(x, meta, nregs, st, crg, L2, rs2, sp, fs, chs2, dst, v, s1), Lg.No,
    g => vm.make4.const_eq(g, funcs, dst, f0, f1, f2, f3, v0, v1, v2, v3, st, e0, e1, e2, e3), tc)

def vm.make4.cg_ok(+funcs: List<&2, Cr.Cir.Func>, hlaw: VmMake4Law(funcs), hput: ImgPutLaw()) -> CgMake4Ok(funcs):
  x => meta => nregs => st => crg => L => rs => sp => fs => chs => L2 => rs2 => chs2 =>
  dst => f0 => f1 => f2 => f3 => v0 => v1 => v2 => v3 => c0 =>
  mp => rm => hnr => hcg => hlen => hsp => hc0 => hr => e0 => e1 => e2 => e3 => hnref => hnfree => hB =>
  vm.make4.cg(funcs, x, meta, nregs, st, crg, L, rs, sp, fs, chs, L2, rs2, chs2, dst, f0, f1, f2, f3, v0, v1, v2, v3, c0,
    mp, rm, hnr, hcg, hlen, hsp, hc0, hr, e0, e1, e2, e3, hnref, hnfree, hB, hlaw, hput)

# the lift of R.make.spec and R.h.node: M.make(dst, h, a, b) of a new term
# node over the owned roots ps, that reads as t
def CgMakeOk(+funcs: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+crg:List<&2, U32> ->
  @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+ps:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+dst:Nat -> @+h:Cr.Cir.Expr -> @+a:Cr.Cir.Expr -> @+b:Cr.Cir.Expr -> @+hv:U32 -> @+av:U32 -> @+bv:U32 -> @+t:Bk.Term -> @+c0:U32 ->
  @+mp:MetaPrimOk(x, meta) ->
  @+rm:RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hnr:{Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hcg:{SS.CgH(x, meta, nregs, st, L, List.append(&2, Hp.Rt, ps, rs), sp, fs, chs) == True{} : Bool} ->
  @+hlen:{List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} ->
  @+hsp:{List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>} ->
  @+hc0:{List.get(&2, U32, crg, 0n) == Some{c0} : Maybe<&2, U32>} ->
  @+hr:{Lg.Reg(st, dst) == Some{c0} : Maybe<&2, U32>} ->
  @+eh:{Cr.Cir.eval.in(True{}, h, st) == Some{hv} : Maybe<&2, U32>} ->
  @+ea:{Cr.Cir.eval.in(True{}, a, st) == Some{av} : Maybe<&2, U32>} ->
  @+eb:{Cr.Cir.eval.in(True{}, b, st) == Some{bv} : Maybe<&2, U32>} ->
  @+hnref:{U32.is_eq(U32.and(hv, 63), Mc.T.ref()) == False{} : Bool} ->
  @+hnfree:{U32.is_eq(U32.and(hv, 63), Mc.K.free()) == False{} : Bool} ->
  @+hc:{Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(StripStateRegs(crg, st)), R.Alloc.cell(StripStateRegs(crg, st)), Cr.Cir.Cell{hv, 1, av, bv}),
      R.Alloc.cell(StripStateRegs(crg, st))) &&
    R.Node.ok(x, R.Make.st(StripStateRegs(crg, st), 0n, Cr.Cir.Cell{hv, 1, av, bv}), R.Alloc.cell(StripStateRegs(crg, st)), ps, t) == True{} : Bool} ->
  Lg.Tot.go(funcs, True{}, Mc.M.make(dst, h, a, b), st, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L)),
    s1 => Make4Post(x, meta, nregs, st, crg, Con{R.Alloc.cell(StripStateRegs(crg, st)), L},
      Con{Hp.Rt{R.Alloc.cell(StripStateRegs(crg, st)), 0n, t}, rs}, sp, fs, chs, dst, Cr.Cir.Cell{hv, 1, av, bv}, s1), Lg.No)

def vm.make.node(+x: Hp.Cx, +S: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +ps: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +v: Cr.Cir.Cell, +t: Bk.Term,
  +hs: {Hp.H(x, S, L, List.append(&2, Hp.Rt, ps, rs), fs, chs) == True{} : Bool},
  +hc: {U32.is_eq(Cr.Cir.Cell.get(1n, v), 1) && Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(S), R.Alloc.cell(S), v), R.Alloc.cell(S)) &&
    R.Node.ok(x, R.Make.st(S, 0n, v), R.Alloc.cell(S), ps, t) == True{} : Bool},
  hnode: VmNodeLaw(), +z: Cr.Cir.State, +ez: {z == R.Make.st(S, 0n, v) : Cr.Cir.State},
  +hn: {U32.is_le(Lg.St.next(z), 268435456) == True{} : Bool}) ->
  {Hp.H(x, z, Con{R.Alloc.cell(S), L}, Con{Hp.Rt{R.Alloc.cell(S), 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +hn1 : {U32.is_le(Lg.St.next(R.Make.st(S, 0n, v)), 268435456) == True{} : Bool} =
    %ez : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}
    hn
  %Equal.sym(Cr.Cir.State, z, R.Make.st(S, 0n, v), ez) :
    {Hp.H(x, _, Con{R.Alloc.cell(S), L}, Con{Hp.Rt{R.Alloc.cell(S), 0n, t}, rs}, fs, chs) == True{} : Bool}
  hnode(x, S, L, rs, fs, chs, 0n, v, ps, t, hs, {==}, hn1, hc)

def vm.make.cg_ok(+funcs: List<&2, Cr.Cir.Func>, hlaw: VmMake4Law(funcs), hnode: VmNodeLaw(), hput: ImgPutLaw()) -> CgMakeOk(funcs):
  x => meta => nregs => st => crg => L => rs => ps => sp => fs => chs => dst => h => a => b => hv => av => bv => t => c0 =>
  mp => rm => hnr => hcg => hlen => hsp => hc0 => hr => eh => ea => eb => hnref => hnfree => hc =>
  +S = StripStateRegs(crg, st)
  +hs = vm.cgh.to_hp_regs(x, meta, nregs, crg, st, L, List.append(&2, Hp.Rt, ps, rs), sp, fs, chs, mp, hlen, vm.sp_ssr(crg, st, sp, hsp), hcg)
  vm.make4.cg(funcs, x, meta, nregs, st, crg, L, List.append(&2, Hp.Rt, ps, rs), sp, fs, chs,
    Con{R.Alloc.cell(S), L}, Con{Hp.Rt{R.Alloc.cell(S), 0n, t}, rs}, chs,
    dst, h, Mc.M.c(1), a, b, hv, 1, av, bv, c0, mp, rm, hnr, hcg, hlen, hsp, hc0, hr, eh, {==}, ea, eb, hnref, hnfree,
    z => ez => hn => vm.make.node(x, S, L, rs, ps, fs, chs, Cr.Cir.Cell{hv, 1, av, bv}, t, hs, hc, hnode, z, ez, hn),
    hlaw, hput)

# 4.6 M.inc keeps what ImgOK reads, on the real cells
# ---------------------------------------------------
# M.inc stores only field 1 of a cell that is not STATIC; a held cell that is
# not STATIC is live, so past the image

def vm.imgok_agree_go_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.go(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hsame = vm.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        vm.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          vm.u32_eq_refl(Hp.Fd(0n, m, c)), vm.u32_eq_refl(Hp.Fd(2n, m, c))),
        vm.u32_eq_refl(Hp.Fd(3n, m, c)))
      vm.and_i(Hp.V.same(m, m, c), I.ImgOK.agree.go(j, U32.inc(c), m, m), hsame, vm.imgok_agree_go_refl(j, U32.inc(c), m))

def vm.imgok_agree_tbl_refl(n: Nat, +c: U32, +m: Cr.Cir.Cells) ->
  {I.ImgOK.agree.tbl(n, c, m, m) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      +hsame = vm.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        vm.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          vm.u32_eq_refl(Hp.Fd(1n, m, c)), vm.u32_eq_refl(Hp.Fd(2n, m, c))),
        vm.u32_eq_refl(Hp.Fd(3n, m, c)))
      vm.and_i(U32.is_eq(Hp.Fd(1n, m, c), Hp.Fd(1n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
        I.ImgOK.agree.tbl(j, U32.inc(c), m, m), hsame, vm.imgok_agree_tbl_refl(j, U32.inc(c), m))

def vm.imgok_agree_refl(+x: Hp.Cx, +m: Cr.Cir.Cells) -> {I.ImgOK.agree(x, m, m) == True{} : Bool}:
  I.ImgOK.agree.fold(x, m, m, K.bool.or_r(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
    vm.and_i(I.ImgOK.agree.go(282n, 1, m, m) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m),
      vm.and_i(I.ImgOK.agree.go(282n, 1, m, m), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m),
        vm.imgok_agree_go_refl(282n, 1, m), vm.imgok_agree_tbl_refl(25n, Mc.I.table(), m)),
      vm.imgok_agree_go_refl(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m))))

def vm.and_false(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def vm.all_own_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State,
  +h: {Hp.V.all.own(List.append(&2, U32, xs, ys), x, st) == True{} : Bool}) ->
  {Hp.V.all.own(xs, x, st) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      vm.and_i(Hp.V.own(x, st, a), Hp.V.all.own(rest, x, st),
        vm.and_l(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h),
        vm.all_own_app_l(rest, ys, x, st, vm.and_r(Hp.V.own(x, st, a), Hp.V.all.own(List.append(&2, U32, rest, ys), x, st), h)))

def vm.part_own.go(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) -> {Hp.V.all.own(L, x, st) == True{} : Bool}:
  match r:
    case None{}:
      K.bool.ff({Hp.V.all.own(L, x, st) == True{} : Bool}, hp)
    case Some{+F}:
      +all = List.append(&2, U32, L, F)
      +h12 = vm.and_l(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
        Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
      vm.all_own_app_l(L, F, x, st, vm.and_r(Hp.V.nodup(all), Hp.V.all.own(all, x, st), h12))

# a held cell that is not STATIC is past the image
def vm.in_nonstatic_im(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +hfl: {Hp.Fl(Lg.St.cells(st), c, Mc.F.static()) == False{} : Bool},
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}:
  +a = Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x))
  +h1 : {Bool.or(K.Mem(L, c), Bool.and(a, False{})) == True{} : Bool} =
    %hfl : {Bool.or(K.Mem(L, c), Bool.and(a, _)) == True{} : Bool}
    hin
  +h2 : {Bool.or(K.Mem(L, c), False{}) == True{} : Bool} =
    %vm.and_false(a) : {Bool.or(K.Mem(L, c), _) == True{} : Bool}
    h1
  +ho = vm.all_own_mem(L, x, st, c, hown, vm.or_f(K.Mem(L, c), h2))
  vm.u32_lt_le(Hp.Cx.im(x), Hp.Cx.fi(x), c, himfi, vm.and_l(U32.is_le(Hp.Cx.fi(x), c), U32.is_lt(c, Lg.St.next(st)), ho))

def vm.inc_store_if(ok: Bool, +x: Hp.Cx, +c: U32, +v: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.store.if(ok, 1n, c, v, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match ok:
    case True{}:
      hput(x, cl, c, Cr.Cir.Cell.set(1n, Cr.Cir.Cells.get(cl, c), v), him)
    case False{}:
      Unit{}

def vm.inc_store.v(mv: Maybe<&2, U32>, +x: Hp.Cx, +c: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.store(1n, Some{c}, mv, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match mv:
    case Some{+v}:
      vm.inc_store_if(Cr.Cir.is_cell(c, im, fi, nx), x, c, v, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, him, hput)
    case None{}:
      Unit{}

def vm.inc_store.g(g: Maybe<&2, U32>, +x: Hp.Cx, +c: U32, +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hg: {g == Some{c} : Maybe<&2, U32>},
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.store(1n, g, Cr.Cir.eval.op(Cr.Cir.Op.add{},
      Cr.Cir.eval.field(1n, g, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{1}),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c2}:
      +him2 : {U32.is_lt(Hp.Cx.im(x), c2) == True{} : Bool} =
        %Equal.sym(U32, c2, c, vm.some_inj(c2, c, hg)) : {U32.is_lt(Hp.Cx.im(x), _) == True{} : Bool}
        him
      vm.inc_store.v(Cr.Cir.eval.op(Cr.Cir.Op.add{}, Cr.Cir.eval.field(1n, Some{c2}, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{1}),
        x, c2, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, him2, hput)
    case None{}:
      Unit{}

def vm.inc_store(+fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +c: U32, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +him: {U32.is_lt(Hp.Cx.im(x), c) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fuel:
    case 0n:
      vm.inc_store.g(List.get(&2, U32, rg, r), x, c, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, hg, him, hput)
    case 1n+_:
      vm.inc_store.g(List.get(&2, U32, rg, r), x, c, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, hg, him, hput)

# the inner when of M.inc, past the field read: fb is the STATIC flag of c
def vm.inc_flag(fb: Bool, +x: Hp.Cx, +c: U32, +L: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hfb: {Hp.Fl(cl, c, Mc.F.static()) == fb : Bool},
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Some{Bool.to_u32(U32.is_zero(Bool.to_u32(fb)))},
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fb:
    case True{}:
      vm.imgok_agree_refl(x, cl)
    case False{}:
      +S : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      +him = vm.in_nonstatic_im(x, S, L, c, hin, hfb, hown, himfi)
      vm.out_inv_no_br(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))), S),
        z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool},
        vm.inc_store(fuel, funcs, x, c, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, hg, him, hput))

def vm.inc_mid.b(b: Bool, +x: Hp.Cx, +c: U32, +c3: U32, +L: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +e3: {c == c3 : U32},
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(
      Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.field.if(b, 0n, cl, c3), Some{Mc.F.static()}), Some{0})),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match b:
    case True{}:
      +S : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      +hin3 : {Hp.V.in(x, S, L, c3) == True{} : Bool} =
        %e3 : {Hp.V.in(x, S, L, _) == True{} : Bool}
        hin
      +hg3 : {List.get(&2, U32, rg, r) == Some{c3} : Maybe<&2, U32>} =
        %e3 : {List.get(&2, U32, rg, r) == Some{_} : Maybe<&2, U32>}
        hg
      vm.inc_flag(Hp.Fl(cl, c3, Mc.F.static()), x, c3, L, fuel, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on,
        {==}, hg3, hin3, hown, himfi, hput)
    case False{}:
      Unit{}

def vm.inc_mid.g(g: Maybe<&2, U32>, +x: Hp.Cx, +c: U32, +L: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hg2: {g == Some{c} : Maybe<&2, U32>},
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(
      Cr.Cir.eval.eqz(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Cr.Cir.eval.op(Cr.Cir.Op.and{},
        Cr.Cir.eval.field(0n, g, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}), Some{Mc.F.static()}), Some{0})),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c3}:
      vm.inc_mid.b(Cr.Cir.is_cell(c3, im, fi, nx), x, c, c3, L, fuel, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on,
        Equal.sym(U32, c3, c, vm.some_inj(c3, c, hg2)), hg, hin, hown, himfi, hput)
    case None{}:
      Unit{}

def vm.inc_mid.f(+fuel: Nat, +x: Hp.Cx, +c: U32, +L: List<&2, U32>, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
      Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
      Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match fuel:
    case 0n:
      vm.inc_mid.g(List.get(&2, U32, rg, r), x, c, L, 0n, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on,
        hg, hg, hin, hown, himfi, hput)
    case 1n+k:
      vm.inc_mid.g(List.get(&2, U32, rg, r), x, c, L, 1n+k, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on,
        hg, hg, hin, hown, himfi, hput)

def vm.inc_outer.g(g: Maybe<&2, U32>, +x: Hp.Cx, +c: U32, +L: List<&2, U32>, +fuel: Nat, +funcs: List<&2, Cr.Cir.Func>, +r: Nat,
  +rg: List<&2, U32>, +cl: Cr.Cir.Cells, +fr: U32, +nx: U32,
  +fi: U32, +im: U32, +pg: U32, +lm: U32, +in0: List<&2, Word(8n)>, +ou: List<&2, Word(8n)>, +on: U32,
  +hg: {List.get(&2, U32, rg, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.no_br(Cr.Cir.exec.if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, g, Some{0}),
      u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
          Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))),
        Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}),
      u => Cr.Cir.Out.next{Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}})),
    z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool}):
  match g:
    case Some{+c2}:
      +S : Cr.Cir.State = Cr.Cir.State{rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on}
      vm.out_inv_no_br(Cr.Cir.exec.if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Some{c2}, Some{0}),
          u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), S),
          u => Cr.Cir.Out.next{S}), z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool},
        vm.out_inv_if(Cr.Cir.eval.op(Cr.Cir.Op.ne{}, Some{c2}, Some{0}), z => {I.ImgOK.agree(x, cl, Lg.St.cells(z)) == True{} : Bool},
          u => Cr.Cir.exec.go(fuel, funcs, True{}, Mc.M.when(Mc.M.not(Mc.M.flag(Mc.M.g(r), Mc.F.static())),
            Mc.M.st(1n, Mc.M.g(r), Mc.M.add(Mc.M.f(1n, Mc.M.g(r)), Mc.M.c(1)))), S),
          u => Cr.Cir.Out.next{S},
          v => _ => _ => vm.inc_mid.f(fuel, x, c, L, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on,
            hg, hin, hown, himfi, hput),
          v => _ => _ => vm.imgok_agree_refl(x, cl)))
    case None{}:
      Unit{}

# M.inc, run in a function, keeps what ImgOK reads
def vm.inc_agree(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, st: Cr.Cir.State, +r: Nat, +c: U32, +L: List<&2, U32>,
  +hr: {Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>},
  +hin: {Hp.V.in(x, st, L, c) == True{} : Bool},
  +hown: {Hp.V.all.own(L, x, st) == True{} : Bool},
  +himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}, hput: ImgPutLaw()) ->
  OutInv(Cr.Cir.exec.go(f, funcs, True{}, Mc.M.inc(r), st), z => {I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(z)) == True{} : Bool}):
  match f st:
    case 0n Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.inc_outer.g(List.get(&2, U32, rg, r), x, c, L, 0n, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, hr, hin, hown, himfi, hput)
    case 1n+g Cr.Cir.State{+rg, +cl, +fr, +nx, +fi, +im, +pg, +lm, +in0, +ou, +on}:
      vm.inc_outer.g(List.get(&2, U32, rg, r), x, c, L, 1n+g, funcs, r, rg, cl, fr, nx, fi, im, pg, lm, in0, ou, on, hr, hin, hown, himfi, hput)

# 4.7 Real-state forms for sem_expr
# ---------------------------------
# sem_expr states the routine laws on the real state (no crg, chs = []).
# MetaPrimOk and RefMetaOk do not follow from CgH (CgH reads meta only through
# the views; RefMetaOk is about each image cell's field 3), so the real-state
# forms take them as premises and give RefMetaOk back.

# what CgH gives about the room: Part, nregs and the image below first
def vm.cgh_room(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {SS.CgH(x, meta, nregs, st, L, rs, sp, fs, chs) == True{} : Bool}, -G: Type,
  k: @+hp: {Hp.Part(x, st, L) == True{} : Bool} -> @+hnr: {Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
    @+himfi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool} -> G) -> G:
  +p1 = SS.Room(x, meta, nregs, st, L)
  +p2 = Hp.Cnt(Lg.St.cells(st), L, rs)
  +p3 = Hp.Clo(x, st, L)
  +p4 = SS.Rts(rs, x, meta, st)
  +p5 = SS.Frs(fs, x, meta, st, sp)
  +p6 = SS.Chs(chs, x, meta, st)
  +p7 = SS.Cov(x, st, L, rs, sp, fs, chs)
  +h1 = vm.and_l(p1, p2, vm.and_l(p1 && p2, p3, vm.and_l(p1 && p2 && p3, p4, vm.and_l(p1 && p2 && p3 && p4, p5,
    vm.and_l(p1 && p2 && p3 && p4 && p5, p6, vm.and_l(p1 && p2 && p3 && p4 && p5 && p6, p7, h))))))
  +hp = vm.and_l(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1)
  +hf = vm.and_r(Hp.Part(x, st, L), SS.Fix(x, meta, nregs, st), h1)
  +c1 = SS.ImgOK(x, meta, Lg.St.cells(st))
  +c2 = U32.is_eq(Hp.Cx.im(x), Lg.St.image(st))
  +c3 = U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st))
  +c4 = U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x))
  +c5 = U32.is_le(Hp.Cx.fi(x), Lg.St.next(st))
  +c6 = U32.is_le(Lg.St.next(st), 268435456)
  +c7 = Nat.is_le(nregs, Lg.St.nregs(st))
  +c8 = U32.is_zero(Lg.St.outn(st))
  +c9 = Hp.V.no_out(Lg.St.out(st))
  +c10 = U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st))
  +h9 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8 && c9, c10, hf)
  +h8 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7 && c8, c9, h9)
  +h7 = vm.and_l(c1 && c2 && c3 && c4 && c5 && c6 && c7, c8, h8)
  +h4 = vm.and_l(c1 && c2 && c3 && c4, c5, vm.and_l(c1 && c2 && c3 && c4 && c5, c6, vm.and_l(c1 && c2 && c3 && c4 && c5 && c6, c7, h7)))
  k(hp, vm.and_r(c1 && c2 && c3 && c4 && c5 && c6, c7, h7), vm.and_r(c1 && c2 && c3, c4, h4))

def vm.part_own(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hp: {Hp.Part(x, st, L) == True{} : Bool}) ->
  {Hp.V.all.own(L, x, st) == True{} : Bool}:
  vm.part_own.go(Hp.V.free(st), x, st, L, hp)

# a Tot run whose every outcome keeps P gives Q and P
def vm.ok_and_inv(o: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, h: Lg.Ok(o, lim, b, Q, H), i: OutInv(o, P)) -> Lg.Ok(o, lim, b, z => Q(z) & P(z), H):
  match o:
    case Cr.Cir.Out.next{_}:
      (h, i)
    case Cr.Cir.Out.br{_, _}:
      h
    case Cr.Cir.Out.halt{_, _}:
      h
    case Cr.Cir.Out.out_of_memory{}:
      h
    case Cr.Cir.Out.trap{}:
      h
    case Cr.Cir.Out.not_done{}:
      h

def vm.tot_and_inv(+funcs: List<&2, Cr.Cir.Func>, +in_func: Bool, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -P: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.go(funcs, in_func, s, st, b, Q, H), inv: @+f:Nat -> OutInv(Cr.Cir.exec.go(f, funcs, in_func, s, st), P)) ->
  Lg.Tot.go(funcs, in_func, s, st, b, z => Q(z) & P(z), H):
  match t:
    case (+g, h):
      (g, vm.ok_and_inv(Cr.Cir.exec.go(g, funcs, in_func, s, st), Lg.Lim(st), b, Q, P, H, h, inv(g)))

# R.Same on stripped states gives SameFixed on the real ones
def vm.same_fixed_of(+crg1: List<&2, U32>, +crg2: List<&2, U32>, st: Cr.Cir.State, s1: Cr.Cir.State, +ws: List<&2, Nat>,
  +h: {R.Same(StripStateRegs(crg1, st), StripStateRegs(crg2, s1), ws) == True{} : Bool}) ->
  {SS.SameFixed(st, s1) == True{} : Bool}:
  match st s1:
    case Cr.Cir.State{_, _, _, _, +fi, +im, _, +lm, +in0, +ou, +on} Cr.Cir.State{_, _, _, _, +fi2, +im2, _, +lm2, +in2, +ou2, +on2}:
      +k0 = Lg.Regs.kept(crg1, crg2, ws, 0n)
      +a = U32.is_eq(lm2, lm)
      +b = Sd.Name.is_eq(in2, in0)
      +c = U32.is_eq(fi2, fi)
      +d = U32.is_eq(im2, im)
      +e = U32.is_eq(on2, on)
      +f = Sd.Name.is_eq(ou2, ou)
      +h5 = vm.and_l(k0 && a && b && c && d && e, f, h)
      +h4 = vm.and_l(k0 && a && b && c && d, e, h5)
      +h3 = vm.and_l(k0 && a && b && c, d, h4)
      +h2 = vm.and_l(k0 && a && b, c, h3)
      +h1 = vm.and_l(k0 && a, b, h2)
      vm.and_i(a && b && c && d && e, f,
        vm.and_i(a && b && c && d, e,
          vm.and_i(a && b && c, d,
            vm.and_i(a && b, c,
              vm.and_i(a, b, vm.and_r(k0, a, h1), vm.and_r(k0 && a, b, h2)),
              vm.and_r(k0 && a && b, c, h3)),
            vm.and_r(k0 && a && b && c, d, h4)),
          vm.and_r(k0 && a && b && c && d, e, h5)),
        vm.and_r(k0 && a && b && c && d && e, f, h))


# =============================================================================
# 4.8 CgH-level spec of M.dec (types; proof: sem_vm_dec.bend vmd.dec.cg_ok)
# =============================================================================
#
# the image agrees, and every image cell keeps its fields 0, 2 and 3
def DecIm(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells) -> Bool:
  I.ImgOK.agree(x, m, m2) && R.ImSame(Hp.Cx.im(x), m, m2)

# The VM post of R.dec.spec (dec.dec_spec_im), from S0: the head root goes, the
# kept cells keep their fields 0, 2 and 3, L shrinks to L2, the image agrees
# (DecIm) and the state does not grow or gain STATIC cells.
def DecB(+x: Hp.Cx, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +S0: Cr.Cir.State, +st2: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> {Hp.H(x, st2, L2, rs, fs, chs) && R.Kept(S0, st2, L2, []) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(S0)) && Nat.is_le(R.Stat(st2), R.Stat(S0)) &&
    DecIm(x, Lg.St.cells(S0), Lg.St.cells(st2)) == True{} : Bool}

# dec.dec_spec_im, as a premise (its proof is in Machine/routines/dec.bend)
def VmDecLaw(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+st:Cr.Cir.State -> @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+fs:List<&2, A.AF> ->
  @+chs:List<&2, Hp.Ch> -> @+r:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+hs:{Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool} ->
  @+hr:{Lg.Reg(st, r) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.dec(r), st, 0n, st2 => DecB(x, L, rs, fs, chs, st, st2), Lg.No)

# the real-state CgH post of M.dec (same fields as sem_expr.DecB, plus
# RefMetaOk on the new state); the roots keep their cells (SS.Kept)
def DecCgB(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State, +L: List<&2, U32>, +L2: List<&2, U32>,
  +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +s1: Cr.Cir.State) -> Bool:
  SS.CgH(x, meta, nregs, s1, L2, rs, sp, fs, chs) && SS.SameFixed(st, s1) &&
    I.ImgOK.agree(x, Lg.St.cells(st), Lg.St.cells(s1)) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(s1), Lg.St.next(st)) && Nat.is_le(R.Stat(s1), R.Stat(st)) && SS.Kept(st, s1, rs)

def CgDecPost(+x: Hp.Cx, +meta: Mc.Img.Trie, +nregs: Nat, +st: Cr.Cir.State,
  +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +sp: U32, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  s1: Cr.Cir.State) -> Type:
  &L2:List<&2, U32> -> ({DecCgB(x, meta, nregs, st, L, L2, rs, sp, fs, chs, s1) == True{} : Bool} &
    RefMetaOk(x, meta, Lg.St.cells(s1))) & {Lg.St.regs(s1) == Lg.St.regs(st) : List<&2, U32>}

# the lift of R.dec.spec: what sem_expr takes as a premise for M.dec
def CgDecOk(+extra: List<&2, Cr.Cir.Func>) -> Type:
  @+x:Hp.Cx -> @+meta:Mc.Img.Trie -> @+nregs:Nat -> @+st:Cr.Cir.State -> @+crg:List<&2, U32> ->
  @+L:List<&2, U32> -> @+rs:List<&2, Hp.Rt> -> @+sp:U32 -> @+fs:List<&2, A.AF> -> @+chs:List<&2, Hp.Ch> ->
  @+dst:Nat -> @+c:U32 -> @+d:Nat -> @+t:Bk.Term ->
  @+mp:MetaPrimOk(x, meta) ->
  @+rm:RefMetaOk(x, meta, Lg.St.cells(st)) ->
  @+hic:{Hp.ImgOK.cg(x, Lg.St.cells(st)) == True{} : Bool} ->
  @+hnr:{Nat.is_le(nregs, Lg.St.nregs(st)) == True{} : Bool} ->
  @+hcg:{SS.CgH(x, meta, nregs, st, L, Con{Hp.Rt{c, d, t}, rs}, sp, fs, chs) == True{} : Bool} ->
  @+hlen:{List.length(&2, U32, crg) == Mc.Mach.regs() : Nat} ->
  @+hsp:{List.get(&2, U32, crg, Mc.R.sp()) == Some{sp} : Maybe<&2, U32>} ->
  @+hc0:{List.get(&2, U32, crg, 0n) == Some{c} : Maybe<&2, U32>} ->
  @+hr:{Lg.Reg(st, dst) == Some{c} : Maybe<&2, U32>} ->
  Lg.Tot.go(R.Funcs(extra), True{}, Mc.M.dec(dst), st, 0n,
    s1 => CgDecPost(x, meta, nregs, st, L, rs, sp, fs, chs, s1), Lg.No)

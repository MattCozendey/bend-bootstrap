# compiler: layer B7, the proofs of the moves of mode 1 (M.ret) but the redexes
# =============================================================================
#
# One def per law of moves/spec.bend for M.ret's frames other than App's
# redexes: M.out, the swaps, Let, Tup a □, Rwt and Min a □.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../../../Wasm/impl.bend as Wa
import ../../need_big.bend as N
import ../../Cir/impl.bend as Cr
import ../../Cir/simulation_memory_bytes.bend as SB
import ../../Cir/simulation_numbers.bend as Z
import ../impl.bend as Mc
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
import ../heap/view.bend as HpV
import ../heap/count.bend as HpC
import ../image/impl.bend as IP
import ../routines/prims.bend as RP
import ../routines/nth.bend as RN
# TEMP: sibling workers updating dec/copy/walk
import ../routines/dec.bend as RD
import ../routines/copy.bend as RC
import ../routines/copy_slow.bend as RCS
# import ../routines/walk.bend as RW
import ../routines/out.bend as RO
import ../routines/input.bend as RI
import ../memory/impl.bend as MeP

# Nat arithmetic
# --------------

def rt.nat.le_0(a: Nat) -> {Nat.is_le(0n, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.nat.le_refl(a: Nat) -> {Nat.is_le(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      rt.nat.le_refl(p)

def rt.nat.le_trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(a, c) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      rt.nat.le_0(c)
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(1n+p, c) == True{} : Bool}, h1)
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_le(1n+p, 0n) == True{} : Bool}, h2)
    case 1n+p 1n+q 1n+r:
      rt.nat.le_trans(p, q, r, h1, h2)

def rt.nat.le_max_l(a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n _:
      rt.nat.le_0(Nat.max(0n, b))
    case 1n+p 0n:
      rt.nat.le_refl(p)
    case 1n+p 1n+q:
      rt.nat.le_max_l(p, q)

def rt.nat.le_max_r(+a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case _ 0n:
      rt.nat.le_0(Nat.max(a, 0n))
    case 0n 1n+q:
      rt.nat.le_refl(q)
    case 1n+p 1n+q:
      rt.nat.le_max_r(p, q)

def rt.nat.max_le(+a: Nat, +b: Nat, +c: Nat, +ha: {Nat.is_le(a, c) == True{} : Bool},
  +hb: {Nat.is_le(b, c) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), c) == True{} : Bool}:
  match a b c:
    case 0n 0n _:
      rt.nat.le_0(c)
    case 0n 1n+q _:
      hb
    case 1n+p 0n _:
      ha
    case 1n+p 1n+q 0n:
      K.bool.ff({Nat.is_le(Nat.max(1n+p, 1n+q), 0n) == True{} : Bool}, ha)
    case 1n+p 1n+q 1n+r:
      rt.nat.max_le(p, q, r, ha, hb)

def rt.nat.add_le_r(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      rt.nat.le_0(b)
    case 1n+p:
      rt.nat.add_le_r(p, b)

def rt.nat.le_succ(a: Nat) -> {Nat.is_le(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      rt.nat.le_succ(p)

def rt.nat.add_le_l(a: Nat, +b: Nat) -> {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      rt.nat.le_refl(b)
    case 1n++p:
      rt.nat.le_trans(b, Nat.add(p, b), 1n+Nat.add(p, b), rt.nat.add_le_l(p, b), rt.nat.le_succ(Nat.add(p, b)))

def rt.nat.add_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +h1: {Nat.is_le(a, b) == True{} : Bool},
  +h2: {Nat.is_le(c, d) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, d)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      h2
    case 0n 1n+q:
      rt.nat.le_trans(c, d, 1n+Nat.add(q, d), h2, rt.nat.add_le_l(1n+q, d))
    case 1n+p 0n:
      K.bool.ff({Nat.is_le(1n+Nat.add(p, c), d) == True{} : Bool}, h1)
    case 1n+p 1n+q:
      rt.nat.add_mono(p, q, c, d, h1, h2)

def rt.nat.mul_mono_r(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.mul(k, a), Nat.mul(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      rt.nat.add_mono(a, b, Nat.mul(p, a), Nat.mul(p, b), h, rt.nat.mul_mono_r(p, a, b, h))

def rt.nat.sub_zero_r(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.nat.sub_mono(+a: Nat, +b: Nat, +c: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}:
  match a b c:
    case 0n _ _:
      rt.nat.le_0(Nat.sub(b, c))
    case 1n+p 0n _:
      K.bool.ff({Nat.is_le(Nat.sub(1n+p, c), Nat.sub(0n, c)) == True{} : Bool}, h)
    case 1n+p 1n+q 0n:
      h
    case 1n+p 1n+q 1n+k:
      rt.nat.sub_mono(p, q, k, h)

def rt.nat.max_zero_r(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.nat.sub_max(+a: Nat, +b: Nat, +c: Nat) ->
  {Nat.sub(Nat.max(a, b), c) == Nat.max(Nat.sub(a, c), Nat.sub(b, c)) : Nat}:
  match a b c:
    case 0n 0n _:
      {==}
    case 0n 1n+q 0n:
      {==}
    case 1n+p 0n 0n:
      {==}
    case 1n+p 1n+q 0n:
      {==}
    case 0n 1n+q 1n+k:
      {==}
    case 1n+p 0n 1n+k:
      Equal.sym(Nat, Nat.max(Nat.sub(p, k), 0n), Nat.sub(p, k), rt.nat.max_zero_r(Nat.sub(p, k)))
    case 1n+p 1n+q 1n+k:
      rt.nat.sub_max(p, q, k)

def rt.nat.sub_add(c: Nat, a: Nat) -> {Nat.sub(Nat.add(c, a), c) == a : Nat}:
  match c:
    case 0n:
      rt.nat.sub_zero_r(a)
    case 1n+p:
      rt.nat.sub_add(p, a)

def rt.nat.add_succ_r(a: Nat, +b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 1n+b), 1n+Nat.add(p, b), rt.nat.add_succ_r(p, b))

def rt.nat.add_zero_r(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, rt.nat.add_zero_r(p))

# Bool, Maybe, U32 helpers
# ------------------------

def rt.beq_eq(a: Bool, b: Bool, +h: {Hp.V.beq(a, b) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.bool.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def rt.mb_eq(r: Maybe<&2, U32>, +v: U32, +h: {I.Mb.is(r, v) == True{} : Bool}) -> {r == Some{v} : Maybe<&2, U32>}:
  match r:
    case Some{+u}:
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, u, v, SB.U32.eq(u, v, h))
    case None{}:
      K.bool.ff({None{} == Some{v} : Maybe<&2, U32>}, h)

def rt.reg_val(+st: Cr.Cir.State, +r: Nat, +v: U32, +h: {Lg.Reg(st, r) == Some{v} : Maybe<&2, U32>}) ->
  {Lg.St.reg(st, r) == v : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(st, r), Some{v}, h)

def rt.cmp.not_lt_zero.fin(b: Bool, c: Cmp, +hc: {Cmp.is_lt(c) == False{} : Bool}) ->
  {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == False{} : Bool}:
  match b c:
    case False{} LT{}:
      hc
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} LT{}:
      hc
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}

def rt.word.not_lt_zero(+n: Nat, +w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, K.word.zero(n))) == False{} : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          rt.cmp.not_lt_zero.fin(b, Word.cmp(p, t, K.word.zero(p)), rt.word.not_lt_zero(p, t))

def rt.u32.not_lt_zero(+a: U32) -> {U32.is_lt(a, 0) == False{} : Bool}:
  match a:
    case U32{+w}:
      rt.word.not_lt_zero(32n, w)

def rt.cmp.le_of_not_lt(c: Cmp, +hn: {Cmp.is_lt(c) == False{} : Bool}, +hl: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      K.bool.tf({False{} == True{} : Bool}, hn)
    case EQ{}:
      {==}
    case GT{}:
      K.bool.ff({False{} == True{} : Bool}, hl)

def rt.u32.le_zero(+a: U32, +h: {U32.is_le(a, 0) == True{} : Bool}) -> {a == 0 : U32}:
  K.u32.is_zero_t(a, rt.cmp.le_of_not_lt(U32.cmp(a, 0), rt.u32.not_lt_zero(a), h))

# a < b and b <= c implies c != 0
def rt.u32.ne_zero(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_zero(c) == False{} : Bool}:
  K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
    hz =>
      +ec = K.u32.is_zero_t(c, hz)
      +h2z = Equal.trans(Bool, U32.is_le(b, 0), U32.is_le(b, c), True{},
        Equal.cong(U32, Bool, z => U32.is_le(b, z), 0, c, Equal.sym(U32, c, 0, ec)), h2)
      +eb = rt.u32.le_zero(b, h2z)
      +h1z = Equal.trans(Bool, U32.is_lt(a, 0), U32.is_lt(a, b), True{},
        Equal.cong(U32, Bool, z => U32.is_lt(a, z), 0, b, Equal.sym(U32, b, 0, eb)), h1)
      K.bool.tf2({U32.is_zero(c) == False{} : Bool}, U32.is_lt(a, 0), h1z, rt.u32.not_lt_zero(a)),
    hf => hf)

# Same / Regs.kept helpers
# ------------------------

def rt.regs.kept_get(rs: List<&2, U32>, rs2: List<&2, U32>, +ws: List<&2, Nat>, +i: Nat, r: Nat,
  +hk: {Lg.Regs.kept(rs, rs2, ws, i) == True{} : Bool},
  +hw: {K.Has(ws, Nat.add(i, r)) == False{} : Bool}) ->
  {List.get(&2, U32, rs2, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}:
  match rs rs2 r:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} _:
      K.bool.ff({List.get(&2, U32, rs2, r) == List.get(&2, U32, Nil{}, r) : Maybe<&2, U32>}, hk)
    case Con{_, _} Nil{} _:
      K.bool.ff({List.get(&2, U32, Nil{}, r) == List.get(&2, U32, rs, r) : Maybe<&2, U32>}, hk)
    case Con{+x, +xr} Con{+y, +yr} 0n:
      +hxy = K.bool.and_l(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hwi = Equal.trans(Bool, K.Has(ws, i), K.Has(ws, Nat.add(i, 0n)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), i, Nat.add(i, 0n), Equal.sym(Nat, Nat.add(i, 0n), i, rt.nat.add_zero_r(i))), hw)
      +eqxy = Equal.trans(Bool, U32.is_eq(x, y), Bool.or(K.Has(ws, i), U32.is_eq(x, y)), True{},
        Equal.cong(Bool, Bool, z => Bool.or(z, U32.is_eq(x, y)), False{}, K.Has(ws, i), Equal.sym(Bool, K.Has(ws, i), False{}, hwi)), hxy)
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, y, x, Equal.sym(U32, x, y, SB.U32.eq(x, y, eqxy)))
    case Con{+x, +xr} Con{+y, +yr} 1n++p:
      +hrst = K.bool.and_r(K.Has(ws, i) || U32.is_eq(x, y), Lg.Regs.kept(xr, yr, ws, 1n+i), hk)
      +hw2 = Equal.trans(Bool, K.Has(ws, 1n+Nat.add(i, p)), K.Has(ws, Nat.add(i, 1n+p)), False{},
        Equal.cong(Nat, Bool, z => K.Has(ws, z), 1n+Nat.add(i, p), Nat.add(i, 1n+p),
          Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), rt.nat.add_succ_r(i, p))), hw)
      rt.regs.kept_get(xr, yr, ws, 1n+i, p, hrst, hw2)

def rt.reg.eval_get(st: Cr.Cir.State, +r: Nat) -> {Lg.Reg(st, r) == List.get(&2, U32, Lg.St.regs(st), r) : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.same.regs(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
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

def rt.same.first(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>,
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
  +hf = K.bool.and_r(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n) && U32.is_eq(Lg.St.limit(st2), Lg.St.limit(st)) &&
    Sd.Name.is_eq(Lg.St.input(st2), Lg.St.input(st)), U32.is_eq(Lg.St.first(st2), Lg.St.first(st)), s4)
  SB.U32.eq(Lg.St.first(st2), Lg.St.first(st), hf)

def rt.same.reg(+st: Cr.Cir.State, +st2: Cr.Cir.State, +ws: List<&2, Nat>, +r: Nat,
  +hs: {R.Same(st, st2, ws) == True{} : Bool}, +hw: {K.Has(ws, r) == False{} : Bool}) ->
  {Lg.Reg(st2, r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, r), List.get(&2, U32, Lg.St.regs(st2), r), Lg.Reg(st, r),
    rt.reg.eval_get(st2, r),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), r), List.get(&2, U32, Lg.St.regs(st), r), Lg.Reg(st, r),
      rt.regs.kept_get(Lg.St.regs(st), Lg.St.regs(st2), ws, 0n, r, rt.same.regs(st, st2, ws, hs), hw),
      Equal.sym(Maybe<&2, U32>, Lg.Reg(st, r), List.get(&2, U32, Lg.St.regs(st), r), rt.reg.eval_get(st, r))))

# State accessors after St.set
# ----------------------------

def rt.first.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.first(Lg.St.set(st, r, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.image.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.stat.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Me.Stat(Lg.St.set(st, r, v)) == Me.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.mem.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Me.Mem.cells(Lg.St.set(st, r, v)) == Me.Mem.cells(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.is_cell.set(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

# Expression evaluation helpers
# -----------------------------

def rt.eval.field(+k: Nat, +c: Cr.Cir.Expr, st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, c), st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}), Some{i}, hc) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def rt.eval.op(+o: Cr.Cir.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +x: U32, +y: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{x} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{y} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Cr.Cir.op.eval(o, x, y)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{x}, ha) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Cr.Cir.op.eval(o, x, y)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{y}, hb) : {Cr.Cir.eval.op(o, Some{x}, _) == Some{Cr.Cir.op.eval(o, x, y)} : Maybe<&2, U32>}
  {==}

def rt.eval.eqz(+a: Cr.Cir.Expr, +st: Cr.Cir.State, +x: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{x} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.eqz{a}, st) == Some{Bool.to_u32(U32.is_zero(x))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{x}, ha) : {Cr.Cir.eval.eqz(_) == Some{Bool.to_u32(U32.is_zero(x))} : Maybe<&2, U32>}
  {==}

def rt.eval.tag(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.tag(c), st) == Some{Hp.Tg(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  rt.eval.op(Cr.Cir.Op.and{}, Mc.M.f(0n, c), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    rt.eval.field(0n, c, st, i, hc, hi), {==})

def rt.eval.q(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(c), st) == Some{Hp.Qn(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +hsh = rt.eval.op(Cr.Cir.Op.shr_u{}, Mc.M.f(0n, c), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), i), 6,
    rt.eval.field(0n, c, st, i, hc, hi), {==})
  rt.eval.op(Cr.Cir.Op.and{}, Mc.M.shr(Mc.M.f(0n, c), Mc.M.c(6)), Mc.M.c(3), st, U32.shrn(Hp.Fd(0n, Lg.St.cells(st), i), 6n), 3,
    hsh, {==})

def rt.eval.flag(+c: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(c, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), i, fl))} : Maybe<&2, U32>}:
  +ha = rt.eval.op(Cr.Cir.Op.and{}, Mc.M.f(0n, c), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), i), fl,
    rt.eval.field(0n, c, st, i, hc, hi), {==})
  rt.eval.op(Cr.Cir.Op.ne{}, Mc.M.and(Mc.M.f(0n, c), Mc.M.c(fl)), Mc.M.c(0), st, U32.and(Hp.Fd(0n, Lg.St.cells(st), i), fl), 0,
    ha, {==})

# Extracting pieces of H
# ----------------------

def rt.h.room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  +h3 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)
  +h2 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), h3)
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), h2)

def rt.h.fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), rt.h.room(x, st, L, rs, fs, chs, h))

def rt.h.frs(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Frs(fs, x, st) == True{} : Bool}:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)

def rt.h.rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +h6 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)
  +h5 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), h6)
  +h4 = K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st),
    Hp.Frs(fs, x, st), h5)
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), h4)

def rt.h.cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  K.bool.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) &&
    Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)

def rt.fix.nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +hn = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hn)

def rt.fix.im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +f6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  +f5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), f6)
  +f4 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f5)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), f4)

def rt.reg_lt(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +hf: {Hp.Fix(x, st) == True{} : Bool},
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) == True{} : Bool}) -> {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(r, Lg.St.nregs(st)), Nat.is_lt(r, Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(r, z), Lg.St.nregs(st), Mc.Mach.regs(), rt.fix.nregs(x, st, hf)), hr)

# Next.mem when next and first are unchanged and Stat did not grow
# ----------------------------------------------------------------

def rt.next_mem_eq(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +st2: Cr.Cir.State,
  +hs: {Nat.is_le(Me.Stat(st2), Me.Stat(st)) == True{} : Bool},
  +hn: {Lg.St.next(st2) == Lg.St.next(st) : U32},
  +hf: {Lg.St.first(st2) == Lg.St.first(st) : U32}) -> {Mv.Next.mem(x, st, s, st2) == True{} : Bool}:
  +em = Equal.trans(Nat, Me.Mem.cells(st2), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st2))), Me.Mem.cells(st),
    Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Lg.St.first(st2))), Lg.St.next(st2), Lg.St.next(st), hn),
    Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(z)), Lg.St.first(st2), Lg.St.first(st), hf))
  +hl = Equal.trans(Bool, Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))),
    Nat.is_le(Me.Mem.cells(st), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))), Me.Mem.cells(st2), Me.Mem.cells(st), em),
    rt.nat.le_max_l(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s)))
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)),
    Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), Me.Need(Hp.Cx.ds(x), st, s))), hs, hl)

# Generalized WP/Tot helpers and universal switch rule
# ----------------------------------------------------

def rt.wp.set.with(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hr: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: K(H, Lg.St.set(st, r, v))) -> Lg.WP.with(funcs, Cr.Cir.Stmt.set{r, e}, b, K, H, st):
  %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.set(r, Cr.Cir.eval.in(False{}, e, st), st), Cr.Cir.Out.next{Lg.St.set(st, r, v)},
    Lg.exec.set(0n, r, e, st, v, he, hr)) : Lg.WP.ok(_, Lg.Lim(st), b, K, H)
  q

def rt.wp.halt.with(+funcs: List<&2, Cr.Cir.Func>, +k: U32, +st: Cr.Cir.State, +b: Nat,
  -K: (U32 -> Cr.Cir.State -> Type) -> Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  h: H(k, st)) -> Lg.WP.with(funcs, Cr.Cir.Stmt.halt{k}, b, K, H, st):
  h

def rt.exec_br_table(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +e: Cr.Cir.Expr, +n: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.br_table{e, n}, st) == Cr.Cir.exec.br_table(Cr.Cir.eval.in(False{}, e, st), n, st) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.exec_arm(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +body: Cr.Cir.Stmt, +rem: Nat, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, body, rem}, st) ==
    Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, body, t)) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.exec_switch_end(f: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt, +st: Cr.Cir.State) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{inner, other}, st) ==
    Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, False{}, inner, st), t => Cr.Cir.exec.go(f, funcs, False{}, other, t)) : Cr.Cir.Out}:
  match f:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.switch.pick(cases: List<&2, Cr.Cir.Stmt>, other: Cr.Cir.Stmt, idx: Nat) -> Cr.Cir.Stmt:
  match cases idx:
    case Nil{} _:
      other
    case Con{s, _} 0n:
      s
    case Con{_, rest} 1n+p:
      rt.switch.pick(rest, other, p)

def rt.br_table_le(n: Nat, +v: U32, +acc: Nat) ->
  {Nat.is_le(Cr.Cir.br_table.target(n, v, acc), Nat.add(acc, n)) == True{} : Bool}:
  match n:
    case 0n:
      %Equal.sym(Nat, Nat.add(acc, 0n), acc, rt.nat.add_zero_r(acc)) : {Nat.is_le(acc, _) == True{} : Bool}
      rt.nat.le_refl(acc)
    case 1n++p:
      K.bool.case(U32.is_zero(v),
        {Nat.is_le(Bool.pick(Nat, U32.is_zero(v), acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p)) == True{} : Bool},
        hz =>
          %Equal.sym(Bool, U32.is_zero(v), True{}, hz) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p)) == True{} : Bool}
          rt.nat.add_le_r(acc, 1n+p),
        hf =>
          %Equal.sym(Bool, U32.is_zero(v), False{}, hf) :
            {Nat.is_le(Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)), Nat.add(acc, 1n+p)) == True{} : Bool}
          %Equal.sym(Nat, Nat.add(acc, 1n+p), 1n+Nat.add(acc, p), rt.nat.add_succ_r(acc, p)) :
            {Nat.is_le(Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), _) == True{} : Bool}
          rt.br_table_le(p, U32.sub(v, 1), 1n+acc))

def rt.wrap.after_br(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +f: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +st2: Cr.Cir.State,
  +h: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, cases), st2} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), st) == Cr.Cir.Out.br{0n, st2} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      h
    case Con{+s, +rest}:
      +rem = {1n+List.length(&2, Cr.Cir.Stmt, rest) : Nat}
      +h1 = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.Out.br{List.length(&2, Cr.Cir.Stmt, rest), st2},
        rt.exec_arm(f, funcs, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out,
          z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
          Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.br{rem, st2}, h))
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest), rt.nat.sub_zero_r(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, rem}, _), st) == Cr.Cir.Out.br{0n, st2} : Cr.Cir.Out}
      rt.wrap.after_br(rest, Cr.Cir.Stmt.arm{inner, s, rem}, f, funcs, st, st2, h1)

def rt.wrap.after_halt(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +f: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State, +k: U32, +st2: Cr.Cir.State,
  +h: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.Out.halt{k, st2} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), st) == Cr.Cir.Out.halt{k, st2} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      h
    case Con{+s, +rest}:
      +rem = {1n+List.length(&2, Cr.Cir.Stmt, rest) : Nat}
      +h1 = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.Out.halt{k, st2},
        rt.exec_arm(f, funcs, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out,
          z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
          Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.halt{k, st2}, h))
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest), rt.nat.sub_zero_r(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, rem}, _), st) == Cr.Cir.Out.halt{k, st2} : Cr.Cir.Out}
      rt.wrap.after_halt(rest, Cr.Cir.Stmt.arm{inner, s, rem}, f, funcs, st, k, st2, h1)

def rt.wrap.after_oom(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +f: Nat, +funcs: List<&2, Cr.Cir.Func>,
  +st: Cr.Cir.State,
  +h: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}:
  match cases:
    case Nil{}:
      h
    case Con{+s, +rest}:
      +rem = {1n+List.length(&2, Cr.Cir.Stmt, rest) : Nat}
      +h1 = Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.Out.out_of_memory{},
        rt.exec_arm(f, funcs, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out,
          z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
          Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.out_of_memory{}, h))
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest), rt.nat.sub_zero_r(List.length(&2, Cr.Cir.Stmt, rest))) :
        {Cr.Cir.exec.go(f, funcs, False{}, Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, rem}, _), st) == Cr.Cir.Out.out_of_memory{} : Cr.Cir.Out}
      rt.wrap.after_oom(rest, Cr.Cir.Stmt.arm{inner, s, rem}, f, funcs, st, h1)

def rt.exit_block_ok(r: Cr.Cir.Out, +lim: Nat, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  hok: Lg.Ok(r, lim, b, Q, H)) -> Lg.Ok(Cr.Cir.exec.exit_block(r), lim, b, Q, H):
  match r hok:
    case Cr.Cir.Out.next{_} q:
      q
    case Cr.Cir.Out.br{_, _} e:
      Empty.absurd(Lg.Ok(Cr.Cir.exec.exit_block(r), lim, b, Q, H), e)
    case Cr.Cir.Out.halt{_, _} h:
      h
    case Cr.Cir.Out.out_of_memory{} h:
      h
    case Cr.Cir.Out.trap{} e:
      Empty.absurd(Empty, e)
    case Cr.Cir.Out.not_done{} e:
      Empty.absurd(Empty, e)

def rt.wrap.arm_hit.go(+s: Cr.Cir.Stmt, +rest: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  r: Cr.Cir.Out,
  harm: {Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, st) ==
    Cr.Cir.exec.arm.after(r, 1n+List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Out},
  hok: Lg.Ok(r, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, False{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, List.length(&2, Cr.Cir.Stmt, rest)), other}, st),
    Lg.Lim(st), b, Q, H):
  match r harm hok:
    case Cr.Cir.Out.next{+st2} h1 q:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      +w = {Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Stmt}
      +hw = rt.wrap.after_br(rest, arm, f, funcs, st, st2, h1)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{w, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, False{}, w, st), t => Cr.Cir.exec.go(f, funcs, False{}, other, t)),
        rt.exec_switch_end(f, funcs, w, other, st)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, w, st), Cr.Cir.Out.br{0n, st2}, hw) :
        Lg.Ok(Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(f, funcs, False{}, other, t)), Lg.Lim(st), b, Q, H)
      q
    case Cr.Cir.Out.br{_, _} _ e:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)), other}, st), Lg.Lim(st), b, Q, H), e)
    case Cr.Cir.Out.halt{+k, +st2} h1 h:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      +w = {Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Stmt}
      +hw = rt.wrap.after_halt(rest, arm, f, funcs, st, k, st2, h1)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{w, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, False{}, w, st), t => Cr.Cir.exec.go(f, funcs, False{}, other, t)),
        rt.exec_switch_end(f, funcs, w, other, st)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, w, st), Cr.Cir.Out.halt{k, st2}, hw) :
        Lg.Ok(Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(f, funcs, False{}, other, t)), Lg.Lim(st), b, Q, H)
      h
    case Cr.Cir.Out.out_of_memory{} h1 h:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      +w = {Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)) : Cr.Cir.Stmt}
      +hw = rt.wrap.after_oom(rest, arm, f, funcs, st, h1)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{w, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, False{}, w, st), t => Cr.Cir.exec.go(f, funcs, False{}, other, t)),
        rt.exec_switch_end(f, funcs, w, other, st)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, w, st), Cr.Cir.Out.out_of_memory{}, hw) :
        Lg.Ok(Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(f, funcs, False{}, other, t)), Lg.Lim(st), b, Q, H)
      h
    case Cr.Cir.Out.trap{} _ e:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)), other}, st), Lg.Lim(st), b, Q, H), e)
    case Cr.Cir.Out.not_done{} _ e:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      Empty.absurd(Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm, List.length(&2, Cr.Cir.Stmt, rest)), other}, st), Lg.Lim(st), b, Q, H), e)

def rt.wrap.arm_hit(+s: Cr.Cir.Stmt, +rest: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +r: Cr.Cir.Out,
  +hr: {Cr.Cir.exec.go(f, funcs, False{}, s, st) == r : Cr.Cir.Out},
  +hinner: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.Out.next{st} : Cr.Cir.Out},
  hok: Lg.Ok(r, Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, False{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, List.length(&2, Cr.Cir.Stmt, rest)), other}, st),
    Lg.Lim(st), b, Q, H):
  +rem = {1n+List.length(&2, Cr.Cir.Stmt, rest) : Nat}
  +arm = {Cr.Cir.Stmt.arm{inner, s, rem} : Cr.Cir.Stmt}
  +harm = Equal.trans(Cr.Cir.Out,
    Cr.Cir.exec.go(f, funcs, False{}, arm, st),
    Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
    Cr.Cir.exec.arm.after(r, rem),
    rt.exec_arm(f, funcs, inner, s, rem, st),
    Equal.trans(Cr.Cir.Out,
      Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
      Cr.Cir.exec.arm.after(Cr.Cir.exec.go(f, funcs, False{}, s, st), rem),
      Cr.Cir.exec.arm.after(r, rem),
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.next{st}, hinner),
      Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm.after(z, rem),
        Cr.Cir.exec.go(f, funcs, False{}, s, st), r, hr)))
  rt.wrap.arm_hit.go(s, rest, inner, other, f, funcs, st, b, Q, H, r, harm, hok)

def rt.arm_peel_br(+f: Nat, +funcs: List<&2, Cr.Cir.Func>, +inner: Cr.Cir.Stmt, +s: Cr.Cir.Stmt, +rem: Nat,
  +st: Cr.Cir.State, p: Nat,
  h: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.Out.br{p, st} : Cr.Cir.Out}) ->
  {Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st) == Cr.Cir.exec.br_depth(p, st) : Cr.Cir.Out}:
  match p h:
    case 0n h0:
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.Out.next{st},
        rt.exec_arm(f, funcs, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
          Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.br{0n, st}, h0))
    case 1n+k h0:
      Equal.trans(Cr.Cir.Out,
        Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.arm{inner, s, rem}, st),
        Cr.Cir.exec.arm(Cr.Cir.exec.go(f, funcs, False{}, inner, st), rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
        Cr.Cir.Out.br{k, st},
        rt.exec_arm(f, funcs, inner, s, rem, st),
        Equal.cong(Cr.Cir.Out, Cr.Cir.Out, z => Cr.Cir.exec.arm(z, rem, t => Cr.Cir.exec.go(f, funcs, False{}, s, t)),
          Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.br{1n+k, st}, h0))

def rt.wrap.dispatch(cases: List<&2, Cr.Cir.Stmt>, +inner: Cr.Cir.Stmt, +other: Cr.Cir.Stmt,
  +f: Nat, +funcs: List<&2, Cr.Cir.Func>, +st: Cr.Cir.State, idx: Nat, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hle: {Nat.is_le(idx, List.length(&2, Cr.Cir.Stmt, cases)) == True{} : Bool},
  +hinner: {Cr.Cir.exec.go(f, funcs, False{}, inner, st) == Cr.Cir.exec.br_depth(idx, st) : Cr.Cir.Out},
  hok: Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, rt.switch.pick(cases, other, idx), st), Lg.Lim(st), b, Q, H)) ->
  Lg.Ok(Cr.Cir.exec.go(f, funcs, False{},
    Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(cases, inner, List.length(&2, Cr.Cir.Stmt, cases)), other}, st),
    Lg.Lim(st), b, Q, H):
  match cases idx hle hinner hok:
    case Nil{} 0n _ h1 h2:
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{inner, other}, st),
        Cr.Cir.exec.switch_end(Cr.Cir.exec.go(f, funcs, False{}, inner, st), t => Cr.Cir.exec.go(f, funcs, False{}, other, t)),
        rt.exec_switch_end(f, funcs, inner, other, st)) : Lg.Ok(_, Lg.Lim(st), b, Q, H)
      %Equal.sym(Cr.Cir.Out, Cr.Cir.exec.go(f, funcs, False{}, inner, st), Cr.Cir.Out.next{st}, h1) :
        Lg.Ok(Cr.Cir.exec.switch_end(_, t => Cr.Cir.exec.go(f, funcs, False{}, other, t)), Lg.Lim(st), b, Q, H)
      rt.exit_block_ok(Cr.Cir.exec.go(f, funcs, False{}, other, st), Lg.Lim(st), b, Q, H, h2)
    case Nil{} 1n+_ h0 _ _:
      K.bool.ff(Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{inner, other}, st), Lg.Lim(st), b, Q, H), h0)
    case Con{+s, +rest} 0n _ h1 h2:
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest), rt.nat.sub_zero_r(List.length(&2, Cr.Cir.Stmt, rest))) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)}, _), other}, st), Lg.Lim(st), b, Q, H)
      rt.wrap.arm_hit(s, rest, inner, other, f, funcs, st, b, Q, H, Cr.Cir.exec.go(f, funcs, False{}, s, st), {==}, h1, h2)
    case Con{+s, +rest} 1n+(+p) h0 h1 h2:
      +arm = {Cr.Cir.Stmt.arm{inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest)} : Cr.Cir.Stmt}
      %Equal.sym(Nat, Nat.sub(List.length(&2, Cr.Cir.Stmt, rest), 0n), List.length(&2, Cr.Cir.Stmt, rest), rt.nat.sub_zero_r(List.length(&2, Cr.Cir.Stmt, rest))) :
        Lg.Ok(Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.switch_end{Mc.M.switch.wrap(rest, arm, _), other}, st), Lg.Lim(st), b, Q, H)
      rt.wrap.dispatch(rest, arm, other, f, funcs, st, p, b, Q, H, h0,
        rt.arm_peel_br(f, funcs, inner, s, 1n+List.length(&2, Cr.Cir.Stmt, rest), st, p, h1), h2)

def rt.tot.switch(+funcs: List<&2, Cr.Cir.Func>, +e: Cr.Cir.Expr, +cases: List<&2, Cr.Cir.Stmt>, +other: Cr.Cir.Stmt,
  +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  t: Lg.Tot.with(funcs, rt.switch.pick(cases, other, Cr.Cir.br_table.target(List.length(&2, Cr.Cir.Stmt, cases), v, 0n)), st, b, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.switch(e, cases, other), st, b, Q, H):
  (+f, hok) = t
  +n = List.length(&2, Cr.Cir.Stmt, cases)
  +idx = Cr.Cir.br_table.target(n, v, 0n)
  +hbt = Equal.trans(Cr.Cir.Out,
    Cr.Cir.exec.go(f, funcs, False{}, Cr.Cir.Stmt.br_table{e, n}, st),
    Cr.Cir.exec.br_table(Cr.Cir.eval.in(False{}, e, st), n, st),
    Cr.Cir.exec.br_depth(idx, st),
    rt.exec_br_table(f, funcs, e, n, st),
    Equal.cong(Maybe<&2, U32>, Cr.Cir.Out, z => Cr.Cir.exec.br_table(z, n, st),
      Cr.Cir.eval.in(False{}, e, st), Some{v}, he))
  (f, rt.wrap.dispatch(cases, Cr.Cir.Stmt.br_table{e, n}, other, f, funcs, st, idx, b, Q, H,
    rt.br_table_le(n, v, 0n), hbt, hok))

def rt.keep_ij.go(+st: Cr.Cir.State, +s: Cr.Cir.Stmt, -Q: Cr.Cir.State -> Type,
  +hij: {Lg.Reg(st, Mc.R.ij()) == Some{0} : Maybe<&2, U32>},
  +hno: {K.Has(Lg.Cir.writes(s), Mc.R.ij()) == False{} : Bool},
  +st2: Cr.Cir.State,
  res: Q(st2) & ({Lg.St.kept(st, st2, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed})) ->
  Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}:
  (q, p) = res
  (+hkept, _) = p
  +hrk = K.bool.and_l(Lg.Regs.kept(Lg.St.regs(st), Lg.St.regs(st2), Lg.Cir.writes(s), 0n), U32.is_le(Lg.St.next(st), Lg.St.next(st2)), hkept)
  +eij = Equal.trans(Maybe<&2, U32>, Lg.Reg(st2, Mc.R.ij()), List.get(&2, U32, Lg.St.regs(st2), Mc.R.ij()), Some{0},
    rt.reg.eval_get(st2, Mc.R.ij()),
    Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st2), Mc.R.ij()), List.get(&2, U32, Lg.St.regs(st), Mc.R.ij()), Some{0},
      rt.regs.kept_get(Lg.St.regs(st), Lg.St.regs(st2), Lg.Cir.writes(s), 0n, Mc.R.ij(), hrk, hno),
      Equal.trans(Maybe<&2, U32>, List.get(&2, U32, Lg.St.regs(st), Mc.R.ij()), Lg.Reg(st, Mc.R.ij()), Some{0},
        Equal.sym(Maybe<&2, U32>, Lg.Reg(st, Mc.R.ij()), List.get(&2, U32, Lg.St.regs(st), Mc.R.ij()), rt.reg.eval_get(st, Mc.R.ij())), hij)))
  (q, eij)

# Keep R.ij == Some{0} across any statement that does not write R.ij
def rt.keep_ij(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hij: {Lg.Reg(st, Mc.R.ij()) == Some{0} : Maybe<&2, U32>},
  +hno: {K.Has(Lg.Cir.writes(s), Mc.R.ij()) == False{} : Bool},
  t: Lg.Tot.with(funcs, s, st, b, Q, H)) ->
  Lg.Tot.with(funcs, s, st, b, st2 => Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, H):
  Lg.tot.wk.go(funcs, False{}, s, st, b, b,
    st2 => Q(st2) & ({Lg.St.kept(st, st2, Lg.Cir.writes(s)) == True{} : Bool} & {Lg.St.fixed(st2) == Lg.St.fixed(st) : Lg.St.Fixed}),
    st2 => Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, H, H,
    rt.nat.le_refl(b),
    st2 => res => rt.keep_ij.go(st, s, Q, hij, hno, st2, res),
    k => y => h => h,
    Lg.tot.frame.go(funcs, False{}, s, st, b, Q, H, t))

# M.ret entry for non-empty frame stack
# -------------------------------------

def rt.ret.arms() -> List<&2, Cr.Cir.Stmt>:
  [Mc.M.ret.app_arg(),
   Mc.M.ret.app_arg(),
   Mc.M.do([
     Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
     Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())),
     Mc.M.pop(),
     Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
   Mc.M.ret.let(),
   Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
   Mc.M.ret.tup(),
   Mc.M.ret.rwt(),
   Mc.M.swap(Mc.M.c(Mc.K.min_a())),
   Mc.M.ret.min()]

def rt.ret.switch() -> Cr.Cir.Stmt:
  Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), rt.ret.arms(), Mc.M.halt(2))

def rt.st1(+st: Cr.Cir.State) -> Cr.Cir.State:
  Lg.St.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))

def rt.st2(+st: Cr.Cir.State, +tg: U32) -> Cr.Cir.State:
  Lg.St.set(rt.st1(st), Mc.R.tag(), tg)

def rt.st2b(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> Cr.Cir.State:
  Lg.St.set(rt.st2(st, tg), Mc.R.q(), qv)

def rt.st3(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> Cr.Cir.State:
  Lg.St.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0)

def rt.st3.cells(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.cells(rt.st3(st, tg, qv)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st3(st, tg, qv)), Lg.St.cells(rt.st2b(st, tg, qv)), Lg.St.cells(st),
    Lg.cells.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st2b(st, tg, qv)), Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(st),
      Lg.cells.set(rt.st2(st, tg), Mc.R.q(), qv),
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(rt.st1(st)), Lg.St.cells(st),
        Lg.cells.set(rt.st1(st), Mc.R.tag(), tg), Lg.cells.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())))))

def rt.st3.next(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.next(rt.st3(st, tg, qv)) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(rt.st3(st, tg, qv)), Lg.St.next(rt.st2b(st, tg, qv)), Lg.St.next(st),
    Lg.next.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0),
    Equal.trans(U32, Lg.St.next(rt.st2b(st, tg, qv)), Lg.St.next(rt.st2(st, tg)), Lg.St.next(st),
      Lg.next.set(rt.st2(st, tg), Mc.R.q(), qv),
      Equal.trans(U32, Lg.St.next(rt.st2(st, tg)), Lg.St.next(rt.st1(st)), Lg.St.next(st),
        Lg.next.set(rt.st1(st), Mc.R.tag(), tg), Lg.next.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())))))

def rt.st3.first(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.first(rt.st3(st, tg, qv)) == Lg.St.first(st) : U32}:
  Equal.trans(U32, Lg.St.first(rt.st3(st, tg, qv)), Lg.St.first(rt.st2b(st, tg, qv)), Lg.St.first(st),
    rt.first.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0),
    Equal.trans(U32, Lg.St.first(rt.st2b(st, tg, qv)), Lg.St.first(rt.st2(st, tg)), Lg.St.first(st),
      rt.first.set(rt.st2(st, tg), Mc.R.q(), qv),
      Equal.trans(U32, Lg.St.first(rt.st2(st, tg)), Lg.St.first(rt.st1(st)), Lg.St.first(st),
        rt.first.set(rt.st1(st), Mc.R.tag(), tg), rt.first.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())))))

def rt.st3.stat(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Me.Stat(rt.st3(st, tg, qv)) == Me.Stat(st) : Nat}:
  Equal.trans(Nat, Me.Stat(rt.st3(st, tg, qv)), Me.Stat(rt.st2b(st, tg, qv)), Me.Stat(st),
    rt.stat.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0),
    Equal.trans(Nat, Me.Stat(rt.st2b(st, tg, qv)), Me.Stat(rt.st2(st, tg)), Me.Stat(st),
      rt.stat.set(rt.st2(st, tg), Mc.R.q(), qv),
      Equal.trans(Nat, Me.Stat(rt.st2(st, tg)), Me.Stat(rt.st1(st)), Me.Stat(st),
        rt.stat.set(rt.st1(st), Mc.R.tag(), tg), rt.stat.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())))))

def rt.st3.nregs(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.nregs(rt.st3(st, tg, qv)) == Lg.St.nregs(st) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(rt.st3(st, tg, qv)), Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(st),
    Lg.nregs.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0),
    Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(st),
      Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv),
      Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st),
        Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())))))

def rt.st3.is_cell(+st: Cr.Cir.State, +tg: U32, +qv: U32, +c: U32) ->
  {Lg.St.is_cell(rt.st3(st, tg, qv), c) == Lg.St.is_cell(st, c) : Bool}:
  Equal.trans(Bool, Lg.St.is_cell(rt.st3(st, tg, qv), c), Lg.St.is_cell(rt.st2b(st, tg, qv), c), Lg.St.is_cell(st, c),
    rt.is_cell.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, c),
    Equal.trans(Bool, Lg.St.is_cell(rt.st2b(st, tg, qv), c), Lg.St.is_cell(rt.st2(st, tg), c), Lg.St.is_cell(st, c),
      rt.is_cell.set(rt.st2(st, tg), Mc.R.q(), qv, c),
      Equal.trans(Bool, Lg.St.is_cell(rt.st2(st, tg), c), Lg.St.is_cell(rt.st1(st), c), Lg.St.is_cell(st, c),
        rt.is_cell.set(rt.st1(st), Mc.R.tag(), tg, c), rt.is_cell.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), c))))

def rt.st3.reg(+st: Cr.Cir.State, +tg: U32, +qv: U32, +r: Nat, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hr1: {Nat.is_eq(Mc.R.h(), r) == False{} : Bool},
  +hr2: {Nat.is_eq(Mc.R.tag(), r) == False{} : Bool},
  +hr3: {Nat.is_eq(Mc.R.q(), r) == False{} : Bool},
  +hr4: {Nat.is_eq(Mc.R.ij(), r) == False{} : Bool}) -> {Lg.Reg(rt.st3(st, tg, qv), r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  +lt_h = Equal.trans(Bool, Nat.is_lt(Mc.R.h(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.h(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.h(), z), Lg.St.nregs(st), Mc.Mach.regs(), hn), {==})
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  +e4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.ij(), r), Some{0}, Lg.Reg(rt.st2b(st, tg, qv), r)), Lg.Reg(rt.st2b(st, tg, qv), r),
    Lg.reg.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, r, lt_ij),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{0}, Lg.Reg(rt.st2b(st, tg, qv), r)), Nat.is_eq(Mc.R.ij(), r), False{}, hr4))
  +e3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2b(st, tg, qv), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.q(), r), Some{qv}, Lg.Reg(rt.st2(st, tg), r)), Lg.Reg(rt.st2(st, tg), r),
    Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, r, lt_q),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{qv}, Lg.Reg(rt.st2(st, tg), r)), Nat.is_eq(Mc.R.q(), r), False{}, hr3))
  +e2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.tag(), r), Some{tg}, Lg.Reg(rt.st1(st), r)), Lg.Reg(rt.st1(st), r),
    Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, r, lt_tag),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{tg}, Lg.Reg(rt.st1(st), r)), Nat.is_eq(Mc.R.tag(), r), False{}, hr2))
  +e1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st1(st), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(Mc.R.h(), r), Some{Lg.St.reg(st, Mc.R.sp())}, Lg.Reg(st, r)), Lg.Reg(st, r),
    Lg.reg.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), r, lt_h),
    Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Some{Lg.St.reg(st, Mc.R.sp())}, Lg.Reg(st, r)), Nat.is_eq(Mc.R.h(), r), False{}, hr1))
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), r), Lg.Reg(rt.st2b(st, tg, qv), r), Lg.Reg(st, r), e4,
    Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2b(st, tg, qv), r), Lg.Reg(rt.st2(st, tg), r), Lg.Reg(st, r), e3,
      Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), r), Lg.Reg(rt.st1(st), r), Lg.Reg(st, r), e2, e1)))

def rt.st3.reg_h(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.h()) == Some{Lg.St.reg(st, Mc.R.sp())} : Maybe<&2, U32>}:
  +lt_h = Equal.trans(Bool, Nat.is_lt(Mc.R.h(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.h(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.h(), z), Lg.St.nregs(st), Mc.Mach.regs(), hn), {==})
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), Mc.R.h()), Lg.Reg(rt.st2b(st, tg, qv), Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
    Lg.reg.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, Mc.R.h(), lt_ij),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2b(st, tg, qv), Mc.R.h()), Lg.Reg(rt.st2(st, tg), Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
      Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.h(), lt_q),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), Mc.R.h()), Lg.Reg(rt.st1(st), Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
        Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, Mc.R.h(), lt_tag), Lg.reg.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), Mc.R.h(), lt_h))))

def rt.st3.reg_tag(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.tag()) == Some{tg} : Maybe<&2, U32>}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), Mc.R.tag()), Lg.Reg(rt.st2b(st, tg, qv), Mc.R.tag()), Some{tg},
    Lg.reg.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, Mc.R.tag(), lt_ij),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2b(st, tg, qv), Mc.R.tag()), Lg.Reg(rt.st2(st, tg), Mc.R.tag()), Some{tg},
      Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.tag(), lt_q), Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, Mc.R.tag(), lt_tag)))

def rt.st3.reg_q(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.q()) == Some{qv} : Maybe<&2, U32>}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), Mc.R.q()), Lg.Reg(rt.st2b(st, tg, qv), Mc.R.q()), Some{qv},
    Lg.reg.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, Mc.R.q(), lt_ij),
    Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.q(), lt_q))

def rt.st3.reg_ij(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.ij()) == Some{0} : Maybe<&2, U32>}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  Lg.reg.set(rt.st2b(st, tg, qv), Mc.R.ij(), 0, Mc.R.ij(), lt_ij)

def rt.st3.h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tg: U32, +qv: U32, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, rt.st3(st, tg, qv), L, rs, fs, chs) == True{} : Bool}:
  +h1 = Hp.h.set(x, st, L, rs, fs, chs, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), h, {==})
  +h2 = Hp.h.set(x, rt.st1(st), L, rs, fs, chs, Mc.R.tag(), tg, h1, {==})
  +h3 = Hp.h.set(x, rt.st2(st, tg), L, rs, fs, chs, Mc.R.q(), qv, h2, {==})
  Hp.h.set(x, rt.st2b(st, tg, qv), L, rs, fs, chs, Mc.R.ij(), 0, h3, {==})

# Extract top frame properties from H(..., Con{fr, fs}, [])
def rt.top_frame.h3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>,
  +h: {Hp.H(x, st, L, rs, Con{fr, fs}, []) == True{} : Bool}) ->
  {Hp.V.own(x, st, Lg.St.reg(st, Mc.R.sp())) && Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) && Hp.V.frame(x, st, Lg.St.reg(st, Mc.R.sp()), fr) == True{} : Bool}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hfrs = rt.h.frs(x, st, L, rs, Con{fr, fs}, [], h)
  +hgo = K.bool.and_l(Hp.Frs.go(Con{fr, fs}, x, st, sp),
    Hp.V.nodup(Hp.Frs.nodes(Con{fr, fs}, Lg.St.cells(st), sp)), hfrs)
  K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp) && Hp.V.frame(x, st, sp, fr),
    Hp.Frs.go(fs, x, st, Hp.Fd(1n, Lg.St.cells(st), sp)), hgo)

def rt.top_frame.own(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>,
  +h: {Hp.H(x, st, L, rs, Con{fr, fs}, []) == True{} : Bool}) -> {Hp.V.own(x, st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +h3 = rt.top_frame.h3(x, st, L, rs, fr, fs, h)
  K.bool.and_l(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp),
    K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), h3))

def rt.top_frame.cell(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>,
  +h: {Hp.H(x, st, L, rs, Con{fr, fs}, []) == True{} : Bool}) -> {Lg.St.is_cell(st, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +h3 = rt.top_frame.h3(x, st, L, rs, fr, fs, h)
  K.bool.and_r(Hp.V.own(x, st, sp), Lg.St.is_cell(st, sp),
    K.bool.and_l(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), h3))

def rt.top_frame.frame(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fr: A.AF, +fs: List<&2, A.AF>,
  +h: {Hp.H(x, st, L, rs, Con{fr, fs}, []) == True{} : Bool}) -> {Hp.V.frame(x, st, Lg.St.reg(st, Mc.R.sp()), fr) == True{} : Bool}:
  +sp = Lg.St.reg(st, Mc.R.sp())
  +h3 = rt.top_frame.h3(x, st, L, rs, fr, fs, h)
  K.bool.and_r(Hp.V.own(x, st, sp) && Lg.St.is_cell(st, sp), Hp.V.frame(x, st, sp, fr), h3)

def rt.frame.f4(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hf: {Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(Lg.St.cells(st), c, Mc.F.static())) && U32.is_eq(Hp.Tg(Lg.St.cells(st), c), A.FK.tag(kind)) &&
    U32.is_eq(Hp.Qn(Lg.St.cells(st), c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(Lg.St.cells(st), c, Mc.F.known()), k) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +f5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k) &&
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a),
    Hp.V.frame.b(kind, x, st, Hp.Fd(3n, m, c), b), hf)
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)) && Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k),
    Hp.V.held.at(x, st, Hp.Fd(2n, m, c), Hp.V.FK.depth(kind), a), f5)

def rt.frame.tg(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hf: {Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}) == True{} : Bool}) ->
  {Hp.Tg(Lg.St.cells(st), c) == A.FK.tag(kind) : U32}:
  +m = Lg.St.cells(st)
  +f4 = rt.frame.f4(x, st, c, kind, q, k, a, b, hf)
  +f3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), f4)
  +f2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)),
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), f3)
  SB.U32.eq(Hp.Tg(m, c), A.FK.tag(kind), K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())), U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), f2))

def rt.frame.q(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hf: {Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}) == True{} : Bool}) ->
  {Hp.Qn(Lg.St.cells(st), c) == Mc.Img.quan(q) : U32}:
  +m = Lg.St.cells(st)
  +f4 = rt.frame.f4(x, st, c, kind, q, k, a, b, hf)
  +f3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) &&
    U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), f4)
  SB.U32.eq(Hp.Qn(m, c), Mc.Img.quan(q), K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)), U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), f3))

def rt.frame.k(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +hf: {Hp.V.frame(x, st, c, A.AF{kind, q, k, a, b}) == True{} : Bool}) ->
  {Hp.Fl(Lg.St.cells(st), c, Mc.F.known()) == k : Bool}:
  +m = Lg.St.cells(st)
  +f4 = rt.frame.f4(x, st, c, kind, q, k, a, b, hf)
  rt.beq_eq(Hp.Fl(m, c, Mc.F.known()), k, K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.static())) && U32.is_eq(Hp.Tg(m, c), A.FK.tag(kind)) && U32.is_eq(Hp.Qn(m, c), Mc.Img.quan(q)), Hp.V.beq(Hp.Fl(m, c, Mc.F.known()), k), f4))

def rt.enter.skip_ij(+funcs: List<&2, Cr.Cir.Func>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +st2: Cr.Cir.State, res: Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}) ->
  Lg.WP.with(funcs, Cr.Cir.Stmt.seq{Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex()), Cr.Cir.Stmt.nop{}}, bud, _ => z => Q(z), H, st2):
  (q2, +hij2) = res
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval.in(False{}, Mc.M.g(Mc.R.ij()), st2), Some{0}, hij2) :
    Lg.WP.if(_,
      k0 => h0 => Lg.WP.with(funcs, Mc.M.redex(), bud, q0 => x0 => k0(q0, x0), j0 => y0 => h0(j0, y0), st2),
      k0 => h0 => Lg.WP.with(funcs, Cr.Cir.Stmt.nop{}, bud, q0 => x0 => k0(q0, x0), j0 => y0 => h0(j0, y0), st2),
      h0 => t0 => Lg.WP.with(funcs, Cr.Cir.Stmt.nop{}, bud, q0 => x0 => Q(x0), j0 => y0 => h0(j0, y0), t0),
      j0 => y0 => H(j0, y0))
  q2

# Enter M.ret on a non-empty frame stack: skip sp==0, set h, tag, q, ij=0,
# dispatch M.switch to the arm for kind, and skip M.when(ij, M.redex) when ij==0
def rt.enter(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  cont: Lg.Tot.with(funcs,
    rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(A.FK.tag(kind), 32), 0n)),
    rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud,
    st2 => Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, H)) ->
  Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hown = rt.top_frame.own(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], fr, fs, hh)
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], fr, fs, hh)
  +hfr = rt.top_frame.frame(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], fr, fs, hh)
  +etg = rt.frame.tg(x, st, sp, kind, q, k, a, b, hfr)
  +eq = rt.frame.q(x, st, sp, kind, q, k, a, b, hfr)
  +hsp_nz = rt.u32.ne_zero(Hp.Cx.im(x), Hp.Cx.fi(x), sp, rt.fix.im_lt_fi(x, st, hfix),
    K.bool.and_l(U32.is_le(Hp.Cx.fi(x), sp), U32.is_lt(sp, Lg.St.next(st)), hown))
  +hsp_reg = Lg.reg.some(st, Mc.R.sp(), rt.reg_lt(x, st, Mc.R.sp(), hfix, {==}))
  +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), st),
    Some{Bool.to_u32(U32.is_zero(sp))}, Some{0},
    rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, sp, 0, hsp_reg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(sp), False{}, hsp_nz))
  +lt_h = rt.reg_lt(x, st, Mc.R.h(), hfix, {==})
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), sp), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(),
    Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +hn2b = Equal.trans(Nat, Lg.St.nregs(rt.st2b(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(),
    Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv), hn2)
  +lt_ij = Equal.trans(Bool, Nat.is_lt(Mc.R.ij(), Lg.St.nregs(rt.st2b(st, tg, qv))), Nat.is_lt(Mc.R.ij(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.ij(), z), Lg.St.nregs(rt.st2b(st, tg, qv)), Mc.Mach.regs(), hn2b), {==})
  +hh1_reg = Lg.reg.set(st, Mc.R.h(), sp, Mc.R.h(), lt_h)
  +hc1 = Equal.trans(Bool, Lg.St.is_cell(rt.st1(st), sp), Lg.St.is_cell(st, sp), True{}, rt.is_cell.set(st, Mc.R.h(), sp, sp), hcell)
  +he_tag = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.h())), rt.st1(st)),
    Some{Hp.Tg(Lg.St.cells(rt.st1(st)), sp)}, Some{tg},
    rt.eval.tag(Mc.M.g(Mc.R.h()), rt.st1(st), sp, hh1_reg, hc1),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(rt.st1(st)), sp)}, Some{Hp.Tg(Lg.St.cells(st), sp)}, Some{tg},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, sp)}, Lg.St.cells(rt.st1(st)), Lg.St.cells(st), Lg.cells.set(st, Mc.R.h(), sp)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), sp), tg, etg)))
  +hh2_reg = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), Mc.R.h()), Lg.Reg(rt.st1(st), Mc.R.h()), Some{sp},
    Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, Mc.R.h(), lt_tag), hh1_reg)
  +hc2 = Equal.trans(Bool, Lg.St.is_cell(rt.st2(st, tg), sp), Lg.St.is_cell(rt.st1(st), sp), True{},
    rt.is_cell.set(rt.st1(st), Mc.R.tag(), tg, sp), hc1)
  +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(rt.st1(st)), Lg.St.cells(st),
    Lg.cells.set(rt.st1(st), Mc.R.tag(), tg), Lg.cells.set(st, Mc.R.h(), sp))
  +he_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.h())), rt.st2(st, tg)),
    Some{Hp.Qn(Lg.St.cells(rt.st2(st, tg)), sp)}, Some{qv},
    rt.eval.q(Mc.M.g(Mc.R.h()), rt.st2(st, tg), sp, hh2_reg, hc2),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(rt.st2(st, tg)), sp)}, Some{Hp.Qn(Lg.St.cells(st), sp)}, Some{qv},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, sp)}, Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(st), ec2),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(st), sp), qv, eq)))
  +s3 = rt.st3(st, tg, qv)
  +he_sub = rt.eval.op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s3, tg, 32, rt.st3.reg_tag(st, tg, qv, hn), {==})
  +when_redex = Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())
  t_sw = rt.tot.switch(funcs, Mc.M.sub(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), rt.ret.arms(), Mc.M.halt(2), s3, bud,
    st2 => Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, H,
    U32.sub(tg, 32), he_sub, cont)
  t_sw_wk = Lg.tot.wk.go(funcs, False{}, rt.ret.switch(), s3, bud, bud,
    st2 => Q(st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>},
    st2 => Lg.WP.with(funcs, Cr.Cir.Stmt.seq{when_redex, Cr.Cir.Stmt.nop{}}, bud, _ => z => Q(z), H, st2), H, H,
    rt.nat.le_refl(bud),
    st2 => res => rt.enter.skip_ij(funcs, bud, Q, H, st2, res),
    k0 => y0 => h0 => h0, t_sw)
  w4 = rt.wp.set.with(funcs, Mc.R.ij(), Mc.M.c(0), rt.st2b(st, tg, qv), bud,
    h => y => Lg.WP.with(funcs, Mc.M.do([rt.ret.switch(), when_redex]), bud, _ => z => Q(z), h, y), H,
    0, {==}, lt_ij, t_sw_wk)
  w3 = rt.wp.set.with(funcs, Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h())), rt.st2(st, tg), bud,
    h => y => Lg.WP.with(funcs, Mc.M.do([Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), when_redex]), bud, _ => z => Q(z), h, y), H,
    qv, he_q, lt_q, w4)
  w2 = rt.wp.set.with(funcs, Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h())), rt.st1(st), bud,
    h => y => Lg.WP.with(funcs, Mc.M.do([Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), when_redex]), bud, _ => z => Q(z), h, y), H,
    tg, he_tag, lt_tag, w3)
  w1 = rt.wp.set.with(funcs, Mc.R.h(), Mc.M.g(Mc.R.sp()), st, bud,
    h => y => Lg.WP.with(funcs, Mc.M.do([Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), when_redex]), bud, _ => z => Q(z), h, y), H,
    sp, hsp_reg, lt_h, w2)
  Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
    Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
      Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), when_redex]),
    st, bud, Q, H, 0, he_cond, Lg.tot.of_wp.go(funcs, False{},
      Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
        Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), when_redex]),
      st, bud, _ => z => Q(z), H, w1))

# Convenience wrapper when the selected arm does not write R.ij
def rt.enter_noij(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hno: {K.Has(Lg.Cir.writes(rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(A.FK.tag(kind), 32), 0n))), Mc.R.ij()) == False{} : Bool},
  cont: Lg.Tot.with(funcs,
    rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(A.FK.tag(kind), 32), 0n)),
    rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud, Q, H)) ->
  Lg.Tot.with(funcs, Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hn = rt.fix.nregs(x, st, rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +s3 = rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q))
  +hij = rt.st3.reg_ij(st, A.FK.tag(kind), Mc.Img.quan(q), hn)
  rt.enter(funcs, x, st, v, kind, q, k, a, b, fs, bud, Q, H, iv,
    rt.keep_ij(funcs, rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(A.FK.tag(kind), 32), 0n)),
      s3, bud, Q, H, hij, hno, cont))

# Common swap completion (for mv.ret.swap, mv.ret.tupb, mv.ret.minb)
# ------------------------------------------------------------------

def rt.swap_post(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +fr2: A.AF, +st2: Cr.Cir.State,
  +hp: {Hp.H(x, st2, Hp.V.Live(st), [Hp.Rt{Hp.Fd(2n, Lg.St.cells(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q))), Lg.St.reg(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Mc.R.sp())), 0n, a}], Con{fr2, fs}, []) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q))), Lg.St.reg(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Mc.R.sp()))) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
    R.Same(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), st2, R.Swap.scr()) &&
    U32.is_eq(Lg.St.next(st2), Lg.St.next(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)))) &&
    Nat.is_le(R.Stat(st2), R.Stat(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)))) == True{} : Bool}) ->
  Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, A.AO.next{A.AS{False{}, a, Con{fr2, fs}}}, st2):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, tg, qv)
  +c2 = Hp.Fd(2n, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp()))
  +p5 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, R.Swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)),
    Nat.is_le(R.Stat(st2), R.Stat(s3)), hp)
  +p4 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, R.Swap.scr()), U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)), p5)
  +p3 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), R.Same(s3, st2, R.Swap.scr()), p4)
  +p2 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2),
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), p3)
  +hH2 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2), p2)
  +hfoc2 = rt.reg_val(st2, Mc.R.focus(), c2, rt.mb_eq(Lg.Reg(st2, Mc.R.focus()), c2,
    K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2), p2)))
  +hmod2 = K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2),
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), p3)
  +hsame = K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), R.Same(s3, st2, R.Swap.scr()), p4)
  +hnx = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(s3), Lg.St.next(st),
    SB.U32.eq(Lg.St.next(st2), Lg.St.next(s3), K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, R.Swap.scr()), U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)), p5)),
    rt.st3.next(st, tg, qv))
  +hfi = Equal.trans(U32, Lg.St.first(st2), Lg.St.first(s3), Lg.St.first(st),
    rt.same.first(s3, st2, R.Swap.scr(), hsame), rt.st3.first(st, tg, qv))
  +hstat = Equal.trans(Bool, Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Stat(st2), Me.Stat(s3)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(st2), z), Me.Stat(st), Me.Stat(s3), Equal.sym(Nat, Me.Stat(s3), Me.Stat(st), rt.st3.stat(st, tg, qv))),
    K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, R.Swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)),
      Nat.is_le(R.Stat(st2), R.Stat(s3)), hp))
  +hH_live = Equal.trans(Bool, Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, a}], Con{fr2, fs}, []),
    Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{z, 0n, a}], Con{fr2, fs}, []), Lg.St.reg(st2, Mc.R.focus()), c2, hfoc2),
    Hp.h.live(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, [], hH2))
  K.bool.and_i(R.MInv(x, st2, A.AS{False{}, a, Con{fr2, fs}}), Mv.Next.mem(x, st, s, st2),
    K.bool.and_i(R.MInv.mode(st2, False{}), Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, a}], Con{fr2, fs}, []), hmod2, hH_live),
    rt.next_mem_eq(x, st, s, st2, hstat, hnx, hfi))

def rt.swap_done(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>, +fr2: A.AF, +he_expr: Cr.Cir.Expr,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hsok: {R.Swap.ok(A.AF{kind, q, k, a, b}, fr2, v) == True{} : Bool},
  +hev: {R.Ev(he_expr, x, rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Hp.V.Live(st), R.Swap.scr()) == Some{R.Fr.header(fr2)} : Maybe<&2, U32>}) ->
  Lg.Tot.with(funcs, Mc.M.swap(he_expr), rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)),
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}, A.AO.next{A.AS{False{}, a, Con{fr2, fs}}}),
    Mv.Halt(A.AO.next{A.AS{False{}, a, Con{fr2, fs}}})):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, tg, qv)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +efoc = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
    rt.st3.reg(st, tg, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}))
  +esp = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.st3.reg(st, tg, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))
  +hh3 = Equal.trans(Bool, Hp.H(x, s3, L, [Hp.Rt{Lg.St.reg(s3, Mc.R.focus()), 0n, v}], Con{fr, fs}, []),
    Hp.H(x, s3, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, s3, L, [Hp.Rt{z, 0n, v}], Con{fr, fs}, []), Lg.St.reg(s3, Mc.R.focus()), Lg.St.reg(st, Mc.R.focus()), efoc),
    rt.st3.h(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], tg, qv, hh))
  +hrh = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())}, Some{Lg.St.reg(s3, Mc.R.sp())},
    rt.st3.reg_h(st, tg, qv, hn),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, Mc.R.sp()), Lg.St.reg(s3, Mc.R.sp()), Equal.sym(U32, Lg.St.reg(s3, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp)))
  sw = R.swap.spec(funcs, x, s3, L, [], fs, [], fr, fr2, v, he_expr, hh3, hrh, hsok, hev)
  Lg.tot.wk.go(funcs, False{}, Mc.M.swap(he_expr), s3, 0n, Me.Budget(x, st, s),
    st2 => {Hp.H(x, st2, L, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp())), 0n, a}], Con{fr2, fs}, []) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp()))) && I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
      R.Same(s3, st2, R.Swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)) && Nat.is_le(R.Stat(st2), R.Stat(s3)) == True{} : Bool},
    Mv.Next(x, st, s, A.AO.next{A.AS{False{}, a, Con{fr2, fs}}}),
    Lg.No, Mv.Halt(A.AO.next{A.AS{False{}, a, Con{fr2, fs}}}),
    rt.nat.le_0(Me.Budget(x, st, s)),
    st2 => hp => rt.swap_post(x, st, v, kind, q, k, a, b, fs, fr2, st2, hp),
    k0 => st2 => e => Empty.absurd(Mv.Halt(A.AO.next{A.AS{False{}, a, Con{fr2, fs}}}, k0, st2), e),
    sw)

# Laws
# ----

def rt.out.halt(r: Maybe<&2, List<&2, Word(8n)>>, +k: U32, +st2: Cr.Cir.State,
  +h: {R.Out.end.of(r, k, st2) == True{} : Bool}) -> {Mv.Halt.is(A.AM.out(r), k, st2) == True{} : Bool}:
  match r:
    case Some{+bs}:
      +hk = K.bool.and_l(U32.is_eq(k, 0), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), bs), h)
      +ho = K.bool.and_r(U32.is_eq(k, 0), Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), bs), h)
      K.bool.and_i(U32.is_eq(k, 0), Bool.not(U32.is_eq(0, 0)) || Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), bs), hk, ho)
    case None{}:
      K.bool.and_i(U32.is_eq(k, 2), Bool.not(U32.is_eq(2, 0)) || Sd.Name.is_eq(List.reverse(&2, Word(8n), Lg.St.out(st2)), []), h, {==})

def Mv.mv.out(extra, x, st, v, iv):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], [], hh)
  +hfrs = rt.h.frs(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], [], hh)
  +hsp0 = K.bool.and_l(U32.is_zero(Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup([]), hfrs)
  +hsp_reg = Lg.reg.some(st, Mc.R.sp(), rt.reg_lt(x, st, Mc.R.sp(), hfix, {==}))
  +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), st),
    Some{Bool.to_u32(U32.is_zero(Lg.St.reg(st, Mc.R.sp())))}, Some{1},
    rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, Lg.St.reg(st, Mc.R.sp()), 0, hsp_reg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(Lg.St.reg(st, Mc.R.sp())), True{}, hsp0))
  +s = {A.AS{True{}, v, []} : A.AS}
  +o = A.AM.out(Pg.Program.unbytes(v))
  +hb = rt.nat.le_max_r(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s)), Pg.Term.size(v)),
    R.Out.budget(st, v))
  tout = Lg.tot.wk.go(funcs, False{}, Mc.M.out(), st, R.Out.budget(st, v), Me.Budget(x, st, s),
    st2 => Empty, Mv.Next(x, st, s, o), k => st2 => {R.Out.end(v, k, st2) == True{} : Bool}, Mv.Halt(o),
    hb, st2 => e => Empty.absurd(Mv.Next(x, st, s, o, st2), e),
    k => st2 => ho => rt.out.halt(Pg.Program.unbytes(v), k, st2, ho),
    R.out.spec(funcs, x, st, v, iv))
  Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
    Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
      Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.ij(), Mc.M.c(0)), rt.ret.switch(), Mc.M.when(Mc.M.g(Mc.R.ij()), Mc.M.redex())]),
    st, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), 1, he_cond, tout)

def rt.swap.arm_eq(kind: A.FK, +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(A.FK.tag(kind), 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(34, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.let{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(35, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.tupb{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(36, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.tupa{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(37, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.rwt{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(38, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.minb{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(39, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)
    case A.FK.mina{}:
      K.bool.ff({rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(40, 32), 0n)) == Mc.M.ret.app_arg() : Cr.Cir.Stmt}, hk)

def rt.swap.kind_ok(kind: A.FK, +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {R.Swap.kind(kind) == True{} : Bool}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      {==}
    case A.FK.let{}:
      K.bool.ff({False{} == True{} : Bool}, hk)
    case A.FK.tupb{}:
      {==}
    case A.FK.tupa{}:
      {==}
    case A.FK.rwt{}:
      K.bool.ff({False{} == True{} : Bool}, hk)
    case A.FK.minb{}:
      {==}
    case A.FK.mina{}:
      {==}

def rt.swap.live_ne0(q: Bk.Quan, +hq: {El.Quan.live(q) == True{} : Bool}) ->
  {U32.is_ne(Mc.Img.quan(q), 0) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      K.bool.ff({U32.is_ne(0, 0) == True{} : Bool}, hq)
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def Mv.mv.ret.swap(extra, x, st, v, kind, q, k, a, b, fs, iv, hk, hs):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
  +fr2 = {A.AF{A.FK.fun{}, q, False{}, v, v} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{False{}, a, Con{fr2, fs}}} : A.AO}
  +tg = A.FK.tag(kind)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, tg, qv)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], fr, fs, hh)
  +hfr = rt.top_frame.frame(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], fr, fs, hh)
  +efl_k = rt.frame.k(x, st, sp, kind, q, k, a, b, hfr)
  +hsk = rt.swap.kind_ok(kind, hk)
  +hlive = K.bool.and_l(El.Quan.live(q), Bool.not(k), hs)
  +hkn = K.bool.not_t(k, K.bool.and_r(El.Quan.live(q), Bool.not(k), hs))
  +hq = rt.st3.reg_q(st, tg, qv, hn)
  +hrh = rt.st3.reg_h(st, tg, qv, hn)
  +hij = rt.st3.reg_ij(st, tg, qv, hn)
  +he_qne = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), s3),
    Some{Bool.to_u32(U32.is_ne(qv, 0))}, Some{1},
    rt.eval.op(Cr.Cir.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s3, qv, 0, hq, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_ne(qv, 0), True{}, rt.swap.live_ne0(q, hlive)))
  +hcell3 = Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, tg, qv, sp), hcell)
  +efl3 = Equal.trans(Bool, Hp.Fl(Lg.St.cells(s3), sp, Mc.F.known()), Hp.Fl(Lg.St.cells(st), sp, Mc.F.known()), False{},
    Equal.cong(Cr.Cir.Cells, Bool, z => Hp.Fl(z, sp, Mc.F.known()), Lg.St.cells(s3), Lg.St.cells(st), rt.st3.cells(st, tg, qv)),
    Equal.trans(Bool, Hp.Fl(Lg.St.cells(st), sp, Mc.F.known()), k, False{}, efl_k, hkn))
  +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s3),
    Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s3), sp, Mc.F.known()))}, Some{0},
    rt.eval.flag(Mc.M.g(Mc.R.h()), Mc.F.known(), s3, sp, hrh, hcell3),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(Lg.St.cells(s3), sp, Mc.F.known()), False{}, efl3))
  +he_notfl = rt.eval.eqz(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()), s3, 0, he_fl)
  +he_and = rt.eval.op(Cr.Cir.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known())),
    s3, 1, 1, he_qne, he_notfl)
  +hsok = K.bool.and_i(R.Swap.kind(kind) && True{}, C.Term.is_eq(v, v),
    K.bool.and_i(R.Swap.kind(kind), True{}, hsk, {==}), C.term.is_eq_refl(v))
  +hev = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
    z => Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{34}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, z, Some{6})), Some{0}),
    Lg.Reg(s3, Mc.R.q()), Some{qv}, hq)
  tsw = rt.keep_ij(funcs, Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), s3,
    Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), hij, {==},
    rt.swap_done(funcs, x, st, v, kind, q, k, a, b, fs, fr2, Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0)), iv, hsok, hev))
  tinner = Lg.tot.if.go(funcs, False{},
    Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
    Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.set(Mc.R.ij(), Mc.M.c(1))]),
    s3, Me.Budget(x, st, s), st2 => Mv.Next(x, st, s, o, st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, Mv.Halt(o), 1, he_and, tsw)
  rt.enter(funcs, x, st, v, kind, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv,
    (%Equal.sym(Cr.Cir.Stmt,
      rt.switch.pick(rt.ret.arms(), Mc.M.halt(2), Cr.Cir.br_table.target(9n, U32.sub(tg, 32), 0n)),
      Mc.M.ret.app_arg(), rt.swap.arm_eq(kind, hk)) :
      Lg.Tot.with(funcs, _, s3, Me.Budget(x, st, s), st2 => Mv.Next(x, st, s, o, st2) & {Lg.Reg(st2, Mc.R.ij()) == Some{0} : Maybe<&2, U32>}, Mv.Halt(o)); tinner))

def Mv.mv.ret.tupb(extra, x, st, v, q, k, a, b, fs, iv):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.tupb{}, q, k, a, b} : A.AF}
  +fr2 = {A.AF{A.FK.tupa{}, q, False{}, v, v} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{False{}, a, Con{fr2, fs}}} : A.AO}
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 36, qv)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hn = rt.fix.nregs(x, st, rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +hq = rt.st3.reg_q(st, 36, qv, hn)
  +hev = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
    z => Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{37}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, z, Some{6})), Some{0}),
    Lg.Reg(s3, Mc.R.q()), Some{qv}, hq)
  tsw = rt.swap_done(funcs, x, st, v, A.FK.tupb{}, q, k, a, b, fs, fr2, Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0)), iv,
    C.term.is_eq_refl(v), hev)
  rt.enter_noij(funcs, x, st, v, A.FK.tupb{}, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv, {==}, tsw)

def Mv.mv.ret.minb(extra, x, st, v, q, k, a, b, fs, iv):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.minb{}, q, k, a, b} : A.AF}
  +fr2 = {A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{False{}, a, Con{fr2, fs}}} : A.AO}
  tsw = rt.swap_done(funcs, x, st, v, A.FK.minb{}, q, k, a, b, fs, fr2, Mc.M.c(Mc.K.min_a()), iv, C.term.is_eq_refl(v), {==})
  rt.enter_noij(funcs, x, st, v, A.FK.minb{}, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv, {==}, tsw)

# Shared helpers for rwt, let, tupa, mina
# ---------------------------------------

def rt.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def rt.rts1.cell(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: {Hp.Rts([Hp.Rt{c, d, t}], x, st) == True{} : Bool}) -> {Lg.St.is_cell(st, c) == True{} : Bool}:
  +h3 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), True{}, hr)
  +h2 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h3)
  K.bool.and_r(Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c), Lg.St.is_cell(st, c), h2)

def rt.rts1.tm(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +d: Nat, +t: Bk.Term,
  +hr: {Hp.Rts([Hp.Rt{c, d, t}], x, st) == True{} : Bool}) -> {Hp.V.at(x, st, c, d) == Some{t} : Maybe<&2, Bk.Term>}:
  +h3 = K.bool.and_l((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c) && Hp.V.held.at(x, st, c, d, t), True{}, hr)
  +hheld = K.bool.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, d, t), h3)
  rt.v_is_some(Hp.V.at(x, st, c, d), t, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, d), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, d), hheld))

def rt.ex_elim(-A: Data, -B: A -> Type, -G: Type, q: &a:A -> B(a), k: @+a: A -> B(a) -> G) -> G:
  match q:
    case Tuple{+a, b}:
      k(a, b)

def rt.dup_st(x: Cr.Cir.State, -G: Cr.Cir.State -> Type, k: @+s: Cr.Cir.State -> G(s)) -> G(x):
  match x:
    case Cr.Cir.State{+regs, +cells, +free, +next, +first, +image, +pages, +limit, +input, +out, +outn}:
      k(Cr.Cir.State{regs, cells, free, next, first, image, pages, limit, input, out, outn})

def rt.tot_bind(+funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +c: Cr.Cir.Stmt, +st: Cr.Cir.State, +b1: Nat, +b: Nat,
  -Q1: Cr.Cir.State -> Type, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +hb: {Nat.is_le(b1, b) == True{} : Bool},
  t1: Lg.Tot.with(funcs, a, st, b1, Q1, Lg.No),
  k: @+x: Cr.Cir.State -> Q1(x) -> Lg.Tot.with(funcs, c, x, b, Q, H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{a, c}, st, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, a, c, st, b, Q, H,
    Lg.tot.wk.go(funcs, False{}, a, st, b1, b, Q1, x => Lg.Tot.with(funcs, c, x, b, Q, H), Lg.No, H, hb,
      x => rt.dup_st(x, y => Q1(y) -> Lg.Tot.with(funcs, c, y, b, Q, H), y => q => k(y, q)),
      k0 => x => e => Empty.absurd(H(k0, x), e), t1))

def rt.tot_set(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +s2: Cr.Cir.Stmt, +st: Cr.Cir.State, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  cont: Lg.Tot.with(funcs, s2, Lg.St.set(st, r, v), bud, Q, H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{Mc.M.set(r, e), s2}, st, bud, Q, H):
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.seq{Mc.M.set(r, e), s2}, st, bud, _ => z => Q(z), H,
    rt.wp.set.with(funcs, r, e, st, bud, h => y => Lg.WP.with(funcs, s2, bud, _ => z => Q(z), h, y), H, v, he, hl,
      Lg.wp.of_tot.go(funcs, False{}, s2, Lg.St.set(st, r, v), bud, _ => z => Q(z), H, cont)))

def rt.tot_set1(+funcs: List<&2, Cr.Cir.Func>, +r: Nat, +e: Cr.Cir.Expr, +st: Cr.Cir.State, +bud: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>},
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool},
  q: Q(Lg.St.set(st, r, v))) -> Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(r, e)]), st, bud, Q, H):
  rt.tot_set(funcs, r, e, Cr.Cir.Stmt.nop{}, st, bud, Q, H, v, he, hl,
    Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, Lg.St.set(st, r, v), bud, _ => z => Q(z), H, q))

def rt.reg.set_ne(+st: Cr.Cir.State, +r: Nat, +v: U32, +q: Nat,
  +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}, +hne: {Nat.is_eq(r, q) == False{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), q) == Lg.Reg(st, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), q),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, q), Some{v}, Lg.Reg(st, q)), Lg.Reg(st, q),
    Lg.reg.set(st, r, v, q, hl),
    Equal.cong(Bool, Maybe<&2, U32>, b => Bool.pick(Maybe<&2, U32>, b, Some{v}, Lg.Reg(st, q)), Nat.is_eq(r, q), False{}, hne))

def rt.reg.set_eq(+st: Cr.Cir.State, +r: Nat, +v: U32, +hl: {Nat.is_lt(r, Lg.St.nregs(st)) == True{} : Bool}) ->
  {Lg.Reg(Lg.St.set(st, r, v), r) == Some{v} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Lg.Reg(Lg.St.set(st, r, v), r),
    Bool.pick(Maybe<&2, U32>, Nat.is_eq(r, r), Some{v}, Lg.Reg(st, r)), Some{v},
    Lg.reg.set(st, r, v, r, hl),
    Equal.cong(Bool, Maybe<&2, U32>, b => Bool.pick(Maybe<&2, U32>, b, Some{v}, Lg.Reg(st, r)), Nat.is_eq(r, r), True{}, K.nat.is_eq_refl(r)))

# Mv.mv.ret.rwt
# -------------

def rt.v_tag_is_rfl(v: Bk.Term) -> {U32.is_eq(Hp.V.tag(v), Mc.T.rfl()) == A.AM.is_rfl(v) : Bool}:
  match v:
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

def rt.rwt.finish(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +f: Bk.Term, +fs: List<&2, A.AF>, +cf: U32,
  +s8: Cr.Cir.State, +L8: List<&2, U32>, +bud: Nat,
  +hH8: {Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) == True{} : Bool},
  +hrn8: {Lg.Reg(s8, Mc.R.n()) == Some{cf} : Maybe<&2, U32>},
  +hnx8: {Lg.St.next(s8) == Lg.St.next(st) : U32},
  +hfi8: {Lg.St.first(s8) == Lg.St.first(st) : U32},
  +hstat8: {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s8, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})):
  +hfix8 = rt.h.fix(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, [], hH8)
  +hn8 = rt.fix.nregs(x, s8, hfix8)
  +lt_foc8 = rt.reg_lt(x, s8, Mc.R.focus(), hfix8, {==})
  +s9 = Lg.St.set(s8, Mc.R.focus(), cf)
  +hH9 = Hp.h.set(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, [], Mc.R.focus(), cf, hH8, {==})
  +hfix9 = rt.h.fix(x, s9, L8, [Hp.Rt{cf, 0n, f}], fs, [], hH9)
  +lt_mod9 = rt.reg_lt(x, s9, Mc.R.mode(), hfix9, {==})
  +s10 = Lg.St.set(s9, Mc.R.mode(), 0)
  +hH10 = Hp.h.set(x, s9, L8, [Hp.Rt{cf, 0n, f}], fs, [], Mc.R.mode(), 0, hH9, {==})
  +hrfoc9 = rt.reg.set_eq(s8, Mc.R.focus(), cf, lt_foc8)
  +hrfoc10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.focus()), Lg.Reg(s9, Mc.R.focus()), Some{cf},
    rt.reg.set_ne(s9, Mc.R.mode(), 0, Mc.R.focus(), lt_mod9, {==}), hrfoc9)
  +efoc10 = rt.reg_val(s10, Mc.R.focus(), cf, hrfoc10)
  +hrmod10 = rt.reg.set_eq(s9, Mc.R.mode(), 0, lt_mod9)
  +hmod10 = Equal.trans(Bool, R.MInv.mode(s10, False{}), I.Mb.is(Some{0}, 0), True{},
    Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 0), Lg.Reg(s10, Mc.R.mode()), Some{0}, hrmod10), {==})
  +hH10_live = Equal.trans(Bool, Hp.H(x, s10, Hp.V.Live(s10), [Hp.Rt{Lg.St.reg(s10, Mc.R.focus()), 0n, f}], fs, []),
    Hp.H(x, s10, Hp.V.Live(s10), [Hp.Rt{cf, 0n, f}], fs, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, s10, Hp.V.Live(s10), [Hp.Rt{z, 0n, f}], fs, []), Lg.St.reg(s10, Mc.R.focus()), cf, efoc10),
    Hp.h.live(x, s10, L8, [Hp.Rt{cf, 0n, f}], fs, [], hH10))
  +hnx10 = Equal.trans(U32, Lg.St.next(s10), Lg.St.next(s9), Lg.St.next(st), Lg.next.set(s9, Mc.R.mode(), 0),
    Equal.trans(U32, Lg.St.next(s9), Lg.St.next(s8), Lg.St.next(st), Lg.next.set(s8, Mc.R.focus(), cf), hnx8))
  +hfi10 = Equal.trans(U32, Lg.St.first(s10), Lg.St.first(s9), Lg.St.first(st), rt.first.set(s9, Mc.R.mode(), 0),
    Equal.trans(U32, Lg.St.first(s9), Lg.St.first(s8), Lg.St.first(st), rt.first.set(s8, Mc.R.focus(), cf), hfi8))
  +hstat10 = Equal.trans(Bool, Nat.is_le(Me.Stat(s10), Me.Stat(st)), Nat.is_le(Me.Stat(s8), Me.Stat(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s10), Me.Stat(s8),
      Equal.trans(Nat, Me.Stat(s10), Me.Stat(s9), Me.Stat(s8), rt.stat.set(s9, Mc.R.mode(), 0), rt.stat.set(s8, Mc.R.focus(), cf))),
    hstat8)
  +q10 = K.bool.and_i(R.MInv(x, s10, A.AS{False{}, f, fs}), Mv.Next.mem(x, st, s0, s10),
    K.bool.and_i(R.MInv.mode(s10, False{}), Hp.H(x, s10, Hp.V.Live(s10), [Hp.Rt{Lg.St.reg(s10, Mc.R.focus()), 0n, f}], fs, []), hmod10, hH10_live),
    rt.next_mem_eq(x, st, s0, s10, hstat10, hnx10, hfi10))
  rt.tot_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s8, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}),
    cf, hrn8, lt_foc8,
    rt.tot_set1(funcs, Mc.R.mode(), Mc.M.c(0), s9, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}),
      Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}), 0, {==}, lt_mod9, q10))

def rt.rwt.step_dec2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +v: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +foc: U32, +cf: U32, +s7: Cr.Cir.State, +L7: List<&2, U32>, +bud: Nat,
  +hH7: {Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrfoc7: {Lg.Reg(s7, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrn7: {Lg.Reg(s7, Mc.R.n()) == Some{cf} : Maybe<&2, U32>},
  +hnx7: {Lg.St.next(s7) == Lg.St.next(st) : U32},
  +hfi7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s7, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})):
  +funcs = R.Funcs(extra)
  +hH7s = Hp.h.rts_swap(x, s7, L7, [], Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}, [], fs, [], hH7)
  d2 = R.dec.spec(extra, x, s7, L7, [Hp.Rt{cf, 0n, f}], fs, [], Mc.R.focus(), foc, 0n, v, hH7s, hrfoc7)
  -Q2 = {s8 => &L8:List<&2, U32> -> {Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) &&
    U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)) && Nat.is_le(R.Stat(s8), R.Stat(s7)) &&
    I.ImgOK.agree(x, Lg.St.cells(s7), Lg.St.cells(s8)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.dec(Mc.R.focus()), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, 0n, bud, Q2, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}),
    rt.nat.le_0(bud), d2,
    s8 => q => rt.ex_elim(List<&2, U32>,
      L8 => {Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) &&
        U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)) && Nat.is_le(R.Stat(s8), R.Stat(s7)) &&
        I.ImgOK.agree(x, Lg.St.cells(s7), Lg.St.cells(s8)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s8, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})),
      q, L8 => p0 => (
      +p = {p0 : {Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) &&
        U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)) && Nat.is_le(R.Stat(s8), R.Stat(s7)) &&
        I.ImgOK.agree(x, Lg.St.cells(s7), Lg.St.cells(s8)) == True{} : Bool}}
      +p5 = K.bool.and_l(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) &&
        U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)) && Nat.is_le(R.Stat(s8), R.Stat(s7)), I.ImgOK.agree(x, Lg.St.cells(s7), Lg.St.cells(s8)), p)
      +p4 = K.bool.and_l(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) &&
        U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)), Nat.is_le(R.Stat(s8), R.Stat(s7)), p5)
      +p3 = K.bool.and_l(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7),
        U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []), R.Shrunk(L8, L7), p3)
      +hH8 = K.bool.and_l(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []), R.Kept(s7, s8, L8, []), p2)
      +hsame8 = K.bool.and_r(Hp.Agree(L8, Lg.St.cells(s7), Lg.St.cells(s8)), R.Same(s7, s8, []),
        K.bool.and_r(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []), R.Kept(s7, s8, L8, []), p2))
      +hrn8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.n()), Lg.Reg(s7, Mc.R.n()), Some{cf}, rt.same.reg(s7, s8, [], Mc.R.n(), hsame8, {==}), hrn7)
      +hnx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s8), Lg.St.next(s7), K.bool.and_r(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7), U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)), p4)), hnx7)
      +hfi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), rt.same.first(s7, s8, [], hsame8), hfi7)
      +hstat8 = rt.nat.le_trans(Me.Stat(s8), Me.Stat(s7), Me.Stat(st),
        K.bool.and_r(Hp.H(x, s8, L8, [Hp.Rt{cf, 0n, f}], fs, []) && R.Kept(s7, s8, L8, []) && R.Shrunk(L8, L7) && U32.is_eq(Lg.St.next(s8), Lg.St.next(s7)), Nat.is_le(R.Stat(s8), R.Stat(s7)), p5), hstat7)
      rt.rwt.finish(funcs, x, st, s0, f, fs, cf, s8, L8, bud, hH8, hrn8, hnx8, hfi8, hstat8))))

def rt.rwt.step_dec1(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +v: Bk.Term, +P: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +foc: U32, +cP: U32, +cf: U32, +s6: Cr.Cir.State, +L6: List<&2, U32>, +bud: Nat,
  +hH6: {Hp.H(x, s6, L6, [Hp.Rt{cP, 2n, P}, Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hry6: {Lg.Reg(s6, Mc.R.y()) == Some{cP} : Maybe<&2, U32>},
  +hrfoc6: {Lg.Reg(s6, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrn6: {Lg.Reg(s6, Mc.R.n()) == Some{cf} : Maybe<&2, U32>},
  +hnx6: {Lg.St.next(s6) == Lg.St.next(st) : U32},
  +hfi6: {Lg.St.first(s6) == Lg.St.first(st) : U32},
  +hstat6: {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s6, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})):
  +funcs = R.Funcs(extra)
  d1 = R.dec.spec(extra, x, s6, L6, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, [], Mc.R.y(), cP, 2n, P, hH6, hry6)
  -Q1 = {s7 => &L7:List<&2, U32> -> {Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) &&
    U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) &&
    I.ImgOK.agree(x, Lg.St.cells(s6), Lg.St.cells(s7)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.dec(Mc.R.y()), Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s6, 0n, bud, Q1, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}),
    rt.nat.le_0(bud), d1,
    s7 => q => rt.ex_elim(List<&2, U32>,
      L7 => {Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) &&
        U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) &&
        I.ImgOK.agree(x, Lg.St.cells(s6), Lg.St.cells(s7)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s7, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})),
      q, L7 => p0 => (
      +p = {p0 : {Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) &&
        U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) &&
        I.ImgOK.agree(x, Lg.St.cells(s6), Lg.St.cells(s7)) == True{} : Bool}}
      +p5 = K.bool.and_l(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) &&
        U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)), I.ImgOK.agree(x, Lg.St.cells(s6), Lg.St.cells(s7)), p)
      +p4 = K.bool.and_l(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) &&
        U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)), Nat.is_le(R.Stat(s7), R.Stat(s6)), p5)
      +p3 = K.bool.and_l(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6),
        U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []), R.Shrunk(L7, L6), p3)
      +hH7 = K.bool.and_l(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []), R.Kept(s6, s7, L7, []), p2)
      +hsame7 = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, []),
        K.bool.and_r(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []), R.Kept(s6, s7, L7, []), p2))
      +hrfoc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.focus()), Lg.Reg(s6, Mc.R.focus()), Some{foc}, rt.same.reg(s6, s7, [], Mc.R.focus(), hsame7, {==}), hrfoc6)
      +hrn7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.n()), Lg.Reg(s6, Mc.R.n()), Some{cf}, rt.same.reg(s6, s7, [], Mc.R.n(), hsame7, {==}), hrn6)
      +hnx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s7), Lg.St.next(s6), K.bool.and_r(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6), U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)), p4)), hnx6)
      +hfi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), rt.same.first(s6, s7, [], hsame7), hfi6)
      +hstat7 = rt.nat.le_trans(Me.Stat(s7), Me.Stat(s6), Me.Stat(st),
        K.bool.and_r(Hp.H(x, s7, L7, [Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s6, s7, L7, []) && R.Shrunk(L7, L6) && U32.is_eq(Lg.St.next(s7), Lg.St.next(s6)), Nat.is_le(R.Stat(s7), R.Stat(s6)), p5), hstat6)
      rt.rwt.step_dec2(extra, x, st, s0, v, f, fs, foc, cf, s7, L7, bud, hH7, hrfoc7, hrn7, hnx7, hfi7, hstat7))))

def rt.rwt.body(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +P: Bk.Term, +f: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.h()))),
    Mc.M.pop(), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    rt.st3(st, 38, Mc.Img.quan(q)), Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.rwt{}, q, k, P, f}, fs}}, A.AO.next{A.AS{False{}, f, fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.rwt{}, q, k, P, f} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 38, qv)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cP = Hp.Fd(2n, m, sp)
  +cf = Hp.Fd(3n, m, sp)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{foc, 0n, v}], fr, fs, hh)
  +hH3 = rt.st3.h(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], 38, qv, hh)
  +hfix3 = rt.h.fix(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH3)
  +lt_y3 = rt.reg_lt(x, s3, Mc.R.y(), hfix3, {==})
  +hrh3 = rt.st3.reg_h(st, 38, qv, hn)
  +hcell3 = Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, 38, qv, sp), hcell)
  +em3 = rt.st3.cells(st, 38, qv)
  +he_y = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s3), Some{Hp.Fd(2n, Lg.St.cells(s3), sp)}, Some{cP},
    rt.eval.field(2n, Mc.M.g(Mc.R.h()), s3, sp, hrh3, hcell3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s3), m, em3))
  +s4 = Lg.St.set(s3, Mc.R.y(), cP)
  +hH4 = Hp.h.set(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.y(), cP, hH3, {==})
  +hfix4 = rt.h.fix(x, s4, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH4)
  +lt_n4 = rt.reg_lt(x, s4, Mc.R.n(), hfix4, {==})
  +hrh4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.h()), Lg.Reg(s3, Mc.R.h()), Some{sp}, rt.reg.set_ne(s3, Mc.R.y(), cP, Mc.R.h(), lt_y3, {==}), hrh3)
  +hcell4 = Equal.trans(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(s3, sp), True{}, rt.is_cell.set(s3, Mc.R.y(), cP, sp), hcell3)
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), m, Lg.cells.set(s3, Mc.R.y(), cP), em3)
  +he_n = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(3n, Mc.M.g(Mc.R.h())), s4), Some{Hp.Fd(3n, Lg.St.cells(s4), sp)}, Some{cf},
    rt.eval.field(3n, Mc.M.g(Mc.R.h()), s4, sp, hrh4, hcell4),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(3n, z, sp)}, Lg.St.cells(s4), m, em4))
  +s5 = Lg.St.set(s4, Mc.R.n(), cf)
  +hH5 = Hp.h.set(x, s4, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.n(), cf, hH4, {==})
  +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), m, Lg.cells.set(s4, Mc.R.n(), cf), em4)
  +hrsp5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()),
      rt.reg.set_ne(s4, Mc.R.n(), cf, Mc.R.sp(), lt_n4, {==}), rt.reg.set_ne(s3, Mc.R.y(), cP, Mc.R.sp(), lt_y3, {==})),
    rt.st3.reg(st, 38, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))
  +esp5 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s5, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), hrsp5)
  +ecP5 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s5, Mc.R.sp())), cP,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s5, Mc.R.sp())), Lg.St.cells(s5), m, em5),
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5))
  +ecf5 = Equal.trans(U32, Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, m, Lg.St.reg(s5, Mc.R.sp())), cf,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(3n, z, Lg.St.reg(s5, Mc.R.sp())), Lg.St.cells(s5), m, em5),
    Equal.cong(U32, U32, z => Hp.Fd(3n, m, z), Lg.St.reg(s5, Mc.R.sp()), sp, esp5))
  +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()),
        rt.reg.set_ne(s4, Mc.R.n(), cf, Mc.R.focus(), lt_n4, {==}), rt.reg.set_ne(s3, Mc.R.y(), cP, Mc.R.focus(), lt_y3, {==})),
      rt.st3.reg(st, 38, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hry5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.y()), Lg.Reg(s4, Mc.R.y()), Some{cP},
    rt.reg.set_ne(s4, Mc.R.n(), cf, Mc.R.y(), lt_n4, {==}), rt.reg.set_eq(s3, Mc.R.y(), cP, lt_y3))
  +hrn5 = rt.reg.set_eq(s4, Mc.R.n(), cf, lt_n4)
  +hnx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s3), Lg.St.next(st),
    Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(s3), Lg.next.set(s4, Mc.R.n(), cf), Lg.next.set(s3, Mc.R.y(), cP)),
    rt.st3.next(st, 38, qv))
  +hfi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s3), Lg.St.first(st),
    Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(s3), rt.first.set(s4, Mc.R.n(), cf), rt.first.set(s3, Mc.R.y(), cP)),
    rt.st3.first(st, 38, qv))
  +hstat5 = Equal.trans(Nat, Me.Stat(s5), Me.Stat(s3), Me.Stat(st),
    Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(s3), rt.stat.set(s4, Mc.R.n(), cf), rt.stat.set(s3, Mc.R.y(), cP)),
    rt.st3.stat(st, 38, qv))
  pp = R.pop.spec(funcs, x, s5, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hH5)
  -Qp = {s6 => &L6:List<&2, U32> -> {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
    R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool} : Cr.Cir.State -> Type}
  t5 = rt.tot_bind(funcs, Mc.M.pop(), Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s5, 0n, bud, Qp, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}),
    rt.nat.le_0(bud), pp,
    s6 => q0 => rt.ex_elim(List<&2, U32>,
      L6 => {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
        R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s6, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}})),
      q0, L6 => p0 => (
      +p = {p0 : {Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)) && Nat.is_le(R.Stat(s6), R.Stat(s5)) == True{} : Bool}}
      +p4 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)), Nat.is_le(R.Stat(s6), R.Stat(s5)), p)
      +p3 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s5, s6, L6, R.Pop.scr()), R.Shrunk(L6, L), p3)
      +hH6a = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
        R.Kept(s5, s6, L6, R.Pop.scr()), p2)
      +hH6 = Equal.trans(Bool, Hp.H(x, s6, L6, [Hp.Rt{cP, 2n, P}, Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
        Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []), True{},
        Equal.trans(Bool, Hp.H(x, s6, L6, [Hp.Rt{cP, 2n, P}, Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
          Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
          Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
          Equal.cong(U32, Bool, z => Hp.H(x, s6, L6, [Hp.Rt{z, 2n, P}, Hp.Rt{cf, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []), cP, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), cP, ecP5)),
          Equal.cong(U32, Bool, z => Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{z, 0n, f}, Hp.Rt{foc, 0n, v}], fs, []), cf, Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), Equal.sym(U32, Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), cf, ecf5))),
        hH6a)
      +hsame6 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s5), Lg.St.cells(s6)), R.Same(s5, s6, R.Pop.scr()),
        K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []),
          R.Kept(s5, s6, L6, R.Pop.scr()), p2))
      +hry6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.y()), Lg.Reg(s5, Mc.R.y()), Some{cP}, rt.same.reg(s5, s6, R.Pop.scr(), Mc.R.y(), hsame6, {==}), hry5)
      +hrfoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.focus()), Lg.Reg(s5, Mc.R.focus()), Some{foc}, rt.same.reg(s5, s6, R.Pop.scr(), Mc.R.focus(), hsame6, {==}), hrfoc5)
      +hrn6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.n()), Lg.Reg(s5, Mc.R.n()), Some{cf}, rt.same.reg(s5, s6, R.Pop.scr(), Mc.R.n(), hsame6, {==}), hrn5)
      +hnx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s6), Lg.St.next(s5), K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)), p4)), hnx5)
      +hfi6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), rt.same.first(s5, s6, R.Pop.scr(), hsame6), hfi5)
      +hstat6 = Equal.trans(Bool, Nat.is_le(Me.Stat(s6), Me.Stat(st)), Nat.is_le(Me.Stat(s6), Me.Stat(s5)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s6), z), Me.Stat(st), Me.Stat(s5), Equal.sym(Nat, Me.Stat(s5), Me.Stat(st), hstat5)),
        K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 2n, P}, Hp.Rt{Hp.Fd(3n, Lg.St.cells(s5), Lg.St.reg(s5, Mc.R.sp())), 0n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s5, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(s5)), Nat.is_le(R.Stat(s6), R.Stat(s5)), p))
      rt.rwt.step_dec1(extra, x, st, s0, v, P, f, fs, foc, cP, cf, s6, L6, bud, hH6, hry6, hrfoc6, hrn6, hnx6, hfi6, hstat6))))
  rt.tot_set(funcs, Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s3, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}), cP, he_y, lt_y3,
    rt.tot_set(funcs, Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.h())),
      Mc.M.do([Mc.M.pop(), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s4, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}), cf, he_n, lt_n4, t5))

def rt.u32.lt_not_le_go(c1: Cmp, c2: Cmp, +x: Nat, +y: Nat, r1: N.Rel(c1, x, y), r2: N.Rel(c2, y, x),
  +h1: {Cmp.is_lt(c1) == True{} : Bool}, +h2: {Cmp.is_le(c2) == True{} : Bool}) -> Empty:
  match c1 r1 h1:
    case LT{} rlt _:
      +hle = N.rel_le(c2, y, x, r2, %Equal.sym(Bool, Cmp.is_le(c2), True{}, h2) : N.T(_); Unit{})
      N.not_succ_le(y, N.le_trans(1n+y, 1n+x, y, hle, rlt))
    case EQ{} _ hf:
      K.bool.ff(Empty, hf)
    case GT{} _ hf:
      K.bool.ff(Empty, hf)

def rt.canon_tag_eq_non10(+t: U32, +k: U32,
  +hne: {U32.is_eq(10, k) == False{} : Bool},
  +hlt: {U32.is_lt(k, 19) == True{} : Bool}) ->
  {U32.is_eq(t, k) == U32.is_eq(Hp.V.tag.of(t), k) : Bool}:
  K.bool.case(U32.is_le(19, t) && U32.is_le(t, 22),
    {U32.is_eq(t, k) == U32.is_eq(Hp.V.tag.of(t), k) : Bool},
    ht =>
      +h19 = K.bool.and_l(U32.is_le(19, t), U32.is_le(t, 22), ht)
      +hneq = K.bool.case(U32.is_eq(t, k), {U32.is_eq(t, k) == False{} : Bool},
        heq =>
          +etk = SB.U32.eq(t, k, heq)
          +h19k = {(%etk : {U32.is_le(19, _) == True{} : Bool}; h19) : {U32.is_le(19, k) == True{} : Bool}}
          Empty.absurd({U32.is_eq(t, k) == False{} : Bool},
            rt.u32.lt_not_le_go(U32.cmp(k, 19), U32.cmp(19, k), U32.to_nat(k), 19n, N.U32.rel(k, 19), N.U32.rel(19, k), hlt, h19k)),
        hf => hf)
      %Equal.sym(Bool, U32.is_le(19, t) && U32.is_le(t, 22), True{}, ht) :
        {U32.is_eq(t, k) == U32.is_eq(Bool.pick(U32, _, 10, t), k) : Bool}
      Equal.trans(Bool, U32.is_eq(t, k), False{}, U32.is_eq(10, k), hneq, Equal.sym(Bool, U32.is_eq(10, k), False{}, hne)),
    hf =>
      %Equal.sym(Bool, U32.is_le(19, t) && U32.is_le(t, 22), False{}, hf) :
        {U32.is_eq(t, k) == U32.is_eq(Bool.pick(U32, _, 10, t), k) : Bool}
      {==})

def rt.tag_of_eq_non10(+t: U32, +k: U32,
  +hne: {U32.is_eq(10, k) == False{} : Bool},
  +hlt: {U32.is_lt(k, 19) == True{} : Bool},
  +he: {Hp.V.tag.of(t) == k : U32}) -> {t == k : U32}:
  +e1 = Equal.trans(Bool, U32.is_eq(t, k), U32.is_eq(Hp.V.tag.of(t), k), True{},
    rt.canon_tag_eq_non10(t, k, hne, hlt),
    Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(t), k), U32.is_eq(k, k), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, k), Hp.V.tag.of(t), k, he), SB.U32.is_eq.refl(k)))
  SB.U32.eq(t, k, e1)

def Mv.mv.ret.rwt(extra, x, st, v, q, k, P, f, fs, iv):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.rwt{}, q, k, P, f} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.need(A.AM.is_rfl(v), A.AS{False{}, f, fs})
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 38, qv)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +hrts = rt.h.rts(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +hfc = rt.rts1.cell(x, st, foc, 0n, v, hrts)
  +hftm = rt.rts1.tm(x, st, foc, 0n, v, hrts)
  +etg = Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), foc, 0n, v, hftm)
  +hrf3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    rt.st3.reg(st, 38, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==}), Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hfc3 = Equal.trans(Bool, Lg.St.is_cell(s3, foc), Lg.St.is_cell(st, foc), True{}, rt.st3.is_cell(st, 38, qv, foc), hfc)
  +he_tg = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.focus())), s3), Some{Hp.Tg(Lg.St.cells(s3), foc)}, Some{Hp.Tg(Lg.St.cells(st), foc)},
    rt.eval.tag(Mc.M.g(Mc.R.focus()), s3, foc, hrf3, hfc3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, foc)}, Lg.St.cells(s3), Lg.St.cells(st), rt.st3.cells(st, 38, qv)))
  +he_eq_b = Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(st), foc), Mc.T.rfl()),
    U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), foc)), Mc.T.rfl()), A.AM.is_rfl(v),
    rt.canon_tag_eq_non10(Hp.Tg(Lg.St.cells(st), foc), Mc.T.rfl(), {==}, {==}),
    Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), foc)), Mc.T.rfl()),
      U32.is_eq(Hp.V.tag(v), Mc.T.rfl()), A.AM.is_rfl(v),
      Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.rfl()), Hp.V.tag.of(Hp.Tg(Lg.St.cells(st), foc)), Hp.V.tag(v), etg),
      rt.v_tag_is_rfl(v)))
  +he_eq = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl())), s3),
    Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(st), foc), Mc.T.rfl()))}, Some{Bool.to_u32(A.AM.is_rfl(v))},
    rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl()), s3, Hp.Tg(Lg.St.cells(st), foc), Mc.T.rfl(), he_tg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, U32.is_eq(Hp.Tg(Lg.St.cells(st), foc), Mc.T.rfl()), A.AM.is_rfl(v), he_eq_b))
  trwt = K.bool.case(A.AM.is_rfl(v), Lg.Tot.with(funcs, Mc.M.ret.rwt(), s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    ht1 => (
      +eo = Equal.cong(Bool, A.AO, b => A.AM.need(b, A.AS{False{}, f, fs}), A.AM.is_rfl(v), True{}, ht1)
      +hec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl())), s3),
        Some{Bool.to_u32(A.AM.is_rfl(v))}, Some{1}, he_eq, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, A.AM.is_rfl(v), True{}, ht1))
      %Equal.sym(A.AO, o, A.AO.next{A.AS{False{}, f, fs}}, eo) : Lg.Tot.with(funcs, Mc.M.ret.rwt(), s3, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
      Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl())),
        Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.h()))),
          Mc.M.pop(), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.halt(2), s3, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, f, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, f, fs}}),
        1, hec, rt.rwt.body(extra, x, st, v, q, k, P, f, fs, iv))),
    hf1 => (
      +eo = Equal.cong(Bool, A.AO, b => A.AM.need(b, A.AS{False{}, f, fs}), A.AM.is_rfl(v), False{}, hf1)
      +hec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl())), s3),
        Some{Bool.to_u32(A.AM.is_rfl(v))}, Some{0}, he_eq, Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, A.AM.is_rfl(v), False{}, hf1))
      %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) : Lg.Tot.with(funcs, Mc.M.ret.rwt(), s3, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
      Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.rfl())),
        Mc.M.do([Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.n(), Mc.M.f(3n, Mc.M.g(Mc.R.h()))),
          Mc.M.pop(), Mc.M.dec(Mc.R.y()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        Mc.M.halt(2), s3, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
        0, hec, Lg.tot.of_wp.go(funcs, False{}, Mc.M.halt(2), s3, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==}))))
  rt.enter_noij(funcs, x, st, v, A.FK.rwt{}, q, k, P, f, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv, {==}, trwt)

# Mv.mv.ret.mina
# --------------

def rt.tot_nop(+funcs: List<&2, Cr.Cir.Func>, +a: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  t: Lg.Tot.with(funcs, a, st, b, Q, H)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.seq{a, Cr.Cir.Stmt.nop{}}, st, b, Q, H):
  Lg.tot.seq.go(funcs, False{}, a, Cr.Cir.Stmt.nop{}, st, b, Q, H,
    Lg.tot.wk.go(funcs, False{}, a, st, b, b, Q, x => Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, x, b, Q, H), H, H,
      rt.nat.le_refl(b),
      x => rt.dup_st(x, y => Q(y) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, y, b, Q, H),
        y => q => Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, y, b, _ => z => Q(z), H, q)),
      k => x => h => h, t))

def rt.le_to_bool(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      rt.nat.le_0(b)
    case 1n+p 0n:
      Empty.absurd({Nat.is_le(1n+p, 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      rt.le_to_bool(p, q, h)

def rt.u32.le_nat_le(+a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  N.rel_le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b),
    %Equal.sym(Bool, U32.is_le(a, b), True{}, h) : N.T(_); Unit{})

def rt.u32.lt_nat_le_go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_lt(c) == True{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      r
    case EQ{}:
      K.bool.ff(N.Le(1n+x, y), h)
    case GT{}:
      K.bool.ff(N.Le(1n+x, y), h)

def rt.u32.lt_nat_le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  rt.u32.lt_nat_le_go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def rt.u32.ge_nat_le_go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +h: {Cmp.is_ge(c) == True{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      K.bool.ff(N.Le(y, x), h)
    case EQ{}:
      N.le_rw_l(x, y, x, r, N.le_refl(x))
    case GT{}:
      N.le_trans(y, 1n+y, x, N.le_succ(y, y, N.le_refl(y)), r)

def rt.u32.ge_nat_le(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  rt.u32.ge_nat_le_go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def rt.u32.le_of_nat_go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

def rt.u32.le_of_nat(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  rt.u32.le_of_nat_go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def rt.u32.le_trans(+a: U32, +b: U32, +c: U32, +h1: {U32.is_le(a, b) == True{} : Bool},
  +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  rt.u32.le_of_nat(a, c, N.le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c),
    rt.u32.le_nat_le(a, b, h1), rt.u32.le_nat_le(b, c, h2)))

def rt.u32.eq_of_nat_go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), r)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, r)))

def rt.u32.eq_of_nat(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  rt.u32.eq_of_nat_go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def rt.u32.not_789_go(n: Nat, +z: U32, +en: {U32.to_nat(z) == n : Nat},
  +h7: {U32.is_eq(z, 7) == False{} : Bool}, +h8: {U32.is_eq(z, 8) == False{} : Bool}, +h9: {U32.is_eq(z, 9) == False{} : Bool},
  hge: N.Le(7n, n), hle: N.Le(n, 9n)) -> Empty:
  match n:
    case 0n: hge
    case 1n+n1:
      match n1:
        case 0n: hge
        case 1n+n2:
          match n2:
            case 0n: hge
            case 1n+n3:
              match n3:
                case 0n: hge
                case 1n+n4:
                  match n4:
                    case 0n: hge
                    case 1n+n5:
                      match n5:
                        case 0n: hge
                        case 1n+n6:
                          match n6:
                            case 0n: hge
                            case 1n+n7:
                              match n7:
                                case 0n:
                                  K.bool.tf2(Empty, U32.is_eq(z, 7), rt.u32.eq_of_nat(z, 7, en), h7)
                                case 1n+n8:
                                  match n8:
                                    case 0n:
                                      K.bool.tf2(Empty, U32.is_eq(z, 8), rt.u32.eq_of_nat(z, 8, en), h8)
                                    case 1n+n9:
                                      match n9:
                                        case 0n:
                                          K.bool.tf2(Empty, U32.is_eq(z, 9), rt.u32.eq_of_nat(z, 9, en), h9)
                                        case 1n+_:
                                          hle

def rt.and_bool(a: Bool, b: Bool) -> {U32.and(Bool.to_u32(a), Bool.to_u32(b)) == Bool.to_u32(Bool.and(a, b)) : U32}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def rt.u32.not_789(+z: U32, +h7: {U32.is_eq(z, 7) == False{} : Bool},
  +h8: {U32.is_eq(z, 8) == False{} : Bool}, +h9: {U32.is_eq(z, 9) == False{} : Bool}) ->
  {U32.and(Bool.to_u32(U32.is_ge(z, 7)), Bool.to_u32(U32.is_le(z, 9))) == 0 : U32}:
  Equal.trans(U32, U32.and(Bool.to_u32(U32.is_ge(z, 7)), Bool.to_u32(U32.is_le(z, 9))),
    Bool.to_u32(Bool.and(U32.is_ge(z, 7), U32.is_le(z, 9))), 0,
    rt.and_bool(U32.is_ge(z, 7), U32.is_le(z, 9)),
    K.bool.case(U32.is_ge(z, 7), {Bool.to_u32(Bool.and(U32.is_ge(z, 7), U32.is_le(z, 9))) == 0 : U32},
      hge =>
        K.bool.case(U32.is_le(z, 9), {Bool.to_u32(Bool.and(U32.is_ge(z, 7), U32.is_le(z, 9))) == 0 : U32},
          hle => Empty.absurd({Bool.to_u32(Bool.and(U32.is_ge(z, 7), U32.is_le(z, 9))) == 0 : U32},
            rt.u32.not_789_go(U32.to_nat(z), z, {==}, h7, h8, h9, rt.u32.ge_nat_le(z, 7, hge), rt.u32.le_nat_le(z, 9, hle))),
          hnle =>
            %Equal.sym(Bool, U32.is_ge(z, 7), True{}, hge) : {Bool.to_u32(Bool.and(_, U32.is_le(z, 9))) == 0 : U32}
            %Equal.sym(Bool, U32.is_le(z, 9), False{}, hnle) : {Bool.to_u32(Bool.and(True{}, _)) == 0 : U32}
            {==}),
      hnge =>
        %Equal.sym(Bool, U32.is_ge(z, 7), False{}, hnge) : {Bool.to_u32(Bool.and(_, U32.is_le(z, 9))) == 0 : U32}
        {==}))

def rt.v_keep_some(zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht =>
          (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h),
        hf =>
          +e0 = {(%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; h) : {None{} == Some{t} : Maybe<&2, Bk.Term>}}
          Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, (%e0 : K.maybe.T(Bk.Term, _); Unit{})))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, (%h : K.maybe.T(Bk.Term, _); Unit{}))

def rt.unlab(z: Maybe<&2, Bk.Term>) -> Maybe<&2, List<&2, Word(8n)>>:
  match z:
    case Some{Bk.Term.Lab{w}}: Some{w}
    case _: None{}

def rt.v_lab_some(r: Maybe<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>,
  +h: {Hp.V.lab(r) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {r == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Some{+j}:
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, List<&2, Word(8n)>>, rt.unlab,
        Some{Bk.Term.Lab{j}}, Some{Bk.Term.Lab{k}}, h)
    case None{}:
      Empty.absurd({None{} == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        (%h : K.maybe.T(Bk.Term, _); Unit{}))

def rt.tm_lab_name(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
        (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n:
      +etg = rt.tag_of_eq_non10(Hp.Tg(m, c), 13, {==}, {==}, Hp.view.tag(1n, x, m, c, 0n, Bk.Term.Lab{k}, htm))
      +hbld = rt.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => fn => None{}),
        x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hlab = {(%etg :
        {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => d1 => d2 => fn => None{}) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; hbld) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}}
      rt.v_lab_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hlab)
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +etg = rt.tag_of_eq_non10(Hp.Tg(m, c), 13, {==}, {==}, Hp.view.tag(2n+f2, x, m, c, 0n, Bk.Term.Lab{k}, htm))
      +hbld = rt.v_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), fn)),
        x, m, c, 0n, Bk.Term.Lab{k}, htm)
      +hlab = {(%etg :
        {Hp.V.build(U32.to_nat(_), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => d1 => d2 => fn => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), fn)) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}; hbld) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}}
      rt.v_lab_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), k, hlab)

def rt.tm_lab_info(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
  -G: Type,
  cont: @+hn: {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} ->
        @+hid: {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32} -> G) -> G:
  +hn = rt.tm_lab_name(g, x, m, c, k, htm)
  +hchk = Hp.view.chk(g, x, m, c, 0n, Bk.Term.Lab{k}, htm)
  +hc7 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Lab{k})) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{k}, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Lab{k}) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Lab{k}) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk)
  +hc6 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Lab{k})) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{k}, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Lab{k}) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Lab{k}), Hp.V.fv.ok(m, c), hc7)
  +hleaf = K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(Bk.Term.Lab{k})) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Lab{k}, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), Bk.Term.Lab{k}),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), 0n, Bk.Term.Lab{k}), hc6)
  cont(hn, SB.U32.eq(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0), hleaf))

def rt.name_eq_refl(xs: List<&2, Word(8n)>) -> {Sd.Name.is_eq(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{+b, rest}:
      K.bool.and_i(Cmp.is_eq(Word.cmp(8n, b, b)), Sd.Name.is_eq(rest, rest), SB.W.cmp.refl(8n, b), rt.name_eq_refl(rest))

def rt.name_eq_ok(xs: List<&2, Word(8n)>, ys: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(xs, ys) == True{} : Bool}) ->
  {xs == ys : List<&2, Word(8n)>}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} Con{_, _}: K.bool.ff({Nil{} == ys : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}: K.bool.ff({xs == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+a, +ar} Con{+b, +br}:
      +e1 = SB.W.eq(8n, a, b, K.bool.and_l(Cmp.is_eq(Word.cmp(8n, a, b)), Sd.Name.is_eq(ar, br), h))
      +e2 = rt.name_eq_ok(ar, br, K.bool.and_r(Cmp.is_eq(Word.cmp(8n, a, b)), Sd.Name.is_eq(ar, br), h))
      %e1 : {Con{a, ar} == Con{_, br} : List<&2, Word(8n)>}
      %e2 : {Con{a, ar} == Con{a, _} : List<&2, Word(8n)>}
      {==}

def rt.and_l(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  K.bool.and_l(a, b, h)

def rt.imgok_q_labs(+x: Hp.Cx, +m: Cr.Cir.Cells, +hi: {Hp.ImgOK(x, m) == True{} : Bool}, -G: Type,
  cont: @+h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool} ->
        @+hq0: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool} ->
        @+hq1: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool} ->
        @+hq2: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool} -> G) -> G:
  +g = U32.to_nat(Hp.Cx.im(x))
  +h1 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), hi)
  +h2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h1)
  +h3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m), h2)
  +h307 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), h3)
  +hf = K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), h3)
  +p7 = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit()) && Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con()) && Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon()) && Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true()) &&
    Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false())
  +p8 = p7 && Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +f25 = K.bool.and_l(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +f24 = K.bool.and_l(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), f25)
  +f23 = K.bool.and_l(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), f24)
  +f22 = K.bool.and_l(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), f23)
  +f21 = K.bool.and_l(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), f22)
  +f20 = K.bool.and_l(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f21)
  +f19 = K.bool.and_l(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f20)
  +f18 = K.bool.and_l(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f19)
  +f17 = K.bool.and_l(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), f18)
  +f16 = K.bool.and_l(p16, Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), f17)
  +f15 = K.bool.and_l(p15, Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), f16)
  +f14 = K.bool.and_l(p14, Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), f15)
  +f13 = K.bool.and_l(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), f14)
  +f12 = K.bool.and_l(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), f13)
  +f11 = K.bool.and_l(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), f12)
  +f10 = K.bool.and_l(p10, Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), f11)
  +hq2 = K.bool.and_r(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), f10)
  +f9 = K.bool.and_l(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), f10)
  +hq1 = K.bool.and_r(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), f9)
  +f8 = K.bool.and_l(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), f9)
  +hq0 = K.bool.and_r(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), f8)
  cont(h307, hq0, hq1, hq2)

def rt.lab_cmp(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>, +i: U32, +name: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>},
  +hil: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, i, name) == True{} : Bool}) ->
  {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool}:
  +ef2 = SB.U32.eq(Hp.Fd(2n, m, Mc.I.lab(i)), i,
    K.bool.and_l(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), Bk.Term.Lab{name}), hil))
  +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, Mc.I.lab(i)), i), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), Bk.Term.Lab{name}), hil)
  +his = K.bool.and_r(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{name}),
    K.bool.and_l(Hp.Fl(m, Mc.I.lab(i), Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{name}),
      Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, Mc.I.lab(i)), x), hat))
  +htmi = rt.v_is_some(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), 0n), Bk.Term.Lab{name}, his)
  rt.tm_lab_info(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.lab(i), name, htmi, {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
    hni => hidi =>
      +hki = {(%ef2 : {Hp.V.name(Hp.Cx.ks(x), _) == Some{name} : Maybe<&2, List<&2, Word(8n)>>}; hni) : {Hp.V.name(Hp.Cx.ks(x), i) == Some{name} : Maybe<&2, List<&2, Word(8n)>>}}
      +hkid = Equal.trans(U32, Mc.Img.id(Hp.Cx.ks(x), name, 0), Hp.Fd(2n, m, Mc.I.lab(i)), i,
        Equal.sym(U32, Hp.Fd(2n, m, Mc.I.lab(i)), Mc.Img.id(Hp.Cx.ks(x), name, 0), hidi), ef2)
      rt.tm_lab_info(g, x, m, c, k, htm, {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
        hn => hid =>
          K.bool.case(U32.is_eq(Hp.Fd(2n, m, c), i), {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
            ht =>
              +ei = SB.U32.eq(Hp.Fd(2n, m, c), i, ht)
              +hnc = {(%ei : {Hp.V.name(Hp.Cx.ks(x), _) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}; hn) : {Hp.V.name(Hp.Cx.ks(x), i) == Some{k} : Maybe<&2, List<&2, Word(8n)>>}}
              +esk = Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{k}, Hp.V.name(Hp.Cx.ks(x), i), Some{name},
                Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), i), Some{k}, hnc), hki)
              +ek = Equal.cong(Maybe<&2, List<&2, Word(8n)>>, List<&2, Word(8n)>,
                z => Maybe.default(&2, List<&2, Word(8n)>, z, Nil{}), Some{k}, Some{name}, esk)
              %Equal.sym(Bool, U32.is_eq(Hp.Fd(2n, m, c), i), True{}, ht) : {_ == Sd.Name.is_eq(k, name) : Bool}
              %ek : {True{} == Sd.Name.is_eq(k, _) : Bool}
              Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, rt.name_eq_refl(k)),
            hf =>
              K.bool.case(Sd.Name.is_eq(k, name), {U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool},
                ht2 =>
                  +ek = rt.name_eq_ok(k, name, ht2)
                  +e2 = Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), name, 0), i,
                    Equal.trans(U32, Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), k, 0), Mc.Img.id(Hp.Cx.ks(x), name, 0),
                      hid, Equal.cong(List<&2, Word(8n)>, U32, z => Mc.Img.id(Hp.Cx.ks(x), z, 0), k, name, ek)), hkid)
                  +ht3 = Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), i), U32.is_eq(i, i), True{},
                    Equal.cong(U32, Bool, z => U32.is_eq(z, i), Hp.Fd(2n, m, c), i, e2), SB.U32.is_eq.refl(i))
                  K.bool.tf2({U32.is_eq(Hp.Fd(2n, m, c), i) == Sd.Name.is_eq(k, name) : Bool}, U32.is_eq(Hp.Fd(2n, m, c), i), ht3, hf),
                hf2 => Equal.trans(Bool, U32.is_eq(Hp.Fd(2n, m, c), i), False{}, Sd.Name.is_eq(k, name), hf,
                  Equal.sym(Bool, Sd.Name.is_eq(k, name), False{}, hf2))))))

def rt.q_id(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}: Mc.N.q0()
    case Bk.Quan.Q1{}: Mc.N.q1()
    case Bk.Quan.Q2{}: Mc.N.q2()

def rt.qmin_u32(+p: U32, +k: U32) -> U32:
  +pick3 = U32.or(U32.and(Mc.N.q0(), U32.sub(0, U32.or(Bool.to_u32(U32.is_eq(p, Mc.N.q0())), Bool.to_u32(U32.is_eq(k, Mc.N.q0()))))),
    U32.and(Mc.N.q1(), U32.sub(U32.or(Bool.to_u32(U32.is_eq(p, Mc.N.q0())), Bool.to_u32(U32.is_eq(k, Mc.N.q0()))), 1)))
  +pick2 = U32.or(U32.and(p, U32.sub(0, Bool.to_u32(U32.is_eq(k, Mc.N.q2())))), U32.and(pick3, U32.sub(Bool.to_u32(U32.is_eq(k, Mc.N.q2())), 1)))
  U32.add(U32.or(U32.and(k, U32.sub(0, Bool.to_u32(U32.is_eq(p, Mc.N.q2())))), U32.and(pick2, U32.sub(Bool.to_u32(U32.is_eq(p, Mc.N.q2())), 1))), 1)

def rt.qmin_eq(p: Bk.Quan, q: Bk.Quan) -> {rt.qmin_u32(rt.q_id(p), rt.q_id(q)) == Mc.I.lab(rt.q_id(El.Quan.min(p, q))) : U32}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}: {==}

def rt.eval_pick(+ce: Cr.Cir.Expr, +ae: Cr.Cir.Expr, +be: Cr.Cir.Expr, +st: Cr.Cir.State, +cv: U32, +av: U32, +bv: U32,
  +hc: {Cr.Cir.eval(ce, st) == Some{cv} : Maybe<&2, U32>},
  +ha: {Cr.Cir.eval(ae, st) == Some{av} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(be, st) == Some{bv} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.pick(ce, ae, be), st) == Some{U32.or(U32.and(av, U32.sub(0, cv)), U32.and(bv, U32.sub(cv, 1)))} : Maybe<&2, U32>}:
  +h1 = rt.eval.op(Cr.Cir.Op.sub{}, Mc.M.c(0), ce, st, 0, cv, {==}, hc)
  +h2 = rt.eval.op(Cr.Cir.Op.and{}, ae, Mc.M.sub(Mc.M.c(0), ce), st, av, U32.sub(0, cv), ha, h1)
  +h3 = rt.eval.op(Cr.Cir.Op.sub{}, ce, Mc.M.c(1), st, cv, 1, hc, {==})
  +h4 = rt.eval.op(Cr.Cir.Op.and{}, be, Mc.M.sub(ce, Mc.M.c(1)), st, bv, U32.sub(cv, 1), hb, h3)
  rt.eval.op(Cr.Cir.Op.or{}, Mc.M.and(ae, Mc.M.sub(Mc.M.c(0), ce)), Mc.M.and(be, Mc.M.sub(ce, Mc.M.c(1))), st,
    U32.and(av, U32.sub(0, cv)), U32.and(bv, U32.sub(cv, 1)), h2, h4)

def rt.eval_qmin_add(+st: Cr.Cir.State, +pv: U32, +kv: U32,
  +hrp: {Lg.Reg(st, Mc.R.p()) == Some{pv} : Maybe<&2, U32>},
  +hrk: {Lg.Reg(st, Mc.R.k()) == Some{kv} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1)), st) == Some{rt.qmin_u32(pv, kv)} : Maybe<&2, U32>}:
  +hp0 = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q0()), st, pv, Mc.N.q0(), hrp, {==})
  +hk0 = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q0()), st, kv, Mc.N.q0(), hrk, {==})
  +hor0 = rt.eval.op(Cr.Cir.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q0())), Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q0())), st,
    Bool.to_u32(U32.is_eq(pv, Mc.N.q0())), Bool.to_u32(U32.is_eq(kv, Mc.N.q0())), hp0, hk0)
  +hpk3 = rt.eval_pick(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q0())), Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q0()))),
    Mc.M.c(Mc.N.q0()), Mc.M.c(Mc.N.q1()), st,
    U32.or(Bool.to_u32(U32.is_eq(pv, Mc.N.q0())), Bool.to_u32(U32.is_eq(kv, Mc.N.q0()))), Mc.N.q0(), Mc.N.q1(), hor0, {==}, {==})
  +hk2 = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q2()), st, kv, Mc.N.q2(), hrk, {==})
  +v3 = U32.or(U32.and(Mc.N.q0(), U32.sub(0, U32.or(Bool.to_u32(U32.is_eq(pv, Mc.N.q0())), Bool.to_u32(U32.is_eq(kv, Mc.N.q0()))))),
    U32.and(Mc.N.q1(), U32.sub(U32.or(Bool.to_u32(U32.is_eq(pv, Mc.N.q0())), Bool.to_u32(U32.is_eq(kv, Mc.N.q0()))), 1)))
  +hpk2 = rt.eval_pick(Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q2())), Mc.M.g(Mc.R.p()),
    Mc.M.pick(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q0())), Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q0()))), Mc.M.c(Mc.N.q0()), Mc.M.c(Mc.N.q1())),
    st, Bool.to_u32(U32.is_eq(kv, Mc.N.q2())), pv, v3, hk2, hrp, hpk3)
  +hp2 = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q2()), st, pv, Mc.N.q2(), hrp, {==})
  +v2 = U32.or(U32.and(pv, U32.sub(0, Bool.to_u32(U32.is_eq(kv, Mc.N.q2())))), U32.and(v3, U32.sub(Bool.to_u32(U32.is_eq(kv, Mc.N.q2())), 1)))
  +hpk1 = rt.eval_pick(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q2())), Mc.M.g(Mc.R.k()),
    Mc.M.pick(Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q2())), Mc.M.g(Mc.R.p()),
      Mc.M.pick(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(Mc.N.q0())), Mc.M.eq(Mc.M.g(Mc.R.k()), Mc.M.c(Mc.N.q0()))), Mc.M.c(Mc.N.q0()), Mc.M.c(Mc.N.q1()))),
    st, Bool.to_u32(U32.is_eq(pv, Mc.N.q2())), kv, v2, hp2, hrk, hpk2)
  +v1 = U32.or(U32.and(kv, U32.sub(0, Bool.to_u32(U32.is_eq(pv, Mc.N.q2())))), U32.and(v2, U32.sub(Bool.to_u32(U32.is_eq(pv, Mc.N.q2())), 1)))
  rt.eval.op(Cr.Cir.Op.add{}, Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1), st, v1, 1, hpk1, {==})

def rt.eval_quan(+e: Cr.Cir.Expr, +st: Cr.Cir.State, +v: U32, +he: {Cr.Cir.eval(e, st) == Some{v} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.quan(e), st) == Some{U32.and(Bool.to_u32(U32.is_ge(v, 7)), Bool.to_u32(U32.is_le(v, 9)))} : Maybe<&2, U32>}:
  +h1 = rt.eval.op(Cr.Cir.Op.ge_u{}, e, Mc.M.c(7), st, v, 7, he, {==})
  +h2 = rt.eval.op(Cr.Cir.Op.le_u{}, e, Mc.M.c(9), st, v, 9, he, {==})
  rt.eval.op(Cr.Cir.Op.and{}, Mc.M.ge(e, Mc.M.c(7)), Mc.M.le(e, Mc.M.c(9)), st,
    Bool.to_u32(U32.is_ge(v, 7)), Bool.to_u32(U32.is_le(v, 9)), h1, h2)

def rt.word_and_zero_l(n: Nat, x: Word(n)) -> {Word.and(n, K.word.zero(n), x) == K.word.zero(n) : Word(n)}:
  match n x:
    case 0n WNil{}: {==}
    case 1n+p WCon{_, r}: Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, K.word.zero(p), r), K.word.zero(p), rt.word_and_zero_l(p, r))

def rt.u32_and_zero_l(w: U32) -> {U32.and(0, w) == 0 : U32}:
  match w:
    case U32{ww}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, K.word.zero(32n), ww), K.word.zero(32n), rt.word_and_zero_l(32n, ww))

def rt.q_static_mask(+m: Cr.Cir.Cells, +c: U32, +etg: {Hp.Tg(m, c) == 13 : U32}) -> {Hp.V.mask(m, c) == 0 : U32}:
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.V.mask(m, c) == 0 : U32},
    ht =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), True{}, ht) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), 13, etg) : {U32.and(Hs.Tbl.mask(_), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))) == 0 : U32}
      rt.u32_and_zero_l(U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))),
    hf =>
      %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hf) :
        {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == 0 : U32}
      %Equal.sym(U32, Hp.Tg(m, c), 13, etg) : {Hs.Tbl.mask(_) == 0 : U32}
      {==})

def rt.q_static_rc_cells(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32,
  +hg: N.Le(1n, g), +etg: {Hp.Tg(Lg.St.cells(st), c) == 13 : U32}, +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool}) ->
  {Hp.V.rc(g, Lg.St.cells(st), c, 0n) && Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  match g:
    case 0n: Empty.absurd({Hp.V.rc(0n, Lg.St.cells(st), c, 0n) && Hp.V.all.in(Hp.V.cells(0n, Lg.St.cells(st), c), x, st, L) == True{} : Bool}, hg)
    case 1n++f:
      +m = Lg.St.cells(st)
      +emk = rt.q_static_mask(m, c, etg)
      +hrc = Equal.trans(Bool, Hp.V.rc(1n+f, m, c, 0n),
        Bool.pick(Bool, U32.is_zero(13), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(13, 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(13, 3n))))),
        True{},
        Equal.cong(U32, Bool, tg => Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n))))),
          Hp.Tg(m, c), 13, etg),
        Equal.cong(U32, Bool, mk =>
          Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), 0n)) &&
          Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), 0n)),
          Hp.V.mask(m, c), 0, emk))
      +ecells = Equal.cong(U32, List<&2, U32>, mk => Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
        Hp.V.mask(m, c), 0, emk)
      +hall = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(1n+f, m, c), x, st, L), Hp.V.all.in([c], x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), Hp.V.cells(1n+f, m, c), [c], ecells),
        K.bool.and_i(Hp.V.in(x, st, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), himg), {==}))
      K.bool.and_i(Hp.V.rc(1n+f, m, c, 0n), Hp.V.all.in(Hp.V.cells(1n+f, m, c), x, st, L), hrc, hall)

def rt.nat.add_sub(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b:
    case 0n _: rt.nat.sub_zero_r(b)
    case 1n+p 0n: Empty.absurd({1n+Nat.add(p, 0n) == 0n : Nat}, h)
    case 1n++p 1n++q: Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, Nat.sub(q, p)), q, rt.nat.add_sub(p, q, h))

def rt.q_lab_pick(q: Bk.Quan, +x: Hp.Cx, +m: Cr.Cir.Cells,
  +hq0: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool},
  +hq1: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool},
  +hq2: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool}) ->
  {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, rt.q_id(q), El.Quan.name(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: hq0
    case Bk.Quan.Q1{}: hq1
    case Bk.Quan.Q2{}: hq2

def rt.q_cn_nz(q: Bk.Quan) -> {Bool.not(U32.is_zero(Mc.I.lab(rt.q_id(q)))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def rt.q_cn_307(q: Bk.Quan) -> {U32.is_le(Mc.I.lab(rt.q_id(q)), 307) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def rt.h_add_q_lab(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +fs: List<&2, A.AF>, +q: Bk.Quan,
  +hH: {Hp.H(x, st, L, [], fs, []) == True{} : Bool}) ->
  {Hp.H(x, st, L, [Hp.Rt{Mc.I.lab(rt.q_id(q)), 0n, Bk.Term.Lab{El.Quan.name(q)}}], fs, []) == True{} : Bool}:
  +hfix = rt.h.fix(x, st, L, [], fs, [], hH)
  +hfix1 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hfix)
  +hfix2 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), hfix1)
  +hfix3 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), hfix2)
  +hfix4 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), hfix3)
  +hfix5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), hfix4)
  +hfi_nx = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), hfix5)
  +hfix6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), hfix5)
  +him_fi = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), hfix6)
  +hfix7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), hfix6)
  +hfix8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), hfix7)
  +hi = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), hfix8)
  +m = Lg.St.cells(st)
  +cn = Mc.I.lab(rt.q_id(q))
  +t = {Bk.Term.Lab{El.Quan.name(q)} : Bk.Term}
  rt.imgok_q_labs(x, m, hi, {Hp.H(x, st, L, [Hp.Rt{cn, 0n, t}], fs, []) == True{} : Bool},
    h307 => hq0 => hq1 => hq2 => (
      +hl = rt.q_lab_pick(q, x, m, hq0, hq1, hq2)
      +hcn_nz = rt.q_cn_nz(q)
      +hcn_307 = rt.q_cn_307(q)
      +hat = K.bool.and_r(U32.is_eq(Hp.Fd(2n, m, cn), rt.q_id(q)), Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, cn, t), hl)
      +hstat_vis = K.bool.and_l(Hp.Fl(m, cn, Mc.F.static()) && Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, cn, 0n), t),
        Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Hp.Cx.im(x)), m, cn), x), hat)
      +hstat = K.bool.and_l(Hp.Fl(m, cn, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, cn, 0n), t), hstat_vis)
      +hvis0 = K.bool.and_r(Hp.Fl(m, cn, Mc.F.static()), Hp.V.is(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, cn, 0n), t), hstat_vis)
      +htm0 = rt.v_is_some(Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, cn, 0n), t, hvis0)
      +hle_im_nx_le = N.le_trans(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
        N.le_trans(U32.to_nat(Hp.Cx.im(x)), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
          N.le_succ(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.im(x)), N.le_refl(U32.to_nat(Hp.Cx.im(x)))),
          rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi)),
        rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx))
      +htm1a = Hp.view.more(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x))), x, m, cn, 0n, t, htm0)
      +htm1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.at(x, st, cn, 0n),
        Hp.V.tm(Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))), x, m, cn, 0n), Some{t},
        Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, cn, 0n), U32.to_nat(Lg.St.next(st)),
          Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))),
          Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))), U32.to_nat(Lg.St.next(st)),
            rt.nat.add_sub(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), hle_im_nx_le))), htm1a)
      +hvis1 = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, st, cn, 0n), t), Hp.V.is(Some{t}, t), True{},
        Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, t), Hp.V.at(x, st, cn, 0n), Some{t}, htm1), C.term.is_eq_refl(t))
      +etg = rt.tag_of_eq_non10(Hp.Tg(m, cn), 13, {==}, {==}, Hp.view.tag(U32.to_nat(Lg.St.next(st)), x, m, cn, 0n, t, htm1))
      +himg = K.bool.and_i(Bool.not(U32.is_zero(cn)) && U32.is_le(cn, Hp.Cx.im(x)), Hp.Fl(m, cn, Mc.F.static()),
        K.bool.and_i(Bool.not(U32.is_zero(cn)), U32.is_le(cn, Hp.Cx.im(x)), hcn_nz, rt.u32.le_trans(cn, 307, Hp.Cx.im(x), hcn_307, h307)), hstat)
      +hg1 = N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
        N.le_zero(U32.to_nat(Hp.Cx.im(x))),
        N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
          rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi), rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx)))
      +hrcc = rt.q_static_rc_cells(U32.to_nat(Lg.St.next(st)), x, st, L, cn, hg1, etg, himg)
      +hrc = K.bool.and_l(Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, cn, 0n), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cn), x, st, L), hrcc)
      +hall = K.bool.and_r(Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, cn, 0n), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cn), x, st, L), hrcc)
      +hc = K.bool.and_i(Hp.V.img(x, m, cn) && Hp.V.held.at(x, st, cn, 0n, t),
        Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, cn), x, st, L),
        K.bool.and_i(Hp.V.img(x, m, cn), Hp.V.held.at(x, st, cn, 0n, t), himg,
          K.bool.and_i(Hp.V.is(Hp.V.at(x, st, cn, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, cn, 0n), hvis1, hrc)),
        hall)
      Hp.h.static_root(x, st, L, [], fs, [], cn, 0n, t, hH, hc)))

def rt.rts2_split(+x: Hp.Cx, +st: Cr.Cir.State, +c1: U32, +d1: Nat, +t1: Bk.Term, +c2: U32, +d2: Nat, +t2: Bk.Term,
  +hr: {Hp.Rts([Hp.Rt{c1, d1, t1}, Hp.Rt{c2, d2, t2}], x, st) == True{} : Bool}, -G: Type,
  cont: @+hc1: {Lg.St.is_cell(st, c1) == True{} : Bool} ->
        @+htm1: {Hp.V.at(x, st, c1, d1) == Some{t1} : Maybe<&2, Bk.Term>} ->
        @+hc2: {Lg.St.is_cell(st, c2) == True{} : Bool} ->
        @+htm2: {Hp.V.at(x, st, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> G) -> G:
  +h1 = K.bool.and_l((Hp.V.own(x, st, c1) || Hp.V.img(x, Lg.St.cells(st), c1)) && Lg.St.is_cell(st, c1) && Hp.V.held.at(x, st, c1, d1, t1),
    Hp.Rts([Hp.Rt{c2, d2, t2}], x, st), hr)
  +h2 = K.bool.and_r((Hp.V.own(x, st, c1) || Hp.V.img(x, Lg.St.cells(st), c1)) && Lg.St.is_cell(st, c1) && Hp.V.held.at(x, st, c1, d1, t1),
    Hp.Rts([Hp.Rt{c2, d2, t2}], x, st), hr)
  +h1a = K.bool.and_l((Hp.V.own(x, st, c1) || Hp.V.img(x, Lg.St.cells(st), c1)) && Lg.St.is_cell(st, c1), Hp.V.held.at(x, st, c1, d1, t1), h1)
  +hc1 = K.bool.and_r(Hp.V.own(x, st, c1) || Hp.V.img(x, Lg.St.cells(st), c1), Lg.St.is_cell(st, c1), h1a)
  +hheld1 = K.bool.and_r((Hp.V.own(x, st, c1) || Hp.V.img(x, Lg.St.cells(st), c1)) && Lg.St.is_cell(st, c1), Hp.V.held.at(x, st, c1, d1, t1), h1)
  +htm1 = rt.v_is_some(Hp.V.at(x, st, c1, d1), t1, K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c1, d1), t1), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c1, d1), hheld1))
  cont(hc1, htm1, rt.rts1.cell(x, st, c2, d2, t2, h2), rt.rts1.tm(x, st, c2, d2, t2, h2))

def rt.mina.dec2(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +v: Bk.Term, +fs: List<&2, A.AF>,
  +foc: U32, +qr: Bk.Quan, +s9: Cr.Cir.State, +L9: List<&2, U32>, +bud: Nat,
  +hH9: {Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrfoc9: {Lg.Reg(s9, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrn9: {Lg.Reg(s9, Mc.R.n()) == Some{Mc.I.lab(rt.q_id(qr))} : Maybe<&2, U32>},
  +hnx9: {Lg.St.next(s9) == Lg.St.next(st) : U32},
  +hfi9: {Lg.St.first(s9) == Lg.St.first(st) : U32},
  +hstat9: {Nat.is_le(Me.Stat(s9), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s9, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(qr)}, fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(qr)}, fs}})):
  +funcs = R.Funcs(extra)
  +cn = Mc.I.lab(rt.q_id(qr))
  +tr = {Bk.Term.Lab{El.Quan.name(qr)} : Bk.Term}
  d2 = R.dec.spec(extra, x, s9, L9, [], fs, [], Mc.R.focus(), foc, 0n, v, hH9, hrfoc9)
  -Q2 = {s10 => &L10:List<&2, U32> -> {Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) &&
    U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
    I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.dec(Mc.R.focus()), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s9, 0n, bud, Q2, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, tr, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, tr, fs}}),
    rt.nat.le_0(bud), d2,
    s10 => q => rt.ex_elim(List<&2, U32>,
      L10 => {Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) &&
        U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
        I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s10, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, tr, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, tr, fs}})),
      q, L10 => p0 => (
      +p = {p0 : {Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) &&
        U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
        I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool}}
      +p5 = K.bool.and_l(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) &&
        U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)), I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)), p)
      +p4 = K.bool.and_l(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) &&
        U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), Nat.is_le(R.Stat(s10), R.Stat(s9)), p5)
      +p3 = K.bool.and_l(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9),
        U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []), R.Shrunk(L10, L9), p3)
      +hH10_0 = K.bool.and_l(Hp.H(x, s10, L10, [], fs, []), R.Kept(s9, s10, L10, []), p2)
      +hH10 = rt.h_add_q_lab(x, s10, L10, fs, qr, hH10_0)
      +hsame10 = K.bool.and_r(Hp.Agree(L10, Lg.St.cells(s9), Lg.St.cells(s10)), R.Same(s9, s10, []),
        K.bool.and_r(Hp.H(x, s10, L10, [], fs, []), R.Kept(s9, s10, L10, []), p2))
      +hrn10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.n()), Lg.Reg(s9, Mc.R.n()), Some{cn}, rt.same.reg(s9, s10, [], Mc.R.n(), hsame10, {==}), hrn9)
      +hnx10 = Equal.trans(U32, Lg.St.next(s10), Lg.St.next(s9), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s10), Lg.St.next(s9), K.bool.and_r(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9), U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), p4)), hnx9)
      +hfi10 = Equal.trans(U32, Lg.St.first(s10), Lg.St.first(s9), Lg.St.first(st), rt.same.first(s9, s10, [], hsame10), hfi9)
      +hstat10 = rt.nat.le_trans(Me.Stat(s10), Me.Stat(s9), Me.Stat(st),
        K.bool.and_r(Hp.H(x, s10, L10, [], fs, []) && R.Kept(s9, s10, L10, []) && R.Shrunk(L10, L9) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), Nat.is_le(R.Stat(s10), R.Stat(s9)), p5), hstat9)
      rt.rwt.finish(funcs, x, st, s0, tr, fs, cn, s10, L10, bud, hH10, hrn10, hnx10, hfi10, hstat10))))

def rt.mina.run_ok(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +a: Bk.Term, +v: Bk.Term, +fs: List<&2, A.AF>,
  +ca: U32, +foc: U32, +qa: Bk.Quan, +qv: Bk.Quan, +s7: Cr.Cir.State, +L7: List<&2, U32>, +bud: Nat,
  +hH7: {Hp.H(x, s7, L7, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx7: {Lg.Reg(s7, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc7: {Lg.Reg(s7, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrp7: {Lg.Reg(s7, Mc.R.p()) == Some{rt.q_id(qa)} : Maybe<&2, U32>},
  +hrk7: {Lg.Reg(s7, Mc.R.k()) == Some{rt.q_id(qv)} : Maybe<&2, U32>},
  +hnx7: {Lg.St.next(s7) == Lg.St.next(st) : U32},
  +hfi7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([
    Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
    Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}})):
  +funcs = R.Funcs(extra)
  +qr = El.Quan.min(qa, qv)
  +cn = Mc.I.lab(rt.q_id(qr))
  +tr = {Bk.Term.Lab{El.Quan.name(qr)} : Bk.Term}
  +hfix7 = rt.h.fix(x, s7, L7, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH7)
  +lt_n7 = rt.reg_lt(x, s7, Mc.R.n(), hfix7, {==})
  +he_n = Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval(Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1)), s7),
    Some{rt.qmin_u32(rt.q_id(qa), rt.q_id(qv))}, Some{cn},
    rt.eval_qmin_add(s7, rt.q_id(qa), rt.q_id(qv), hrp7, hrk7),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, rt.qmin_u32(rt.q_id(qa), rt.q_id(qv)), cn, rt.qmin_eq(qa, qv)))
  +s8 = Lg.St.set(s7, Mc.R.n(), cn)
  +hH8 = Hp.h.set(x, s7, L7, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], Mc.R.n(), cn, hH7, {==})
  +hrx8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.x()), Lg.Reg(s7, Mc.R.x()), Some{ca}, rt.reg.set_ne(s7, Mc.R.n(), cn, Mc.R.x(), lt_n7, {==}), hrx7)
  +hrfoc8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.focus()), Lg.Reg(s7, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s7, Mc.R.n(), cn, Mc.R.focus(), lt_n7, {==}), hrfoc7)
  +hrn8 = rt.reg.set_eq(s7, Mc.R.n(), cn, lt_n7)
  +hnx8 = Equal.trans(U32, Lg.St.next(s8), Lg.St.next(s7), Lg.St.next(st), Lg.next.set(s7, Mc.R.n(), cn), hnx7)
  +hfi8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st), rt.first.set(s7, Mc.R.n(), cn), hfi7)
  +hstat8 = Equal.trans(Bool, Nat.is_le(Me.Stat(s8), Me.Stat(st)), Nat.is_le(Me.Stat(s7), Me.Stat(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s8), Me.Stat(s7), rt.stat.set(s7, Mc.R.n(), cn)), hstat7)
  d1 = R.dec.spec(extra, x, s8, L7, [Hp.Rt{foc, 0n, v}], fs, [], Mc.R.x(), ca, 0n, a, hH8, hrx8)
  -Q1 = {s9 => &L9:List<&2, U32> -> {Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) &&
    U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
    I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_set(funcs, Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1)),
    Mc.M.do([Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, tr, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, tr, fs}}),
    cn, he_n, lt_n7,
    rt.tot_bind(funcs, Mc.M.dec(Mc.R.x()), Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
      s8, 0n, bud, Q1, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, tr, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, tr, fs}}),
      rt.nat.le_0(bud), d1,
      s9 => q => rt.ex_elim(List<&2, U32>,
        L9 => {Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) &&
          U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
          I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool},
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s9, bud,
          Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, tr, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, tr, fs}})),
        q, L9 => p0 => (
        +p = {p0 : {Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) &&
          U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
          I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool}}
        +p5 = K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) &&
          U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)), I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)), p)
        +p4 = K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) &&
          U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), Nat.is_le(R.Stat(s9), R.Stat(s8)), p5)
        +p3 = K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7),
          U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), p4)
        +p2 = K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []), R.Shrunk(L9, L7), p3)
        +hH9 = K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []), R.Kept(s8, s9, L9, []), p2)
        +hsame9 = K.bool.and_r(Hp.Agree(L9, Lg.St.cells(s8), Lg.St.cells(s9)), R.Same(s8, s9, []),
          K.bool.and_r(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []), R.Kept(s8, s9, L9, []), p2))
        +hrfoc9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.focus()), Lg.Reg(s8, Mc.R.focus()), Some{foc}, rt.same.reg(s8, s9, [], Mc.R.focus(), hsame9, {==}), hrfoc8)
        +hrn9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.n()), Lg.Reg(s8, Mc.R.n()), Some{cn}, rt.same.reg(s8, s9, [], Mc.R.n(), hsame9, {==}), hrn8)
        +hnx9 = Equal.trans(U32, Lg.St.next(s9), Lg.St.next(s8), Lg.St.next(st),
          SB.U32.eq(Lg.St.next(s9), Lg.St.next(s8), K.bool.and_r(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7), U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), p4)), hnx8)
        +hfi9 = Equal.trans(U32, Lg.St.first(s9), Lg.St.first(s8), Lg.St.first(st), rt.same.first(s8, s9, [], hsame9), hfi8)
        +hstat9 = rt.nat.le_trans(Me.Stat(s9), Me.Stat(s8), Me.Stat(st),
          K.bool.and_r(Hp.H(x, s9, L9, [Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s8, s9, L9, []) && R.Shrunk(L9, L7) && U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), Nat.is_le(R.Stat(s9), R.Stat(s8)), p5), hstat8)
        rt.mina.dec2(extra, x, st, s0, v, fs, foc, qr, s9, L9, bud, hH9, hrfoc9, hrn9, hnx9, hfi9, hstat9)))))

def rt.quan_classify.go(b0: Bool, b1: Bool, b2: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +g: Nat, +c: U32, +nm: List<&2, Word(8n)>,
  +e0: {U32.is_eq(Hp.Fd(2n, m, c), 7) == b0 : Bool},
  +e1: {U32.is_eq(Hp.Fd(2n, m, c), 8) == b1 : Bool},
  +e2: {U32.is_eq(Hp.Fd(2n, m, c), 9) == b2 : Bool},
  +eb0: {Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})) == b0 : Bool},
  +eb1: {Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})) == b1 : Bool},
  +eb2: {Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})) == b2 : Bool},
  -G: Type,
  on_some: @+qq: Bk.Quan -> @+er: {El.Quan.read(nm) == Some{qq} : Maybe<Bk.Quan>} ->
           @+ef: {Hp.Fd(2n, m, c) == rt.q_id(qq) : U32} ->
           @+hq: {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 1 : U32} -> G,
  on_none: @+er: {El.Quan.read(nm) == None{} : Maybe<Bk.Quan>} ->
           @+hq: {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 0 : U32} -> G) -> G:
  match b0 b1 b2:
    case True{} _ _:
      +er = {(%Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})), True{}, eb0) :
        {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{},
          El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == Some{Bk.Quan.Q0{}} : Maybe<Bk.Quan>}; {==}) :
        {El.Quan.read(nm) == Some{Bk.Quan.Q0{}} : Maybe<Bk.Quan>}}
      +ef = SB.U32.eq(Hp.Fd(2n, m, c), 7, e0)
      +hq = {(%Equal.sym(U32, Hp.Fd(2n, m, c), 7, ef) : {U32.and(Bool.to_u32(U32.is_ge(_, 7)), Bool.to_u32(U32.is_le(_, 9))) == 1 : U32}; {==}) :
        {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 1 : U32}}
      on_some(Bk.Quan.Q0{}, er, ef, hq)
    case False{} True{} _:
      +er = {(%Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})), False{}, eb0) :
        {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{},
          El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == Some{Bk.Quan.Q1{}} : Maybe<Bk.Quan>}
        %Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), True{}, eb1) :
        {El.Quan.read.if(_, Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{})) == Some{Bk.Quan.Q1{}} : Maybe<Bk.Quan>}; {==}) :
        {El.Quan.read(nm) == Some{Bk.Quan.Q1{}} : Maybe<Bk.Quan>}}
      +ef = SB.U32.eq(Hp.Fd(2n, m, c), 8, e1)
      +hq = {(%Equal.sym(U32, Hp.Fd(2n, m, c), 8, ef) : {U32.and(Bool.to_u32(U32.is_ge(_, 7)), Bool.to_u32(U32.is_le(_, 9))) == 1 : U32}; {==}) :
        {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 1 : U32}}
      on_some(Bk.Quan.Q1{}, er, ef, hq)
    case False{} False{} True{}:
      +er = {(%Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})), False{}, eb0) :
        {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{},
          El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == Some{Bk.Quan.Q2{}} : Maybe<Bk.Quan>}
        %Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), False{}, eb1) :
        {El.Quan.read.if(_, Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{})) == Some{Bk.Quan.Q2{}} : Maybe<Bk.Quan>}
        %Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), True{}, eb2) :
        {El.Quan.read.if(_, Bk.Quan.Q2{}, None{}) == Some{Bk.Quan.Q2{}} : Maybe<Bk.Quan>}; {==}) :
        {El.Quan.read(nm) == Some{Bk.Quan.Q2{}} : Maybe<Bk.Quan>}}
      +ef = SB.U32.eq(Hp.Fd(2n, m, c), 9, e2)
      +hq = {(%Equal.sym(U32, Hp.Fd(2n, m, c), 9, ef) : {U32.and(Bool.to_u32(U32.is_ge(_, 7)), Bool.to_u32(U32.is_le(_, 9))) == 1 : U32}; {==}) :
        {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 1 : U32}}
      on_some(Bk.Quan.Q2{}, er, ef, hq)
    case False{} False{} False{}:
      +er = {(%Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})), False{}, eb0) :
        {El.Quan.read.if(_, Bk.Quan.Q0{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), Bk.Quan.Q1{},
          El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{}))) == None{} : Maybe<Bk.Quan>}
        %Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})), False{}, eb1) :
        {El.Quan.read.if(_, Bk.Quan.Q1{}, El.Quan.read.if(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), Bk.Quan.Q2{}, None{})) == None{} : Maybe<Bk.Quan>}
        %Equal.sym(Bool, Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), False{}, eb2) :
        {El.Quan.read.if(_, Bk.Quan.Q2{}, None{}) == None{} : Maybe<Bk.Quan>}; {==}) :
        {El.Quan.read(nm) == None{} : Maybe<Bk.Quan>}}
      +hq = rt.u32.not_789(Hp.Fd(2n, m, c), e0, e1, e2)
      on_none(er, hq)

def rt.quan_classify(+x: Hp.Cx, +m: Cr.Cir.Cells, +g: Nat, +c: U32, +nm: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{nm}} : Maybe<&2, Bk.Term>},
  +hq0: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})) == True{} : Bool},
  +hq1: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})) == True{} : Bool},
  +hq2: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})) == True{} : Bool},
  -G: Type,
  on_some: @+qq: Bk.Quan -> @+er: {El.Quan.read(nm) == Some{qq} : Maybe<Bk.Quan>} ->
           @+ef: {Hp.Fd(2n, m, c) == rt.q_id(qq) : U32} ->
           @+hq: {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 1 : U32} -> G,
  on_none: @+er: {El.Quan.read(nm) == None{} : Maybe<Bk.Quan>} ->
           @+hq: {U32.and(Bool.to_u32(U32.is_ge(Hp.Fd(2n, m, c), 7)), Bool.to_u32(U32.is_le(Hp.Fd(2n, m, c), 9))) == 0 : U32} -> G) -> G:
  +e0 = rt.lab_cmp(g, x, m, c, nm, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}), htm, hq0)
  +e1 = rt.lab_cmp(g, x, m, c, nm, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}), htm, hq1)
  +e2 = rt.lab_cmp(g, x, m, c, nm, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}), htm, hq2)
  rt.quan_classify.go(Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q0{})), Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q1{})),
    Sd.Name.is_eq(nm, El.Quan.name(Bk.Quan.Q2{})), x, m, g, c, nm, e0, e1, e2, {==}, {==}, {==}, G, on_some, on_none)

def rt.mina.labs(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +ia: List<&2, Word(8n)>, +iv_nm: List<&2, Word(8n)>, +fs: List<&2, A.AF>,
  +ca: U32, +foc: U32, +s5: Cr.Cir.State, +L5: List<&2, U32>, +bud: Nat,
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, Bk.Term.Lab{ia}}, Hp.Rt{foc, 0n, Bk.Term.Lab{iv_nm}}], fs, []) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc5: {Lg.Reg(s5, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hnx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hfi5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([
    Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
    Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
      Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    s5, bud,
    Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet.of(El.Quan.read(ia), El.Quan.read(iv_nm)), fs)),
    Mv.Halt(A.AM.meet(El.Eval.meet.of(El.Quan.read(ia), El.Quan.read(iv_nm)), fs))):
  +funcs = R.Funcs(extra)
  +a = {Bk.Term.Lab{ia} : Bk.Term}
  +v = {Bk.Term.Lab{iv_nm} : Bk.Term}
  +o = A.AM.meet(El.Eval.meet.of(El.Quan.read(ia), El.Quan.read(iv_nm)), fs)
  +m5 = Lg.St.cells(s5)
  +pa = Hp.Fd(2n, m5, ca)
  +pk = Hp.Fd(2n, m5, foc)
  +hfix5 = rt.h.fix(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hrts5 = rt.h.rts(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hfix5_1 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)) && U32.is_le(Lg.St.next(s5), 268435456) &&
    Nat.is_eq(Lg.St.nregs(s5), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(s5)) && Hp.V.no_out(Lg.St.out(s5)),
    U32.is_zero(Lg.St.free(s5)) || Cr.Cir.is_cell(Lg.St.free(s5), Lg.St.image(s5), Lg.St.first(s5), Lg.St.next(s5)), hfix5)
  +hfix5_2 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)) && U32.is_le(Lg.St.next(s5), 268435456) &&
    Nat.is_eq(Lg.St.nregs(s5), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(s5)), Hp.V.no_out(Lg.St.out(s5)), hfix5_1)
  +hfix5_3 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)) && U32.is_le(Lg.St.next(s5), 268435456) &&
    Nat.is_eq(Lg.St.nregs(s5), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(s5)), hfix5_2)
  +hfix5_4 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)) && U32.is_le(Lg.St.next(s5), 268435456),
    Nat.is_eq(Lg.St.nregs(s5), Mc.Mach.regs()), hfix5_3)
  +hfix5_5 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)), U32.is_le(Lg.St.next(s5), 268435456), hfix5_4)
  +hfix5_6 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(s5)), hfix5_5)
  +hfix5_7 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), hfix5_6)
  +hfix5_8 = K.bool.and_l(Hp.ImgOK(x, m5) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(s5)), hfix5_7)
  +hi5 = K.bool.and_l(Hp.ImgOK(x, m5), U32.is_eq(Hp.Cx.im(x), Lg.St.image(s5)), hfix5_8)
  rt.rts2_split(x, s5, ca, 0n, a, foc, 0n, v, hrts5,
    Lg.Tot.with(funcs, Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
      Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
      Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
        Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
        Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
      s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    hca5 => htma5 => hfoc5 => htmv5 => (
      +lt_p5 = rt.reg_lt(x, s5, Mc.R.p(), hfix5, {==})
      +he_p = rt.eval.field(2n, Mc.M.g(Mc.R.x()), s5, ca, hrx5, hca5)
      +s6 = Lg.St.set(s5, Mc.R.p(), pa)
      +hH6 = Hp.h.set(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], Mc.R.p(), pa, hH5, {==})
      +hfix6 = rt.h.fix(x, s6, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH6)
      +lt_k6 = rt.reg_lt(x, s6, Mc.R.k(), hfix6, {==})
      +hrfoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.focus()), Lg.Reg(s5, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s5, Mc.R.p(), pa, Mc.R.focus(), lt_p5, {==}), hrfoc5)
      +hfoc6 = Equal.trans(Bool, Lg.St.is_cell(s6, foc), Lg.St.is_cell(s5, foc), True{}, rt.is_cell.set(s5, Mc.R.p(), pa, foc), hfoc5)
      +he_k = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.focus())), s6), Some{Hp.Fd(2n, Lg.St.cells(s6), foc)}, Some{pk},
        rt.eval.field(2n, Mc.M.g(Mc.R.focus()), s6, foc, hrfoc6, hfoc6),
        Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, foc)}, Lg.St.cells(s6), m5, Lg.cells.set(s5, Mc.R.p(), pa)))
      +s7 = Lg.St.set(s6, Mc.R.k(), pk)
      +hH7 = Hp.h.set(x, s6, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], Mc.R.k(), pk, hH6, {==})
      +hrx7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{ca},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.x()), Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()),
          rt.reg.set_ne(s6, Mc.R.k(), pk, Mc.R.x(), lt_k6, {==}), rt.reg.set_ne(s5, Mc.R.p(), pa, Mc.R.x(), lt_p5, {==})), hrx5)
      +hrfoc7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.focus()), Lg.Reg(s6, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s6, Mc.R.k(), pk, Mc.R.focus(), lt_k6, {==}), hrfoc6)
      +hrp7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.p()), Lg.Reg(s6, Mc.R.p()), Some{pa},
        rt.reg.set_ne(s6, Mc.R.k(), pk, Mc.R.p(), lt_k6, {==}), rt.reg.set_eq(s5, Mc.R.p(), pa, lt_p5))
      +hrk7 = rt.reg.set_eq(s6, Mc.R.k(), pk, lt_k6)
      +hnx7 = Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s5), Lg.St.next(st),
        Equal.trans(U32, Lg.St.next(s7), Lg.St.next(s6), Lg.St.next(s5), Lg.next.set(s6, Mc.R.k(), pk), Lg.next.set(s5, Mc.R.p(), pa)), hnx5)
      +hfi7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s5), Lg.St.first(st),
        Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(s5), rt.first.set(s6, Mc.R.k(), pk), rt.first.set(s5, Mc.R.p(), pa)), hfi5)
      +hstat7 = Equal.trans(Bool, Nat.is_le(Me.Stat(s7), Me.Stat(st)), Nat.is_le(Me.Stat(s5), Me.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s7), Me.Stat(s5),
          Equal.trans(Nat, Me.Stat(s7), Me.Stat(s6), Me.Stat(s5), rt.stat.set(s6, Mc.R.k(), pk), rt.stat.set(s5, Mc.R.p(), pa))), hstat5)
      +he_qp = rt.eval_quan(Mc.M.g(Mc.R.p()), s7, pa, hrp7)
      +he_qk = rt.eval_quan(Mc.M.g(Mc.R.k()), s7, pk, hrk7)
      +qp_v = U32.and(Bool.to_u32(U32.is_ge(pa, 7)), Bool.to_u32(U32.is_le(pa, 9)))
      +qk_v = U32.and(Bool.to_u32(U32.is_ge(pk, 7)), Bool.to_u32(U32.is_le(pk, 9)))
      +he_both = rt.eval.op(Cr.Cir.Op.and{}, Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k())), s7, qp_v, qk_v, he_qp, he_qk)
      t7 = rt.imgok_q_labs(x, m5, hi5,
        Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
          Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
          s7, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
        _ => hq0 => hq1 => hq2 =>
          rt.quan_classify(x, m5, U32.to_nat(Lg.St.next(s5)), ca, ia, htma5, hq0, hq1, hq2,
            Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
              Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
              s7, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
            qa => era => efa => hqa =>
              rt.quan_classify(x, m5, U32.to_nat(Lg.St.next(s5)), foc, iv_nm, htmv5, hq0, hq1, hq2,
                Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                  Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                  Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
                  s7, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
                qv => erv => efv => hqv => (
                  +eo = Equal.trans(A.AO, o, A.AM.meet(El.Eval.meet.of(Some{qa}, Some{qv}), fs),
                    A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}},
                    Equal.trans(A.AO, o, A.AM.meet(El.Eval.meet.of(Some{qa}, El.Quan.read(iv_nm)), fs), A.AM.meet(El.Eval.meet.of(Some{qa}, Some{qv}), fs),
                      Equal.cong(Maybe<Bk.Quan>, A.AO, z => A.AM.meet(El.Eval.meet.of(z, El.Quan.read(iv_nm)), fs), El.Quan.read(ia), Some{qa}, era),
                      Equal.cong(Maybe<Bk.Quan>, A.AO, z => A.AM.meet(El.Eval.meet.of(Some{qa}, z), fs), El.Quan.read(iv_nm), Some{qv}, erv)),
                    {==})
                  +hec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), s7),
                    Some{U32.and(qp_v, qk_v)}, Some{1}, he_both,
                    Equal.trans(Maybe<&2, U32>, Some{U32.and(qp_v, qk_v)}, Some{U32.and(1, qk_v)}, Some{1},
                      Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.and(z, qk_v)}, qp_v, 1, hqa),
                      Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.and(1, z)}, qk_v, 1, hqv)))
                  +hrp7q = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.p()), Some{pa}, Some{rt.q_id(qa)}, hrp7, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, pa, rt.q_id(qa), efa))
                  +hrk7q = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.k()), Some{pk}, Some{rt.q_id(qv)}, hrk7, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, pk, rt.q_id(qv), efv))
                  %Equal.sym(A.AO, o, A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}}, eo) :
                    Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                      Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
                      s7, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
                  Lg.tot.if.go(funcs, False{}, Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))),
                    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                    Mc.M.halt(2), s7, bud,
                    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}}),
                    Mv.Halt(A.AO.next{A.AS{False{}, Bk.Term.Lab{El.Quan.name(El.Quan.min(qa, qv))}, fs}}),
                    1, hec, rt.mina.run_ok(extra, x, st, s0, a, v, fs, ca, foc, qa, qv, s7, L5, bud, hH7, hrx7, hrfoc7, hrp7q, hrk7q, hnx7, hfi7, hstat7))),
                erv => hqv => (
                  +eo = Equal.trans(A.AO, o, A.AM.meet(El.Eval.meet.of(Some{qa}, None{}), fs), A.AO.halt{2, []},
                    Equal.trans(A.AO, o, A.AM.meet(El.Eval.meet.of(Some{qa}, El.Quan.read(iv_nm)), fs), A.AM.meet(El.Eval.meet.of(Some{qa}, None{}), fs),
                      Equal.cong(Maybe<Bk.Quan>, A.AO, z => A.AM.meet(El.Eval.meet.of(z, El.Quan.read(iv_nm)), fs), El.Quan.read(ia), Some{qa}, era),
                      Equal.cong(Maybe<Bk.Quan>, A.AO, z => A.AM.meet(El.Eval.meet.of(Some{qa}, z), fs), El.Quan.read(iv_nm), None{}, erv)),
                    {==})
                  +hec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), s7),
                    Some{U32.and(qp_v, qk_v)}, Some{0}, he_both,
                    Equal.trans(Maybe<&2, U32>, Some{U32.and(qp_v, qk_v)}, Some{U32.and(1, qk_v)}, Some{0},
                      Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.and(z, qk_v)}, qp_v, 1, hqa),
                      Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.and(1, z)}, qk_v, 0, hqv)))
                  %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) :
                    Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                      Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
                      s7, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
                  Lg.tot.if.go(funcs, False{}, Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))),
                    Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                    Mc.M.halt(2), s7, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
                    0, hec, Lg.tot.of_wp.go(funcs, False{}, Mc.M.halt(2), s7, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==})))),
            era => hqa => (
              +eo = Equal.trans(A.AO, o, A.AM.meet(El.Eval.meet.of(None{}, El.Quan.read(iv_nm)), fs), A.AO.halt{2, []},
                Equal.cong(Maybe<Bk.Quan>, A.AO, z => A.AM.meet(El.Eval.meet.of(z, El.Quan.read(iv_nm)), fs), El.Quan.read(ia), None{}, era), {==})
              +h0k = Equal.trans(U32, U32.and(0, qk_v), Bool.to_u32(Bool.and(False{}, Bool.and(U32.is_ge(pk, 7), U32.is_le(pk, 9)))), 0,
                Equal.trans(U32, U32.and(0, qk_v), U32.and(Bool.to_u32(False{}), Bool.to_u32(Bool.and(U32.is_ge(pk, 7), U32.is_le(pk, 9)))),
                  Bool.to_u32(Bool.and(False{}, Bool.and(U32.is_ge(pk, 7), U32.is_le(pk, 9)))),
                  Equal.cong(U32, U32, z => U32.and(0, z), qk_v, Bool.to_u32(Bool.and(U32.is_ge(pk, 7), U32.is_le(pk, 9))), rt.and_bool(U32.is_ge(pk, 7), U32.is_le(pk, 9))),
                  rt.and_bool(False{}, Bool.and(U32.is_ge(pk, 7), U32.is_le(pk, 9)))), {==})
              +hec = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), s7),
                Some{U32.and(qp_v, qk_v)}, Some{0}, he_both,
                Equal.trans(Maybe<&2, U32>, Some{U32.and(qp_v, qk_v)}, Some{U32.and(0, qk_v)}, Some{0},
                  Equal.cong(U32, Maybe<&2, U32>, z => Some{U32.and(z, qk_v)}, qp_v, 0, hqa),
                  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(0, qk_v), 0, h0k)))
              %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) :
                Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                  Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                  Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
                  s7, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
              Lg.tot.if.go(funcs, False{}, Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))),
                Mc.M.do([Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                  Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
                Mc.M.halt(2), s7, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
                0, hec, Lg.tot.of_wp.go(funcs, False{}, Mc.M.halt(2), s7, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==})))))
      rt.tot_set(funcs, Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x())),
        Mc.M.do([Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
          Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
            Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
            Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), pa, he_p, lt_p5,
        rt.tot_set(funcs, Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus())),
          Mc.M.do([Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
            Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
            Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
          s6, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), pk, he_k, lt_k6,
          rt.tot_nop(funcs, Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
            Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
            Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))])),
            s7, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), t7)))))

def rt.is_lab_tag(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lab{_}: True{}
    case _: False{}

def rt.v_tag_is_lab(t: Bk.Term) -> {U32.is_eq(Hp.V.tag(t), Mc.T.lab()) == rt.is_lab_tag(t) : Bool}:
  match t:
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

def rt.not_lab_meet_r(+i: List<&2, Word(8n)>, v: Bk.Term, +h: {rt.is_lab_tag(v) == False{} : Bool}) ->
  {El.Eval.meet(Bk.Term.Lab{i}, v) == None{} : Maybe<Bk.Term>}:
  match v:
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
    case Bk.Term.Lab{j}: K.bool.tf({El.Eval.meet(Bk.Term.Lab{i}, Bk.Term.Lab{j}) == None{} : Maybe<Bk.Term>}, h)
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def rt.mina.not_labs(a: Bk.Term, +v: Bk.Term, +h: {Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)) == False{} : Bool}) ->
  {El.Eval.meet(a, v) == None{} : Maybe<Bk.Term>}:
  match a:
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
    case Bk.Term.Lab{i}: rt.not_lab_meet_r(i, v, h)
    case Bk.Term.Mat{_, _, _}: {==}
    case Bk.Term.Efq{}: {==}
    case Bk.Term.Eql{_, _, _}: {==}
    case Bk.Term.Rfl{}: {==}
    case Bk.Term.Rwt{_, _, _}: {==}

def rt.is_lab_elim(t: Bk.Term, +h: {rt.is_lab_tag(t) == True{} : Bool}, -G: Bk.Term -> Type,
  f: @+i: List<&2, Word(8n)> -> G(Bk.Term.Lab{i})) -> G(t):
  match t:
    case Bk.Term.Var{x}: K.bool.ff(G(Bk.Term.Var{x}), h)
    case Bk.Term.Ref{x}: K.bool.ff(G(Bk.Term.Ref{x}), h)
    case Bk.Term.Ann{x, y}: K.bool.ff(G(Bk.Term.Ann{x, y}), h)
    case Bk.Term.Let{q, x, y}: K.bool.ff(G(Bk.Term.Let{q, x, y}), h)
    case Bk.Term.Typ{x}: K.bool.ff(G(Bk.Term.Typ{x}), h)
    case Bk.Term.Min{x, y}: K.bool.ff(G(Bk.Term.Min{x, y}), h)
    case Bk.Term.All{q, x, y}: K.bool.ff(G(Bk.Term.All{q, x, y}), h)
    case Bk.Term.Lam{q, x}: K.bool.ff(G(Bk.Term.Lam{q, x}), h)
    case Bk.Term.App{q, x, y}: K.bool.ff(G(Bk.Term.App{q, x, y}), h)
    case Bk.Term.Sig{q, x, y}: K.bool.ff(G(Bk.Term.Sig{q, x, y}), h)
    case Bk.Term.Tup{q, x, y}: K.bool.ff(G(Bk.Term.Tup{q, x, y}), h)
    case Bk.Term.Prj{x}: K.bool.ff(G(Bk.Term.Prj{x}), h)
    case Bk.Term.Enu{x}: K.bool.ff(G(Bk.Term.Enu{x}), h)
    case Bk.Term.Lab{+i}: f(i)
    case Bk.Term.Mat{j, x, y}: K.bool.ff(G(Bk.Term.Mat{j, x, y}), h)
    case Bk.Term.Efq{}: K.bool.ff(G(Bk.Term.Efq{}), h)
    case Bk.Term.Eql{x, y, z}: K.bool.ff(G(Bk.Term.Eql{x, y, z}), h)
    case Bk.Term.Rfl{}: K.bool.ff(G(Bk.Term.Rfl{}), h)
    case Bk.Term.Rwt{x, y, z}: K.bool.ff(G(Bk.Term.Rwt{x, y, z}), h)

def rt.mina.after_pop_labs(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +a0: Bk.Term, +v0: Bk.Term, +fs: List<&2, A.AF>,
  +ca: U32, +foc: U32, +s5: Cr.Cir.State, +L5: List<&2, U32>, +bud: Nat,
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a0}, Hp.Rt{foc, 0n, v0}], fs, []) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc5: {Lg.Reg(s5, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hnx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hfi5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  +ht: {Bool.and(rt.is_lab_tag(a0), rt.is_lab_tag(v0)) == True{} : Bool},
  +hec: {Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))), s5) == Some{1} : Maybe<&2, U32>}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
    Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
      Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
        Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
        Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
    s5, bud, Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet(a0, v0), fs)), Mv.Halt(A.AM.meet(El.Eval.meet(a0, v0), fs))):
  +funcs = R.Funcs(extra)
  +ha = K.bool.and_l(rt.is_lab_tag(a0), rt.is_lab_tag(v0), ht)
  +hv = K.bool.and_r(rt.is_lab_tag(a0), rt.is_lab_tag(v0), ht)
  rt.is_lab_elim(a0, ha,
    a1 => {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a1}, Hp.Rt{foc, 0n, v0}], fs, []) == True{} : Bool} ->
      Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
        Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
          Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
            Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
            Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
        s5, bud, Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet(a1, v0), fs)), Mv.Halt(A.AM.meet(El.Eval.meet(a1, v0), fs))),
    ia => hHa =>
      rt.is_lab_elim(v0, hv,
        v1 => {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, Bk.Term.Lab{ia}}, Hp.Rt{foc, 0n, v1}], fs, []) == True{} : Bool} ->
          Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
            Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
              Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
            s5, bud, Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet(Bk.Term.Lab{ia}, v1), fs)), Mv.Halt(A.AM.meet(El.Eval.meet(Bk.Term.Lab{ia}, v1), fs))),
        iv_nm => hHav =>
          Lg.tot.if.go(funcs, False{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
            Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
              Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
            Mc.M.halt(2), s5, bud,
            Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet.of(El.Quan.read(ia), El.Quan.read(iv_nm)), fs)),
            Mv.Halt(A.AM.meet(El.Eval.meet.of(El.Quan.read(ia), El.Quan.read(iv_nm)), fs)),
            1, hec, rt.mina.labs(extra, x, st, s0, ia, iv_nm, fs, ca, foc, s5, L5, bud, hHav, hrx5, hrfoc5, hnx5, hfi5, hstat5)),
        hHa),
    hH5)

def rt.mina.after_pop(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +a: Bk.Term, +v: Bk.Term, +fs: List<&2, A.AF>,
  +ca: U32, +foc: U32, +s5: Cr.Cir.State, +L5: List<&2, U32>, +bud: Nat,
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc5: {Lg.Reg(s5, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hnx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hfi5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
    Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
      Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
        Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
        Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
    s5, bud, Mv.Next(x, st, s0, A.AM.meet(El.Eval.meet(a, v), fs)), Mv.Halt(A.AM.meet(El.Eval.meet(a, v), fs))):
  +funcs = R.Funcs(extra)
  +o = A.AM.meet(El.Eval.meet(a, v), fs)
  +hrts5 = rt.h.rts(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  rt.rts2_split(x, s5, ca, 0n, a, foc, 0n, v, hrts5,
    Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
      Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
        Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
          Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
          Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
      s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
    hca5 => htma5 => hfoc5 => htmv5 => (
      +etga = Hp.view.tag(U32.to_nat(Lg.St.next(s5)), x, Lg.St.cells(s5), ca, 0n, a, htma5)
      +etgv = Hp.view.tag(U32.to_nat(Lg.St.next(s5)), x, Lg.St.cells(s5), foc, 0n, v, htmv5)
      +he_ta = rt.eval.tag(Mc.M.g(Mc.R.x()), s5, ca, hrx5, hca5)
      +he_tv = rt.eval.tag(Mc.M.g(Mc.R.focus()), s5, foc, hrfoc5, hfoc5)
      +ea_b = Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(s5), ca), Mc.T.lab()),
        U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), ca)), Mc.T.lab()), rt.is_lab_tag(a),
        rt.canon_tag_eq_non10(Hp.Tg(Lg.St.cells(s5), ca), Mc.T.lab(), {==}, {==}),
        Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), ca)), Mc.T.lab()),
          U32.is_eq(Hp.V.tag(a), Mc.T.lab()), rt.is_lab_tag(a),
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.lab()), Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), ca)), Hp.V.tag(a), etga),
          rt.v_tag_is_lab(a)))
      +ev_b = Equal.trans(Bool, U32.is_eq(Hp.Tg(Lg.St.cells(s5), foc), Mc.T.lab()),
        U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), foc)), Mc.T.lab()), rt.is_lab_tag(v),
        rt.canon_tag_eq_non10(Hp.Tg(Lg.St.cells(s5), foc), Mc.T.lab(), {==}, {==}),
        Equal.trans(Bool, U32.is_eq(Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), foc)), Mc.T.lab()),
          U32.is_eq(Hp.V.tag(v), Mc.T.lab()), rt.is_lab_tag(v),
          Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.lab()), Hp.V.tag.of(Hp.Tg(Lg.St.cells(s5), foc)), Hp.V.tag(v), etgv),
          rt.v_tag_is_lab(v)))
      +he_ea = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), s5),
        Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(s5), ca), Mc.T.lab()))}, Some{Bool.to_u32(rt.is_lab_tag(a))},
        rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab()), s5, Hp.Tg(Lg.St.cells(s5), ca), Mc.T.lab(), he_ta, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, U32.is_eq(Hp.Tg(Lg.St.cells(s5), ca), Mc.T.lab()), rt.is_lab_tag(a), ea_b))
      +he_ev = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab())), s5),
        Some{Bool.to_u32(U32.is_eq(Hp.Tg(Lg.St.cells(s5), foc), Mc.T.lab()))}, Some{Bool.to_u32(rt.is_lab_tag(v))},
        rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()), s5, Hp.Tg(Lg.St.cells(s5), foc), Mc.T.lab(), he_tv, {==}),
        Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, U32.is_eq(Hp.Tg(Lg.St.cells(s5), foc), Mc.T.lab()), rt.is_lab_tag(v), ev_b))
      +he_and = Equal.trans(Maybe<&2, U32>,
        Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))), s5),
        Some{U32.and(Bool.to_u32(rt.is_lab_tag(a)), Bool.to_u32(rt.is_lab_tag(v)))},
        Some{Bool.to_u32(Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)))},
        rt.eval.op(Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab())), s5,
          Bool.to_u32(rt.is_lab_tag(a)), Bool.to_u32(rt.is_lab_tag(v)), he_ea, he_ev),
        Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(rt.is_lab_tag(a)), Bool.to_u32(rt.is_lab_tag(v))),
          Bool.to_u32(Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v))), rt.and_bool(rt.is_lab_tag(a), rt.is_lab_tag(v))))
      K.bool.case(Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)),
        Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
          Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
            Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
              Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
              Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
          s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
        ht => (
          +hec = Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))), s5),
            Some{Bool.to_u32(Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)))}, Some{1}, he_and,
            Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)), True{}, ht))
          rt.mina.after_pop_labs(extra, x, st, s0, a, v, fs, ca, foc, s5, L5, bud, hH5, hrx5, hrfoc5, hnx5, hfi5, hstat5, ht, hec)),
        hf => (
          +eo = Equal.cong(Maybe<Bk.Term>, A.AO, z => A.AM.meet(z, fs), El.Eval.meet(a, v), None{}, rt.mina.not_labs(a, v, hf))
          +hec = Equal.trans(Maybe<&2, U32>,
            Cr.Cir.eval(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))), s5),
            Some{Bool.to_u32(Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)))}, Some{0}, he_and,
            Equal.cong(Bool, Maybe<&2, U32>, b => Some{Bool.to_u32(b)}, Bool.and(rt.is_lab_tag(a), rt.is_lab_tag(v)), False{}, hf))
          %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) :
            Lg.Tot.with(funcs, Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
              Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
                Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                  Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                  Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])),
              s5, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
          Lg.tot.if.go(funcs, False{}, Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
            Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
              Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
                Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
                Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
            Mc.M.halt(2), s5, bud, Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
            0, hec, Lg.tot.of_wp.go(funcs, False{}, Mc.M.halt(2), s5, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==}))))))

def Mv.mv.ret.mina(extra, x, st, v, q, k, a, b, fs, iv):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.mina{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.meet(El.Eval.meet(a, v), fs)
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 40, qv)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +ca = Hp.Fd(2n, m, sp)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{foc, 0n, v}], fr, fs, hh)
  +hH3 = rt.st3.h(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], 40, qv, hh)
  +hfix3 = rt.h.fix(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH3)
  +lt_x3 = rt.reg_lt(x, s3, Mc.R.x(), hfix3, {==})
  +hrh3 = rt.st3.reg_h(st, 40, qv, hn)
  +hcell3 = Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, 40, qv, sp), hcell)
  +em3 = rt.st3.cells(st, 40, qv)
  +he_x = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s3), Some{Hp.Fd(2n, Lg.St.cells(s3), sp)}, Some{ca},
    rt.eval.field(2n, Mc.M.g(Mc.R.h()), s3, sp, hrh3, hcell3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s3), m, em3))
  +s4 = Lg.St.set(s3, Mc.R.x(), ca)
  +hH4 = Hp.h.set(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.x(), ca, hH3, {==})
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), m, Lg.cells.set(s3, Mc.R.x(), ca), em3)
  +hrsp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.sp(), lt_x3, {==}), rt.st3.reg(st, 40, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))
  +esp4 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), hrsp4)
  +eca4 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s4, Mc.R.sp())), ca,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s4, Mc.R.sp())), Lg.St.cells(s4), m, em4),
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s4, Mc.R.sp()), sp, esp4))
  +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
      rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.focus(), lt_x3, {==}), rt.st3.reg(st, 40, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hrx4 = rt.reg.set_eq(s3, Mc.R.x(), ca, lt_x3)
  +hnx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.x(), ca), rt.st3.next(st, 40, qv))
  +hfi4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.x(), ca), rt.st3.first(st, 40, qv))
  +hstat4 = Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), rt.stat.set(s3, Mc.R.x(), ca), rt.st3.stat(st, 40, qv))
  pp = R.pop.spec(funcs, x, s4, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hH4)
  -Qp = {s5 => &L5:List<&2, U32> -> {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
    R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool} : Cr.Cir.State -> Type}
  +inner = {Mc.M.need(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.focus())), Mc.M.c(Mc.T.lab()))),
    Mc.M.do([Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))), Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
      Mc.M.need(Mc.M.and(Mc.M.quan(Mc.M.g(Mc.R.p())), Mc.M.quan(Mc.M.g(Mc.R.k()))), Mc.M.do([
        Mc.M.set(Mc.R.n(), Mc.M.add(Mc.M.qmin(Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k())), Mc.M.c(1))),
        Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))])) : Cr.Cir.Stmt}
  t4 = rt.tot_bind(funcs, Mc.M.pop(), Mc.M.do([inner]), s4, 0n, bud, Qp, Mv.Next(x, st, s0, o), Mv.Halt(o),
    rt.nat.le_0(bud), pp,
    s5 => q0 => rt.ex_elim(List<&2, U32>,
      L5 => {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([inner]), s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
      q0, L5 => p0 => (
      +p = {p0 : {Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool}}
      +p4 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p)
      +p3 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()), R.Shrunk(L5, L), p3)
      +hH5a = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        R.Kept(s4, s5, L5, R.Pop.scr()), p2)
      +hH5 = Equal.trans(Bool, Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), True{},
        Equal.cong(U32, Bool, z => Hp.H(x, s5, L5, [Hp.Rt{z, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), ca, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())),
          Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), ca, eca4)), hH5a)
      +hsame5 = K.bool.and_r(Hp.Agree(L5, Lg.St.cells(s4), Lg.St.cells(s5)), R.Same(s4, s5, R.Pop.scr()),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
          R.Kept(s4, s5, L5, R.Pop.scr()), p2))
      +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{ca}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.x(), hsame5, {==}), hrx4)
      +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{foc}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.focus(), hsame5, {==}), hrfoc4)
      +hnx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s5), Lg.St.next(s4), K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)), hnx4)
      +hfi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), rt.same.first(s4, s5, R.Pop.scr(), hsame5), hfi4)
      +hstat5 = Equal.trans(Bool, Nat.is_le(Me.Stat(s5), Me.Stat(st)), Nat.is_le(Me.Stat(s5), Me.Stat(s4)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s5), z), Me.Stat(st), Me.Stat(s4), Equal.sym(Nat, Me.Stat(s4), Me.Stat(st), hstat4)),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p))
      rt.tot_nop(funcs, inner, s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
        rt.mina.after_pop(extra, x, st, s0, a, v, fs, ca, foc, s5, L5, bud, hH5, hrx5, hrfoc5, hnx5, hfi5, hstat5)))))
  tmin = rt.tot_set(funcs, Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())), Mc.M.do([Mc.M.pop(), inner]),
    s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ca, he_x, lt_x3, t4)
  rt.enter_noij(funcs, x, st, v, A.FK.mina{}, q, k, a, b, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv, {==}, tmin)

# Shared budget, Need, Hw, and Cov helpers (for mv.ret.let and mv.ret.tupa)
# -------------------------------------------------------------------------

def rt.fromT(b: Bool, t: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, t)

def rt.fix.fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Cr.Cir.is_cell(Lg.St.free(st), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +f6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  +f5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), f6)
  +f4 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f5)
  +f3 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)),
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), f4)
  SB.U32.eq(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), f3))

def rt.plug_size_le(fr: A.AF, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t))):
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

def rt.plugs_size_le(fs: List<&2, A.AF>, +t: Bk.Term) -> N.Le(Pg.Term.size(t), Pg.Term.size(A.AF.plugs(fs, t))):
  match fs:
    case Nil{}:
      N.le_refl(Pg.Term.size(t))
    case Con{+fr, +rest}:
      N.le_trans(Pg.Term.size(t), Pg.Term.size(A.AF.plug(fr, t)), Pg.Term.size(A.AF.plugs(rest, A.AF.plug(fr, t))),
        rt.plug_size_le(fr, t), rt.plugs_size_le(rest, A.AF.plug(fr, t)))

def rt.le_mul3(+a: Nat) -> N.Le(a, Nat.mul(3n, a)):
  N.le_add_r(a, Nat.mul(2n, a))

def rt.add2_le_mul3(+a: Nat) -> N.Le(Nat.add(a, a), Nat.mul(3n, a)):
  N.add_mono(a, a, a, Nat.mul(2n, a), N.le_refl(a), N.le_add_r(a, Nat.mul(1n, a)))

def rt.half_le(n: Nat) -> N.Le(Me.Half(n), n):
  match n:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n++p:
      N.le_succ(Me.Half(p), p, rt.half_le(p))

def rt.half_mono(a: Nat, b: Nat, h: N.Le(a, b)) -> N.Le(Me.Half(a), Me.Half(b)):
  match a b:
    case 0n _:
      N.le_zero(Me.Half(b))
    case 1n _:
      N.le_zero(Me.Half(b))
    case 2n+p 0n:
      Empty.absurd(N.Le(1n+Me.Half(p), 0n), h)
    case 2n+p 1n:
      Empty.absurd(N.Le(1n+Me.Half(p), 0n), h)
    case 2n+p 2n+q:
      rt.half_mono(p, q, h)

def rt.half_add_self(n: Nat) -> N.Le(Nat.add(Me.Half(n), Me.Half(n)), n):
  match n:
    case 0n:
      Unit{}
    case 1n:
      Unit{}
    case 2n++p:
      N.le_rw_l(2n+Nat.add(Me.Half(p), Me.Half(p)), Nat.add(1n+Me.Half(p), 1n+Me.Half(p)), 2n+p,
        Equal.sym(Nat, Nat.add(1n+Me.Half(p), 1n+Me.Half(p)), 2n+Nat.add(Me.Half(p), Me.Half(p)),
          Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Me.Half(p), 1n+Me.Half(p)), 1n+Nat.add(Me.Half(p), Me.Half(p)), N.add_succ_r(Me.Half(p), Me.Half(p)))),
        rt.half_add_self(p))

def rt.r_half_eq(n: Nat) -> {R.Half(n) == Me.Half(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      Equal.cong(Nat, Nat, z => 1n+z, R.Half(p), Me.Half(p), rt.r_half_eq(p))

def rt.need_ge_1(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +iv: {R.MInv(x, st, s) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s)):
  +ds = Hp.Cx.ds(x)
  +T = A.AS.term(s)
  +sz = Pg.Term.size(T)
  +mx = Nat.max(sz, Me.StepSize(ds, T))
  +hsz_half = Me.Half(Nat.mul(3n, sz))
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), hsz_half), Me.live.le(x, st, s, iv))
  +h1 = N.le_rw_r(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+Nat.add(Me.Stat(st), hsz_half), Nat.add(Me.Stat(st), 1n+hsz_half),
    Equal.sym(Nat, Nat.add(Me.Stat(st), 1n+hsz_half), 1n+Nat.add(Me.Stat(st), hsz_half), N.add_succ_r(Me.Stat(st), hsz_half)), hlive)
  +hsz = N.le_trans(hsz_half, Nat.mul(3n, sz), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
    rt.half_le(Nat.mul(3n, sz)),
    N.le_trans(Nat.mul(3n, sz), Nat.mul(3n, mx), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
      N.mul_mono_r(3n, sz, mx, N.toLe(sz, mx, rt.nat.le_max_l(sz, Me.StepSize(ds, T)))),
      N.le_trans(Nat.mul(3n, mx), Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
        N.le_add_r(Nat.mul(3n, mx), Me.Half(mx)), N.le_add_r(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))))))
  +hrest = N.add_mono(1n, 16n, hsz_half, Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))), Unit{}, hsz)
  N.le_trans(1n+List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), 1n+hsz_half), Me.Need(ds, st, s), h1,
    N.add_mono(Me.Stat(st), Me.Stat(st), 1n+hsz_half,
      Nat.add(16n, Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds)))), N.le_refl(Me.Stat(st)), hrest))

def rt.need_ge_ret_let(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +L7: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool},
  +hl7: {Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}) ->
  N.Le(Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f))),
    Me.Need(Hp.Cx.ds(x), st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}})):
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +ds = Hp.Cx.ds(x)
  +T = A.AS.term(s)
  +sz = Pg.Term.size(T)
  +mx = Nat.max(sz, Me.StepSize(ds, T))
  +hsz = Me.Half(Nat.mul(3n, sz))
  +hlive = N.toLe(List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), hsz), Me.live.le(x, st, s, iv))
  +hfle0 = N.le_trans(Pg.Term.size(f), Pg.Term.size(Bk.Term.Let{q, v, f}), sz,
    N.le_succ(Pg.Term.size(f), Nat.add(Pg.Term.size(v), Pg.Term.size(f)), N.le_add_l(Pg.Term.size(v), Pg.Term.size(f))),
    rt.plugs_size_le(fs, Bk.Term.Let{q, v, f}))
  +hfle = N.le_rw_l(Me.Half(Nat.mul(3n, Pg.Term.size(f))), R.Copy.cells(f), hsz,
    Equal.sym(Nat, R.Copy.cells(f), Me.Half(Nat.mul(3n, Pg.Term.size(f))), rt.r_half_eq(Nat.mul(3n, Pg.Term.size(f)))),
    rt.half_mono(Nat.mul(3n, Pg.Term.size(f)), Nat.mul(3n, sz), N.mul_mono_r(3n, Pg.Term.size(f), sz, hfle0)))
  +ha = N.le_trans(List.length(&2, U32, L7), 1n+List.length(&2, U32, Hp.V.Live(st)), Nat.add(Me.Stat(st), 1n+hsz),
    N.toLe(List.length(&2, U32, L7), 1n+List.length(&2, U32, Hp.V.Live(st)), hl7),
    N.le_rw_r(1n+List.length(&2, U32, Hp.V.Live(st)), 1n+Nat.add(Me.Stat(st), hsz), Nat.add(Me.Stat(st), 1n+hsz),
      Equal.sym(Nat, Nat.add(Me.Stat(st), 1n+hsz), 1n+Nat.add(Me.Stat(st), hsz), N.add_succ_r(Me.Stat(st), hsz)), hlive))
  +hsum = N.add_mono(List.length(&2, U32, L7), Nat.add(Me.Stat(st), 1n+hsz), 1n+R.Copy.cells(f), 1n+hsz, ha, hfle)
  +eassoc = N.add_assoc(Me.Stat(st), 1n+hsz, 1n+hsz)
  +etwo = Equal.cong(Nat, Nat, z => 1n+z, Nat.add(hsz, 1n+hsz), 1n+Nat.add(hsz, hsz), N.add_succ_r(hsz, hsz))
  +erear = Equal.trans(Nat, Nat.add(Nat.add(Me.Stat(st), 1n+hsz), 1n+hsz), Nat.add(Me.Stat(st), Nat.add(1n+hsz, 1n+hsz)),
    Nat.add(Me.Stat(st), 2n+Nat.add(hsz, hsz)), eassoc,
    Equal.cong(Nat, Nat, z => Nat.add(Me.Stat(st), z), Nat.add(1n+hsz, 1n+hsz), 2n+Nat.add(hsz, hsz), etwo))
  +hsum2 = N.le_rw_r(Nat.add(List.length(&2, U32, L7), 1n+R.Copy.cells(f)), Nat.add(Nat.add(Me.Stat(st), 1n+hsz), 1n+hsz),
    Nat.add(Me.Stat(st), 2n+Nat.add(hsz, hsz)), erear, hsum)
  +h2sz = N.le_trans(Nat.add(hsz, hsz), Nat.mul(3n, sz), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
    rt.half_add_self(Nat.mul(3n, sz)),
    N.le_trans(Nat.mul(3n, sz), Nat.mul(3n, mx), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
      N.mul_mono_r(3n, sz, mx, N.toLe(sz, mx, rt.nat.le_max_l(sz, Me.StepSize(ds, T)))),
      N.le_trans(Nat.mul(3n, mx), Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))),
        N.le_add_r(Nat.mul(3n, mx), Me.Half(mx)), N.le_add_r(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))))))
  +hrest = N.add_mono(2n, 16n, Nat.add(hsz, hsz), Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds))), Unit{}, h2sz)
  N.le_trans(Nat.add(List.length(&2, U32, L7), 1n+R.Copy.cells(f)), Nat.add(Me.Stat(st), 2n+Nat.add(hsz, hsz)),
    Me.Need(ds, st, s), hsum2,
    N.add_mono(Me.Stat(st), Me.Stat(st), 2n+Nat.add(hsz, hsz),
      Nat.add(16n, Nat.add(Nat.add(Nat.mul(3n, mx), Me.Half(mx)), Nat.mul(4n, Me.Defs.big(ds)))), N.le_refl(Me.Stat(st)), hrest))

def rt.bytes_le_budget(+x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS, +k: Nat,
  hk: N.Le(k, Me.Need(Hp.Cx.ds(x), st, s))) ->
  {Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)) == True{} : Bool}:
  +fi = U32.to_nat(Hp.Cx.fi(x))
  +nd = Me.Need(Hp.Cx.ds(x), st, s)
  +n = Pg.Term.size(A.AS.term(s))
  +h1 = N.mul_mono_r(16n, Nat.add(fi, k), Nat.add(fi, nd), N.add_mono(fi, fi, k, nd, N.le_refl(fi), hk))
  +h2 = N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), I.Cells.bytes(Hp.Cx.fi(x), nd), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n),
    h1, N.le_add_r(I.Cells.bytes(Hp.Cx.fi(x), nd), n))
  rt.fromT(Nat.is_le(I.Cells.bytes(Hp.Cx.fi(x), k), Me.Budget(x, st, s)),
    N.le_trans(I.Cells.bytes(Hp.Cx.fi(x), k), Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Me.Budget(x, st, s),
      h2, N.toLe(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Me.Budget(x, st, s),
        rt.nat.le_max_l(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), nd), n), Nat.add(Nat.mul(16n, U32.to_nat(Lg.St.next(st))), n)))))

def rt.nat.max_mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  +h1: {Nat.is_le(a, c) == True{} : Bool}, +h2: {Nat.is_le(b, d) == True{} : Bool}) ->
  {Nat.is_le(Nat.max(a, b), Nat.max(c, d)) == True{} : Bool}:
  rt.nat.max_le(a, b, Nat.max(c, d),
    rt.nat.le_trans(a, c, Nat.max(c, d), h1, rt.nat.le_max_l(c, d)),
    rt.nat.le_trans(b, d, Nat.max(c, d), h2, rt.nat.le_max_r(c, d)))

def rt.hw_chain(+st: Cr.Cir.State, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32, +k1: Nat, +k2: Nat, +K: Nat,
  +h1: {R.Hw(st, st1, fi, k1) == True{} : Bool},
  +h2: {R.Hw(st1, st2, fi, k2) == True{} : Bool},
  hk1: N.Le(k1, K), hk2: N.Le(k2, K)) -> {R.Hw(st, st2, fi, K) == True{} : Bool}:
  +n0 = U32.to_nat(Lg.St.next(st))
  +n1 = U32.to_nat(Lg.St.next(st1))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +f0 = U32.to_nat(fi)
  +mx = Nat.max(n0, Nat.add(f0, K))
  +l1 = rt.nat.le_trans(n1, Nat.max(n0, Nat.add(f0, k1)), mx, h1,
    rt.nat.max_mono(n0, Nat.add(f0, k1), n0, Nat.add(f0, K), rt.nat.le_refl(n0),
      rt.nat.add_mono(f0, f0, k1, K, rt.nat.le_refl(f0), rt.fromT(Nat.is_le(k1, K), hk1))))
  rt.nat.le_trans(n2, Nat.max(n1, Nat.add(f0, k2)), mx, h2,
    rt.nat.max_le(n1, Nat.add(f0, k2), mx, l1,
      rt.nat.le_trans(Nat.add(f0, k2), Nat.add(f0, K), mx,
        rt.nat.add_mono(f0, f0, k2, K, rt.nat.le_refl(f0), rt.fromT(Nat.is_le(k2, K), hk2)),
        rt.nat.le_max_r(n0, Nat.add(f0, K)))))

def rt.hw_to_next_mem(+x: Hp.Cx, +st: Cr.Cir.State, +st2: Cr.Cir.State, +s: A.AS, +k: Nat,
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
  +h1 = rt.nat.sub_mono(n2, Nat.max(n0, Nat.add(fi, k)), fi, hhw)
  +e1 = Equal.trans(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi),
    Nat.max(Nat.sub(n0, fi), Nat.sub(Nat.add(fi, k), fi)), Nat.max(Nat.sub(n0, fi), k),
    rt.nat.sub_max(n0, Nat.add(fi, k), fi),
    Equal.cong(Nat, Nat, z => Nat.max(Nat.sub(n0, fi), z), Nat.sub(Nat.add(fi, k), fi), k, rt.nat.sub_add(fi, k)))
  +h2 = rt.nat.le_trans(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), k), Nat.max(Nat.sub(n0, fi), nd),
    Equal.trans(Bool, Nat.is_le(Nat.sub(n2, fi), Nat.max(Nat.sub(n0, fi), k)),
      Nat.is_le(Nat.sub(n2, fi), Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(Nat.sub(n2, fi), z), Nat.max(Nat.sub(n0, fi), k), Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi),
        Equal.sym(Nat, Nat.sub(Nat.max(n0, Nat.add(fi, k)), fi), Nat.max(Nat.sub(n0, fi), k), e1)), h1),
    rt.nat.max_mono(Nat.sub(n0, fi), k, Nat.sub(n0, fi), nd, rt.nat.le_refl(Nat.sub(n0, fi)), rt.fromT(Nat.is_le(k, nd), hk)))
  +h3 = {(%ef1 : {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Nat.sub(n0, U32.to_nat(_)), nd)) == True{} : Bool}; h2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(Lg.St.first(st))), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}}
  +h4 = {(%Equal.sym(U32, Lg.St.first(st2), Lg.St.first(st), ef2) :
    {Nat.is_le(Nat.sub(n2, U32.to_nat(_)), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}; h3) :
    {Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)) == True{} : Bool}}
  K.bool.and_i(Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Mem.cells(st2), Nat.max(Me.Mem.cells(st), nd)),
    hstat, h4)

def rt.h_drop_empty_ch(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +c0: U32, +hh: {Hp.H(x, st, L, rs, fs, [Hp.Ch{c0, []}]) == True{} : Bool}) ->
  {Hp.H(x, st, L, rs, fs, []) == True{} : Bool}:
  +base = Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st)
  +h6 = K.bool.and_l(base && Hp.Chs([Hp.Ch{c0, []}], x, st), Hp.Cov(x, st, L, rs, fs, [Hp.Ch{c0, []}]), hh)
  +hcov = K.bool.and_r(base && Hp.Chs([Hp.Ch{c0, []}], x, st), Hp.Cov(x, st, L, rs, fs, [Hp.Ch{c0, []}]), hh)
  +h5 = K.bool.and_l(base, Hp.Chs([Hp.Ch{c0, []}], x, st), h6)
  K.bool.and_i(base && Hp.Chs([], x, st), Hp.Cov(x, st, L, rs, fs, []),
    K.bool.and_i(base, Hp.Chs([], x, st), h5, {==}), hcov)

def rt.all_in_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(xs, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h)
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L), hc, rt.all_in_app_l(rest, ys, x, st, L, hr))

def rt.all_in_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(List.append(&2, U32, xs, ys), x, st, L) == True{} : Bool}) ->
  {Hp.V.all.in(ys, x, st, L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      rt.all_in_app_r(rest, ys, x, st, L, K.bool.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(List.append(&2, U32, rest, ys), x, st, L), h))

def rt.v_cells_head_in(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, Lg.St.cells(st), c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ha: {Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  {Hp.V.in(x, st, L, c) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.in(x, st, L, c) == True{} : Bool}, (%et : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +m = Lg.St.cells(st)
      +mk = Hp.V.mask(m, c)
      K.bool.and_l(Hp.V.in(x, st, L, c),
        Hp.V.all.in(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), x, st, L),
        ha)

def rt.cov_all_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L) == True{} : Bool}:
  +hcov = rt.h.cov(x, st, L, rs, fs, chs, h)
  +h2 = K.bool.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)) && Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L),
    Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)
  K.bool.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, rs, fs, chs)), Hp.V.all.in(Hp.V.held(st, rs, fs, chs), x, st, L), h2)

def rt.first_rt_cells_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +d: Nat, +t: Bk.Term,
  +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool}) ->
  {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  +ha = rt.cov_all_in(x, st, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs, h)
  +hrts = rt.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, d, t}, rs}, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L, ha)
  rt.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st), x, st, L, hrts)

def rt.mb_of_some(+r: Maybe<&2, U32>, +v: U32, +e: {r == Some{v} : Maybe<&2, U32>}) ->
  {I.Mb.is(r, v) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, r, Some{v}, e) : {I.Mb.is(_, v) == True{} : Bool}
  rt.u32.eq_of_nat(v, v, {==})

# Mv.mv.ret.let
# -------------

def rt.chk.data(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.data()) == El.Term.is_data(t) : Bool}:
  +c7 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +c6 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), Hp.V.fv.ok(m, c), c7)
  +c5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), c6)
  +c4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, c), t), c5)
  +c3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), c4)
  +c2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), c3)
  rt.beq_eq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t),
    K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), c2))

def rt.let.finish(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +u: Bk.Term, +fs: List<&2, A.AF>, +nr: U32,
  +s10: Cr.Cir.State, +L10: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_10: {Lg.St.first(s10) == Lg.St.first(st) : U32},
  +hH10: {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) == True{} : Bool},
  +hrn10: {Lg.Reg(s10, Mc.R.n()) == Some{nr} : Maybe<&2, U32>},
  +hhw10: {R.Hw(st, s10, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  +hstat10: {Nat.is_le(Me.Stat(s10), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s10, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})):
  +hfix10 = rt.h.fix(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, [], hH10)
  +hn10 = rt.fix.nregs(x, s10, hfix10)
  +lt_foc10 = rt.reg_lt(x, s10, Mc.R.focus(), hfix10, {==})
  +s11 = Lg.St.set(s10, Mc.R.focus(), nr)
  +hH11 = Hp.h.set(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, [], Mc.R.focus(), nr, hH10, {==})
  +hn11 = Equal.trans(Nat, Lg.St.nregs(s11), Lg.St.nregs(s10), Mc.Mach.regs(), Lg.nregs.set(s10, Mc.R.focus(), nr), hn10)
  +lt_mod11 = Equal.trans(Bool, Nat.is_lt(Mc.R.mode(), Lg.St.nregs(s11)), Nat.is_lt(Mc.R.mode(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.mode(), z), Lg.St.nregs(s11), Mc.Mach.regs(), hn11), {==})
  +s12 = Lg.St.set(s11, Mc.R.mode(), 0)
  +hH12 = Hp.h.set(x, s11, L10, [Hp.Rt{nr, 0n, u}], fs, [], Mc.R.mode(), 0, hH11, {==})
  +efoc12 = rt.reg_val(s12, Mc.R.focus(), nr,
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s12, Mc.R.focus()), Lg.Reg(s11, Mc.R.focus()), Some{nr},
      rt.reg.set_ne(s11, Mc.R.mode(), 0, Mc.R.focus(), lt_mod11, {==}), rt.reg.set_eq(s10, Mc.R.focus(), nr, lt_foc10)))
  +hmod12 = Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 0), Lg.Reg(s12, Mc.R.mode()), Some{0}, rt.reg.set_eq(s11, Mc.R.mode(), 0, lt_mod11))
  +hH_live = Equal.trans(Bool, Hp.H(x, s12, Hp.V.Live(s12), [Hp.Rt{Lg.St.reg(s12, Mc.R.focus()), 0n, u}], fs, []),
    Hp.H(x, s12, Hp.V.Live(s12), [Hp.Rt{nr, 0n, u}], fs, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, s12, Hp.V.Live(s12), [Hp.Rt{z, 0n, u}], fs, []), Lg.St.reg(s12, Mc.R.focus()), nr, efoc12),
    Hp.h.live(x, s12, L10, [Hp.Rt{nr, 0n, u}], fs, [], hH12))
  +enx12 = Equal.trans(U32, Lg.St.next(s12), Lg.St.next(s11), Lg.St.next(s10), Lg.next.set(s11, Mc.R.mode(), 0), Lg.next.set(s10, Mc.R.focus(), nr))
  +ef_12 = Equal.trans(U32, Lg.St.first(s12), Lg.St.first(s10), Lg.St.first(st),
    Equal.trans(U32, Lg.St.first(s12), Lg.St.first(s11), Lg.St.first(s10), rt.first.set(s11, Mc.R.mode(), 0), rt.first.set(s10, Mc.R.focus(), nr)),
    ef_10)
  +estat12 = Equal.trans(Nat, Me.Stat(s12), Me.Stat(s11), Me.Stat(s10), rt.stat.set(s11, Mc.R.mode(), 0), rt.stat.set(s10, Mc.R.focus(), nr))
  +hstat12 = Equal.trans(Bool, Nat.is_le(Me.Stat(s12), Me.Stat(st)), Nat.is_le(Me.Stat(s10), Me.Stat(st)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s12), Me.Stat(s10), estat12), hstat10)
  +hhw12 = {(%Equal.sym(U32, Lg.St.next(s12), Lg.St.next(s10), enx12) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)))) == True{} : Bool}; hhw10) :
    {R.Hw(st, s12, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool}}
  +hnext = K.bool.and_i(R.MInv(x, s12, A.AS{False{}, u, fs}), Mv.Next.mem(x, st, s0, s12),
    K.bool.and_i(R.MInv.mode(s12, False{}), Hp.H(x, s12, Hp.V.Live(s12), [Hp.Rt{Lg.St.reg(s12, Mc.R.focus()), 0n, u}], fs, []), hmod12, hH_live),
    rt.hw_to_next_mem(x, st, s12, s0, Me.Need(Hp.Cx.ds(x), st, s0), ef1, ef_12, hhw12, N.le_refl(Me.Need(Hp.Cx.ds(x), st, s0)), hstat12))
  rt.tot_set(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s10, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}), nr, hrn10, lt_foc10,
    rt.tot_set1(funcs, Mc.R.mode(), Mc.M.c(0), s11, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
      0, {==}, lt_mod11, hnext))

def rt.let.after_rel(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cf: U32, +f: Bk.Term, +nr: U32, +u: Bk.Term,
  +fs: List<&2, A.AF>, +na: U32, +s8: Cr.Cir.State, +s9: Cr.Cir.State, +L8: List<&2, U32>, +L9: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_8: {Lg.St.first(s8) == Lg.St.first(st) : U32},
  +hrz8: {Lg.Reg(s8, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hrn8: {Lg.Reg(s8, Mc.R.n()) == Some{nr} : Maybe<&2, U32>},
  +hhw8: {R.Hw(st, s8, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  +hstat8: {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool},
  +hrel: {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
    R.Kept(s8, s9, L9, R.Release_arg.scr()) && R.Shrunk(L9, L8) &&
    U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
    I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s9, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})):
  +funcs = R.Funcs(extra)
  +c0 = Hp.Fd(1n, Lg.St.cells(s8), na)
  +r2 = Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]) && R.Kept(s8, s9, L9, R.Release_arg.scr())
  +r3 = r2 && R.Shrunk(L9, L8)
  +r4 = r3 && U32.is_eq(Lg.St.next(s9), Lg.St.next(s8))
  +r5 = r4 && Nat.is_le(R.Stat(s9), R.Stat(s8))
  +hr = K.bool.and_l(r5, I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)), hrel)
  +hstat9_8 = K.bool.and_r(r4, Nat.is_le(R.Stat(s9), R.Stat(s8)), hr)
  +hr4 = K.bool.and_l(r4, Nat.is_le(R.Stat(s9), R.Stat(s8)), hr)
  +enx9_8 = SB.U32.eq(Lg.St.next(s9), Lg.St.next(s8), K.bool.and_r(r3, U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), hr4))
  +hr2 = K.bool.and_l(r2, R.Shrunk(L9, L8), K.bool.and_l(r3, U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), hr4))
  +hH9a = rt.h_drop_empty_ch(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, c0,
    K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]), R.Kept(s8, s9, L9, R.Release_arg.scr()), hr2))
  +hH9 = Hp.h.rts_swap(x, s9, L9, [], Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}, [], fs, [], hH9a)
  +hsame9 = K.bool.and_r(Hp.Agree(L9, Lg.St.cells(s8), Lg.St.cells(s9)), R.Same(s8, s9, R.Release_arg.scr()),
    K.bool.and_r(Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]), R.Kept(s8, s9, L9, R.Release_arg.scr()), hr2))
  +hrz9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.z()), Lg.Reg(s8, Mc.R.z()), Some{cf}, rt.same.reg(s8, s9, R.Release_arg.scr(), Mc.R.z(), hsame9, {==}), hrz8)
  +hrn9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.n()), Lg.Reg(s8, Mc.R.n()), Some{nr}, rt.same.reg(s8, s9, R.Release_arg.scr(), Mc.R.n(), hsame9, {==}), hrn8)
  +ef_9 = Equal.trans(U32, Lg.St.first(s9), Lg.St.first(s8), Lg.St.first(st), rt.same.first(s8, s9, R.Release_arg.scr(), hsame9), ef_8)
  +hhw9 = {(%Equal.sym(U32, Lg.St.next(s9), Lg.St.next(s8), enx9_8) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)))) == True{} : Bool}; hhw8) :
    {R.Hw(st, s9, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool}}
  +hstat9 = rt.nat.le_trans(Me.Stat(s9), Me.Stat(s8), Me.Stat(st), hstat9_8, hstat8)
  td = R.dec.spec(extra, x, s9, L9, [Hp.Rt{nr, 0n, u}], fs, [], Mc.R.z(), cf, 1n, f, hH9, hrz9)
  -Qd = {s10 => &L10:List<&2, U32> -> {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, []) &&
    R.Shrunk(L10, L9) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
    I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.dec(Mc.R.z()), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s9, 0n, bud, Qd, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    rt.nat.le_0(bud), td,
    s10 => q0 => rt.ex_elim(List<&2, U32>,
      L10 => {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, []) &&
        R.Shrunk(L10, L9) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
        I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s10, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, L10 => hd0 => (
      +d2 = Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, [])
      +d3 = d2 && R.Shrunk(L10, L9)
      +d4 = d3 && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9))
      +d5 = d4 && Nat.is_le(R.Stat(s10), R.Stat(s9))
      +hd = K.bool.and_l(d5, I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)), hd0)
      +hstat10_9 = K.bool.and_r(d4, Nat.is_le(R.Stat(s10), R.Stat(s9)), hd)
      +hd4 = K.bool.and_l(d4, Nat.is_le(R.Stat(s10), R.Stat(s9)), hd)
      +enx10_9 = SB.U32.eq(Lg.St.next(s10), Lg.St.next(s9), K.bool.and_r(d3, U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), hd4))
      +hd2 = K.bool.and_l(d2, R.Shrunk(L10, L9), K.bool.and_l(d3, U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), hd4))
      +hH10 = K.bool.and_l(Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []), R.Kept(s9, s10, L10, []), hd2)
      +hsame10 = K.bool.and_r(Hp.Agree(L10, Lg.St.cells(s9), Lg.St.cells(s10)), R.Same(s9, s10, []),
        K.bool.and_r(Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []), R.Kept(s9, s10, L10, []), hd2))
      +hrn10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.n()), Lg.Reg(s9, Mc.R.n()), Some{nr}, rt.same.reg(s9, s10, [], Mc.R.n(), hsame10, {==}), hrn9)
      +ef_10 = Equal.trans(U32, Lg.St.first(s10), Lg.St.first(s9), Lg.St.first(st), rt.same.first(s9, s10, [], hsame10), ef_9)
      +hhw10 = {(%Equal.sym(U32, Lg.St.next(s10), Lg.St.next(s9), enx10_9) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)))) == True{} : Bool}; hhw9) :
        {R.Hw(st, s10, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool}}
      +hstat10 = rt.nat.le_trans(Me.Stat(s10), Me.Stat(s9), Me.Stat(st), hstat10_9, hstat9)
      rt.let.finish(funcs, x, st, s0, u, fs, nr, s10, L10, bud, ef1, ef_10, hH10, hrn10, hhw10, hstat10))))

def rt.let.after_copy(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +v: Bk.Term, +cf: U32, +f: Bk.Term, +fs: List<&2, A.AF>,
  +na: U32, +s7: Cr.Cir.State, +s8: Cr.Cir.State, +L7: List<&2, U32>, +nr: U32, +L8: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hrz7: {Lg.Reg(s7, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hwa7: {Lg.Reg(s7, Mc.R.wa()) == Some{na} : Maybe<&2, U32>},
  +hhw7: {R.Hw(st, s7, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  hk2: N.Le(Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f))), Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool},
  +hc: {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
    Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])}, Hp.Rt{cf, 1n, f}], fs,
      [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(s7, s8, L7, [Mc.R.n()]) &&
    Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f))) &&
    R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f)))) &&
    Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s8, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +funcs = R.Funcs(extra)
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +kcopy = Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f)))
  +w2 = I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) && Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}])
  +w3 = w2 && R.Kept(s7, s8, L7, [Mc.R.n()])
  +w4 = w3 && Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f)))
  +w5 = w4 && R.Hw(s7, s8, Hp.Cx.fi(x), kcopy)
  +hstat8_7 = K.bool.and_r(w5, Nat.is_le(R.Stat(s8), R.Stat(s7)), hc)
  +hw5 = K.bool.and_l(w5, Nat.is_le(R.Stat(s8), R.Stat(s7)), hc)
  +hhw8_7 = K.bool.and_r(w4, R.Hw(s7, s8, Hp.Cx.fi(x), kcopy), hw5)
  +hw4 = K.bool.and_l(w4, R.Hw(s7, s8, Hp.Cx.fi(x), kcopy), hw5)
  +hw3 = K.bool.and_l(w3, Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f))), hw4)
  +hsame8 = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s7), Lg.St.cells(s8)), R.Same(s7, s8, [Mc.R.n()]),
    K.bool.and_r(w2, R.Kept(s7, s8, L7, [Mc.R.n()]), hw3))
  +hw2 = K.bool.and_l(w2, R.Kept(s7, s8, L7, [Mc.R.n()]), hw3)
  +hH8 = K.bool.and_r(I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr), Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), hw2)
  +hrn8 = rt.mb_eq(Lg.Reg(s8, Mc.R.n()), nr,
    K.bool.and_l(I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr), Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), hw2))
  +hrz8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.z()), Lg.Reg(s7, Mc.R.z()), Some{cf},
    rt.same.reg(s7, s8, [Mc.R.n()], Mc.R.z(), hsame8, {==}), hrz7)
  +hwa8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wa()), Lg.Reg(s7, Mc.R.wa()), Some{na},
    rt.same.reg(s7, s8, [Mc.R.n()], Mc.R.wa(), hsame8, {==}), hwa7)
  +ef_8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st),
    rt.same.first(s7, s8, [Mc.R.n()], hsame8), ef_7)
  +hhw8 = rt.hw_chain(st, s7, s8, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0), kcopy, Me.Need(Hp.Cx.ds(x), st, s0),
    hhw7, hhw8_7, N.le_refl(Me.Need(Hp.Cx.ds(x), st, s0)), hk2)
  +hstat8 = rt.nat.le_trans(Me.Stat(s8), Me.Stat(s7), Me.Stat(st), hstat8_7, hstat7)
  trel = R.release_arg.spec(extra, x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [], Mc.R.wa(), na, A.Ag{Bk.Quan.Q0{}, False{}, v}, [], hH8, hwa8, {==})
  -Qr = {s9 => &L9:List<&2, U32> -> {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
    R.Kept(s8, s9, L9, R.Release_arg.scr()) && R.Shrunk(L9, L8) &&
    U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
    I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.release.arg(Mc.R.wa()),
    Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s8, 0n, bud, Qr, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    rt.nat.le_0(bud), trel,
    s9 => q0 => rt.ex_elim(List<&2, U32>,
      L9 => {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
        R.Kept(s8, s9, L9, R.Release_arg.scr()) && R.Shrunk(L9, L8) &&
        U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
        I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s9, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, L9 => hrel => rt.let.after_rel(extra, x, st, s0, cf, f, nr, u, fs, na, s8, s9, L8, L9, bud, ef1, ef_8, hrz8, hrn8, hhw8, hstat8, hrel)))

def rt.let.after_one(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +cf: U32, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +s6: Cr.Cir.State, +s7: Cr.Cir.State, +L6: List<&2, U32>, +na: U32, +L7: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_6: {Lg.St.first(s6) == Lg.St.first(st) : U32},
  +enx6: {Lg.St.next(s6) == Lg.St.next(st) : U32},
  +hl6: {Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hrz6: {Lg.Reg(s6, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hstat6: {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool},
  +ho: {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) &&
    Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(s6, s7, L6, R.One.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
    R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +q3 = I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1)
  +q4 = q3 && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}])
  +q5 = q4 && R.Kept(s6, s7, L6, R.One.scr())
  +q6 = q5 && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6))
  +q7 = q6 && R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6))
  +hstat7_6 = K.bool.and_r(q7, Nat.is_le(R.Stat(s7), R.Stat(s6)), ho)
  +h7 = K.bool.and_l(q7, Nat.is_le(R.Stat(s7), R.Stat(s6)), ho)
  +hhw7_6 = K.bool.and_r(q6, R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), h7)
  +h6 = K.bool.and_l(q6, R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), h7)
  +hl7_6 = K.bool.and_r(q5, Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)), h6)
  +h5 = K.bool.and_l(q5, Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)), h6)
  +hsame7 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, R.One.scr()),
    K.bool.and_r(q4, R.Kept(s6, s7, L6, R.One.scr()), h5))
  +h4 = K.bool.and_l(q4, R.Kept(s6, s7, L6, R.One.scr()), h5)
  +hH7 = K.bool.and_r(q3, Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), h4)
  +h3 = K.bool.and_l(q3, Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), h4)
  +hclen7 = K.bool.and_r(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1), h3)
  +h2 = K.bool.and_l(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1), h3)
  +hcenv7 = K.bool.and_r(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na), I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), h2)
  +hwa7 = rt.mb_eq(Lg.Reg(s7, Mc.R.wa()), na, K.bool.and_l(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na), I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), h2))
  +hrz7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.z()), Lg.Reg(s6, Mc.R.z()), Some{cf}, rt.same.reg(s6, s7, R.One.scr(), Mc.R.z(), hsame7, {==}), hrz6)
  +ef_7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), rt.same.first(s6, s7, R.One.scr(), hsame7), ef_6)
  +hstat7 = rt.nat.le_trans(Me.Stat(s7), Me.Stat(s6), Me.Stat(st), hstat7_6, hstat6)
  +hl7 = rt.nat.le_trans(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), hl7_6, hl6)
  +hk1 = N.le_trans(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), hl6), rt.need_ge_1(x, st, s0, iv))
  +hhw7a = {(%enx6 : {Nat.is_le(U32.to_nat(Lg.St.next(s7)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L6)))) == True{} : Bool}; hhw7_6) :
    {R.Hw(st, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) == True{} : Bool}}
  +hhw7 = rt.nat.le_trans(U32.to_nat(Lg.St.next(s7)),
    Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L6))),
    Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0))),
    hhw7a, rt.nat.max_mono(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L6)),
      U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)),
      rt.nat.le_refl(U32.to_nat(Lg.St.next(st))),
      rt.nat.add_mono(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L6), Me.Need(Hp.Cx.ds(x), st, s0),
        rt.nat.le_refl(U32.to_nat(Hp.Cx.fi(x))), rt.fromT(Nat.is_le(1n+List.length(&2, U32, L6), Me.Need(Hp.Cx.ds(x), st, s0)), hk1))))
  +hk2 = rt.need_ge_ret_let(x, st, v, q, k, f, b, fs, L7, iv, hl7)
  +hbud_copy = rt.bytes_le_budget(x, st, s0, Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f))), hk2)
  +hcells_in = rt.first_rt_cells_in(x, s7, L7, cf, 1n, f, [], fs, [Hp.Ch{na, es}], hH7)
  +hrts7 = rt.h.rts(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}], hH7)
  +et7 = rt.rts1.tm(x, s7, cf, 1n, f, hrts7)
  +hcf_in = rt.v_cells_head_in(U32.to_nat(Lg.St.next(s7)), x, s7, L7, cf, 1n, f, et7, hcells_in)
  +hvis7 = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, s7, cf, 1n), f), Hp.V.is(Some{f}, f), True{},
    Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, f), Hp.V.at(x, s7, cf, 1n), Some{f}, et7), C.term.is_eq_refl(f))
  +hc7 = K.bool.and_i(I.Mb.is(Lg.Reg(s7, Mc.R.z()), cf) && Hp.V.Held(x, s7, L7, cf, 1n, f) &&
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s7)), Lg.St.cells(s7), cf), x, s7, L7),
    Nat.is_le(1n, 1n) || Hp.Fl(Lg.St.cells(s7), cf, Mc.F.static()),
    K.bool.and_i(I.Mb.is(Lg.Reg(s7, Mc.R.z()), cf) && Hp.V.Held(x, s7, L7, cf, 1n, f),
      Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s7)), Lg.St.cells(s7), cf), x, s7, L7),
      K.bool.and_i(I.Mb.is(Lg.Reg(s7, Mc.R.z()), cf), Hp.V.Held(x, s7, L7, cf, 1n, f),
        rt.mb_of_some(Lg.Reg(s7, Mc.R.z()), cf, hrz7),
        K.bool.and_i(Hp.V.in(x, s7, L7, cf), Hp.V.is(Hp.V.at(x, s7, cf, 1n), f), hcf_in, hvis7)),
      hcells_in),
    {==})
  +he7 = K.bool.and_i(I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1), hcenv7, hclen7)
  tcopy = R.copy.spec(extra, x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [], False{}, cf, f, na, es, hH7, hc7, he7, {==})
  -Qc = {s8 => &nr:U32 -> &L8:List<&2, U32> -> {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
    Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
    R.Kept(s7, s8, L7, [Mc.R.n()]) &&
    Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f))) &&
    R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f)))) &&
    Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, R.Copy.budget(x, L7, f, es), bud, Qc, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    hbud_copy, tcopy,
    s8 => q0 => rt.ex_elim(U32,
      nr => &L8:List<&2, U32> -> {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
        Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
        R.Kept(s7, s8, L7, [Mc.R.n()]) &&
        Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f))) &&
        R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f)))) &&
        Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s8, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, nr => q1 => rt.ex_elim(List<&2, U32>,
        L8 => {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
          Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
          R.Kept(s7, s8, L7, [Mc.R.n()]) &&
          Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), R.Copy.cells(f))) &&
          R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, R.Copy.cells(f)))) &&
          Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool},
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s8, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
        q1, L8 => hc => rt.let.after_copy(extra, x, st, s0, v, cf, f, fs, na, s7, s8, L7, nr, L8, bud, ef1, ef_7, hrz7, hwa7, hhw7, hk2, hstat7, hc))))

def rt.let.after_pop(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +cf: U32, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +foc: U32, +s6: Cr.Cir.State, +L6: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_6: {Lg.St.first(s6) == Lg.St.first(st) : U32},
  +enx6: {Lg.St.next(s6) == Lg.St.next(st) : U32},
  +hl6: {Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH6: {Hp.H(x, s6, L6, [Hp.Rt{cf, 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrfoc6: {Lg.Reg(s6, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrz6: {Lg.Reg(s6, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hstat6: {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s6, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +u = A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])
  +hH6s = Hp.h.rts_swap(x, s6, L6, [], Hp.Rt{cf, 1n, f}, Hp.Rt{foc, 0n, v}, [], fs, [], hH6)
  +hk1 = N.le_trans(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), hl6), rt.need_ge_1(x, st, s0, iv))
  +hbud_one = rt.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L6), hk1)
  tone = R.one.spec(funcs, x, s6, L6, [Hp.Rt{cf, 1n, f}], fs, [], Mc.R.focus(), foc, v, hH6s, hrfoc6, {==})
  -Qo = {s7 => &na:U32 -> &L7:List<&2, U32> -> {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
    I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(s6, s7, L6, R.One.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
    R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.one(Mc.R.focus()),
    Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s6, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), bud, Qo,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    hbud_one, tone,
    s7 => q0 => rt.ex_elim(U32,
      na => &L7:List<&2, U32> -> {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
        I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
        R.Kept(s6, s7, L6, R.One.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
        R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
      Lg.Tot.with(funcs, Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s7, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, na => q1 => rt.ex_elim(List<&2, U32>,
        L7 => {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
          I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
          R.Kept(s6, s7, L6, R.One.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
          R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s7, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
        q1, L7 => ho => rt.let.after_one(extra, x, st, v, q, k, cf, f, b, fs, s6, s7, L6, na, L7, iv, ef1, ef_6, enx6, hl6, hrz6, hstat6, ho))))

def rt.let.after_when(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +sw: Cr.Cir.State,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hHw: {Hp.H(x, sw, Hp.V.Live(st), [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{A.AF{A.FK.let{}, q, k, f, b}, fs}, []) == True{} : Bool},
  +hwok: {Lg.Reg(sw, Mc.R.wok()) == Some{Bool.to_u32(El.Quan.fits(q, v))} : Maybe<&2, U32>},
  +hrhw: {Lg.Reg(sw, Mc.R.h()) == Some{Lg.St.reg(st, Mc.R.sp())} : Maybe<&2, U32>},
  +hrfocw: {Lg.Reg(sw, Mc.R.focus()) == Some{Lg.St.reg(st, Mc.R.focus())} : Maybe<&2, U32>},
  +hrspw: {Lg.Reg(sw, Mc.R.sp()) == Lg.Reg(st, Mc.R.sp()) : Maybe<&2, U32>},
  +emw: {Lg.St.cells(sw) == Lg.St.cells(st) : Cr.Cir.Cells},
  +hcellw: {Lg.St.is_cell(sw, Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hnxw: {Lg.St.next(sw) == Lg.St.next(st) : U32},
  +hfiw: {Lg.St.first(sw) == Lg.St.first(st) : U32},
  +hstatw: {Me.Stat(sw) == Me.Stat(st) : Nat}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
    Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
    Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sw, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}},
      A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}))):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +u = A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])
  +o = A.AM.need(El.Quan.fits(q, v), A.AS{False{}, u, fs})
  +foc = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +cf = Hp.Fd(2n, m, sp)
  +body = {Mc.M.do([Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
    Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]) : Cr.Cir.Stmt}
  rt.tot_nop(funcs, Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
    K.bool.case(El.Quan.fits(q, v),
      Lg.Tot.with(funcs, Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
      ht => (
        +hw1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(sw, Mc.R.wok()), Some{Bool.to_u32(El.Quan.fits(q, v))}, Some{1},
          hwok, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.fits(q, v), True{}, ht))
        +eo = Equal.cong(Bool, A.AO, z => A.AM.need(z, A.AS{False{}, u, fs}), El.Quan.fits(q, v), True{}, ht)
        +hfixw = rt.h.fix(x, sw, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hHw)
        +lt_zw = rt.reg_lt(x, sw, Mc.R.z(), hfixw, {==})
        +he_z = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), sw), Some{Hp.Fd(2n, Lg.St.cells(sw), sp)}, Some{cf},
          rt.eval.field(2n, Mc.M.g(Mc.R.h()), sw, sp, hrhw, hcellw),
          Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(sw), m, emw))
        +sz = Lg.St.set(sw, Mc.R.z(), cf)
        +hHz = Hp.h.set(x, sw, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.z(), cf, hHw, {==})
        +emz = Equal.trans(Cr.Cir.Cells, Lg.St.cells(sz), Lg.St.cells(sw), m, Lg.cells.set(sw, Mc.R.z(), cf), emw)
        +hrspz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz, Mc.R.sp()), Lg.Reg(sw, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
          rt.reg.set_ne(sw, Mc.R.z(), cf, Mc.R.sp(), lt_zw, {==}), hrspw)
        +espz = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(sz, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), hrspz)
        +ecfz = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(sz, Mc.R.sp())), cf,
          Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(sz, Mc.R.sp())), Lg.St.cells(sz), m, emz),
          Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(sz, Mc.R.sp()), sp, espz))
        +hrfocz = Equal.trans(Maybe<&2, U32>, Lg.Reg(sz, Mc.R.focus()), Lg.Reg(sw, Mc.R.focus()), Some{foc},
          rt.reg.set_ne(sw, Mc.R.z(), cf, Mc.R.focus(), lt_zw, {==}), hrfocw)
        +hrzz = rt.reg.set_eq(sw, Mc.R.z(), cf, lt_zw)
        +hnxz = Equal.trans(U32, Lg.St.next(sz), Lg.St.next(sw), Lg.St.next(st), Lg.next.set(sw, Mc.R.z(), cf), hnxw)
        +hfiz = Equal.trans(U32, Lg.St.first(sz), Lg.St.first(sw), Lg.St.first(st), rt.first.set(sw, Mc.R.z(), cf), hfiw)
        +hstatz = Equal.trans(Nat, Me.Stat(sz), Me.Stat(sw), Me.Stat(st), rt.stat.set(sw, Mc.R.z(), cf), hstatw)
        pp = R.pop.spec(funcs, x, sz, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hHz)
        -Qp = {s6 => &L6:List<&2, U32> -> {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
          R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool} : Cr.Cir.State -> Type}
        tpop = rt.tot_bind(funcs, Mc.M.pop(),
          Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          sz, 0n, bud, Qp, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
          rt.nat.le_0(bud), pp,
          s6 => q0 => rt.ex_elim(List<&2, U32>,
            L6 => {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool},
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
              s6, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
            q0, L6 => p0 => (
            +p = {p0 : {Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool}}
            +p4 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), Nat.is_le(R.Stat(s6), R.Stat(sz)), p)
            +p3 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), p4)
            +p2 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()), R.Shrunk(L6, L), p3)
            +hsh6 = K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, R.Pop.scr()), R.Shrunk(L6, L), p3)
            +hl6 = K.bool.and_r(R.Live.sub(L6, L), Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, L)), hsh6)
            +hH6a = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
              R.Kept(sz, s6, L6, R.Pop.scr()), p2)
            +hH6 = Equal.trans(Bool, Hp.H(x, s6, L6, [Hp.Rt{cf, 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
              Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []), True{},
              Equal.cong(U32, Bool, z => Hp.H(x, s6, L6, [Hp.Rt{z, 1n, f}, Hp.Rt{foc, 0n, v}], fs, []), cf, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())),
                Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), cf, ecfz)), hH6a)
            +hsame6 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(sz), Lg.St.cells(s6)), R.Same(sz, s6, R.Pop.scr()),
              K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
                R.Kept(sz, s6, L6, R.Pop.scr()), p2))
            +hrfoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.focus()), Lg.Reg(sz, Mc.R.focus()), Some{foc}, rt.same.reg(sz, s6, R.Pop.scr(), Mc.R.focus(), hsame6, {==}), hrfocz)
            +hrz6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.z()), Lg.Reg(sz, Mc.R.z()), Some{cf}, rt.same.reg(sz, s6, R.Pop.scr(), Mc.R.z(), hsame6, {==}), hrzz)
            +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(sz), Lg.St.next(st),
              SB.U32.eq(Lg.St.next(s6), Lg.St.next(sz), K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), p4)), hnxz)
            +ef_6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(sz), Lg.St.first(st), rt.same.first(sz, s6, R.Pop.scr(), hsame6), hfiz)
            +hstat6 = Equal.trans(Bool, Nat.is_le(Me.Stat(s6), Me.Stat(st)), Nat.is_le(Me.Stat(s6), Me.Stat(sz)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s6), z), Me.Stat(st), Me.Stat(sz), Equal.sym(Nat, Me.Stat(sz), Me.Stat(st), hstatz)),
              K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(sz, s6, L6, R.Pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), Nat.is_le(R.Stat(s6), R.Stat(sz)), p))
            rt.let.after_pop(extra, x, st, v, q, k, cf, f, b, fs, foc, s6, L6, iv, ef1, ef_6, enx6, hl6, hH6, hrfoc6, hrz6, hstat6))))
        %Equal.sym(A.AO, o, A.AO.next{A.AS{False{}, u, fs}}, eo) :
          Lg.Tot.with(funcs, Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
        Lg.tot.if.go(funcs, False{}, Mc.M.g(Mc.R.wok()), body, Mc.M.halt(2), sw, bud,
          Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
          1, hw1,
          rt.tot_set(funcs, Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
            Mc.M.do([Mc.M.pop(), Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
            sw, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
            cf, he_z, lt_zw, tpop))),
      hf => (
        +hw0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(sw, Mc.R.wok()), Some{Bool.to_u32(El.Quan.fits(q, v))}, Some{0},
          hwok, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.fits(q, v), False{}, hf))
        +eo = Equal.cong(Bool, A.AO, z => A.AM.need(z, A.AS{False{}, u, fs}), El.Quan.fits(q, v), False{}, hf)
        %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) :
          Lg.Tot.with(funcs, Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
        Lg.tot.if.go(funcs, False{}, Mc.M.g(Mc.R.wok()), body, Mc.M.halt(2), sw, bud,
          Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
          0, hw0, Lg.tot.of_wp.go(funcs, False{}, Mc.M.halt(2), sw, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==})))))

def rt.let.when_q(+extra: List<&2, Cr.Cir.Func>, q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +k: Bool, +f: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +hH4: {Hp.H(x, Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Hp.V.Live(st),
    [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{A.AF{A.FK.let{}, q, k, f, b}, fs}, []) == True{} : Bool},
  +hrwok4: {Lg.Reg(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Mc.R.wok()) == Some{1} : Maybe<&2, U32>},
  +hrq4: {Lg.Reg(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hrh4: {Lg.Reg(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Mc.R.h()) == Some{Lg.St.reg(st, Mc.R.sp())} : Maybe<&2, U32>},
  +hrfoc4: {Lg.Reg(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Mc.R.focus()) == Some{Lg.St.reg(st, Mc.R.focus())} : Maybe<&2, U32>},
  +hrsp4: {Lg.Reg(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Mc.R.sp()) == Lg.Reg(st, Mc.R.sp()) : Maybe<&2, U32>},
  +em4: {Lg.St.cells(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1)) == Lg.St.cells(st) : Cr.Cir.Cells},
  +hcell4: {Lg.St.is_cell(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1), Lg.St.reg(st, Mc.R.sp())) == True{} : Bool},
  +hnx4: {Lg.St.next(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1)) == Lg.St.next(st) : U32},
  +hfi4: {Lg.St.first(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1)) == Lg.St.first(st) : U32},
  +hstat4: {Me.Stat(Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1)) == Me.Stat(st) : Nat}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([
    Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
    Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
      Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
      Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    Lg.St.set(rt.st3(st, 35, Mc.Img.quan(q)), Mc.R.wok(), 1),
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}},
      A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}))):
  match q:
    case Bk.Quan.Q0{}:
      +funcs = R.Funcs(extra)
      +s4 = Lg.St.set(rt.st3(st, 35, 0), Mc.R.wok(), 1)
      +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q0{}, k, f, b}, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +o = {A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}} : A.AO}
      +he_q = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 0, 2, hrq4, {==})
      tw = Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s4 : Cr.Cir.State}, Lg.No, 0, he_q,
        Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, s4, 0n, _ => z => {z == s4 : Cr.Cir.State}, Lg.No, {==}))
      rt.tot_bind(funcs, Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s4 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s4, esw) :
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(extra, x, st, v, Bk.Quan.Q0{}, k, f, b, fs, s4, iv, ef1, hH4, hrwok4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4)))
    case Bk.Quan.Q1{}:
      +funcs = R.Funcs(extra)
      +s4 = Lg.St.set(rt.st3(st, 35, 1), Mc.R.wok(), 1)
      +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q1{}, k, f, b}, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +o = {A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}} : A.AO}
      +he_q = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 1, 2, hrq4, {==})
      tw = Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s4 : Cr.Cir.State}, Lg.No, 0, he_q,
        Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, s4, 0n, _ => z => {z == s4 : Cr.Cir.State}, Lg.No, {==}))
      rt.tot_bind(funcs, Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s4 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s4, esw) :
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(extra, x, st, v, Bk.Quan.Q1{}, k, f, b, fs, s4, iv, ef1, hH4, hrwok4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4)))
    case Bk.Quan.Q2{}:
      +funcs = R.Funcs(extra)
      +L = Hp.V.Live(st)
      +fr = {A.AF{A.FK.let{}, Bk.Quan.Q2{}, k, f, b} : A.AF}
      +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +o = A.AM.need(El.Term.is_data(v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})
      +foc = Lg.St.reg(st, Mc.R.focus())
      +sp = Lg.St.reg(st, Mc.R.sp())
      +s4 = Lg.St.set(rt.st3(st, 35, 2), Mc.R.wok(), 1)
      +hfix4 = rt.h.fix(x, s4, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH4)
      +hrts4 = rt.h.rts(x, s4, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH4)
      +hcell_foc4 = rt.rts1.cell(x, s4, foc, 0n, v, hrts4)
      +et_foc4 = rt.rts1.tm(x, s4, foc, 0n, v, hrts4)
      +hchk_foc4 = Hp.view.chk(U32.to_nat(Lg.St.next(s4)), x, Lg.St.cells(s4), foc, 0n, v, et_foc4)
      +edata4 = rt.chk.data(x, Lg.St.cells(s4), foc, 0n, v, hchk_foc4)
      +he_fl = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()), s4),
        Some{Bool.to_u32(Hp.Fl(Lg.St.cells(s4), foc, Mc.F.data()))}, Some{Bool.to_u32(El.Term.is_data(v))},
        rt.eval.flag(Mc.M.g(Mc.R.focus()), Mc.F.data(), s4, foc, hrfoc4, hcell_foc4),
        Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, Hp.Fl(Lg.St.cells(s4), foc, Mc.F.data()), El.Term.is_data(v), edata4))
      +dv = Bool.to_u32(El.Term.is_data(v))
      +lt_wok4 = rt.reg_lt(x, s4, Mc.R.wok(), hfix4, {==})
      +s5 = Lg.St.set(s4, Mc.R.wok(), dv)
      +he_q = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 2, 2, hrq4, {==})
      tw = Lg.tot.if.go(funcs, False{}, Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s5 : Cr.Cir.State}, Lg.No, 1, he_q,
        Lg.tot.of_wp.go(funcs, False{}, Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), s4, 0n, _ => z => {z == s5 : Cr.Cir.State}, Lg.No,
          rt.wp.set.with(funcs, Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()), s4, 0n, _ => z => {z == s5 : Cr.Cir.State}, Lg.No,
            dv, he_fl, lt_wok4, {==})))
      +hH5 = Hp.h.set(x, s4, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.wok(), dv, hH4, {==})
      +hrwok5 = rt.reg.set_eq(s4, Mc.R.wok(), dv, lt_wok4)
      +hrh5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.h()), Lg.Reg(s4, Mc.R.h()), Some{sp}, rt.reg.set_ne(s4, Mc.R.wok(), dv, Mc.R.h(), lt_wok4, {==}), hrh4)
      +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s4, Mc.R.wok(), dv, Mc.R.focus(), lt_wok4, {==}), hrfoc4)
      +hrsp5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.sp()), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), rt.reg.set_ne(s4, Mc.R.wok(), dv, Mc.R.sp(), lt_wok4, {==}), hrsp4)
      +em5 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s5), Lg.St.cells(s4), Lg.St.cells(st), Lg.cells.set(s4, Mc.R.wok(), dv), em4)
      +hcell5 = Equal.trans(Bool, Lg.St.is_cell(s5, sp), Lg.St.is_cell(s4, sp), True{}, rt.is_cell.set(s4, Mc.R.wok(), dv, sp), hcell4)
      +hnx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st), Lg.next.set(s4, Mc.R.wok(), dv), hnx4)
      +hfi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), rt.first.set(s4, Mc.R.wok(), dv), hfi4)
      +hstat5 = Equal.trans(Nat, Me.Stat(s5), Me.Stat(s4), Me.Stat(st), rt.stat.set(s4, Mc.R.wok(), dv), hstat4)
      rt.tot_bind(funcs, Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s5 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s5, esw) :
            Lg.Tot.with(funcs, Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(extra, x, st, v, Bk.Quan.Q2{}, k, f, b, fs, s5, iv, ef1, hH5, hrwok5, hrh5, hrfoc5, hrsp5, em5, hcell5, hnx5, hfi5, hstat5)))

def Mv.mv.ret.let(extra, x, st, v, q, k, f, b, fs, iv):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 35, qv)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +ef1 = rt.fix.fi(x, st, hfix)
  +hn = rt.fix.nregs(x, st, hfix)
  +hq3 = rt.st3.reg_q(st, 35, qv, hn)
  +hrh3 = rt.st3.reg_h(st, 35, qv, hn)
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{foc, 0n, v}], fr, fs, hh)
  +hH3 = rt.st3.h(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], 35, qv, hh)
  +hfix3 = rt.h.fix(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH3)
  +lt_wok3 = rt.reg_lt(x, s3, Mc.R.wok(), hfix3, {==})
  +s4 = Lg.St.set(s3, Mc.R.wok(), 1)
  +hH4 = Hp.h.set(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.wok(), 1, hH3, {==})
  +hrwok4 = rt.reg.set_eq(s3, Mc.R.wok(), 1, lt_wok3)
  +hrq4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{qv}, rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.q(), lt_wok3, {==}), hq3)
  +hrh4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.h()), Lg.Reg(s3, Mc.R.h()), Some{sp}, rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.h(), lt_wok3, {==}), hrh3)
  +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
      rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.focus(), lt_wok3, {==}), rt.st3.reg(st, 35, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hrsp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.sp(), lt_wok3, {==}), rt.st3.reg(st, 35, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), Lg.St.cells(st), Lg.cells.set(s3, Mc.R.wok(), 1), rt.st3.cells(st, 35, qv))
  +hcell4 = Equal.trans(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(s3, sp), True{},
    rt.is_cell.set(s3, Mc.R.wok(), 1, sp),
    Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, 35, qv, sp), hcell))
  +hnx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.wok(), 1), rt.st3.next(st, 35, qv))
  +hfi4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.wok(), 1), rt.st3.first(st, 35, qv))
  +hstat4 = Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), rt.stat.set(s3, Mc.R.wok(), 1), rt.st3.stat(st, 35, qv))
  tlet = rt.tot_set(funcs, Mc.R.wok(), Mc.M.c(1),
    Mc.M.do([
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
      Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
        Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, {==}, lt_wok3,
    rt.let.when_q(extra, q, x, st, v, k, f, b, fs, iv, ef1, hH4, hrwok4, hrq4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4))
  rt.enter_noij(funcs, x, st, v, A.FK.let{}, q, k, f, b, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv, {==}, tlet)

# Mv.mv.ret.tupa helpers: U32 / Word arithmetic & header decoding
# ---------------------------------------------------------------

def rt.bool.or_assoc(+a: Bool, +b: Bool, +c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def rt.word.or_assoc(+n: Nat, +a: Word(n), +b: Word(n), +c: Word(n)) ->
  {Word.or(n, Word.or(n, a, b), c) == Word.or(n, a, Word.or(n, b, c)) : Word(n)}:
  match n:
    case 0n:
      match a b c:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{+ab, +at} WCon{+bb, +bt} WCon{+cb, +ct}:
          +hb = rt.bool.or_assoc(ab, bb, cb)
          +ht = rt.word.or_assoc(p, at, bt, ct)
          Equal.trans(Word(1n+p),
            WCon{Bool.or(Bool.or(ab, bb), cb), Word.or(p, Word.or(p, at, bt), ct)},
            WCon{Bool.or(ab, Bool.or(bb, cb)), Word.or(p, Word.or(p, at, bt), ct)},
            WCon{Bool.or(ab, Bool.or(bb, cb)), Word.or(p, at, Word.or(p, bt, ct))},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.or(p, Word.or(p, at, bt), ct)}, Bool.or(Bool.or(ab, bb), cb), Bool.or(ab, Bool.or(bb, cb)), hb),
            Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.or(ab, Bool.or(bb, cb)), z}, Word.or(p, Word.or(p, at, bt), ct), Word.or(p, at, Word.or(p, bt, ct)), ht))

def rt.u32.or_assoc(+a: U32, +b: U32, +c: U32) ->
  {U32.or(U32.or(a, b), c) == U32.or(a, U32.or(b, c)) : U32}:
  match a b c:
    case U32{+aw} U32{+bw} U32{+cw}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.or(32n, Word.or(32n, aw, bw), cw), Word.or(32n, aw, Word.or(32n, bw, cw)),
        rt.word.or_assoc(32n, aw, bw, cw))

def rt.word.and_zero_r(+n: Nat, +a: Word(n)) -> {Word.and(n, a, K.word.zero(n)) == K.word.zero(n) : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.and(p, at, K.word.zero(p)), K.word.zero(p), rt.word.and_zero_r(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.and(p, at, K.word.zero(p)), K.word.zero(p), rt.word.and_zero_r(p, at))

def rt.bool.and_f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.bool.and_t(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.u32.and_512_bit(b: Bool, +r: Word(22n)) ->
  {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b, K.word.zero(22n)}}}}}}}}}}} ==
    Bool.pick(U32, U32.is_ne(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b, K.word.zero(22n)}}}}}}}}}}}, 0), 512, 0) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u32.and_512_go(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +b6: Bool, +b7: Bool, +b8: Bool, +b9: Bool, +r: Word(22n)) ->
  {U32.and(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, r}}}}}}}}}}}, 512) ==
    U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}:
  +e0 = rt.bool.and_f(b0)
  +e1 = rt.bool.and_f(b1)
  +e2 = rt.bool.and_f(b2)
  +e3 = rt.bool.and_f(b3)
  +e4 = rt.bool.and_f(b4)
  +e5 = rt.bool.and_f(b5)
  +e6 = rt.bool.and_f(b6)
  +e7 = rt.bool.and_f(b7)
  +e8 = rt.bool.and_f(b8)
  +e9 = rt.bool.and_t(b9)
  +er = rt.word.and_zero_r(22n, r)
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, e0) : {U32{WCon{_, WCon{Bool.and(b1, False{}), WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, e1) : {U32{WCon{False{}, WCon{_, WCon{Bool.and(b2, False{}), WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b2, False{}), False{}, e2) : {U32{WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b3, False{}), WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b3, False{}), False{}, e3) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b4, False{}), WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b4, False{}), False{}, e4) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b5, False{}), WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b5, False{}), False{}, e5) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b6, False{}), WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b6, False{}), False{}, e6) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b7, False{}), WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b7, False{}), False{}, e7) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b8, False{}), WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b8, False{}), False{}, e8) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(b9, True{}), Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Bool, Bool.and(b9, True{}), b9, e9) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, Word.and(22n, r, K.word.zero(22n))}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  %Equal.sym(Word(22n), Word.and(22n, r, K.word.zero(22n)), K.word.zero(22n), er) : {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, _}}}}}}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
  {==}

def rt.u32.and_512(a: U32) -> {U32.and(a, 512) == Bool.pick(U32, U32.is_ne(U32.and(a, 512), 0), 512, 0) : U32}:
  match a:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, +r}}}}}}}}}}}:
      +u = {U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, r}}}}}}}}}}} : U32}
      +v = {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{b9, K.word.zero(22n)}}}}}}}}}}} : U32}
      +e = rt.u32.and_512_go(b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, r)
      Equal.trans(U32, U32.and(u, 512), v, Bool.pick(U32, U32.is_ne(U32.and(u, 512), 0), 512, 0), e,
        Equal.trans(U32, v, Bool.pick(U32, U32.is_ne(v, 0), 512, 0), Bool.pick(U32, U32.is_ne(U32.and(u, 512), 0), 512, 0),
          rt.u32.and_512_bit(b9, r),
          Equal.cong(U32, U32, z => Bool.pick(U32, U32.is_ne(z, 0), 512, 0), v, U32.and(u, 512), Equal.sym(U32, U32.and(u, 512), v, e))))

def rt.bool.and_comm(+a: Bool, +b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def rt.word.and_comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          +hb = rt.bool.and_comm(ab, bb)
          +ht = rt.word.and_comm(p, at, bt)
          Equal.trans(Word(1n+p), WCon{Bool.and(ab, bb), Word.and(p, at, bt)}, WCon{Bool.and(bb, ab), Word.and(p, at, bt)}, WCon{Bool.and(bb, ab), Word.and(p, bt, at)},
            Equal.cong(Bool, Word(1n+p), z => WCon{z, Word.and(p, at, bt)}, Bool.and(ab, bb), Bool.and(bb, ab), hb),
            Equal.cong(Word(p), Word(1n+p), z => WCon{Bool.and(bb, ab), z}, Word.and(p, at, bt), Word.and(p, bt, at), ht))

def rt.u32.and_comm(+a: U32, +b: U32) -> {U32.and(a, b) == U32.and(b, a) : U32}:
  match a b:
    case U32{+aw} U32{+bw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, aw, bw), Word.and(32n, bw, aw), rt.word.and_comm(32n, aw, bw))

def rt.u32.data_of_bits(q: Bk.Quan, da: Bool, dv: Bool) ->
  {U32.and(Bool.pick(U32, dv, 512, 0), U32.or(Bool.pick(U32, da, 512, 0), U32.and(U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(q), 0))), 512))) ==
    Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), da), dv), 512, 0) : U32}:
  match q da dv:
    case Bk.Quan.Q0{} True{} True{}: {==}
    case Bk.Quan.Q0{} True{} False{}: {==}
    case Bk.Quan.Q0{} False{} True{}: {==}
    case Bk.Quan.Q0{} False{} False{}: {==}
    case Bk.Quan.Q1{} True{} True{}: {==}
    case Bk.Quan.Q1{} True{} False{}: {==}
    case Bk.Quan.Q1{} False{} True{}: {==}
    case Bk.Quan.Q1{} False{} False{}: {==}
    case Bk.Quan.Q2{} True{} True{}: {==}
    case Bk.Quan.Q2{} True{} False{}: {==}
    case Bk.Quan.Q2{} False{} True{}: {==}
    case Bk.Quan.Q2{} False{} False{}: {==}

def rt.u32.data_of_eq(+ha: U32, +hv: U32, +q: Bk.Quan) ->
  {U32.and(U32.and(hv, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(q), 0))))), 512) ==
    Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), U32.is_ne(U32.and(ha, 512), 0)), U32.is_ne(U32.and(hv, 512), 0)), 512, 0) : U32}:
  +zq = U32.sub(0, Bool.to_u32(U32.is_eq(Mc.Img.quan(q), 0)))
  +e1 = Equal.trans(U32,
    U32.and(U32.and(hv, U32.or(ha, zq)), 512),
    U32.and(hv, U32.and(U32.or(ha, zq), 512)),
    U32.and(U32.and(hv, 512), U32.and(U32.or(ha, zq), 512)),
    Hs.mask.and_and(hv, U32.or(ha, zq), 512),
    Equal.trans(U32,
      U32.and(hv, U32.and(U32.or(ha, zq), 512)),
      U32.and(hv, U32.and(512, U32.and(U32.or(ha, zq), 512))),
      U32.and(U32.and(hv, 512), U32.and(U32.or(ha, zq), 512)),
      Equal.cong(U32, U32, z => U32.and(hv, z), U32.and(U32.or(ha, zq), 512), U32.and(512, U32.and(U32.or(ha, zq), 512)),
        Equal.trans(U32, U32.and(U32.or(ha, zq), 512), U32.and(U32.or(ha, zq), U32.and(512, 512)), U32.and(512, U32.and(U32.or(ha, zq), 512)),
          {==},
          Equal.trans(U32, U32.and(U32.or(ha, zq), U32.and(512, 512)), U32.and(U32.and(U32.or(ha, zq), 512), 512), U32.and(512, U32.and(U32.or(ha, zq), 512)),
            Equal.sym(U32, U32.and(U32.and(U32.or(ha, zq), 512), 512), U32.and(U32.or(ha, zq), U32.and(512, 512)), Hs.mask.and_and(U32.or(ha, zq), 512, 512)),
            rt.u32.and_comm(U32.and(U32.or(ha, zq), 512), 512)))),
      Equal.sym(U32, U32.and(U32.and(hv, 512), U32.and(U32.or(ha, zq), 512)), U32.and(hv, U32.and(512, U32.and(U32.or(ha, zq), 512))),
        Hs.mask.and_and(hv, 512, U32.and(U32.or(ha, zq), 512)))))
  +e2 = Equal.trans(U32,
    U32.and(U32.and(hv, 512), U32.and(U32.or(ha, zq), 512)),
    U32.and(U32.and(hv, 512), U32.or(U32.and(ha, 512), U32.and(zq, 512))),
    U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), U32.and(zq, 512))),
    Equal.cong(U32, U32, z => U32.and(U32.and(hv, 512), z), U32.and(U32.or(ha, zq), 512), U32.or(U32.and(ha, 512), U32.and(zq, 512)), Hs.mask.and_or(ha, zq, 512)),
    Equal.trans(U32,
      U32.and(U32.and(hv, 512), U32.or(U32.and(ha, 512), U32.and(zq, 512))),
      U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(U32.and(ha, 512), U32.and(zq, 512))),
      U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), U32.and(zq, 512))),
      Equal.cong(U32, U32, z => U32.and(z, U32.or(U32.and(ha, 512), U32.and(zq, 512))), U32.and(hv, 512), Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), rt.u32.and_512(hv)),
      Equal.cong(U32, U32, z => U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(z, U32.and(zq, 512))), U32.and(ha, 512), Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), rt.u32.and_512(ha))))
  Equal.trans(U32, U32.and(U32.and(hv, U32.or(ha, zq)), 512),
    U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), U32.and(zq, 512))),
    Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), U32.is_ne(U32.and(ha, 512), 0)), U32.is_ne(U32.and(hv, 512), 0)), 512, 0),
    Equal.trans(U32, U32.and(U32.and(hv, U32.or(ha, zq)), 512), U32.and(U32.and(hv, 512), U32.and(U32.or(ha, zq), 512)),
      U32.and(Bool.pick(U32, U32.is_ne(U32.and(hv, 512), 0), 512, 0), U32.or(Bool.pick(U32, U32.is_ne(U32.and(ha, 512), 0), 512, 0), U32.and(zq, 512))), e1, e2),
    rt.u32.data_of_bits(q, U32.is_ne(U32.and(ha, 512), 0), U32.is_ne(U32.and(hv, 512), 0)))

def rt.u32.pick_max_go(c: Cmp, +a: U32, +b: U32, +ec: {U32.cmp(a, b) == c : Cmp}) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(Cmp.is_gt(c)))), U32.and(b, U32.sub(Bool.to_u32(Cmp.is_gt(c)), 1))) ==
    Bool.pick(U32, Cmp.is_lt(c), b, a) : U32}:
  match c:
    case GT{}:
      Equal.trans(U32, U32.or(U32.and(a, 4294967295), U32.and(b, 0)), U32.or(a, 0), a,
        Equal.trans(U32, U32.or(U32.and(a, 4294967295), U32.and(b, 0)), U32.or(a, U32.and(b, 0)), U32.or(a, 0),
          Equal.cong(U32, U32, z => U32.or(z, U32.and(b, 0)), U32.and(a, 4294967295), a, HsP.mask.and_all(a)),
          Equal.cong(U32, U32, z => U32.or(a, z), U32.and(b, 0), 0, Hs.mask.and_zero(b))),
        Hs.mask.or_zero(a))
    case LT{}:
      Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), U32.or(0, b), b,
        Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), U32.or(0, U32.and(b, 4294967295)), U32.or(0, b),
          Equal.cong(U32, U32, z => U32.or(z, U32.and(b, 4294967295)), U32.and(a, 0), 0, Hs.mask.and_zero(a)),
          Equal.cong(U32, U32, z => U32.or(0, z), U32.and(b, 4294967295), b, HsP.mask.and_all(b))),
        Hs.mask.zero_or(b))
    case EQ{}:
      +eb = Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), U32.or(0, b), b,
        Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), U32.or(0, U32.and(b, 4294967295)), U32.or(0, b),
          Equal.cong(U32, U32, z => U32.or(z, U32.and(b, 4294967295)), U32.and(a, 0), 0, Hs.mask.and_zero(a)),
          Equal.cong(U32, U32, z => U32.or(0, z), U32.and(b, 4294967295), b, HsP.mask.and_all(b))),
        Hs.mask.zero_or(b))
      +eab = SB.U32.eq(a, b, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(a, b), EQ{}, ec))
      Equal.trans(U32, U32.or(U32.and(a, 0), U32.and(b, 4294967295)), b, a, eb, Equal.sym(U32, a, b, eab))

def rt.u32.max_unfold(a: U32, b: U32) -> {U32.max(a, b) == Bool.pick(U32, U32.is_lt(a, b), b, a) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def rt.u32.pick_max(+a: U32, +b: U32) ->
  {U32.or(U32.and(a, U32.sub(0, Bool.to_u32(U32.is_gt(a, b)))), U32.and(b, U32.sub(Bool.to_u32(U32.is_gt(a, b)), 1))) ==
    U32.max(a, b) : U32}:
  Equal.trans(U32,
    U32.or(U32.and(a, U32.sub(0, Bool.to_u32(U32.is_gt(a, b)))), U32.and(b, U32.sub(Bool.to_u32(U32.is_gt(a, b)), 1))),
    Bool.pick(U32, U32.is_lt(a, b), b, a), U32.max(a, b),
    rt.u32.pick_max_go(U32.cmp(a, b), a, b, {==}),
    Equal.sym(U32, U32.max(a, b), Bool.pick(U32, U32.is_lt(a, b), b, a), rt.u32.max_unfold(a, b)))

def rt.u32.max_lt(+a: U32, +b: U32, +c: U32, +ha: {U32.is_lt(a, c) == True{} : Bool},
  +hb: {U32.is_lt(b, c) == True{} : Bool}) -> {U32.is_lt(U32.max(a, b), c) == True{} : Bool}:
  %Equal.sym(U32, U32.max(a, b), Bool.pick(U32, U32.is_lt(a, b), b, a), rt.u32.max_unfold(a, b)) : {U32.is_lt(_, c) == True{} : Bool}
  K.bool.case(U32.is_lt(a, b), {U32.is_lt(Bool.pick(U32, U32.is_lt(a, b), b, a), c) == True{} : Bool},
    ht => (%Equal.sym(Bool, U32.is_lt(a, b), True{}, ht) : {U32.is_lt(Bool.pick(U32, _, b, a), c) == True{} : Bool}; hb),
    hf => (%Equal.sym(Bool, U32.is_lt(a, b), False{}, hf) : {U32.is_lt(Bool.pick(U32, _, b, a), c) == True{} : Bool}; ha))

def rt.u32.max_zero_r(+a: U32) -> {U32.max(a, 0) == a : U32}:
  %Equal.sym(U32, U32.max(a, 0), Bool.pick(U32, U32.is_lt(a, 0), 0, a), rt.u32.max_unfold(a, 0)) : {_ == a : U32}
  %Equal.sym(Bool, U32.is_lt(a, 0), False{}, rt.u32.not_lt_zero(a)) : {Bool.pick(U32, _, 0, a) == a : U32}
  {==}

def rt.word.sub_zero(+n: Nat, +a: Word(n)) -> {Word.adc(n, a, K.word.zero(n), True{}, True{}) == a : Word(n)}:
  match n:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+p:
      match a:
        case WCon{False{}, +at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, K.word.zero(p), True{}, True{}), at, rt.word.sub_zero(p, at))
        case WCon{True{}, +at}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, K.word.zero(p), True{}, True{}), at, rt.word.sub_zero(p, at))

def rt.u32.sub_zero(+a: U32) -> {U32.sub(a, 0) == a : U32}:
  match a:
    case U32{+aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, aw, K.word.zero(32n), True{}, True{}), aw, rt.word.sub_zero(32n, aw))

def rt.u32.img_down_0_go(c: Cmp, +fv: U32, +ec: {U32.cmp(fv, 0) == c : Cmp}) ->
  {Bool.pick(U32, Cmp.is_gt(c), U32.sub(fv, 0), 0) == fv : U32}:
  match c:
    case GT{}:
      rt.u32.sub_zero(fv)
    case EQ{}:
      Equal.sym(U32, fv, 0, SB.U32.eq(fv, 0, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), U32.cmp(fv, 0), EQ{}, ec)))
    case LT{}:
      K.bool.tf({0 == fv : U32},
        Equal.trans(Bool, True{}, Cmp.is_lt(U32.cmp(fv, 0)), False{},
          Equal.sym(Bool, Cmp.is_lt(U32.cmp(fv, 0)), True{}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U32.cmp(fv, 0), LT{}, ec)),
          rt.u32.not_lt_zero(fv)))

def rt.u32.img_down_0(+fv: U32) -> {Mc.Img.down(fv, 0) == fv : U32}:
  K.bool.case(U32.is_eq(fv, 524287), {Mc.Img.down(fv, 0) == fv : U32},
    ht => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), True{}, ht) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      Equal.sym(U32, fv, 524287, SB.U32.eq(fv, 524287, ht))),
    hf => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), False{}, hf) : {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      rt.u32.img_down_0_go(U32.cmp(fv, 0), fv, {==})))

def rt.word.top1(n: Nat) -> Word(1n+n):
  match n:
    case 0n:
      WCon{True{}, WNil{}}
    case 1n+p:
      WCon{False{}, rt.word.top1(p)}

def rt.word.cmp_pad_top1(+n: Nat, +w: Word(n)) -> {Word.cmp(1n+n, Word.shr.pad(n, w), rt.word.top1(n)) == LT{} : Cmp}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{+b, +t}:
          %Equal.sym(Cmp, Word.cmp(1n+p, Word.shr.pad(p, t), rt.word.top1(p)), LT{}, rt.word.cmp_pad_top1(p, t)) :
            {Word.cmp.fin(b, False{}, _) == LT{} : Cmp}
          {==}

def rt.word.cmp_pad_eq.step(+p: Nat, ab: Bool, bb: Bool, +at: Word(p), +bt: Word(p), c: Cmp,
  +ec: {Word.cmp(p, at, bt) == c : Cmp}, +h: {Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)) == EQ{} : Cmp},
  rec: {Word.cmp(p, at, bt) == EQ{} : Cmp} -> {Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt)) == EQ{} : Cmp}) ->
  {Word.cmp.fin(ab, bb, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt))) == EQ{} : Cmp}:
  match c:
    case EQ{}:
      +hb = {(%ec : {Word.cmp.fin(ab, bb, _) == EQ{} : Cmp}; h) : {Bool.cmp(ab, bb) == EQ{} : Cmp}}
      %Equal.sym(Cmp, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt)), EQ{}, rec(ec)) :
        {Word.cmp.fin(ab, bb, _) == EQ{} : Cmp}
      hb
    case LT{}:
      +ha = {(%ec : {Word.cmp.fin(ab, bb, _) == EQ{} : Cmp}; h) : {LT{} == EQ{} : Cmp}}
      K.bool.ff({Word.cmp.fin(ab, bb, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt))) == EQ{} : Cmp},
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), LT{}, EQ{}, ha))
    case GT{}:
      +ha = {(%ec : {Word.cmp.fin(ab, bb, _) == EQ{} : Cmp}; h) : {GT{} == EQ{} : Cmp}}
      K.bool.ff({Word.cmp.fin(ab, bb, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt))) == EQ{} : Cmp},
        Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), GT{}, EQ{}, ha))

def rt.word.cmp_pad_eq(+n: Nat, +a: Word(n), +b: Word(n), +h: {Word.cmp(n, a, b) == EQ{} : Cmp}) ->
  {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == EQ{} : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          rt.word.cmp_pad_eq.step(p, ab, bb, at, bt, Word.cmp(p, at, bt), {==}, h, e => rt.word.cmp_pad_eq(p, at, bt, e))

def rt.word.cmp_pad_lt.step(+p: Nat, ab: Bool, bb: Bool, +at: Word(p), +bt: Word(p), c: Cmp,
  +ec: {Word.cmp(p, at, bt) == c : Cmp}, +h: {Word.cmp.fin(ab, bb, Word.cmp(p, at, bt)) == LT{} : Cmp},
  rec: {Word.cmp(p, at, bt) == LT{} : Cmp} -> {Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt)) == LT{} : Cmp}) ->
  {Word.cmp.fin(ab, bb, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt))) == LT{} : Cmp}:
  match c:
    case LT{}:
      %Equal.sym(Cmp, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt)), LT{}, rec(ec)) :
        {Word.cmp.fin(ab, bb, _) == LT{} : Cmp}
      {==}
    case EQ{}:
      +hb = {(%ec : {Word.cmp.fin(ab, bb, _) == LT{} : Cmp}; h) : {Bool.cmp(ab, bb) == LT{} : Cmp}}
      %Equal.sym(Cmp, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt)), EQ{}, rt.word.cmp_pad_eq(p, at, bt, ec)) :
        {Word.cmp.fin(ab, bb, _) == LT{} : Cmp}
      hb
    case GT{}:
      +ha = {(%ec : {Word.cmp.fin(ab, bb, _) == LT{} : Cmp}; h) : {GT{} == LT{} : Cmp}}
      K.bool.ff({Word.cmp.fin(ab, bb, Word.cmp(1n+p, Word.shr.pad(p, at), Word.shr.pad(p, bt))) == LT{} : Cmp},
        Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, ha))

def rt.word.cmp_pad_lt(+n: Nat, +a: Word(n), +b: Word(n), +h: {Word.cmp(n, a, b) == LT{} : Cmp}) ->
  {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == LT{} : Cmp}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          %h : {Word.cmp(1n, Word.shr.pad(0n, WNil{}), Word.shr.pad(0n, WNil{})) == _ : Cmp}
          {==}
    case 1n+p:
      match a b:
        case WCon{+ab, +at} WCon{+bb, +bt}:
          rt.word.cmp_pad_lt.step(p, ab, bb, at, bt, Word.cmp(p, at, bt), {==}, h, e => rt.word.cmp_pad_lt(p, at, bt, e))

def rt.word.cmp_tail_even(ab: Bool, c: Cmp, +h: {Word.cmp.fin(ab, False{}, c) == LT{} : Cmp}) -> {c == LT{} : Cmp}:
  match ab c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      h
    case True{} EQ{}:
      K.bool.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, h))
    case _ GT{}:
      K.bool.ff({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), GT{}, LT{}, h))

def rt.u32.bit0(u: U32) -> Bool:
  match u:
    case U32{WCon{+b, +r}}:
      b

def rt.u32.shr_lt_even(+a: U32, +b: U32, +he: {U32.and(b, 1) == 0 : U32},
  +h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.cmp(U32.shr(a), U32.shr(b)) == LT{} : Cmp}:
  match a b:
    case U32{WCon{+ab, +at}} U32{WCon{+bb, +bt}}:
      match bb:
        case False{}:
          rt.word.cmp_pad_lt(31n, at, bt, rt.word.cmp_tail_even(ab, Word.cmp(31n, at, bt), h))
        case True{}:
          K.bool.tf({Word.cmp(32n, Word.shr.pad(31n, at), Word.shr.pad(31n, bt)) == LT{} : Cmp},
            Equal.cong(U32, Bool, z => rt.u32.bit0(z), U32.and(U32{WCon{True{}, bt}}, 1), 0, he))

def rt.u32.shr1_lt(+a: U32) -> {U32.cmp(U32.shr(a), 2147483648) == LT{} : Cmp}:
  match a:
    case U32{WCon{_, +t}}:
      rt.word.cmp_pad_top1(31n, t)

def rt.u32.shrn13_lt(+a: U32) -> {U32.is_lt(U32.shrn(a, 13n), 524288) == True{} : Bool}:
  +h1  = rt.u32.shr1_lt(a)
  +h2  = rt.u32.shr_lt_even(U32.shrn(a, 1n), 2147483648, {==}, h1)
  +h3  = rt.u32.shr_lt_even(U32.shrn(a, 2n), 1073741824, {==}, h2)
  +h4  = rt.u32.shr_lt_even(U32.shrn(a, 3n), 536870912, {==}, h3)
  +h5  = rt.u32.shr_lt_even(U32.shrn(a, 4n), 268435456, {==}, h4)
  +h6  = rt.u32.shr_lt_even(U32.shrn(a, 5n), 134217728, {==}, h5)
  +h7  = rt.u32.shr_lt_even(U32.shrn(a, 6n), 67108864, {==}, h6)
  +h8  = rt.u32.shr_lt_even(U32.shrn(a, 7n), 33554432, {==}, h7)
  +h9  = rt.u32.shr_lt_even(U32.shrn(a, 8n), 16777216, {==}, h8)
  +h10 = rt.u32.shr_lt_even(U32.shrn(a, 9n), 8388608, {==}, h9)
  +h11 = rt.u32.shr_lt_even(U32.shrn(a, 10n), 4194304, {==}, h10)
  +h12 = rt.u32.shr_lt_even(U32.shrn(a, 11n), 2097152, {==}, h11)
  +h13 = rt.u32.shr_lt_even(U32.shrn(a, 12n), 1048576, {==}, h12)
  Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), U32.cmp(U32.shrn(a, 13n), 524288), LT{}, h13)

def rt.word.ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, rt.word.ones(p)}

def rt.word.to_nat_inc(+n: Nat, +w: Word(n), hne: {Word.cmp(n, w, rt.word.ones(n)) == EQ{} : Cmp} -> Empty) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          Empty.absurd({0n == 1n : Nat}, hne({==}))
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          {==}
        case WCon{True{}, +t}:
          +ht = rt.word.to_nat_inc(p, t, et => hne(Equal.cong(Cmp, Cmp, z => Word.cmp.fin(True{}, True{}, z), Word.cmp(p, t, rt.word.ones(p)), EQ{}, et)))
          Equal.cong(Nat, Nat, z => Nat.double(z), Word.to_nat(p, Word.inc(p, t)), 1n+Word.to_nat(p, t), ht)

def rt.u32.to_nat_inc(+a: U32, +hl: {U32.is_le(a, 214748364) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      rt.word.to_nat_inc(32n, w, e => (
        +eq = SB.U32.eq(U32{w}, 4294967295, Equal.cong(Cmp, Bool, z => Cmp.is_eq(z), Word.cmp(32n, w, rt.word.ones(32n)), EQ{}, e))
        +hf = {(%eq : {U32.is_le(_, 214748364) == True{} : Bool}; hl) : {False{} == True{} : Bool}}
        K.bool.ff(Empty, hf)))

# DAG fuel-shrink lemma (for free != 0 in M.make)
# -----------------------------------------------

def rt.some_inj(-A: Data, -a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, b), Some{a}, Some{b}, e)

def rt.v_tm_keep_some(+zero: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(zero, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match zero r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        ht => (%ht : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e),
        hf => Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>},
          (%{(%hf : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {None{} == Some{t} : Maybe<&2, Bk.Term>}} : K.maybe.T(Bk.Term, _); Unit{})))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_mk1_some(-k: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mk1(k, r) == Some{t} : Maybe<&2, Bk.Term>}) -> &a:Bk.Term -> ({r == Some{a} : Maybe<&2, Bk.Term>} & {t == k(a) : Bk.Term}):
  match r:
    case Some{+a}:
      Tuple{a, Tuple{{==}, Equal.sym(Bk.Term, k(a), t, rt.some_inj(Bk.Term, k(a), t, e))}}
    case None{}:
      Empty.absurd(&a:Bk.Term -> ({None{} == Some{a} : Maybe<&2, Bk.Term>} & {t == k(a) : Bk.Term}), (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_mk2_some(-k: Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mk2(k, r, s) == Some{t} : Maybe<&2, Bk.Term>}) ->
  &a:Bk.Term -> &b:Bk.Term -> ({r == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & {t == k(a, b) : Bk.Term})):
  match r s:
    case Some{+a} Some{+b}:
      Tuple{a, Tuple{b, Tuple{{==}, Tuple{{==}, Equal.sym(Bk.Term, k(a, b), t, rt.some_inj(Bk.Term, k(a, b), t, e))}}}}
    case None{} _:
      Empty.absurd(&a:Bk.Term -> &b:Bk.Term -> ({None{} == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & {t == k(a, b) : Bk.Term})), (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{a} None{}:
      Empty.absurd(&a0:Bk.Term -> &b:Bk.Term -> ({Some{a} == Some{a0} : Maybe<&2, Bk.Term>} & ({None{} == Some{b} : Maybe<&2, Bk.Term>} & {t == k(a0, b) : Bk.Term})), (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_mk3_some(-k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, w: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mk3(k, r, s, w) == Some{t} : Maybe<&2, Bk.Term>}) ->
  &a:Bk.Term -> &b:Bk.Term -> &c:Bk.Term -> ({r == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & ({w == Some{c} : Maybe<&2, Bk.Term>} & {t == k(a, b, c) : Bk.Term}))):
  match r s w:
    case Some{+a} Some{+b} Some{+c}:
      Tuple{a, Tuple{b, Tuple{c, Tuple{{==}, Tuple{{==}, Tuple{{==}, Equal.sym(Bk.Term, k(a, b, c), t, rt.some_inj(Bk.Term, k(a, b, c), t, e))}}}}}}
    case None{} _ _:
      Empty.absurd(&a:Bk.Term -> &b:Bk.Term -> &c:Bk.Term -> ({None{} == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & ({w == Some{c} : Maybe<&2, Bk.Term>} & {t == k(a, b, c) : Bk.Term}))), (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{a} None{} _:
      Empty.absurd(&a0:Bk.Term -> &b:Bk.Term -> &c:Bk.Term -> ({Some{a} == Some{a0} : Maybe<&2, Bk.Term>} & ({None{} == Some{b} : Maybe<&2, Bk.Term>} & ({w == Some{c} : Maybe<&2, Bk.Term>} & {t == k(a0, b, c) : Bk.Term}))), (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{a} Some{b} None{}:
      Empty.absurd(&a0:Bk.Term -> &b0:Bk.Term -> &c:Bk.Term -> ({Some{a} == Some{a0} : Maybe<&2, Bk.Term>} & ({Some{b} == Some{b0} : Maybe<&2, Bk.Term>} & ({None{} == Some{c} : Maybe<&2, Bk.Term>} & {t == k(a0, b0, c) : Bk.Term}))), (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_lab_size_some(r: Maybe<&2, List<&2, Word(8n)>>, +t: Bk.Term, +e: {Hp.V.lab(r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t) == 1n : Nat}:
  match r:
    case Some{+k}:
      Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t, Bk.Term.Lab{k}, Equal.sym(Bk.Term, Bk.Term.Lab{k}, t, rt.some_inj(Bk.Term, Bk.Term.Lab{k}, t, e)))
    case None{}:
      Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_ref_some(ins: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {Hp.V.ref(ins, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t) == 1n : Nat}:
  match ins r:
    case True{} Some{Bk.Term.Ref{+k}}:
      Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t, Bk.Term.Ref{k}, Equal.sym(Bk.Term, Bk.Term.Ref{k}, t, rt.some_inj(Bk.Term, Bk.Term.Ref{k}, t, e)))
    case False{} _:
      Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} None{}:
      Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Var{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Ann{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Let{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Typ{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Min{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.All{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Lam{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.App{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Sig{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Tup{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Prj{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Enu{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Lab{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Mat{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Efq{}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Eql{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Rfl{}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Rwt{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_enu_some(ins: Bool, r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {Hp.V.enu(ins, r) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t) == 1n : Nat}:
  match ins r:
    case True{} Some{Bk.Term.Enu{+ks}}:
      Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t, Bk.Term.Enu{ks}, Equal.sym(Bk.Term, Bk.Term.Enu{ks}, t, rt.some_inj(Bk.Term, Bk.Term.Enu{ks}, t, e)))
    case False{} _:
      Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} None{}:
      Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Var{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Ref{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Ann{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Let{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Typ{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Min{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.All{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Lam{_, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.App{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Sig{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Tup{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Prj{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Lab{_}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Mat{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Efq{}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Eql{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Rfl{}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case True{} Some{Bk.Term.Rwt{_, _, _}}: Empty.absurd({Pg.Term.size(t) == 1n : Nat}, (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_mat_some(n: Maybe<&2, List<&2, Word(8n)>>, r: Maybe<&2, Bk.Term>, s: Maybe<&2, Bk.Term>, +t: Bk.Term,
  +e: {Hp.V.mat(n, r, s) == Some{t} : Maybe<&2, Bk.Term>}) ->
  &a:Bk.Term -> &b:Bk.Term -> ({r == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat})):
  match n r s:
    case Some{+k} Some{+a} Some{+b}:
      Tuple{a, Tuple{b, Tuple{{==}, Tuple{{==}, Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t, Bk.Term.Mat{k, a, b}, Equal.sym(Bk.Term, Bk.Term.Mat{k, a, b}, t, rt.some_inj(Bk.Term, Bk.Term.Mat{k, a, b}, t, e)))}}}}
    case None{} _ _:
      Empty.absurd(&a:Bk.Term -> &b:Bk.Term -> ({r == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat})), (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{_} None{} _:
      Empty.absurd(&a:Bk.Term -> &b:Bk.Term -> ({None{} == Some{a} : Maybe<&2, Bk.Term>} & ({s == Some{b} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t) == 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)) : Nat})), (%e : K.maybe.T(Bk.Term, _); Unit{}))
    case Some{_} Some{a} None{}:
      Empty.absurd(&a0:Bk.Term -> &b:Bk.Term -> ({Some{a} == Some{a0} : Maybe<&2, Bk.Term>} & ({None{} == Some{b} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t) == 1n+Nat.add(Pg.Term.size(a0), Pg.Term.size(b)) : Nat})), (%e : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_tm_eq_size_mk1_k(-k: Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(k(a1)) == Pg.Term.size(k(a2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32,
  +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  rec: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, d1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, d2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  p1: &a1:Bk.Term -> ({Hp.V.tm(f1, x, m, c2, d1) == Some{a1} : Maybe<&2, Bk.Term>} & {t1 == k(a1) : Bk.Term}),
  p2: &a2:Bk.Term -> ({Hp.V.tm(f2, x, m, c2, d2) == Some{a2} : Maybe<&2, Bk.Term>} & {t2 == k(a2) : Bk.Term})) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match p1 p2:
    case Tuple{+a1, Tuple{+ea1, +et1}} Tuple{+a2, Tuple{+ea2, +et2}}:
      +sa = rec(a1, a2, ea1, ea2)
      %Equal.sym(Bk.Term, t1, k(a1), et1) : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
      %Equal.sym(Bk.Term, t2, k(a2), et2) : {Pg.Term.size(k(a1)) == Pg.Term.size(_) : Nat}
      kc(a1, a2, sa)

def rt.v_tm_eq_size_mk1(-k: Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(k(a1)) == Pg.Term.size(k(a2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32,
  +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.mk1(k, Hp.V.tm(f1, x, m, c2, d1)) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.mk1(k, Hp.V.tm(f2, x, m, c2, d2)) == Some{t2} : Maybe<&2, Bk.Term>},
  rec: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, d1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, d2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  rt.v_tm_eq_size_mk1_k(k, kc, f1, f2, x, m, c2, d1, d2, t1, t2, rec,
    rt.v_mk1_some(k, Hp.V.tm(f1, x, m, c2, d1), t1, e1), rt.v_mk1_some(k, Hp.V.tm(f2, x, m, c2, d2), t2, e2))

def rt.v_tm_eq_size_mk2_k(-k: Bk.Term -> Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> @+b1: Bk.Term -> @+b2: Bk.Term ->
    {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat} ->
    {Pg.Term.size(k(a1, b1)) == Pg.Term.size(k(a2, b2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32, +c3: U32,
  +da1: Nat, +db1: Nat, +da2: Nat, +db2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  reca: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  recb: @+b1: Bk.Term -> @+b2: Bk.Term -> @+eb1: {Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat},
  p1: &a1:Bk.Term -> &b1:Bk.Term -> ({Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} & {t1 == k(a1, b1) : Bk.Term})),
  p2: &a2:Bk.Term -> &b2:Bk.Term -> ({Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} & {t2 == k(a2, b2) : Bk.Term}))) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match p1:
    case Tuple{+a1, p1b}:
      match p1b:
        case Tuple{+b1, p1c}:
          match p1c:
            case Tuple{+ea1, p1d}:
              match p1d:
                case Tuple{+eb1, et1}:
                  match p2:
                    case Tuple{+a2, p2b}:
                      match p2b:
                        case Tuple{+b2, p2c}:
                          match p2c:
                            case Tuple{+ea2, p2d}:
                              match p2d:
                                case Tuple{+eb2, et2}:
                                  +sa = reca(a1, a2, ea1, ea2)
                                  +sb = recb(b1, b2, eb1, eb2)
                                  %Equal.sym(Bk.Term, t1, k(a1, b1), et1) : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                                  %Equal.sym(Bk.Term, t2, k(a2, b2), et2) : {Pg.Term.size(k(a1, b1)) == Pg.Term.size(_) : Nat}
                                  kc(a1, a2, b1, b2, sa, sb)

def rt.v_tm_eq_size_mk2(-k: Bk.Term -> Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> @+b1: Bk.Term -> @+b2: Bk.Term ->
    {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat} ->
    {Pg.Term.size(k(a1, b1)) == Pg.Term.size(k(a2, b2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32, +c3: U32,
  +da1: Nat, +db1: Nat, +da2: Nat, +db2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.mk2(k, Hp.V.tm(f1, x, m, c2, da1), Hp.V.tm(f1, x, m, c3, db1)) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.mk2(k, Hp.V.tm(f2, x, m, c2, da2), Hp.V.tm(f2, x, m, c3, db2)) == Some{t2} : Maybe<&2, Bk.Term>},
  reca: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  recb: @+b1: Bk.Term -> @+b2: Bk.Term -> @+eb1: {Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  rt.v_tm_eq_size_mk2_k(k, kc, f1, f2, x, m, c2, c3, da1, db1, da2, db2, t1, t2, reca, recb,
    rt.v_mk2_some(k, Hp.V.tm(f1, x, m, c2, da1), Hp.V.tm(f1, x, m, c3, db1), t1, e1),
    rt.v_mk2_some(k, Hp.V.tm(f2, x, m, c2, da2), Hp.V.tm(f2, x, m, c3, db2), t2, e2))

def rt.v_tm_eq_size_mk3_k(-k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> @+b1: Bk.Term -> @+b2: Bk.Term -> @+u1: Bk.Term -> @+u2: Bk.Term ->
    {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat} ->
    {Pg.Term.size(k(a1, b1, u1)) == Pg.Term.size(k(a2, b2, u2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32, +c3: U32, +c4: U32,
  +da1: Nat, +db1: Nat, +du1: Nat, +da2: Nat, +db2: Nat, +du2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  reca: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  recb: @+b1: Bk.Term -> @+b2: Bk.Term -> @+eb1: {Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat},
  recu: @+u1: Bk.Term -> @+u2: Bk.Term -> @+eu1: {Hp.V.tm(f1, x, m, c4, du1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    @+eu2: {Hp.V.tm(f2, x, m, c4, du2) == Some{u2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  p1: &a1:Bk.Term -> &b1:Bk.Term -> &u1:Bk.Term -> ({Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, c4, du1) == Some{u1} : Maybe<&2, Bk.Term>} & {t1 == k(a1, b1, u1) : Bk.Term}))),
  p2: &a2:Bk.Term -> &b2:Bk.Term -> &u2:Bk.Term -> ({Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, c4, du2) == Some{u2} : Maybe<&2, Bk.Term>} & {t2 == k(a2, b2, u2) : Bk.Term})))) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match p1:
    case Tuple{+a1, p1b}:
      match p1b:
        case Tuple{+b1, p1c}:
          match p1c:
            case Tuple{+u1, p1d}:
              match p1d:
                case Tuple{+ea1, p1e}:
                  match p1e:
                    case Tuple{+eb1, p1f}:
                      match p1f:
                        case Tuple{+eu1, et1}:
                          match p2:
                            case Tuple{+a2, p2b}:
                              match p2b:
                                case Tuple{+b2, p2c}:
                                  match p2c:
                                    case Tuple{+u2, p2d}:
                                      match p2d:
                                        case Tuple{+ea2, p2e}:
                                          match p2e:
                                            case Tuple{+eb2, p2f}:
                                              match p2f:
                                                case Tuple{+eu2, et2}:
                                                  +sa = reca(a1, a2, ea1, ea2)
                                                  +sb = recb(b1, b2, eb1, eb2)
                                                  +su = recu(u1, u2, eu1, eu2)
                                                  %Equal.sym(Bk.Term, t1, k(a1, b1, u1), et1) : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                                                  %Equal.sym(Bk.Term, t2, k(a2, b2, u2), et2) : {Pg.Term.size(k(a1, b1, u1)) == Pg.Term.size(_) : Nat}
                                                  kc(a1, a2, b1, b2, u1, u2, sa, sb, su)

def rt.v_tm_eq_size_mk3(-k: Bk.Term -> Bk.Term -> Bk.Term -> Bk.Term,
  kc: @+a1: Bk.Term -> @+a2: Bk.Term -> @+b1: Bk.Term -> @+b2: Bk.Term -> @+u1: Bk.Term -> @+u2: Bk.Term ->
    {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat} ->
    {Pg.Term.size(k(a1, b1, u1)) == Pg.Term.size(k(a2, b2, u2)) : Nat},
  +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c2: U32, +c3: U32, +c4: U32,
  +da1: Nat, +db1: Nat, +du1: Nat, +da2: Nat, +db2: Nat, +du2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.mk3(k, Hp.V.tm(f1, x, m, c2, da1), Hp.V.tm(f1, x, m, c3, db1), Hp.V.tm(f1, x, m, c4, du1)) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.mk3(k, Hp.V.tm(f2, x, m, c2, da2), Hp.V.tm(f2, x, m, c3, db2), Hp.V.tm(f2, x, m, c4, du2)) == Some{t2} : Maybe<&2, Bk.Term>},
  reca: @+a1: Bk.Term -> @+a2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c2, da1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c2, da2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  recb: @+b1: Bk.Term -> @+b2: Bk.Term -> @+eb1: {Hp.V.tm(f1, x, m, c3, db1) == Some{b1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, c3, db2) == Some{b2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat},
  recu: @+u1: Bk.Term -> @+u2: Bk.Term -> @+eu1: {Hp.V.tm(f1, x, m, c4, du1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    @+eu2: {Hp.V.tm(f2, x, m, c4, du2) == Some{u2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  rt.v_tm_eq_size_mk3_k(k, kc, f1, f2, x, m, c2, c3, c4, da1, db1, du1, da2, db2, du2, t1, t2, reca, recb, recu,
    rt.v_mk3_some(k, Hp.V.tm(f1, x, m, c2, da1), Hp.V.tm(f1, x, m, c3, db1), Hp.V.tm(f1, x, m, c4, du1), t1, e1),
    rt.v_mk3_some(k, Hp.V.tm(f2, x, m, c2, da2), Hp.V.tm(f2, x, m, c3, db2), Hp.V.tm(f2, x, m, c4, du2), t2, e2))

def rt.add2_cong(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +sa: {a1 == a2 : Nat}, +sb: {b1 == b2 : Nat}) ->
  {1n+Nat.add(a1, b1) == 1n+Nat.add(a2, b2) : Nat}:
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a1, b1), Nat.add(a2, b2),
    Equal.trans(Nat, Nat.add(a1, b1), Nat.add(a2, b1), Nat.add(a2, b2),
      Equal.cong(Nat, Nat, z => Nat.add(z, b1), a1, a2, sa),
      Equal.cong(Nat, Nat, z => Nat.add(a2, z), b1, b2, sb)))

def rt.add3_cong(+a1: Nat, +a2: Nat, +b1: Nat, +b2: Nat, +u1: Nat, +u2: Nat,
  +sa: {a1 == a2 : Nat}, +sb: {b1 == b2 : Nat}, +su: {u1 == u2 : Nat}) ->
  {1n+Nat.add(a1, Nat.add(b1, u1)) == 1n+Nat.add(a2, Nat.add(b2, u2)) : Nat}:
  +sbu = Equal.trans(Nat, Nat.add(b1, u1), Nat.add(b2, u1), Nat.add(b2, u2),
    Equal.cong(Nat, Nat, z => Nat.add(z, u1), b1, b2, sb),
    Equal.cong(Nat, Nat, z => Nat.add(b2, z), u1, u2, su))
  rt.add2_cong(a1, a2, Nat.add(b1, u1), Nat.add(b2, u2), sa, sbu)

def rt.v_tm_eq_size_mat_k(+f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c3: U32, +c4: U32,
  +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term, +a1: Bk.Term, +b1: Bk.Term, +a2: Bk.Term, +b2: Bk.Term,
  rec3: @+u1: Bk.Term -> @+u2: Bk.Term -> @+ea1: {Hp.V.tm(f1, x, m, c3, d1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, c3, d2) == Some{u2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  rec4: @+v1: Bk.Term -> @+v2: Bk.Term -> @+eb1: {Hp.V.tm(f1, x, m, c4, d1) == Some{v1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, c4, d2) == Some{v2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(v1) == Pg.Term.size(v2) : Nat},
  r1: {Hp.V.tm(f1, x, m, c3, d1) == Some{a1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, c4, d1) == Some{b1} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t1) == 1n+Nat.add(Pg.Term.size(a1), Pg.Term.size(b1)) : Nat}),
  r2: {Hp.V.tm(f2, x, m, c3, d2) == Some{a2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, c4, d2) == Some{b2} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t2) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat})) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match r1:
    case Tuple{+ea1, r1b}:
      match r1b:
        case Tuple{+eb1, es1}:
          match r2:
            case Tuple{+ea2, r2b}:
              match r2b:
                case Tuple{+eb2, es2}:
                  +sa = rec3(a1, a2, ea1, ea2)
                  +sb = rec4(b1, b2, eb1, eb2)
                  Equal.trans(Nat, Pg.Term.size(t1), 1n+Nat.add(Pg.Term.size(a1), Pg.Term.size(b1)), Pg.Term.size(t2), es1,
                    Equal.trans(Nat, 1n+Nat.add(Pg.Term.size(a1), Pg.Term.size(b1)), 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)), Pg.Term.size(t2),
                      rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
                      Equal.sym(Nat, Pg.Term.size(t2), 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)), es2)))

def rt.u32.and_zero_r(+a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{+aw}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, aw, K.word.zero(32n)), K.word.zero(32n), rt.word.and_zero_r(32n, aw))

def rt.kid_some_lt_2(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 1)) == False{} : Bool}) ->
  &u:Bk.Term -> ({Hp.V.kid(t, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))):
  match t:
    case Bk.Term.Var{+n}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Var{n}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ref{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Ref{s}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ann{+a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Let{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Typ{+a}: Tuple{a, Tuple{{==}, N.le_refl(Pg.Term.size(a))}}
    case Bk.Term.Min{+a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.All{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Lam{_, +a}: Tuple{a, Tuple{{==}, N.le_refl(Pg.Term.size(a))}}
    case Bk.Term.App{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Sig{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Tup{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Prj{+a}: Tuple{a, Tuple{{==}, N.le_refl(Pg.Term.size(a))}}
    case Bk.Term.Enu{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Enu{s}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Lab{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Lab{s}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Mat{+s, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Mat{s, a, b}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Mat{s, a, b}))), hk)
    case Bk.Term.Efq{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Efq{}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Eql{+a, +b, +u}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u)))}}
    case Bk.Term.Rfl{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Rfl{}, 2n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Rwt{+a, +b, +u}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u)))}}

def rt.or_map_l(-A: Type, -A2: Type, -B: Type, e: Or(A, B), f: A -> A2) -> Or(A2, B):
  match e:
    case Inl{a}:
      Inl{f(a)}
    case Inr{b}:
      Inr{b}

def rt.mem_app_or(xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32,
  +h: {K.Mem(List.append(&2, U32, xs, ys), w) == True{} : Bool}) ->
  Or({K.Mem(xs, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool}):
  match xs:
    case Nil{}:
      Inr{h}
    case Con{+c, +rest}:
      K.bool.case(U32.is_eq(c, w), Or({K.Mem(Con{c, rest}, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool}),
        ht => Inl{(%Equal.sym(Bool, U32.is_eq(c, w), True{}, ht) : {Bool.or(_, K.Mem(rest, w)) == True{} : Bool}; {==})},
        hf => rt.or_map_l({K.Mem(rest, w) == True{} : Bool}, {K.Mem(Con{c, rest}, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool},
          rt.mem_app_or(rest, ys, w, (%hf : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool}; h)),
          hl => (%Equal.sym(Bool, U32.is_eq(c, w), False{}, hf) : {Bool.or(_, K.Mem(rest, w)) == True{} : Bool}; hl)))

def rt.mem_v_app_or(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32,
  +h: {K.Mem(Hp.V.app(b, xs, ys), w) == True{} : Bool}) ->
  Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool}):
  K.bool.case(U32.is_zero(b),
    Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool}),
    hz => Inr{(%hz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), w) == True{} : Bool}; h)},
    hnz => rt.or_map_l({K.Mem(xs, w) == True{} : Bool}, {U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool},
      rt.mem_app_or(xs, ys, w, (%hnz : {K.Mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), w) == True{} : Bool}; h)),
      hl => Tuple{hnz, hl}))

def rt.mem_v_app_elim_k(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32, -G: Type,
  e: Or({U32.is_zero(b) == False{} : Bool} & {K.Mem(xs, w) == True{} : Bool}, {K.Mem(ys, w) == True{} : Bool}),
  fl: @+hb: {U32.is_zero(b) == False{} : Bool} -> @+hl: {K.Mem(xs, w) == True{} : Bool} -> G,
  fr: @+hr: {K.Mem(ys, w) == True{} : Bool} -> G) -> G:
  match e:
    case Inl{p}:
      match p:
        case Tuple{+hb, hl}:
          fl(hb, hl)
    case Inr{+hr}:
      fr(hr)

def rt.mem_v_app_elim(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32, -G: Type,
  +h: {K.Mem(Hp.V.app(b, xs, ys), w) == True{} : Bool},
  fl: @+hb: {U32.is_zero(b) == False{} : Bool} -> @+hl: {K.Mem(xs, w) == True{} : Bool} -> G,
  fr: @+hr: {K.Mem(ys, w) == True{} : Bool} -> G) -> G:
  rt.mem_v_app_elim_k(b, xs, ys, w, G, rt.mem_v_app_or(b, xs, ys, w, h), fl, fr)

def rt.v_tm_in_cells_lift(+x: Hp.Cx, +m: Cr.Cir.Cells, +w: U32, +u: Bk.Term, +t: Bk.Term,
  hle: N.Le(Pg.Term.size(u), Pg.Term.size(t)),
  r: &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(u)))) ->
  &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))):
  match r:
    case Tuple{+g, r1}:
      match r1:
        case Tuple{+dw, r2}:
          match r2:
            case Tuple{+tw, r3}:
              match r3:
                case Tuple{+ew, hle2}:
                  Tuple{g, Tuple{dw, Tuple{tw, Tuple{ew, N.le_trans(Pg.Term.size(tw), Pg.Term.size(u), Pg.Term.size(t), hle2, hle)}}}}

def rt.v_tm_in_cells_kid_k(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +k: Nat, +w: U32, +u: Bk.Term,
  +ekid: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Hp.V.kid(t, k) : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), w) == True{} : Bool},
  rec: @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} ->
    &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(u))),
  p: {Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))) ->
  &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))):
  match p:
    case Tuple{+eku, hlt}:
      +eu = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), Hp.V.kid(t, k), Some{u}, ekid, eku)
      r = rec(eu)
      rt.v_tm_in_cells_lift(x, m, w, u, t, N.le_trans(Pg.Term.size(u), 1n+Pg.Term.size(u), Pg.Term.size(t), N.le_succ(Pg.Term.size(u), Pg.Term.size(u), N.le_refl(Pg.Term.size(u))), hlt), r)

def rt.nat.not_lt_self(n: Nat, h: N.Le(1n+n, n)) -> Empty:
  match n:
    case 0n:
      h
    case 1n+p:
      rt.nat.not_lt_self(p, h)

def rt.all_mem(cs: List<&2, U32>, +S: List<&2, U32>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, rest}:
      K.Mem(S, c) && rt.all_mem(rest, S)

def rt.remove(S: List<&2, U32>, +c: U32) -> List<&2, U32>:
  match S:
    case Nil{}:
      []
    case Con{+x, +rest}:
      Bool.pick(List<&2, U32>, U32.is_eq(x, c), rt.remove(rest, c), Con{x, rt.remove(rest, c)})

def rt.remove_len_le(S: List<&2, U32>, +c: U32) -> N.Le(List.length(&2, U32, rt.remove(S, c)), List.length(&2, U32, S)):
  match S:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c), N.Le(List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(x, c), rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest)),
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, ht) : N.Le(List.length(&2, U32, Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest))
          N.le_succ(List.length(&2, U32, rt.remove(rest, c)), List.length(&2, U32, rest), rt.remove_len_le(rest, c))),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : N.Le(List.length(&2, U32, Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest))
          rt.remove_len_le(rest, c)))

def rt.remove_len_lt(S: List<&2, U32>, +c: U32, +hm: {K.Mem(S, c) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, rt.remove(S, c)), List.length(&2, U32, S)):
  match S:
    case Nil{}:
      K.bool.ff(N.Le(1n, 0n), hm)
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c), N.Le(1n+List.length(&2, U32, Bool.pick(List<&2, U32>, U32.is_eq(x, c), rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest)),
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, ht) : N.Le(1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest))
          rt.remove_len_le(rest, c)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : N.Le(1n+List.length(&2, U32, Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)})), 1n+List.length(&2, U32, rest))
          rt.remove_len_lt(rest, c, (%hf : {Bool.or(_, K.Mem(rest, c)) == True{} : Bool}; hm))))

def rt.mem_remove(S: List<&2, U32>, +c: U32, +w: U32, +hm: {K.Mem(S, w) == True{} : Bool},
  +hne: {U32.is_eq(c, w) == False{} : Bool}) -> {K.Mem(rt.remove(S, c), w) == True{} : Bool}:
  match S:
    case Nil{}:
      hm
    case Con{+x, +rest}:
      K.bool.case(U32.is_eq(x, c), {K.Mem(Bool.pick(List<&2, U32>, U32.is_eq(x, c), rt.remove(rest, c), Con{x, rt.remove(rest, c)}), w) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_eq(x, c), True{}, ht) : {K.Mem(Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)}), w) == True{} : Bool}
          +exc = SB.U32.eq(x, c, ht)
          +hxnw = {(%Equal.sym(U32, x, c, exc) : {U32.is_eq(_, w) == False{} : Bool}; hne) : {U32.is_eq(x, w) == False{} : Bool}}
          rt.mem_remove(rest, c, w, (%hxnw : {Bool.or(_, K.Mem(rest, w)) == True{} : Bool}; hm), hne)),
        hf => (
          %Equal.sym(Bool, U32.is_eq(x, c), False{}, hf) : {K.Mem(Bool.pick(List<&2, U32>, _, rt.remove(rest, c), Con{x, rt.remove(rest, c)}), w) == True{} : Bool}
          K.bool.case(U32.is_eq(x, w), {Bool.or(U32.is_eq(x, w), K.Mem(rt.remove(rest, c), w)) == True{} : Bool},
            hxw => (%Equal.sym(Bool, U32.is_eq(x, w), True{}, hxw) : {Bool.or(_, K.Mem(rt.remove(rest, c), w)) == True{} : Bool}; {==}),
            hxnw => (%Equal.sym(Bool, U32.is_eq(x, w), False{}, hxnw) : {Bool.or(_, K.Mem(rt.remove(rest, c), w)) == True{} : Bool};
              rt.mem_remove(rest, c, w, (%hxnw : {Bool.or(_, K.Mem(rest, w)) == True{} : Bool}; hm), hne)))))

def rt.all_mem_remove(cs: List<&2, U32>, +S: List<&2, U32>, +c: U32,
  +ha: {rt.all_mem(cs, S) == True{} : Bool}, +hnot: {K.Mem(cs, c) == False{} : Bool}) ->
  {rt.all_mem(cs, rt.remove(S, c)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      +hw = K.bool.and_l(K.Mem(S, w), rt.all_mem(rest, S), ha)
      +hr = K.bool.and_r(K.Mem(S, w), rt.all_mem(rest, S), ha)
      +hwc = K.bool.case(U32.is_eq(w, c), {U32.is_eq(w, c) == False{} : Bool},
        ht => K.bool.tf({U32.is_eq(w, c) == False{} : Bool}, (%ht : {Bool.or(_, K.Mem(rest, c)) == False{} : Bool}; hnot)),
        hf => hf)
      +hnot_r = {(%hwc : {Bool.or(_, K.Mem(rest, c)) == False{} : Bool}; hnot) : {K.Mem(rest, c) == False{} : Bool}}
      +hcnw = K.bool.case(U32.is_eq(c, w), {U32.is_eq(c, w) == False{} : Bool},
        ht => K.bool.tf({U32.is_eq(c, w) == False{} : Bool},
          Equal.trans(Bool, True{}, U32.is_eq(w, c), False{},
            Equal.sym(Bool, U32.is_eq(w, c), True{}, rt.u32.eq_of_nat(w, c, Equal.cong(U32, Nat, z => U32.to_nat(z), w, c, Equal.sym(U32, c, w, SB.U32.eq(c, w, ht))))), hwc)),
        hf => hf)
      K.bool.and_i(K.Mem(rt.remove(S, c), w), rt.all_mem(rest, rt.remove(S, c)),
        rt.mem_remove(S, c, w, hw, hcnw), rt.all_mem_remove(rest, S, c, hr, hnot_r))

def rt.all_mem_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) -> {rt.all_mem(xs, S) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      K.bool.and_i(K.Mem(S, w), rt.all_mem(rest, S),
        K.bool.and_l(K.Mem(S, w), rt.all_mem(List.append(&2, U32, rest, ys), S), h),
        rt.all_mem_app_l(rest, ys, S, K.bool.and_r(K.Mem(S, w), rt.all_mem(List.append(&2, U32, rest, ys), S), h)))

def rt.all_mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) -> {rt.all_mem(ys, S) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+w, +rest}:
      rt.all_mem_app_r(rest, ys, S, K.bool.and_r(K.Mem(S, w), rt.all_mem(List.append(&2, U32, rest, ys), S), h))

def rt.all_mem_v_app_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool}, +h: {rt.all_mem(Hp.V.app(b, xs, ys), S) == True{} : Bool}) ->
  {rt.all_mem(xs, S) == True{} : Bool}:
  rt.all_mem_app_l(xs, ys, S, (%hb : {rt.all_mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), S) == True{} : Bool}; h))

def rt.all_mem_v_app_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.all_mem(Hp.V.app(b, xs, ys), S) == True{} : Bool}) -> {rt.all_mem(ys, S) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {rt.all_mem(ys, S) == True{} : Bool},
    hz => (%hz : {rt.all_mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), S) == True{} : Bool}; h),
    hnz => rt.all_mem_app_r(xs, ys, S, (%hnz : {rt.all_mem(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), S) == True{} : Bool}; h)))

def rt.v_tag_from_nat(t: Bk.Term) -> {U32.from_nat(U32.to_nat(Hp.V.tag(t))) == Hp.V.tag(t) : U32}:
  match t:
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

def rt.fst_tm(+kp: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +dj: Nat,
  r: ({Hp.V.tm(kp, x, m, p, dj) == Hp.V.tm(f, x, m, p, dj) : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, p, dj) == True{} : Bool})) ->
  {Hp.V.tm(kp, x, m, p, dj) == Hp.V.tm(f, x, m, p, dj) : Maybe<&2, Bk.Term>}:
  match r:
    case Tuple{a, _}:
      a

def rt.snd_rc(+kp: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +dj: Nat,
  r: ({Hp.V.tm(kp, x, m, p, dj) == Hp.V.tm(f, x, m, p, dj) : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, p, dj) == True{} : Bool})) ->
  {Hp.V.rc(kp, m, p, dj) == True{} : Bool}:
  match r:
    case Tuple{_, b}:
      b

def rt.v_shrink_kid_k2(+kp: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +pj: U32, +dj: Nat, +u: Bk.Term,
  +eu: {Hp.V.tm(f, x, m, pj, dj) == Some{u} : Maybe<&2, Bk.Term>},
  r: ({Hp.V.tm(kp, x, m, pj, dj) == Some{u} : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, pj, dj) == True{} : Bool})) ->
  ({Hp.V.tm(kp, x, m, pj, dj) == Hp.V.tm(f, x, m, pj, dj) : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, pj, dj) == True{} : Bool}):
  match r:
    case Tuple{+ekp, hrc_kp}:
      Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(kp, x, m, pj, dj), Some{u}, Hp.V.tm(f, x, m, pj, dj),
        ekp, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, pj, dj), Some{u}, eu)), hrc_kp}

# Range helper & Part/Make.st helpers for Mv.mv.ret.tupa
# ------------------------------------------------------

def rt.u32_range(n: Nat, +c: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{c, rt.u32_range(k, U32.inc(c))}

def rt.u32_range_len(n: Nat, +c: U32) -> {List.length(&2, U32, rt.u32_range(n, c)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, rt.u32_range(k, U32.inc(c))), k, rt.u32_range_len(k, U32.inc(c)))

def rt.len_app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, ys)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, rest, ys)),
        Nat.add(List.length(&2, U32, rest), List.length(&2, U32, ys)), rt.len_app(rest, ys))

def rt.mem_app_l_i(xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32, +h: {K.Mem(xs, w) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), w) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.bool.ff({K.Mem(ys, w) == True{} : Bool}, h)
    case Con{+c, +rest}:
      K.bool.case(U32.is_eq(c, w), {Bool.or(U32.is_eq(c, w), K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool},
        ht => (%Equal.sym(Bool, U32.is_eq(c, w), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool}; {==}),
        hf => (%Equal.sym(Bool, U32.is_eq(c, w), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool};
          rt.mem_app_l_i(rest, ys, w, (%hf : {Bool.or(_, K.Mem(rest, w)) == True{} : Bool}; h))))

def rt.mem_app_r_i(xs: List<&2, U32>, +ys: List<&2, U32>, +w: U32, +h: {K.Mem(ys, w) == True{} : Bool}) ->
  {K.Mem(List.append(&2, U32, xs, ys), w) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      K.bool.case(U32.is_eq(c, w), {Bool.or(U32.is_eq(c, w), K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool},
        ht => (%Equal.sym(Bool, U32.is_eq(c, w), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool}; {==}),
        hf => (%Equal.sym(Bool, U32.is_eq(c, w), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, rest, ys), w)) == True{} : Bool};
          rt.mem_app_r_i(rest, ys, w, h)))

def rt.nat.sub_succ_r(a: Nat, b: Nat, h: N.Le(1n+b, a)) -> {1n+Nat.sub(a, 1n+b) == Nat.sub(a, b) : Nat}:
  match a b:
    case 0n _:
      Empty.absurd({1n+Nat.sub(0n, 1n+b) == Nat.sub(0n, b) : Nat}, h)
    case 1n+ap 0n:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(ap, 0n), ap, rt.nat.sub_zero_r(ap))
    case 1n+ap 1n+bp:
      rt.nat.sub_succ_r(ap, bp, h)

def rt.nat.lt_of_le_ne(a: Nat, b: Nat, hle: N.Le(a, b), hne: {a == b : Nat} -> Empty) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      Empty.absurd(N.Le(1n, 0n), hne({==}))
    case 0n 1n++p:
      N.toLe(0n, p, rt.nat.le_0(p))
    case 1n+p 0n:
      Empty.absurd(N.Le(2n+p, 0n), hle)
    case 1n+p 1n+q:
      rt.nat.lt_of_le_ne(p, q, hle, e => hne(Equal.cong(Nat, Nat, z => 1n+z, p, q, e)))

def rt.mem_u32_range(n: Nat, +c: U32, +u: U32,
  +hu: {U32.is_le(u, 214748364) == True{} : Bool},
  hle: N.Le(U32.to_nat(c), U32.to_nat(u)),
  hlt: N.Le(1n+Nat.sub(U32.to_nat(u), U32.to_nat(c)), n)) -> {K.Mem(rt.u32_range(n, c), u) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({False{} == True{} : Bool}, hlt)
    case 1n++k:
      +hleb = rt.le_to_bool(U32.to_nat(c), U32.to_nat(u), hle)
      K.bool.case(U32.is_eq(c, u), {Bool.or(U32.is_eq(c, u), K.Mem(rt.u32_range(k, U32.inc(c)), u)) == True{} : Bool},
        ht => (%Equal.sym(Bool, U32.is_eq(c, u), True{}, ht) : {Bool.or(_, K.Mem(rt.u32_range(k, U32.inc(c)), u)) == True{} : Bool}; {==}),
        hf => (
          %Equal.sym(Bool, U32.is_eq(c, u), False{}, hf) : {Bool.or(_, K.Mem(rt.u32_range(k, U32.inc(c)), u)) == True{} : Bool}
          +hcltb = rt.le_to_bool(1n+U32.to_nat(c), U32.to_nat(u),
            rt.nat.lt_of_le_ne(U32.to_nat(c), U32.to_nat(u), N.toLe(U32.to_nat(c), U32.to_nat(u), hleb), eq => K.bool.tf(Empty,
              Equal.trans(Bool, True{}, U32.is_eq(c, u), False{},
                Equal.sym(Bool, U32.is_eq(c, u), True{}, rt.u32.eq_of_nat(c, u, eq)), hf))))
          +hc_le_max = rt.u32.le_of_nat(c, 214748364, N.le_trans(U32.to_nat(c), U32.to_nat(u), U32.to_nat(214748364),
            N.toLe(U32.to_nat(c), U32.to_nat(u), hleb), rt.u32.le_nat_le(u, 214748364, hu)))
          +einc = rt.u32.to_nat_inc(c, hc_le_max)
          +hle2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(_, U32.to_nat(u)); N.toLe(1n+U32.to_nat(c), U32.to_nat(u), hcltb)) : N.Le(U32.to_nat(U32.inc(c)), U32.to_nat(u))}
          +esub = rt.nat.sub_succ_r(U32.to_nat(u), U32.to_nat(c), N.toLe(1n+U32.to_nat(c), U32.to_nat(u), hcltb))
          +hlt1 = {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(u), 1n+U32.to_nat(c)), Nat.sub(U32.to_nat(u), U32.to_nat(c)), esub) : N.Le(1n+_, 1n+k); hlt) :
            N.Le(1n+Nat.sub(U32.to_nat(u), 1n+U32.to_nat(c)), k)}
          +hlt2 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(1n+Nat.sub(U32.to_nat(u), _), k); hlt1) :
            N.Le(1n+Nat.sub(U32.to_nat(u), U32.to_nat(U32.inc(c))), k)}
          rt.mem_u32_range(k, U32.inc(c), u, hu, hle2, hlt2)))

def rt.all_in_to_all_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +him_le: {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool},
  +h: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {rt.all_mem(cs, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +S = List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)
      +hu = K.bool.and_l(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), h)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), h)
      +hmu = K.bool.case(K.Mem(L, u), {K.Mem(S, u) == True{} : Bool},
        hml => rt.mem_app_r_i(rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L, u, hml),
        hnml => (
          +himg = {(%hnml : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), u)) == True{} : Bool}; hu) : {Hp.V.img(x, Lg.St.cells(st), u) == True{} : Bool}}
          +h2 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), himg)
          +hnz = K.bool.and_l(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h2)
          +hle_im = K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h2)
          +hu_max = rt.u32.le_trans(u, Hp.Cx.im(x), 214748364, hle_im, him_le)
          +hu_ge1 = rt.nat.lt_of_le_ne(0n, U32.to_nat(u), N.toLe(0n, U32.to_nat(u), rt.nat.le_0(U32.to_nat(u))), e0 => (
            +ez = rt.u32.eq_of_nat(u, 0, Equal.sym(Nat, 0n, U32.to_nat(u), e0))
            K.bool.ff(Empty, (%ez : {Bool.not(_) == True{} : Bool}; hnz))))
          +hu_le = rt.u32.le_nat_le(u, Hp.Cx.im(x), hle_im)
          +esub1 = rt.nat.sub_succ_r(U32.to_nat(u), 0n, hu_ge1)
          +esub2 = Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(u), 1n), Nat.sub(U32.to_nat(u), 0n), U32.to_nat(u), esub1, rt.nat.sub_zero_r(U32.to_nat(u)))
          +hlt_im = {(%Equal.sym(Nat, 1n+Nat.sub(U32.to_nat(u), 1n), U32.to_nat(u), esub2) : N.Le(_, U32.to_nat(Hp.Cx.im(x))); hu_le) :
            N.Le(1n+Nat.sub(U32.to_nat(u), U32.to_nat(1)), U32.to_nat(Hp.Cx.im(x)))}
          rt.mem_app_l_i(rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L, u, rt.mem_u32_range(U32.to_nat(Hp.Cx.im(x)), 1, u, hu_max, hu_ge1, hlt_im))))
      K.bool.and_i(K.Mem(S, u), rt.all_mem(rest, S), hmu, rt.all_in_to_all_mem(rest, x, st, L, him_le, hr))

def rt.part_extract(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  &F:List<&2, U32> -> ({r == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
      Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}):
  match r:
    case Some{+F}:
      Tuple{F, Tuple{{==}, hp}}
    case None{}:
      K.bool.ff(&F:List<&2, U32> -> ({None{} == Some{F} : Maybe<&2, List<&2, U32>>} &
        {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}), hp)

def rt.free_list_nil(n: Nat, +m: Cr.Cir.Cells, +c: U32, +hz: {U32.is_zero(c) == True{} : Bool}) ->
  {Hp.Free.list(n, m, c) == Some{[]} : Maybe<&2, List<&2, U32>>}:
  match n:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}
    case 1n+k:
      %Equal.sym(Bool, U32.is_zero(c), True{}, hz) : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{[]} : Maybe<&2, List<&2, U32>>}
      {==}

def rt.free_list_cons_step(fr: Bool, +c: U32, r: Maybe<&2, List<&2, U32>>, +F: List<&2, U32>,
  +e: {Hp.V.free.step(False{}, fr, c, r) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  &F2:List<&2, U32> -> {F == Con{c, F2} : List<&2, U32>}:
  match fr r:
    case True{} Some{+F2}:
      Tuple{F2, Equal.sym(List<&2, U32>, Con{c, F2}, F, rt.some_inj(List<&2, U32>, Con{c, F2}, F, e))}
    case True{} None{}:
      Empty.absurd(&F2:List<&2, U32> -> {F == Con{c, F2} : List<&2, U32>}, (%e : K.maybe.T(List<&2, U32>, _); Unit{}))
    case False{} _:
      Empty.absurd(&F2:List<&2, U32> -> {F == Con{c, F2} : List<&2, U32>}, (%e : K.maybe.T(List<&2, U32>, _); Unit{}))

def rt.free_list_cons(n: Nat, +m: Cr.Cir.Cells, +c: U32, +F: List<&2, U32>,
  +hnz: {U32.is_zero(c) == False{} : Bool},
  +e: {Hp.Free.list(n, m, c) == Some{F} : Maybe<&2, List<&2, U32>>}) ->
  &F2:List<&2, U32> -> {F == Con{c, F2} : List<&2, U32>}:
  match n:
    case 0n:
      +e2 = {(%hnz : {Bool.pick(Maybe<&2, List<&2, U32>>, _, Some{[]}, None{}) == Some{F} : Maybe<&2, List<&2, U32>>}; e) : {None{} == Some{F} : Maybe<&2, List<&2, U32>>}}
      Empty.absurd(&F2:List<&2, U32> -> {F == Con{c, F2} : List<&2, U32>}, (%e2 : K.maybe.T(List<&2, U32>, _); Unit{}))
    case 1n++k:
      +e1 = {(%hnz : {Hp.V.free.step(_, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}; e) :
        {Hp.V.free.step(False{}, U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c))) == Some{F} : Maybe<&2, List<&2, U32>>}}
      rt.free_list_cons_step(U32.is_eq(Hp.Tg(m, c), Mc.K.free()), c, Hp.Free.list(k, m, Hp.Fd(1n, m, c)), F, e1)

def rt.nodup_app_disj(L: List<&2, U32>, +F: List<&2, U32>, +u: U32, +n: U32,
  +hnd: {Hp.V.nodup(List.append(&2, U32, L, F)) == True{} : Bool},
  +hl: {K.Mem(L, u) == True{} : Bool}, +hf: {K.Mem(F, n) == True{} : Bool}) -> {U32.is_eq(u, n) == False{} : Bool}:
  match L:
    case Nil{}:
      K.bool.ff({U32.is_eq(u, n) == False{} : Bool}, hl)
    case Con{+x, +rest}:
      +hnx = K.bool.and_l(Bool.not(K.Mem(List.append(&2, U32, rest, F), x)), Hp.V.nodup(List.append(&2, U32, rest, F)), hnd)
      +hndr = K.bool.and_r(Bool.not(K.Mem(List.append(&2, U32, rest, F), x)), Hp.V.nodup(List.append(&2, U32, rest, F)), hnd)
      K.bool.case(U32.is_eq(x, u), {U32.is_eq(u, n) == False{} : Bool},
        heq => (
          +exu = SB.U32.eq(x, u, heq)
          K.bool.case(U32.is_eq(u, n), {U32.is_eq(u, n) == False{} : Bool},
            hun => (
              +eun = SB.U32.eq(u, n, hun)
              +exn = Equal.trans(U32, x, u, n, exu, eun)
              +hmx = {(%Equal.sym(U32, x, n, exn) : {K.Mem(F, _) == True{} : Bool}; hf) : {K.Mem(F, x) == True{} : Bool}}
              +hmapp = rt.mem_app_r_i(rest, F, x, hmx)
              K.bool.ff({U32.is_eq(u, n) == False{} : Bool}, (%hmapp : {Bool.not(_) == True{} : Bool}; hnx))),
            hno => hno)),
        hne => rt.nodup_app_disj(rest, F, u, n, hndr, (%hne : {Bool.or(_, K.Mem(rest, u)) == True{} : Bool}; hl), hf))

def rt.all_own_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +u: U32,
  +ha: {Hp.V.all.own(cs, x, st) == True{} : Bool}, +hm: {K.Mem(cs, u) == True{} : Bool}) ->
  {Hp.V.own(x, st, u) == True{} : Bool}:
  match cs:
    case Nil{}:
      K.bool.ff({Hp.V.own(x, st, u) == True{} : Bool}, hm)
    case Con{+c, +rest}:
      +hc = K.bool.and_l(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ha)
      +hr = K.bool.and_r(Hp.V.own(x, st, c), Hp.V.all.own(rest, x, st), ha)
      K.bool.case(U32.is_eq(c, u), {Hp.V.own(x, st, u) == True{} : Bool},
        heq => (%SB.U32.eq(c, u, heq) : {Hp.V.own(x, st, _) == True{} : Bool}; hc),
        hne => rt.all_own_mem(rest, x, st, u, hr, (%hne : {Bool.or(_, K.Mem(rest, u)) == True{} : Bool}; hm)))

def rt.alloc_first(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.first(Lg.St.alloc(st, r, p)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.stat_go_set_nonstat(k: Nat, +m: Cr.Cir.Cells, +c: U32, +o: U32, +v: Cr.Cir.Cell,
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(R.Stat.go(k, Cr.Cir.Cells.set(m, o, v), c), R.Stat.go(k, m, c)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +ec = Lg.cells.get_set(m, o, v, c)
      +h1 = K.bool.case(U32.is_eq(o, c),
        {Nat.is_le(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool},
        ht => (
          +ec2 = {(%ht : {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, c)) : Cr.Cir.Cell}; ec) :
            {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == v : Cr.Cir.Cell}}
          %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), v, ec2) :
            {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
          %Equal.sym(Bool, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{}, hns) :
            {Nat.is_le(Bool.pick(Nat, _, 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
          rt.nat.le_0(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))),
        hf => (
          +ec2 = {(%hf : {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, c)) : Cr.Cir.Cell}; ec) :
            {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}}
          %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c), Cr.Cir.Cells.get(m, c), ec2) :
            {Nat.is_le(Bool.pick(Nat, U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, _), Mc.F.static()), 0), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)) == True{} : Bool}
          rt.nat.le_refl(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))))
      rt.nat.add_mono(Bool.pick(Nat, Hp.Fl(Cr.Cir.Cells.set(m, o, v), c, Mc.F.static()), 1n, 0n), Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n),
        R.Stat.go(p, Cr.Cir.Cells.set(m, o, v), U32.inc(c)), R.Stat.go(p, m, U32.inc(c)),
        h1, rt.stat_go_set_nonstat(p, m, U32.inc(c), o, v, hns))

def rt.u32_inc_n(k: Nat, +c: U32) -> U32:
  match k:
    case 0n:
      c
    case 1n+p:
      rt.u32_inc_n(p, U32.inc(c))

def rt.stat_go_succ(k: Nat, +m: Cr.Cir.Cells, +c: U32) ->
  {R.Stat.go(1n+k, m, c) == Nat.add(R.Stat.go(k, m, c), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(k, c), Mc.F.static()), 1n, 0n)) : Nat}:
  match k:
    case 0n:
      rt.nat.add_zero_r(Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n))
    case 1n++p:
      +b = Bool.pick(Nat, Hp.Fl(m, c, Mc.F.static()), 1n, 0n)
      Equal.trans(Nat, Nat.add(b, R.Stat.go(1n+p, m, U32.inc(c))),
        Nat.add(b, Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n))),
        Nat.add(Nat.add(b, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n)),
        Equal.cong(Nat, Nat, z => Nat.add(b, z), R.Stat.go(1n+p, m, U32.inc(c)),
          Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n)),
          rt.stat_go_succ(p, m, U32.inc(c))),
        Equal.sym(Nat, Nat.add(Nat.add(b, R.Stat.go(p, m, U32.inc(c))), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n)),
          Nat.add(b, Nat.add(R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n))),
          N.add_assoc(b, R.Stat.go(p, m, U32.inc(c)), Bool.pick(Nat, Hp.Fl(m, rt.u32_inc_n(p, U32.inc(c)), Mc.F.static()), 1n, 0n))))

def rt.u32_inc_n_to_nat(k: Nat, +c: U32, +cap: U32, +hcap: {U32.is_le(cap, 214748364) == True{} : Bool},
  +hl: N.Le(Nat.add(U32.to_nat(c), k), U32.to_nat(cap))) ->
  {U32.to_nat(rt.u32_inc_n(k, c)) == Nat.add(U32.to_nat(c), k) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), rt.nat.add_zero_r(U32.to_nat(c)))
    case 1n++p:
      +hc = rt.u32.le_trans(c, cap, 214748364,
        rt.u32.le_of_nat(c, cap, N.le_trans(U32.to_nat(c), Nat.add(U32.to_nat(c), 1n+p), U32.to_nat(cap), N.le_add_r(U32.to_nat(c), 1n+p), hl)),
        hcap)
      +einc = rt.u32.to_nat_inc(c, hc)
      +es = rt.nat.add_succ_r(U32.to_nat(c), p)
      +hl2 = {(%es : N.Le(_, U32.to_nat(cap)); hl) : N.Le(1n+Nat.add(U32.to_nat(c), p), U32.to_nat(cap))}
      +hl3 = {(%Equal.sym(Nat, U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc) : N.Le(Nat.add(_, p), U32.to_nat(cap)); hl2) :
        N.Le(Nat.add(U32.to_nat(U32.inc(c)), p), U32.to_nat(cap))}
      Equal.trans(Nat, U32.to_nat(rt.u32_inc_n(p, U32.inc(c))), Nat.add(U32.to_nat(U32.inc(c)), p), Nat.add(U32.to_nat(c), 1n+p),
        rt.u32_inc_n_to_nat(p, U32.inc(c), cap, hcap, hl3),
        Equal.trans(Nat, Nat.add(U32.to_nat(U32.inc(c)), p), 1n+Nat.add(U32.to_nat(c), p), Nat.add(U32.to_nat(c), 1n+p),
          Equal.cong(Nat, Nat, z => Nat.add(z, p), U32.to_nat(U32.inc(c)), 1n+U32.to_nat(c), einc),
          Equal.sym(Nat, Nat.add(U32.to_nat(c), 1n+p), 1n+Nat.add(U32.to_nat(c), p), es)))

def rt.nat.sub_succ_l(a: Nat, b: Nat, h: N.Le(b, a)) -> {Nat.sub(1n+a, b) == 1n+Nat.sub(a, b) : Nat}:
  match a b:
    case _ 0n:
      Equal.cong(Nat, Nat, z => 1n+z, a, Nat.sub(a, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, rt.nat.sub_zero_r(a)))
    case 0n 1n+bp:
      Empty.absurd({Nat.sub(1n, 1n+bp) == 1n+Nat.sub(0n, 1n+bp) : Nat}, h)
    case 1n+ap 1n+bp:
      rt.nat.sub_succ_l(ap, bp, h)

# Mv.mv.ret.tupa
# --------------

def rt.tupa.fits(q: Bk.Quan, b: Bool, +fv: U32, +hfv: {U32.is_lt(fv, 524288) == True{} : Bool}) ->
  {Hs.Hd.fits(10, Mc.Img.quan(q), U32.or(256, Bool.pick(U32, b, 512, 0)), fv) == True{} : Bool}:
  match q b:
    case Bk.Quan.Q0{} True{}: hfv
    case Bk.Quan.Q0{} False{}: hfv
    case Bk.Quan.Q1{} True{}: hfv
    case Bk.Quan.Q1{} False{}: hfv
    case Bk.Quan.Q2{} True{}: hfv
    case Bk.Quan.Q2{} False{}: hfv

def rt.tupa.fl_has(b: Bool, +bit: U32) -> {Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), bit) == Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), bit) : Bool}:
  {==}

def rt.tupa.fl_build(b: Bool) -> {Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), Mc.F.build()) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.tupa.fl_static(b: Bool) -> {Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), Mc.F.static()) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.tupa.fl_value(b: Bool) -> {Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), Mc.F.value()) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.tupa.fl_data(b: Bool) -> {Hs.Hd.has(U32.or(256, Bool.pick(U32, b, 512, 0)), Mc.F.data()) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.tupa.v_quan(q: Bk.Quan) -> {Hp.V.quan(Mc.Img.quan(q)) == q : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}: {==}
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: {==}

def rt.tupa.vals_ok(+ds: List<&2, Bk.Def>, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term, +v: Bk.Term, +fs: List<&2, A.AF>,
  +ok: {A.AS.ok0(ds, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool}) ->
  {El.Eval.vals(ds, Bk.Term.Tup{q, a, v}, False{}) == True{} : Bool}:
  +h2 = K.bool.and_l(A.AFs.ok(ds, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}) && El.Eval.vals(ds, v, False{}),
    C.Canon.is(A.AS.term(A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}})), ok)
  +hfrs = K.bool.and_l(A.AFs.ok(ds, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}), El.Eval.vals(ds, v, False{}), h2)
  +hv = K.bool.and_r(A.AFs.ok(ds, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}), El.Eval.vals(ds, v, False{}), h2)
  +ha = K.bool.and_l(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), A.AFs.ok(ds, fs), hfrs)
  K.bool.and_i(Bool.not(El.Quan.live(q)) || El.Eval.vals(ds, a, False{}), El.Eval.vals(ds, v, False{}), ha, hv)

def rt.agree_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h),
        rt.agree_app_l(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h)))

def rt.agree_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(List.append(&2, U32, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      rt.agree_app_r(rest, ys, m, m2, K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(List.append(&2, U32, rest, ys), m, m2), h))

def rt.agree_v_app_l(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +hb: {U32.is_zero(b) == False{} : Bool},
  +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(xs, m, m2) == True{} : Bool}:
  rt.agree_app_l(xs, ys, m, m2, (%hb : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h))

def rt.agree_v_app_r(+b: U32, +xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +h: {Hp.Agree(Hp.V.app(b, xs, ys), m, m2) == True{} : Bool}) -> {Hp.Agree(ys, m, m2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.Agree(ys, m, m2) == True{} : Bool},
    hz => (%hz : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h),
    hnz => rt.agree_app_r(xs, ys, m, m2, (%hnz : {Hp.Agree(Bool.pick(List<&2, U32>, _, ys, List.append(&2, U32, xs, ys)), m, m2) == True{} : Bool}; h)))

def rt.v_app_cong(+b: U32, +xs1: List<&2, U32>, +xs2: List<&2, U32>, +ys1: List<&2, U32>, +ys2: List<&2, U32>,
  hx: @+hb: {U32.is_zero(b) == False{} : Bool} -> {xs1 == xs2 : List<&2, U32>},
  +hy: {ys1 == ys2 : List<&2, U32>}) ->
  {Hp.V.app(b, xs1, ys1) == Hp.V.app(b, xs2, ys2) : List<&2, U32>}:
  K.bool.case(U32.is_zero(b), {Hp.V.app(b, xs1, ys1) == Hp.V.app(b, xs2, ys2) : List<&2, U32>},
    hz => (
      %Equal.sym(Bool, U32.is_zero(b), True{}, hz) :
        {Bool.pick(List<&2, U32>, _, ys1, List.append(&2, U32, xs1, ys1)) == Bool.pick(List<&2, U32>, _, ys2, List.append(&2, U32, xs2, ys2)) : List<&2, U32>}
      hy),
    hnz => (
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) :
        {Bool.pick(List<&2, U32>, _, ys1, List.append(&2, U32, xs1, ys1)) == Bool.pick(List<&2, U32>, _, ys2, List.append(&2, U32, xs2, ys2)) : List<&2, U32>}
      Equal.trans(List<&2, U32>, List.append(&2, U32, xs1, ys1), List.append(&2, U32, xs2, ys1), List.append(&2, U32, xs2, ys2),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, z, ys1), xs1, xs2, hx(hnz)),
        Equal.cong(List<&2, U32>, List<&2, U32>, z => List.append(&2, U32, xs2, z), ys1, ys2, hy))))

def rt.tupa.kids_in_s6_nz_k(+gp: Nat, +x: Hp.Cx, +s6: Cr.Cir.State, +ca: U32, +a: Bk.Term, +foc: U32, +v: Bk.Term,
  +eg: {U32.to_nat(Lg.St.next(s6)) == 1n+gp : Nat},
  ra: {Hp.V.tm(gp, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} & {Hp.V.rc(gp, Lg.St.cells(s6), ca, 0n) == True{} : Bool},
  rv: {Hp.V.tm(gp, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} & {Hp.V.rc(gp, Lg.St.cells(s6), foc, 0n) == True{} : Bool}) ->
  &g:Nat -> ({U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
    ({Hp.V.tm(g, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
     ({Hp.V.rc(g, Lg.St.cells(s6), ca, 0n) == True{} : Bool} &
      ({Hp.V.tm(g, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
       {Hp.V.rc(g, Lg.St.cells(s6), foc, 0n) == True{} : Bool})))):
  match ra rv:
    case Tuple{+ea_gp, hrca_gp} Tuple{+ev_gp, hrcv_gp}:
      Tuple{gp, Tuple{eg, Tuple{ea_gp, Tuple{hrca_gp, Tuple{ev_gp, hrcv_gp}}}}}

def rt.v_beq_refl(b: Bool) -> {Hp.V.beq(b, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The two `when`s of M.ret.tup (Machine/impl.bend), named so the proof can split it
# ---------------------------------------------------------------------------------

def rt.tp.pack_con() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.focus()))),
    Mc.M.when(Mc.M.pair(Mc.R.t2()), Mc.M.when(Mc.M.last(Mc.R.t2()), Mc.M.do([
      Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.t2()))),
      Mc.M.inc(Mc.R.t1()),
      Mc.M.inc(Mc.R.t2()),
      Mc.M.dec(Mc.R.x()),
      Mc.M.dec(Mc.R.focus()),
      Mc.M.make(Mc.R.focus(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.con(), Mc.M.c(1), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2()), Mc.M.c(1))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.t1())), Mc.M.fv(Mc.M.g(Mc.R.t2()))), Mc.M.c(13))), Mc.M.g(Mc.R.t1()), Mc.M.g(Mc.R.t2())),
      Mc.M.set(Mc.R.t4(), Mc.M.c(1))
    ])))])

def rt.tp.pack_wcon() -> Cr.Cir.Stmt:
  Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
    Mc.M.set(Mc.R.t2(), Mc.M.f(3n, Mc.M.g(Mc.R.focus()))),
    Mc.M.when(Mc.M.and(Mc.M.pair(Mc.R.t1()), Mc.M.pair(Mc.R.t2())), Mc.M.when(Mc.M.and(Mc.M.last(Mc.R.t1()), Mc.M.last(Mc.R.t2())), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.f(2n, Mc.M.g(Mc.R.t1()))),
      Mc.M.set(Mc.R.k(), Mc.M.f(2n, Mc.M.g(Mc.R.t2()))),
      Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.p())), Mc.M.c(Mc.T.lab())), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.k())), Mc.M.c(Mc.T.word()))), Mc.M.do([
        Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.p()))),
        Mc.M.set(Mc.R.t2(), Mc.M.f(2n, Mc.M.g(Mc.R.k()))),
        Mc.M.when(Mc.M.and(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.N.true())), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.N.false()))), Mc.M.lt(Mc.M.g(Mc.R.t2()), Mc.M.c(32))), Mc.M.do([
          Mc.M.set(Mc.R.p(), Mc.M.add(Mc.M.g(Mc.R.t2()), Mc.M.c(1))),
          Mc.M.set(Mc.R.k(), Mc.M.or(Mc.M.shl(Mc.M.f(3n, Mc.M.g(Mc.R.k())), Mc.M.c(1)), Mc.M.eq(Mc.M.g(Mc.R.t1()), Mc.M.c(Mc.N.true())))),
          Mc.M.dec(Mc.R.x()),
          Mc.M.dec(Mc.R.focus()),
          Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.p()), Mc.M.c(8)),
            Mc.M.set(Mc.R.focus(), Mc.M.add(Mc.M.c(Mc.I.cache()), Mc.M.g(Mc.R.k()))),
            Mc.M.make(Mc.R.focus(), Mc.M.c(Mc.M.h.word()), Mc.M.g(Mc.R.p()), Mc.M.g(Mc.R.k()))),
          Mc.M.set(Mc.R.t4(), Mc.M.c(1))]))]))])))])

def rt.tp.pack_u32() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.last(Mc.R.focus()), Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.word())), Mc.M.eq(Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Mc.M.c(32))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.f(3n, Mc.M.g(Mc.R.t1()))),
      Mc.M.dec(Mc.R.x()),
      Mc.M.dec(Mc.R.focus()),
      Mc.M.make(Mc.R.focus(), Mc.M.c(Mc.M.h.u32()), Mc.M.g(Mc.R.p()), Mc.M.c(0)),
      Mc.M.set(Mc.R.t4(), Mc.M.c(1))]))]))

def rt.tp.pack_succ() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.last(Mc.R.focus()), Mc.M.do([
    Mc.M.set(Mc.R.t1(), Mc.M.f(2n, Mc.M.g(Mc.R.focus()))),
    Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.t1())), Mc.M.c(Mc.T.nat())), Mc.M.lt(Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Mc.M.c(4294967295))), Mc.M.do([
      Mc.M.set(Mc.R.p(), Mc.M.add(Mc.M.f(2n, Mc.M.g(Mc.R.t1())), Mc.M.c(1))),
      Mc.M.dec(Mc.R.x()),
      Mc.M.dec(Mc.R.focus()),
      Mc.M.make(Mc.R.focus(), Mc.M.c(Mc.M.h.nat()), Mc.M.g(Mc.R.p()), Mc.M.c(0)),
      Mc.M.set(Mc.R.t4(), Mc.M.c(1))]))]))

def rt.tp.arms() -> List<&2, Cr.Cir.Stmt>:
  [
      Mc.M.when(Mc.M.pair(Mc.R.focus()), rt.tp.pack_con()),
      Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
        Mc.M.dec(Mc.R.x()),
        Mc.M.dec(Mc.R.focus()),
        Mc.M.set(Mc.R.focus(), Mc.M.c(Mc.I.wnil())),
        Mc.M.set(Mc.R.t4(), Mc.M.c(1))])),
      Mc.M.when(Mc.M.pair(Mc.R.focus()), rt.tp.pack_wcon()),
      Mc.M.nop(), Mc.M.nop(), Mc.M.nop(), Mc.M.nop(), Mc.M.nop(), Mc.M.nop(),
      Mc.M.when(Mc.M.pair(Mc.R.focus()), rt.tp.pack_u32()),
      Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
        Mc.M.dec(Mc.R.x()),
        Mc.M.dec(Mc.R.focus()),
        Mc.M.set(Mc.R.focus(), Mc.M.c(Mc.I.zero())),
        Mc.M.set(Mc.R.t4(), Mc.M.c(1))])),
      Mc.M.when(Mc.M.pair(Mc.R.focus()), rt.tp.pack_succ())]

def rt.tp.w1() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(1)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab()))), Mc.M.do([
    Mc.M.set(Mc.R.t3(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), rt.tp.arms(),
      Mc.M.nop())]))

def rt.tp.w2() -> Cr.Cir.Stmt:
  Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.t4()), Mc.M.c(0)), Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]))

# Reading a kid one level lower after a make (copied from Codegen/sem_prims.bend, which ret.bend cannot import)
# -------------------------------------------------------------------------------------------------------

def rt.sp.fst(-A: Type, -B: Type, p: A & B) -> A:
  match p:
    case (a, _):
      a

def rt.sp.snd(-A: Type, -B: Type, p: A & B) -> B:
  match p:
    case (_, b):
      b

def rt.sp.elim(-A: Type, -B: A -> Type, -R: Type, p: &a:A -> B(a), k: @a:A -> B(a) -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def rt.sp.pair_elim(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def rt.sp.and_l(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def rt.sp.and_r(+a: Bool, -b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.bool.ff({b == True{} : Bool}, h)

def rt.sp.and_i(+a: Bool, -b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) ->
  {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      K.bool.ff({Bool.and(False{}, b) == True{} : Bool}, ha)

def rt.sp.not_t(a: Bool, +h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)

def rt.sp.some_inj(-A: Data, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => Maybe.default(&2, A, m, a), Some{a}, Some{b}, e)

def rt.sp.none_ne_some(-A: Data, -G: Type, +a: A, +e: {None{} == Some{a} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%e : K.maybe.T(A, _); Unit{}))

def rt.sp.fin_ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rt.sp.fin_tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rt.sp.fin_ff(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rt.sp.fin_tt(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) == Cmp.is_eq(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rt.sp.word_cmp_refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, rt.sp.word_cmp_refl(p, t)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
      {==}
    case 1n+p WCon{True{}, t}:
      %Equal.sym(Cmp, Word.cmp(p, t, t), EQ{}, rt.sp.word_cmp_refl(p, t)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
      {==}

def rt.sp.word_cmp_ok(+n: Nat, +a: Word(n), +b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, +at} WCon{False{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              rt.sp.fin_ff(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{False{}, t}, at, bt, rt.sp.word_cmp_ok(p, at, bt, ht))
        case WCon{False{}, +at} WCon{True{}, +bt}:
          K.bool.ff({WCon{False{}, at} == WCon{True{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp(p, at, bt))), True{}, e), rt.sp.fin_ft(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          K.bool.ff({WCon{True{}, at} == WCon{False{}, bt} : Word(1n+p)},
            Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), False{},
              Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(p, at, bt))), True{}, e), rt.sp.fin_tf(Word.cmp(p, at, bt)))))
        case WCon{True{}, +at} WCon{True{}, +bt}:
          +ht = Equal.trans(Bool, Cmp.is_eq(Word.cmp(p, at, bt)), Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))),
            True{}, Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp(p, at, bt))), Cmp.is_eq(Word.cmp(p, at, bt)),
              rt.sp.fin_tt(Word.cmp(p, at, bt))), e)
          Equal.cong(Word(p), Word(1n+p), t => WCon{True{}, t}, at, bt, rt.sp.word_cmp_ok(p, at, bt, ht))

def rt.sp.u32_eq_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, rt.sp.word_cmp_refl(32n, w)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}

def rt.sp.u32_cmp_eq(a: U32, b: U32, +e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+wa} U32{+wb}:
      Equal.cong(Word(32n), U32, w => U32{w}, wa, wb, rt.sp.word_cmp_ok(32n, wa, wb, e))

def rt.sp.list_app_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, rt.sp.list_app_nil(A, rest))

def rt.sp.u32_get_set_ne(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell, +c: U32,
  +hne: {U32.is_eq(o, c) == False{} : Bool}) ->
  {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c) == Cr.Cir.Cells.get(m, c) : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), c),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, c), v, Cr.Cir.Cells.get(m, c)), Cr.Cir.Cells.get(m, c),
    Lg.cells.get_set(m, o, v, c),
    Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m, c)), U32.is_eq(o, c), False{}, hne))

def rt.sp.nat_le_to_T(a: Nat, b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> N.Le(a, b):
  match a b h:
    case 0n bp _:
      N.le_zero(bp)
    case 1n+ap 0n h:
      K.bool.ff(N.Le(1n+ap, 0n), h)
    case 1n+ap 1n+bp h:
      rt.sp.nat_le_to_T(ap, bp, h)

def rt.sp.nat_add_2(+d: Nat) -> {Nat.add(d, 2n) == 2n+d : Nat}:
  %N.add_zero(d) : {Nat.add(d, 2n) == 2n+_ : Nat}
  %N.add_succ_r(d, 0n) : {Nat.add(d, 2n) == 1n+_ : Nat}
  N.add_succ_r(d, 1n)

def rt.sp.nat_add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+ap:
      +ap0 = ap
      Equal.trans(Nat, 1n+Nat.add(ap0, b), 1n+Nat.add(b, ap0), Nat.add(b, 1n+ap0),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap0, b), Nat.add(b, ap0), rt.sp.nat_add_comm(ap0, b)),
        Equal.sym(Nat, Nat.add(b, 1n+ap0), 1n+Nat.add(b, ap0), N.add_succ_r(b, ap0)))

def rt.sp.tm_size_pos(t: Bk.Term) -> N.Le(1n, Pg.Term.size(t)):
  match t:
    case Bk.Term.Var{_}: N.le_zero(0n)
    case Bk.Term.Ref{_}: N.le_zero(0n)
    case Bk.Term.Ann{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Let{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Typ{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Min{a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.All{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Lam{_, a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.App{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Sig{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Tup{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Prj{a}: N.le_zero(Pg.Term.size(a))
    case Bk.Term.Enu{_}: N.le_zero(0n)
    case Bk.Term.Lab{_}: N.le_zero(0n)
    case Bk.Term.Mat{_, a, b}: N.le_zero(Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
    case Bk.Term.Efq{}: N.le_zero(0n)
    case Bk.Term.Eql{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
    case Bk.Term.Rfl{}: N.le_zero(0n)
    case Bk.Term.Rwt{a, b, c}: N.le_zero(Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))

def rt.sp.keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {z == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r e:
    case False{} Some{+u} e:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        +hc =>
          +e1 : {Some{u} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)
          ({==}, e1),
        +hnc =>
          +e1 : {None{} == Some{t} : Maybe<&2, Bk.Term>} =
            (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)
          rt.sp.none_ne_some(Bk.Term, {False{} == False{} : Bool} & {Some{u} == Some{t} : Maybe<&2, Bk.Term>}, t, e1))
    case True{} _ e:
      rt.sp.none_ne_some(Bk.Term, {True{} == False{} : Bool} & {r == Some{t} : Maybe<&2, Bk.Term>}, t, e)
    case False{} None{} e:
      rt.sp.none_ne_some(Bk.Term, {False{} == False{} : Bool} & {None{} == Some{t} : Maybe<&2, Bk.Term>}, t, e)

def rt.sp.mk1_elim(f: Bk.Term -> Bk.Term, r: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.mk1(f, r) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+er:{r == Some{a} : Maybe<&2, Bk.Term>} -> @+et:{f(a) == t : Bk.Term} -> G) -> G:
  match r e:
    case None{} e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)
    case Some{+a} e:
      k(a, {==}, rt.sp.some_inj(Bk.Term, f(a), t, e))

def rt.sp.mk2_elim(f: Bk.Term -> Bk.Term -> Bk.Term, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.mk2(f, r1, r2) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+b:Bk.Term -> @+e1:{r1 == Some{a} : Maybe<&2, Bk.Term>} ->
     @+e2:{r2 == Some{b} : Maybe<&2, Bk.Term>} -> @+et:{f(a, b) == t : Bk.Term} -> G) -> G:
  match r1 r2 e:
    case Some{+a} Some{+b} e:
      k(a, b, {==}, {==}, rt.sp.some_inj(Bk.Term, f(a, b), t, e))
    case None{} _ e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)
    case Some{_} None{} e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)

def rt.sp.aux_elim(+m: Cr.Cir.Cells, +p: U32, +tg: U32, r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>,
  -f: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.aux(m, p, tg, r1, r2, f) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+b:Bk.Term -> @+e1:{r1 == Some{a} : Maybe<&2, Bk.Term>} ->
     @+e2:{r2 == Some{b} : Maybe<&2, Bk.Term>} -> @+hc:{Hp.V.aux.chk(m, p, tg) == True{} : Bool} ->
     @+ef:{f(a, b) == Some{t} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r1 r2 e:
    case Some{+a} Some{+b} e:
      K.bool.case(Hp.V.aux.chk(m, p, tg), G,
        +hc => k(a, b, {==}, {==}, hc, (%hc : {Bool.pick(Maybe<&2, Bk.Term>, _, f(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)),
        +hnc => rt.sp.none_ne_some(Bk.Term, G, t, (%hnc : {Bool.pick(Maybe<&2, Bk.Term>, _, f(a, b), None{}) == Some{t} : Maybe<&2, Bk.Term>}; e)))
    case None{} _ e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)
    case Some{_} None{} e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)

def rt.sp.bind_elim(r: Maybe<&2, Bk.Term>, f: Bk.Term -> Maybe<&2, Bk.Term>, +t: Bk.Term, -G: Type,
  +e: {Hp.V.bind(r, f) == Some{t} : Maybe<&2, Bk.Term>},
  k: @+a:Bk.Term -> @+er:{r == Some{a} : Maybe<&2, Bk.Term>} -> @+ef:{f(a) == Some{t} : Maybe<&2, Bk.Term>} -> G) -> G:
  match r e:
    case None{} e:
      rt.sp.none_ne_some(Bk.Term, G, t, e)
    case Some{+a} e:
      k(a, {==}, e)

def rt.sp.v_mat_size_eq(mn: Maybe<&2, List<&2, Word(8n)>>, +x1: Bk.Term, +y1: Bk.Term, +x2: Bk.Term, +y2: Bk.Term,
  +t1: Bk.Term, +t2: Bk.Term,
  +ex: {Pg.Term.size(x1) == Pg.Term.size(x2) : Nat}, +ey: {Pg.Term.size(y1) == Pg.Term.size(y2) : Nat},
  +ef1: {Hp.V.mat(mn, Some{x1}, Some{y1}) == Some{t1} : Maybe<&2, Bk.Term>},
  +ef2: {Hp.V.mat(mn, Some{x2}, Some{y2}) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match mn ef1 ef2:
    case None{} ef1 _:
      rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, ef1)
    case Some{+nm} ef1 ef2:
      +et1 = rt.sp.some_inj(Bk.Term, Bk.Term.Mat{nm, x1, y1}, t1, ef1)
      +et2 = rt.sp.some_inj(Bk.Term, Bk.Term.Mat{nm, x2, y2}, t2, ef2)
      %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
      %et2 : {Pg.Term.size(Bk.Term.Mat{nm, x1, y1}) == Pg.Term.size(_) : Nat}
      %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
        {1n+Nat.add(_, Pg.Term.size(y1)) == 1n+Nat.add(Pg.Term.size(x2), Pg.Term.size(y2)) : Nat}
      Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(x2), z), Pg.Term.size(y1), Pg.Term.size(y2), ey)

def rt.sp.v_build_size_eq(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r3a: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r2b: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  +t1: Bk.Term, +t2: Bk.Term,
  h2: @+e1:Nat -> @+e2:Nat -> @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r2a(e1) == Some{u1} : Maybe<&2, Bk.Term>} -> {r2b(e2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  h3: @+e1:Nat -> @+e2:Nat -> @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r3a(e1) == Some{u1} : Maybe<&2, Bk.Term>} -> {r3b(e2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  hp: @+atg:U32 -> @+a1:Nat -> @+b1:Nat -> @+a2:Nat -> @+b2:Nat ->
    @-f1:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> @-f2:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    @+u1:Bk.Term -> @+u2:Bk.Term ->
    {r3pa(atg, a1, b1, f1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    {r3pb(atg, a2, b2, f2) == Some{u2} : Maybe<&2, Bk.Term>} ->
    (@+x1:Bk.Term -> @+y1:Bk.Term -> @+x2:Bk.Term -> @+y2:Bk.Term ->
      {Pg.Term.size(x1) == Pg.Term.size(x2) : Nat} -> {Pg.Term.size(y1) == Pg.Term.size(y2) : Nat} ->
      {f1(x1, y1) == Some{u1} : Maybe<&2, Bk.Term>} -> {f2(x2, y2) == Some{u2} : Maybe<&2, Bk.Term>} ->
      {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}) ->
    {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat},
  +eb1: {Hp.V.build(tg, x, m, c, d1, q, r2a, r3a, r3pa) == Some{t1} : Maybe<&2, Bk.Term>},
  +eb2: {Hp.V.build(tg, x, m, c, d2, q, r2b, r3b, r3pb) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match tg eb1 eb2:
    case 0n eb1 eb2:
      +e1 = rt.sp.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t1, eb1)
      +e2 = rt.sp.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}, t2, eb2)
      %e1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
      %e2 : {1n == Pg.Term.size(_) : Nat}
      {==}
    case 1n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.ref(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t1}, eb1), eb2)))
    case 2n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.Ann{a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.Ann{a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Ann{a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 3n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.Let{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.Let{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Let{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 4n eb1 eb2:
      rt.sp.mk1_elim(a => Bk.Term.Typ{a}, r2a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          rt.sp.mk1_elim(a => Bk.Term.Typ{a}, r2b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Typ{a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2))))
    case 5n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.Min{a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.Min{a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Min{a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 6n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.All{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.All{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.All{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 7n eb1 eb2:
      rt.sp.mk1_elim(a => Bk.Term.Lam{q, a}, r2a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          rt.sp.mk1_elim(a => Bk.Term.Lam{q, a}, r2b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Lam{q, a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(1n+d1, 1n+d2, a1, a2, ea1, ea2))))
    case 8n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.App{q, a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.App{q, a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.App{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 9n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.Sig{q, a, b}, r2a(d1), r3a(1n+d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.Sig{q, a, b}, r2b(d2), r3b(1n+d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Sig{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(1n+d1, 1n+d2, b1, b2, eb1a, eb2a))))
    case 10n eb1 eb2:
      rt.sp.mk2_elim(a => b => Bk.Term.Tup{q, a, b}, r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(a => b => Bk.Term.Tup{q, a, b}, r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Tup{q, a1, b1}) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {1n+Nat.add(_, Pg.Term.size(b1)) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat}
              Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), z), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 11n eb1 eb2:
      rt.sp.mk1_elim(a => Bk.Term.Prj{a}, r2a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +et1 =>
          rt.sp.mk1_elim(a => Bk.Term.Prj{a}, r2b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Bk.Term.Prj{a1}) == Pg.Term.size(_) : Nat}
              Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2))))
    case 12n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.enu(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.enu(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c)), Some{t1}, eb1), eb2)))
    case 13n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1},
          Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))), Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))), Some{t1}, eb1), eb2)))
    case 14n eb1 eb2:
      hp(Mc.T.pair(), d1, d1, d2, d2,
        a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        t1, t2, eb1, eb2,
        +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
          rt.sp.v_mat_size_eq(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), x1, y1, x2, y2, t1, t2, ex, ey, ef1, ef2))
    case 15n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Bk.Term.Efq{}}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Bk.Term.Efq{}}, Some{t1}, eb1), eb2)))
    case 16n eb1 eb2:
      rt.sp.bind_elim(r2a(d1), a => r3pa(Mc.T.pair(), d1, d1, b => T => Some{Bk.Term.Eql{a, b, T}}), t1,
        {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +er1 =>
          rt.sp.bind_elim(r2b(d2), a => r3pb(Mc.T.pair(), d2, d2, b => T => Some{Bk.Term.Eql{a, b, T}}), t2,
            {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +er2 =>
              +esa = h2(d1, d2, a1, a2, ea1, ea2)
              hp(Mc.T.pair(), d1, d1, d2, d2,
                b => T => Some{Bk.Term.Eql{a1, b, T}}, b => T => Some{Bk.Term.Eql{a2, b, T}},
                t1, t2, er1, er2,
                +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
                  +et1 = rt.sp.some_inj(Bk.Term, Bk.Term.Eql{a1, x1, y1}, t1, ef1)
                  +et2 = rt.sp.some_inj(Bk.Term, Bk.Term.Eql{a2, x2, y2}, t2, ef2)
                  %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                  %et2 : {Pg.Term.size(Bk.Term.Eql{a1, x1, y1}) == Pg.Term.size(_) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), esa) :
                    {1n+Nat.add(_, Nat.add(Pg.Term.size(x1), Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
                    {1n+Nat.add(Pg.Term.size(a2), Nat.add(_, Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), z)), Pg.Term.size(y1), Pg.Term.size(y2), ey))))
    case 17n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Bk.Term.Rfl{}}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Bk.Term.Rfl{}}, Some{t1}, eb1), eb2)))
    case 18n eb1 eb2:
      rt.sp.bind_elim(r2a(d1), e => r3pa(Mc.T.rwt_pf(), 2n+d1, d1, P => f => Some{Bk.Term.Rwt{e, P, f}}), t1,
        {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +ea1 => +er1 =>
          rt.sp.bind_elim(r2b(d2), e => r3pb(Mc.T.rwt_pf(), 2n+d2, d2, P => f => Some{Bk.Term.Rwt{e, P, f}}), t2,
            {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +ea2 => +er2 =>
              +esa = h2(d1, d2, a1, a2, ea1, ea2)
              hp(Mc.T.rwt_pf(), 2n+d1, d1, 2n+d2, d2,
                P => f => Some{Bk.Term.Rwt{a1, P, f}}, P => f => Some{Bk.Term.Rwt{a2, P, f}},
                t1, t2, er1, er2,
                +x1 => +y1 => +x2 => +y2 => +ex => +ey => +ef1 => +ef2 =>
                  +et1 = rt.sp.some_inj(Bk.Term, Bk.Term.Rwt{a1, x1, y1}, t1, ef1)
                  +et2 = rt.sp.some_inj(Bk.Term, Bk.Term.Rwt{a2, x2, y2}, t2, ef2)
                  %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
                  %et2 : {Pg.Term.size(Bk.Term.Rwt{a1, x1, y1}) == Pg.Term.size(_) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), esa) :
                    {1n+Nat.add(_, Nat.add(Pg.Term.size(x1), Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  %Equal.sym(Nat, Pg.Term.size(x1), Pg.Term.size(x2), ex) :
                    {1n+Nat.add(Pg.Term.size(a2), Nat.add(_, Pg.Term.size(y1))) == 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), Pg.Term.size(y2))) : Nat}
                  Equal.cong(Nat, Nat, z => 1n+Nat.add(Pg.Term.size(a2), Nat.add(Pg.Term.size(x2), z)), Pg.Term.size(y1), Pg.Term.size(y2), ey))))
    case 19n eb1 eb2:
      +w = Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)),
        Some{Hp.V.word(U32.to_nat(Hp.Fd(2n, m, c)), Hp.Fd(3n, m, c))}, None{})
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, w, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, w, Some{t1}, eb1), eb2)))
    case 20n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Hp.V.u32(Hp.Fd(2n, m, c))}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Hp.V.u32(Hp.Fd(2n, m, c))}, Some{t1}, eb1), eb2)))
    case 21n eb1 eb2:
      Equal.cong(Bk.Term, Nat, Pg.Term.size, t1, t2,
        rt.sp.some_inj(Bk.Term, t1, t2, Equal.trans(Maybe<&2, Bk.Term>, Some{t1}, Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))}, Some{t2},
          Equal.sym(Maybe<&2, Bk.Term>, Some{Hp.V.nat(U32.to_nat(Hp.Fd(2n, m, c)))}, Some{t1}, eb1), eb2)))
    case 22n eb1 eb2:
      rt.sp.mk2_elim(h => tl => Hp.V.con(h, tl), r2a(d1), r3a(d1), t1, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb1,
        +a1 => +b1 => +ea1 => +eb1a => +et1 =>
          rt.sp.mk2_elim(h => tl => Hp.V.con(h, tl), r2b(d2), r3b(d2), t2, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, eb2,
            +a2 => +b2 => +ea2 => +eb2a => +et2 =>
              %et1 : {Pg.Term.size(_) == Pg.Term.size(t2) : Nat}
              %et2 : {Pg.Term.size(Hp.V.con(a1, b1)) == Pg.Term.size(_) : Nat}
              %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(a2), h2(d1, d2, a1, a2, ea1, ea2)) :
                {3n+Nat.add(_, 1n+Nat.add(Pg.Term.size(b1), 1n)) == 3n+Nat.add(Pg.Term.size(a2), 1n+Nat.add(Pg.Term.size(b2), 1n)) : Nat}
              Equal.cong(Nat, Nat, z => 3n+Nat.add(Pg.Term.size(a2), 1n+Nat.add(z, 1n)), Pg.Term.size(b1), Pg.Term.size(b2), h3(d1, d2, b1, b2, eb1a, eb2a))))
    case 23n+_ eb1 _:
      rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, eb1)

def rt.sp.v_tm_size_same_g(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.tm(g, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +h2: {Hp.V.tm(g, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match g h1 h2:
    case 0n h1 _:
      rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, t1, h1)
    case 1n h1 h2:
      +eb1 = rt.sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => a => b => k => None{}) == Some{t1} : Maybe<&2, Bk.Term>},
        rt.sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => a => b => k => None{}),
          x, m, c, d1, t1, h1))
      +eb2 = rt.sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => None{}, e => None{}, tg => a => b => k => None{}) == Some{t2} : Maybe<&2, Bk.Term>},
        rt.sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
            e => None{}, e => None{}, tg => a => b => k => None{}),
          x, m, c, d2, t2, h2))
      rt.sp.v_build_size_eq(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, d2, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => a => b => k => None{},
        e => None{}, e => None{}, tg => a => b => k => None{},
        t1, t2,
        +_ => +_ => +u1 => +u2 => +en => +_ => rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        +_ => +_ => +u1 => +u2 => +en => +_ => rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        +_ => +_ => +_ => +_ => +_ => _ => _ => +u1 => +u2 => +en => +_ => _ => rt.sp.none_ne_some(Bk.Term, {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, u1, en),
        eb1, eb2)
    case 2n++f2 h1 h2:
      +p = Hp.Fd(3n, m, c)
      +eb1 = rt.sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)) == Some{t1} : Maybe<&2, Bk.Term>},
        rt.sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
            e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)),
          x, m, c, d1, t1, h1))
      +eb2 = rt.sp.snd({U32.is_zero(c) == False{} : Bool},
        {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
          e => Hp.V.tm(1n+f2, x, m, p, e),
          tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)) == Some{t2} : Maybe<&2, Bk.Term>},
        rt.sp.keep_some(U32.is_zero(c),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
            e => Hp.V.tm(1n+f2, x, m, p, e),
            tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k)),
          x, m, c, d2, t2, h2))
      rt.sp.v_build_size_eq(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, d2, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e),
        e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => a => b => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b), k),
        t1, t2,
        +e1 => +e2 => +u1 => +u2 => +ea => +eb => rt.sp.v_tm_size_same_g(1n+f2, x, m, Hp.Fd(2n, m, c), e1, e2, u1, u2, ea, eb),
        +e1 => +e2 => +u1 => +u2 => +ea => +eb => rt.sp.v_tm_size_same_g(1n+f2, x, m, p, e1, e2, u1, u2, ea, eb),
        +atg => +a1 => +b1 => +a2 => +b2 => fn1 => fn2 => +u1 => +u2 => +er1 => +er2 => cont =>
          rt.sp.aux_elim(m, p, atg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b1), fn1, u1,
            {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, er1,
            +x1 => +y1 => +ex1 => +ey1 => +_ => +ef1 =>
              rt.sp.aux_elim(m, p, atg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), a2), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), b2), fn2, u2,
                {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}, er2,
                +x2 => +y2 => +ex2 => +ey2 => +_ => +ef2 =>
                  cont(x1, y1, x2, y2,
                    rt.sp.v_tm_size_same_g(f2, x, m, Hp.Fd(2n, m, p), a1, a2, x1, x2, ex1, ex2),
                    rt.sp.v_tm_size_same_g(f2, x, m, Hp.Fd(3n, m, p), b1, b2, y1, y2, ey1, ey2), ef1, ef2))),
        eb1, eb2)

def rt.sp.v_tm_size_eq(+g1: Nat, +g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat, +t1: Bk.Term, +t2: Bk.Term,
  +h1: {Hp.V.tm(g1, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +h2: {Hp.V.tm(g2, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  +h1m = Hp.view.more(g1, g2, x, m, c, d1, t1, h1)
  +h2m0 = Hp.view.more(g2, g1, x, m, c, d2, t2, h2)
  +h2m : {Hp.V.tm(Nat.add(g1, g2), x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>} =
    (%rt.sp.nat_add_comm(g2, g1) : {Hp.V.tm(_, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}; h2m0)
  rt.sp.v_tm_size_same_g(Nat.add(g1, g2), x, m, c, d1, d2, t1, t2, h1m, h2m)

def rt.sp.cell_sz_le(+x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +N: Nat) -> Type:
  (@+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term ->
    {Hp.V.tm(g1, x, m, u, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), N)) &
  (@+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
    {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} ->
    {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, u), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
    {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, u), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
    N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N))

def rt.sp.cell_sz_le_mono(+x: Hp.Cx, +m: Cr.Cir.Cells, +u: U32, +N1: Nat, +N2: Nat,
  +hle: N.Le(N1, N2), h: rt.sp.cell_sz_le(x, m, u, N1)) -> rt.sp.cell_sz_le(x, m, u, N2):
  rt.sp.pair_elim(
    @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, u, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), N1),
    @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
      {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} ->
      {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, u), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
      {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, u), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
      N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N1),
    rt.sp.cell_sz_le(x, m, u, N2), h,
    f1 => f2 =>
      (+g1 => +d1 => +tu => htm => N.le_trans(Pg.Term.size(tu), N1, N2, f1(g1, d1, tu, htm), hle),
       +g1 => +g2 => +d1 => +d2 => +a => +b => +htg => +ha => +hb =>
         N.le_trans(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), N1, N2, f2(g1, g2, d1, d2, a, b, htg, ha, hb), hle)))

def rt.sp.bool_and_false_r(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.sp.v_tag_le18(t: Bk.Term) -> {U32.is_le(Hp.V.tag(t), 18) == True{} : Bool}:
  match t:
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

def rt.sp.v_tm_not_aux(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool}) -> Empty:
  +etg = Hp.view.tag(g, x, m, c, d, t, htm)
  +h2324 : {U32.is_le(23, Hp.Tg(m, c)) == True{} : Bool} =
    K.bool.case(U32.is_eq(Hp.Tg(m, c), 23), {U32.is_le(23, Hp.Tg(m, c)) == True{} : Bool},
      +e23 => (%Equal.sym(U32, Hp.Tg(m, c), 23, rt.sp.u32_cmp_eq(Hp.Tg(m, c), 23, e23)) : {U32.is_le(23, _) == True{} : Bool}; {==}),
      +n23 =>
        +e24 : {U32.is_eq(Hp.Tg(m, c), 24) == True{} : Bool} = (%n23 : {Bool.or(_, U32.is_eq(Hp.Tg(m, c), 24)) == True{} : Bool}; haux)
        %Equal.sym(U32, Hp.Tg(m, c), 24, rt.sp.u32_cmp_eq(Hp.Tg(m, c), 24, e24)) : {U32.is_le(23, _) == True{} : Bool}
        {==})
  +hnot19 : {U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool} =
    K.bool.case(U32.is_le(Hp.Tg(m, c), 22), {U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool},
      +hle => K.bool.ff({U32.is_le(Hp.Tg(m, c), 22) == False{} : Bool}, RP.pr.u32_le_trans(23, Hp.Tg(m, c), 22, h2324, hle)),
      +hnle => hnle)
  +eof : {Hp.V.tag.of(Hp.Tg(m, c)) == Hp.Tg(m, c) : U32} =
    %Equal.sym(Bool, U32.is_le(Hp.Tg(m, c), 22), False{}, hnot19) :
      {Bool.pick(U32, U32.is_le(19, Hp.Tg(m, c)) && _, 10, Hp.Tg(m, c)) == Hp.Tg(m, c) : U32}
    %Equal.sym(Bool, U32.is_le(19, Hp.Tg(m, c)) && False{}, False{}, rt.sp.bool_and_false_r(U32.is_le(19, Hp.Tg(m, c)))) :
      {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == Hp.Tg(m, c) : U32}
    {==}
  +etg2 = Equal.trans(U32, Hp.Tg(m, c), Hp.V.tag.of(Hp.Tg(m, c)), Hp.V.tag(t),
    Equal.sym(U32, Hp.V.tag.of(Hp.Tg(m, c)), Hp.Tg(m, c), eof), etg)
  +h2318 : {U32.is_le(23, 18) == True{} : Bool} =
    RP.pr.u32_le_trans(23, Hp.V.tag(t), 18, (%etg2 : {U32.is_le(23, _) == True{} : Bool}; h2324), rt.sp.v_tag_le18(t))
  K.bool.ff(Empty, h2318)

def rt.sp.v_kid_sz_lt(t: Bk.Term, k: Nat, +tk: Bk.Term, +e: {Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)):
  match t k e:
    case Bk.Term.Ann{+a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Ann{+a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Let{_, +a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Let{_, +a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Typ{+a} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.Min{+a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Min{+a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.All{_, +a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.All{_, +a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Lam{_, +a} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.App{_, +a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.App{_, +a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Sig{_, +a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Sig{_, +a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Tup{_, +a, +b} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Tup{_, +a, +b} 3n e:
      %rt.sp.some_inj(Bk.Term, b, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)))
      N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))
    case Bk.Term.Prj{+a} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Pg.Term.size(a))
      N.le_refl(Pg.Term.size(a))
    case Bk.Term.Eql{+a, +b, +c} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
      N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))
    case Bk.Term.Rwt{+a, +b, +c} 2n e:
      %rt.sp.some_inj(Bk.Term, a, tk, e) : N.Le(1n+Pg.Term.size(_), 1n+Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c))))
      N.le_add_r(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(c)))
    case Bk.Term.Ann{_, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 3n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 3n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 4n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 3n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 3n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 3n+_ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ann{_, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ann{_, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Let{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Typ{_} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Min{_, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.All{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lam{_, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.App{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Sig{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Tup{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Prj{_} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Eql{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 0n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rwt{_, _, _} 1n e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Var{_} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Ref{_} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Enu{_} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Lab{_} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Mat{_, _, _} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Efq{} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)
    case Bk.Term.Rfl{} _ e:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t)), tk, e)

def rt.sp.v_aux_sz_lt(t: Bk.Term, +a: Bk.Term, +b: Bk.Term,
  +ea: {Hp.V.aux.a(t) == Some{a} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.aux.b(t) == Some{b} : Maybe<&2, Bk.Term>}) ->
  N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)):
  match t ea eb:
    case Bk.Term.Mat{_, +h, +m} ea eb:
      %rt.sp.some_inj(Bk.Term, h, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
      %rt.sp.some_inj(Bk.Term, m, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(h), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
      N.le_refl(Nat.add(Pg.Term.size(h), Pg.Term.size(m)))
    case Bk.Term.Eql{+e0, +b0, +T0} ea eb:
      %rt.sp.some_inj(Bk.Term, b0, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0))))
      %rt.sp.some_inj(Bk.Term, T0, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(b0), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0))))
      N.le_add_l(Pg.Term.size(e0), Nat.add(Pg.Term.size(b0), Pg.Term.size(T0)))
    case Bk.Term.Rwt{+e0, +P0, +f0} ea eb:
      %rt.sp.some_inj(Bk.Term, P0, a, ea) : N.Le(1n+Nat.add(Pg.Term.size(_), Pg.Term.size(b)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0))))
      %rt.sp.some_inj(Bk.Term, f0, b, eb) : N.Le(1n+Nat.add(Pg.Term.size(P0), Pg.Term.size(_)), 1n+Nat.add(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0))))
      N.le_add_l(Pg.Term.size(e0), Nat.add(Pg.Term.size(P0), Pg.Term.size(f0)))
    case Bk.Term.Var{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Ref{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Ann{_, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Let{_, _, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Typ{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Min{_, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.All{_, _, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Lam{_, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.App{_, _, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Sig{_, _, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Tup{_, _, _} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Prj{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Enu{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Lab{_} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Efq{} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)
    case Bk.Term.Rfl{} ea _:
      rt.sp.none_ne_some(Bk.Term, N.Le(1n+Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), a, ea)

def rt.sp.v_con_sz_lt_h(+h: Bk.Term, +tl: Bk.Term) -> N.Le(1n+Pg.Term.size(h), Pg.Term.size(Hp.V.con(h, tl))):
  N.le_succ(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
    N.le_succ(Pg.Term.size(h), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
      N.le_add_r(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n))))

def rt.sp.v_con_sz_lt_tl(+h: Bk.Term, +tl: Bk.Term) -> N.Le(1n+Pg.Term.size(tl), Pg.Term.size(Hp.V.con(h, tl))):
  N.le_succ(Pg.Term.size(tl), 1n+Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
    N.le_succ(Pg.Term.size(tl), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
      N.le_trans(Pg.Term.size(tl), 1n+Nat.add(Pg.Term.size(tl), 1n), Nat.add(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)),
        N.le_succ(Pg.Term.size(tl), Nat.add(Pg.Term.size(tl), 1n), N.le_add_r(Pg.Term.size(tl), 1n)),
        N.le_add_l(Pg.Term.size(h), 1n+Nat.add(Pg.Term.size(tl), 1n)))))

def rt.sp.mem_v_app_elim.go(z: Bool, +b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +u: U32, -G: Type,
  +ez: {U32.is_zero(b) == z : Bool},
  +hm: {K.Mem(Hp.V.app(b, xs, rest), u) == True{} : Bool},
  on_xs: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, u) == True{} : Bool} -> G,
  on_r: @+hr:{K.Mem(rest, u) == True{} : Bool} -> G) -> G:
  match z ez:
    case True{} ez:
      on_r((%ez : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), u) == True{} : Bool}; hm))
    case False{} ez:
      +hm2 : {K.Mem(List.append(&2, U32, xs, rest), u) == True{} : Bool} =
        (%ez : {K.Mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), u) == True{} : Bool}; hm)
      RP.pr.mem_app_elim(xs, rest, u, G, hm2, +hx => on_xs(ez, hx), on_r)

def rt.sp.mem_v_app_elim(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +u: U32, -G: Type,
  +hm: {K.Mem(Hp.V.app(b, xs, rest), u) == True{} : Bool},
  on_xs: @+hb:{U32.is_zero(b) == False{} : Bool} -> @+hx:{K.Mem(xs, u) == True{} : Bool} -> G,
  on_r: @+hr:{K.Mem(rest, u) == True{} : Bool} -> G) -> G:
  rt.sp.mem_v_app_elim.go(U32.is_zero(b), b, xs, rest, u, G, {==}, hm, on_xs, on_r)

def rt.sp.chk_not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +p1 = Bool.not(Hp.Fl(m, c, Mc.F.build()))
  +p2 = p1 && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t))
  +p3 = p2 && (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}))
  +p4 = p3 && (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()))
  +p5 = p4 && Hp.V.q.ok(Hp.Qn(m, c), t)
  +p6 = p5 && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  +p7 = p6 && Hp.V.fv.ok(m, c)
  rt.sp.not_t(Hp.Fl(m, c, Mc.F.build()),
    rt.sp.and_l(p1, Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    rt.sp.and_l(p2, Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
    rt.sp.and_l(p3, Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()),
    rt.sp.and_l(p4, Hp.V.q.ok(Hp.Qn(m, c), t),
    rt.sp.and_l(p5, Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    rt.sp.and_l(p6, Hp.V.fv.ok(m, c), rt.sp.and_l(p7, Hp.V.st.ok(m, c), hc))))))))

def rt.sp.v_mask_not_build(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

def rt.sp.v_con_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +htg: {Hp.Tg(m, c) == Mc.T.con() : U32},
  cont: @+hd:Bk.Term -> @+tl:Bk.Term ->
    @+et:{t == Hp.V.con(hd, tl) : Bk.Term} ->
    @+eh:{Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>} ->
    @+etl:{Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>} -> G) -> G:
  rt.sp.elim(Bk.Term, hd => &tl:Bk.Term -> Pair({t == Hp.V.con(hd, tl) : Bk.Term},
    Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
      {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
    G, Hp.view.con(f, x, m, c, d, t, he, htg),
    +hd => p1 =>
      rt.sp.elim(Bk.Term, tl => Pair({t == Hp.V.con(hd, tl) : Bk.Term},
        Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>})),
        G, p1,
        +tl => p2 =>
          RP.pr.p_eq_elim(Bk.Term, t, Hp.V.con(hd, tl),
            Pair({Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d) == Some{hd} : Maybe<&2, Bk.Term>},
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}), G, p2,
            +et => p3 =>
              RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), d), Some{hd},
                {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), d) == Some{tl} : Maybe<&2, Bk.Term>}, G, p3,
                +eh => +etl => cont(hd, tl, et, eh, etl)))))

def rt.sp.v_kid_elim(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hd: {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(k, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool},
  cont: @+tk:Bk.Term ->
    @+evk:{Hp.V.kid(t, k) == Some{tk} : Maybe<&2, Bk.Term>} ->
    @+etk:{Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{tk} : Maybe<&2, Bk.Term>} -> G) -> G:
  RP.pr.vcells_kid_elim(f, x, m, c, d, k, t, G, he, hk, hd,
    +tk => +etk =>
      +evk = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.kid(t, k),
        Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))), Some{tk},
        Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))),
          Hp.V.kid(t, k), Hp.view.kid(f, x, m, c, d, k, t, he, hk, hd)), etk)
      cont(tk, evk, etk))

def rt.sp.v_aux_elim(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, -G: Type,
  +he: {Hp.V.tm(2n+f2, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
  cont: @+ta:Bk.Term -> @+tb:Bk.Term ->
    @+hachk:{Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool} ->
    @+eaa:{Hp.V.aux.a(t) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+ebb:{Hp.V.aux.b(t) == Some{tb} : Maybe<&2, Bk.Term>} ->
    @+ea:{Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} ->
    @+eb:{Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Some{tb} : Maybe<&2, Bk.Term>} -> G) -> G:
  RP.pr.vaux_elim(f2, x, m, c, d, t, G, he, haux,
    +ta => +tb => +hachk => +ea => +eb =>
      p = Hp.view.aux(f2, x, m, c, d, t, he, haux)
      RP.pr.p_eq_elim(Bool, Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)), True{},
        Pair({Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.aux.a(t) : Maybe<&2, Bk.Term>},
          {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}), G, p,
        +_ => p2 =>
          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
            Hp.V.aux.a(t),
            {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.aux.b(t) : Maybe<&2, Bk.Term>}, G, p2,
            +ea0 => +eb0 =>
              +eaa = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.aux.a(t),
                Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta},
                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                  Hp.V.aux.a(t), ea0), ea)
              +ebb = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.aux.b(t),
                Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d), Some{tb},
                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d),
                  Hp.V.aux.b(t), eb0), eb)
              cont(ta, tb, hachk, eaa, ebb, ea, eb))))

def rt.sp.v_aux_tag_is_23_24(t: Bk.Term) ->
  {U32.is_eq(Hp.V.aux.tag(t), Mc.T.pair()) || U32.is_eq(Hp.V.aux.tag(t), Mc.T.rwt_pf()) == True{} : Bool}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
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

def rt.sp.mem_app_or_t(+xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +hm: {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}) ->
  Or({K.Mem(xs, u) == True{} : Bool}, {K.Mem(ys, u) == True{} : Bool}):
  RP.pr.mem_app_elim(xs, ys, u, Or({K.Mem(xs, u) == True{} : Bool}, {K.Mem(ys, u) == True{} : Bool}), hm,
    +hx => Inl{hx}, +hy => Inr{hy})

def rt.sp.v_cells_sz_le_aux_pick(
  +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +ta: Bk.Term, +tb: Bk.Term,
  o: Or({K.Mem(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), u) == True{} : Bool},
        {K.Mem(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), u) == True{} : Bool}),
  +ea: {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) == Some{tb} : Maybe<&2, Bk.Term>},
  +hsz_ab: N.Le(1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t)),
  rec: @+c2:U32 -> @+d2:Nat -> @+t2:Bk.Term ->
    {Hp.V.tm(f20, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
    {K.Mem(Hp.V.cells(f20, m, c2), u) == True{} : Bool} -> rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t2))) ->
  rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match o:
    case Inl{+hm_a}:
      rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(ta), Pg.Term.size(t),
        N.le_trans(Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
          N.le_add_r(Pg.Term.size(ta), Pg.Term.size(tb)),
          N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
        rec(Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, ea, hm_a))
    case Inr{+hm_b}:
      rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tb), Pg.Term.size(t),
        N.le_trans(Pg.Term.size(tb), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
          N.le_add_l(Pg.Term.size(ta), Pg.Term.size(tb)),
          N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
        rec(Hp.Fd(3n, m, p), d, tb, eb, hm_b))

def rt.sp.v_cells_sz_le_aux(f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +htm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +haux: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
  +hm3k: {K.Mem(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), u) == True{} : Bool},
  rec: @+f2:Nat -> @+e:{f == 1n+f2 : Nat} -> @+c2:U32 -> @+d2:Nat -> @+t2:Bk.Term ->
    {Hp.V.tm(f2, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} ->
    {K.Mem(Hp.V.cells(f2, m, c2), u) == True{} : Bool} -> rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t2))) ->
  rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match f htm hm3k rec:
    case 0n htm _ _:
      Empty.absurd(rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), Hp.view.aux_deep(x, m, c, d, t, htm, haux))
    case 1n+f2 htm hm3k rec:
      +f20 = f2
      +p = Hp.Fd(3n, m, c)
      rt.sp.v_aux_elim(f20, x, m, c, d, t, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, haux,
        +ta => +tb => +hachk => +eaa => +ebb => +ea => +eb =>
          +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
          +hmp : {K.Mem(Con{p, List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)))}, u) == True{} : Bool} =
            %rt.sp.list_app_nil(U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p))) :
              {K.Mem(Con{p, List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), _)}, u) == True{} : Bool}
            (%emkp : {K.Mem(Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
              Hp.V.app(U32.and(_, 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []))}, u) == True{} : Bool}; hm3k)
          +hsz_ab = rt.sp.v_aux_sz_lt(t, ta, tb, eaa, ebb)
          K.bool.case(U32.is_eq(p, u), rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
            +hep =>
              +epu = rt.sp.u32_cmp_eq(p, u, hep)
              +hachk_u : {Hp.V.aux.chk(m, u, Hp.V.aux.tag(t)) == True{} : Bool} = (%epu : {Hp.V.aux.chk(m, _, Hp.V.aux.tag(t)) == True{} : Bool}; hachk)
              +htgu = rt.sp.u32_cmp_eq(Hp.Tg(m, u), Hp.V.aux.tag(t),
                rt.sp.and_r(Bool.not(U32.is_zero(u)), U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)),
                  rt.sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)), Bool.not(Hp.Fl(m, u, Mc.F.build())),
                    rt.sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)) && Bool.not(Hp.Fl(m, u, Mc.F.build())), Hp.V.fv.ok(m, u),
                      rt.sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_eq(Hp.Tg(m, u), Hp.V.aux.tag(t)) && Bool.not(Hp.Fl(m, u, Mc.F.build())) && Hp.V.fv.ok(m, u),
                        Hp.V.st.ok(m, u), hachk_u)))))
              +haux_u : {U32.is_eq(Hp.Tg(m, u), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, u), Mc.T.rwt_pf()) == True{} : Bool} =
                (%Equal.sym(U32, Hp.Tg(m, u), Hp.V.aux.tag(t), htgu) : {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                  rt.sp.v_aux_tag_is_23_24(t))
              +ea_u : {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, u), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>} =
                (%epu : {Hp.V.tm(f20, x, m, Hp.Fd(2n, m, _), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Some{ta} : Maybe<&2, Bk.Term>}; ea)
              +eb_u : {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, u), d) == Some{tb} : Maybe<&2, Bk.Term>} =
                (%epu : {Hp.V.tm(f20, x, m, Hp.Fd(3n, m, _), d) == Some{tb} : Maybe<&2, Bk.Term>}; eb)
              (+g1 => +d1 => +tu => htm1 =>
                Empty.absurd(N.Le(Pg.Term.size(tu), Pg.Term.size(t)), rt.sp.v_tm_not_aux(g1, x, m, u, d1, tu, htm1, haux_u)),
               +g1 => +g2 => +d1 => +d2 => +a1 => +b1 => +_ => +ha1 => +hb1 =>
                +esa = rt.sp.v_tm_size_eq(g1, f20, x, m, Hp.Fd(2n, m, u), d1, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), a1, ta, ha1, ea_u)
                +esb = rt.sp.v_tm_size_eq(g2, f20, x, m, Hp.Fd(3n, m, u), d2, d, b1, tb, hb1, eb_u)
                %Equal.sym(Nat, Pg.Term.size(a1), Pg.Term.size(ta), esa) : N.Le(Nat.add(_, Pg.Term.size(b1)), Pg.Term.size(t))
                %Equal.sym(Nat, Pg.Term.size(b1), Pg.Term.size(tb), esb) : N.Le(Nat.add(Pg.Term.size(ta), _), Pg.Term.size(t))
                N.weaken(Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t), hsz_ab)),
            +hnep =>
              +hmpk : {K.Mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p))), u) == True{} : Bool} =
                (%hnep : {Bool.or(_, K.Mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p))), u)) == True{} : Bool}; hmp)
              rt.sp.v_cells_sz_le_aux_pick(f20, x, m, p, d, t, u, ta, tb,
                rt.sp.mem_app_or_t(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), u, hmpk),
                ea, eb, hsz_ab,
                +c2 => +d2 => +t2 => +et2 => +hm2 => rec(f20, {==}, c2, d2, t2, et2, hm2))))

def rt.sp.v_cells_sz_le(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +u: U32,
  +htm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), u) == True{} : Bool}) -> rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)):
  match g htm hm:
    case 0n htm _:
      rt.sp.none_ne_some(Bk.Term, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), t, htm)
    case 1n++f htm hm:
      +hnb = rt.sp.chk_not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, htm))
      +emk = rt.sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hm2 : {K.Mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, u) == True{} : Bool} =
        (%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))}, u) == True{} : Bool}; hm)
      K.bool.case(U32.is_eq(c, u), rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
        +heq =>
          +ecu = rt.sp.u32_cmp_eq(c, u, heq)
          +htm_u : {Hp.V.tm(1n+f, x, m, u, d) == Some{t} : Maybe<&2, Bk.Term>} = (%ecu : {Hp.V.tm(1n+f, x, m, _, d) == Some{t} : Maybe<&2, Bk.Term>}; htm)
          (+g1 => +d1 => +tu => htm1 =>
            %Equal.sym(Nat, Pg.Term.size(tu), Pg.Term.size(t), rt.sp.v_tm_size_eq(g1, 1n+f, x, m, u, d1, d, tu, t, htm1, htm_u)) :
              N.Le(_, Pg.Term.size(t))
            N.le_refl(Pg.Term.size(t)),
           +g1 => +g2 => +d1 => +d2 => +a => +b => +haux => +_ => +_ =>
            Empty.absurd(N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(t)), rt.sp.v_tm_not_aux(1n+f, x, m, u, d, t, htm_u, haux))),
        +hne =>
          +hm_kids : {K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), u) == True{} : Bool} =
            (%hne : {Bool.or(_, K.Mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), u)) == True{} : Bool}; hm2)
          rt.sp.mem_v_app_elim(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), u, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm_kids,
            +hb2 => +hm2k =>
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                +hcon =>
                  rt.sp.v_con_elim(f, x, m, c, d, t, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                    +hh => +htl => +et => +eh => +_ =>
                      rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(hh), Pg.Term.size(t),
                        N.le_rw_r(Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et)),
                          N.weaken(Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), rt.sp.v_con_sz_lt_h(hh, htl))),
                        rt.sp.v_cells_sz_le(f, x, m, Hp.Fd(2n, m, c), d, hh, u, eh, hm2k))),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}
                    {==}
                  rt.sp.v_kid_elim(f, x, m, c, d, 2n, t, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, hb2, hd2,
                    +tk => +evk => +etk =>
                      rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tk), Pg.Term.size(t),
                        N.weaken(Pg.Term.size(tk), Pg.Term.size(t), rt.sp.v_kid_sz_lt(t, 2n, tk, evk)),
                        rt.sp.v_cells_sz_le(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk, u, etk, hm2k)))),
            +hm3a =>
              rt.sp.mem_v_app_elim(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [], u, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm3a,
                +hb3 => +hm3k =>
                  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                    +hcon =>
                      rt.sp.v_con_elim(f, x, m, c, d, t, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                        +hh => +htl => +et => +_ => +etl =>
                          rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(htl), Pg.Term.size(t),
                            N.le_rw_r(Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                              Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et)),
                              N.weaken(Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), rt.sp.v_con_sz_lt_tl(hh, htl))),
                            rt.sp.v_cells_sz_le(f, x, m, Hp.Fd(3n, m, c), d, htl, u, etl, hm3k))),
                    +hncon =>
                      K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)),
                        +haux =>
                          rt.sp.v_cells_sz_le_aux(f, x, m, c, d, t, u, htm, haux, hm3k,
                            +f2 => +ef => +c2 => +d2 => +t2 => +et2 => +hm2a =>
                              rt.sp.v_cells_sz_le(f, x, m, c2, d2, t2, u,
                                (%Equal.sym(Nat, f, 1n+f2, ef) : {Hp.V.tm(_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>};
                                  %N.add_zero(f2) : {Hp.V.tm(1n+_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>}
                                  %N.add_succ_r(f2, 0n) : {Hp.V.tm(_, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>}
                                  Hp.view.more(f2, 1n, x, m, c2, d2, t2, et2)),
                                (%Equal.sym(Nat, f, 1n+f2, ef) : {K.Mem(Hp.V.cells(_, m, c2), u) == True{} : Bool};
                                  %Equal.sym(List<&2, U32>, Hp.V.cells(1n+f2, m, c2), Hp.V.cells(f2, m, c2),
                                    RP.pr.vcells_le(f2, 1n+f2, x, m, c2, d2, t2, N.le_succ(f2, f2, N.le_refl(f2)), et2)) :
                                    {K.Mem(_, u) == True{} : Bool}
                                  hm2a))),
                        +hnaux =>
                          +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                            %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                              {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}
                            %Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}
                            {==}
                          rt.sp.v_kid_elim(f, x, m, c, d, 3n, t, rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), htm, hb3, hd3,
                            +tk => +evk => +etk =>
                              rt.sp.cell_sz_le_mono(x, m, u, Pg.Term.size(tk), Pg.Term.size(t),
                                N.weaken(Pg.Term.size(tk), Pg.Term.size(t), rt.sp.v_kid_sz_lt(t, 3n, tk, evk)),
                                rt.sp.v_cells_sz_le(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk, u, etk, hm3k))))),
                +hm_nil => K.bool.ff(rt.sp.cell_sz_le(x, m, u, Pg.Term.size(t)), hm_nil))))

def rt.sp.all_mem(xs: List<&2, U32>, +S: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      K.Mem(S, x) && rt.sp.all_mem(rest, S)

def rt.sp.all_mem_app_l(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.sp.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) ->
  {rt.sp.all_mem(xs, S) == True{} : Bool}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +xr} h:
      rt.sp.and_i(K.Mem(S, x), rt.sp.all_mem(xr, S),
        rt.sp.and_l(K.Mem(S, x), rt.sp.all_mem(List.append(&2, U32, xr, ys), S), h),
        rt.sp.all_mem_app_l(xr, ys, S, rt.sp.and_r(K.Mem(S, x), rt.sp.all_mem(List.append(&2, U32, xr, ys), S), h)))

def rt.sp.all_mem_app_r(xs: List<&2, U32>, +ys: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.sp.all_mem(List.append(&2, U32, xs, ys), S) == True{} : Bool}) ->
  {rt.sp.all_mem(ys, S) == True{} : Bool}:
  match xs h:
    case Nil{} h:
      h
    case Con{+x, +xr} h:
      rt.sp.all_mem_app_r(xr, ys, S, rt.sp.and_r(K.Mem(S, x), rt.sp.all_mem(List.append(&2, U32, xr, ys), S), h))

def rt.sp.all_mem_v_app_l(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +S: List<&2, U32>,
  +hb: {U32.is_zero(b) == False{} : Bool},
  +h: {rt.sp.all_mem(Hp.V.app(b, xs, rest), S) == True{} : Bool}) ->
  {rt.sp.all_mem(xs, S) == True{} : Bool}:
  +h2 : {rt.sp.all_mem(List.append(&2, U32, xs, rest), S) == True{} : Bool} =
    (%hb : {rt.sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h)
  rt.sp.all_mem_app_l(xs, rest, S, h2)

def rt.sp.all_mem_v_app_r(+b: U32, +xs: List<&2, U32>, +rest: List<&2, U32>, +S: List<&2, U32>,
  +h: {rt.sp.all_mem(Hp.V.app(b, xs, rest), S) == True{} : Bool}) ->
  {rt.sp.all_mem(rest, S) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {rt.sp.all_mem(rest, S) == True{} : Bool},
    +hz => (%hz : {rt.sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h),
    +hnz => rt.sp.all_mem_app_r(xs, rest, S,
      (%hnz : {rt.sp.all_mem(Bool.pick(List<&2, U32>, _, rest, List.append(&2, U32, xs, rest)), S) == True{} : Bool}; h)))

def rt.sp.all_mem_rm(xs: List<&2, U32>, +S: List<&2, U32>, +c: U32,
  +h: {rt.sp.all_mem(xs, S) == True{} : Bool},
  +hnm: {K.Mem(xs, c) == False{} : Bool}) ->
  {rt.sp.all_mem(xs, RP.pr.rm_u32(S, c)) == True{} : Bool}:
  match xs h hnm:
    case Nil{} _ _:
      {==}
    case Con{+x, +xr} h hnm:
      +hx = rt.sp.and_l(K.Mem(S, x), rt.sp.all_mem(xr, S), h)
      +hxr = rt.sp.and_r(K.Mem(S, x), rt.sp.all_mem(xr, S), h)
      +hne = K.bool.case(U32.is_eq(x, c), {U32.is_eq(x, c) == False{} : Bool},
        +ht => K.bool.tf({U32.is_eq(x, c) == False{} : Bool}, (%ht : {Bool.or(_, K.Mem(xr, c)) == False{} : Bool}; hnm)),
        +hf => hf)
      +hnmr : {K.Mem(xr, c) == False{} : Bool} = (%hne : {Bool.or(_, K.Mem(xr, c)) == False{} : Bool}; hnm)
      +hne_cx = RP.pr.u32_ne_sym(x, c, hne)
      +hrmx : {K.Mem(RP.pr.rm_u32(S, c), x) == True{} : Bool} =
        (%Equal.sym(Bool, K.Mem(RP.pr.rm_u32(S, c), x), K.Mem(S, x), RP.pr.rm_mem_ne(S, c, x, hne_cx)) : {_ == True{} : Bool}; hx)
      rt.sp.and_i(K.Mem(RP.pr.rm_u32(S, c), x), rt.sp.all_mem(xr, RP.pr.rm_u32(S, c)), hrmx, rt.sp.all_mem_rm(xr, S, c, hxr, hnmr))

def rt.sp.v_cells_not_self_kid(+g: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +ck: U32, +dk: Nat, +tk: Bk.Term,
  +hc: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {Hp.V.tm(f, x, m, ck, dk) == Some{tk} : Maybe<&2, Bk.Term>},
  +hlt: N.Le(1n+Pg.Term.size(tk), Pg.Term.size(t))) ->
  {K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f, m, ck), c), {K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool},
    +hm =>
      sz = rt.sp.v_cells_sz_le(f, x, m, ck, dk, tk, c, hk, hm)
      +hle = rt.sp.fst(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, c, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(tk)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, c), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, c), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(tk)), sz)(g, d, t, hc)
      Empty.absurd({K.Mem(Hp.V.cells(f, m, ck), c) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(tk), N.le_trans(1n+Pg.Term.size(tk), Pg.Term.size(t), Pg.Term.size(tk), hlt, hle))),
    +hnm => hnm)

def rt.sp.v_cells_not_aux_l(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +da: Nat, +db: Nat, +ta: Bk.Term, +tb: Bk.Term,
  +haux: {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool},
  +ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), da) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), db) == Some{tb} : Maybe<&2, Bk.Term>}) ->
  {K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p), {K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool},
    +hm =>
      sz = rt.sp.v_cells_sz_le(f2, x, m, Hp.Fd(2n, m, p), da, ta, p, ea, hm)
      +hle = rt.sp.snd(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, p, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(ta)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(ta)), sz)(f2, f2, da, db, ta, tb, haux, ea, eb)
      +h1 = N.add_mono(Pg.Term.size(ta), Pg.Term.size(ta), 1n, Pg.Term.size(tb), N.le_refl(Pg.Term.size(ta)), rt.sp.tm_size_pos(tb))
      +h2 = N.le_trans(1n+Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), 1n), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)),
        N.le_succ_add(Pg.Term.size(ta)), h1)
      Empty.absurd({K.Mem(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), p) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(ta), N.le_trans(1n+Pg.Term.size(ta), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(ta), h2, hle))),
    +hnm => hnm)

def rt.sp.v_cells_not_aux_r(+f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +p: U32, +da: Nat, +db: Nat, +ta: Bk.Term, +tb: Bk.Term,
  +haux: {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool},
  +ea: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), da) == Some{ta} : Maybe<&2, Bk.Term>},
  +eb: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), db) == Some{tb} : Maybe<&2, Bk.Term>}) ->
  {K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool}:
  K.bool.case(K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p), {K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool},
    +hm =>
      sz = rt.sp.v_cells_sz_le(f2, x, m, Hp.Fd(3n, m, p), db, tb, p, eb, hm)
      +hle = rt.sp.snd(
        @+g1:Nat -> @+d1:Nat -> @+tu:Bk.Term -> {Hp.V.tm(g1, x, m, p, d1) == Some{tu} : Maybe<&2, Bk.Term>} -> N.Le(Pg.Term.size(tu), Pg.Term.size(tb)),
        @+g1:Nat -> @+g2:Nat -> @+d1:Nat -> @+d2:Nat -> @+a:Bk.Term -> @+b:Bk.Term ->
          {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} ->
          {Hp.V.tm(g1, x, m, Hp.Fd(2n, m, p), d1) == Some{a} : Maybe<&2, Bk.Term>} ->
          {Hp.V.tm(g2, x, m, Hp.Fd(3n, m, p), d2) == Some{b} : Maybe<&2, Bk.Term>} ->
          N.Le(Nat.add(Pg.Term.size(a), Pg.Term.size(b)), Pg.Term.size(tb)), sz)(f2, f2, da, db, ta, tb, haux, ea, eb)
      +h1 = N.add_mono(1n, Pg.Term.size(ta), Pg.Term.size(tb), Pg.Term.size(tb), rt.sp.tm_size_pos(ta), N.le_refl(Pg.Term.size(tb)))
      Empty.absurd({K.Mem(Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), p) == False{} : Bool},
        N.not_succ_le(Pg.Term.size(tb), N.le_trans(1n+Pg.Term.size(tb), Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(tb), h1, hle))),
    +hnm => hnm)

def rt.sp.bind_ext(r: Maybe<&2, Bk.Term>, f: Bk.Term -> Maybe<&2, Bk.Term>, g: Bk.Term -> Maybe<&2, Bk.Term>,
  h: @+a:Bk.Term -> {f(a) == g(a) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.bind(r, f) == Hp.V.bind(r, g) : Maybe<&2, Bk.Term>}:
  match r:
    case None{}: {==}
    case Some{+a}: h(a)

def rt.sp.v_build_ext(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2a: Nat -> Maybe<&2, Bk.Term>, r3a: Nat -> Maybe<&2, Bk.Term>,
  r3pa: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  r2b: Nat -> Maybe<&2, Bk.Term>, r3b: Nat -> Maybe<&2, Bk.Term>,
  r3pb: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  h2: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 1)) == False{} : Bool} ->
    {r2a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) == r2b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) : Maybe<&2, Bk.Term>},
  h3: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 2)) == False{} : Bool} ->
    {Hp.V.has_aux(U32.from_nat(tg)) == False{} : Bool} ->
    {r3a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) == r3b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) : Maybe<&2, Bk.Term>},
  hp: {Hp.V.has_aux(U32.from_nat(tg)) == True{} : Bool} ->
    @+atg:U32 -> @+d1:Nat -> @+d2:Nat -> @-k:(Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) ->
    {d1 == Nat.add(d, Hs.Tbl.bind(atg, 2n)) : Nat} -> {d2 == d : Nat} ->
    {r3pa(atg, d1, d2, k) == r3pb(atg, d1, d2, k) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tg, x, m, c, d, q, r2a, r3a, r3pa) == Hp.V.build(tg, x, m, c, d, q, r2b, r3b, r3pb) : Maybe<&2, Bk.Term>}:
  match tg h2 h3 hp:
    case 0n _ _ _: {==}
    case 1n _ _ _: {==}
    case 2n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Ann{a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 3n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Let{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 4n h2 _ _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Typ{a}, z), r2a(d), r2b(d), e2)
    case 5n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Min{a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Min{a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Min{a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 6n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.All{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 7n h2 _ _:
      +e2 : {r2a(1n+d) == r2b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(1n+_) == r2b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Lam{q, a}, z), r2a(1n+d), r2b(1n+d), e2)
    case 8n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.App{q, a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 9n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(1n+d) == r3b(1n+d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(1n+_) == r3b(1n+_) : Maybe<&2, Bk.Term>}; %N.add_succ_r(d, 0n) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, _, r3a(1n+d)) == Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, r2b(d), r3b(1n+d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Sig{q, a, b}, r2b(d), z), r3a(1n+d), r3b(1n+d), e3)
    case 10n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, _, r3a(d)) == Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, r2b(d), z), r3a(d), r3b(d), e3)
    case 11n h2 _ _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(a => Bk.Term.Prj{a}, z), r2a(d), r2b(d), e2)
    case 12n _ _ _: {==}
    case 13n _ _ _: {==}
    case 14n _ _ hp:
      hp({==}, Mc.T.pair(), d, d, a => b => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Some{a}, Some{b}),
        Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)), {==})
    case 15n _ _ _: {==}
    case 16n h2 _ hp:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) :
        {Hp.V.bind(_, a => r3pa(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}})) ==
          Hp.V.bind(r2b(d), a => r3pb(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}})) : Maybe<&2, Bk.Term>}
      rt.sp.bind_ext(r2b(d),
        a => r3pa(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}),
        a => r3pb(Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}),
        +a => hp({==}, Mc.T.pair(), d, d, b => T => Some{Bk.Term.Eql{a, b, T}}, Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)), {==}))
    case 17n _ _ _: {==}
    case 18n h2 _ hp:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) :
        {Hp.V.bind(_, e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}})) ==
          Hp.V.bind(r2b(d), e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}})) : Maybe<&2, Bk.Term>}
      rt.sp.bind_ext(r2b(d),
        e => r3pa(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        e => r3pb(Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}}),
        +e => hp({==}, Mc.T.rwt_pf(), 2n+d, d, P => f => Some{Bk.Term.Rwt{e, P, f}},
          Equal.sym(Nat, Nat.add(d, 2n), 2n+d, rt.sp.nat_add_2(d)), {==}))
    case 19n _ _ _: {==}
    case 20n _ _ _: {==}
    case 21n _ _ _: {==}
    case 22n h2 h3 _:
      +e2 : {r2a(d) == r2b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r2a(_) == r2b(_) : Maybe<&2, Bk.Term>}; h2({==}))
      +e3 : {r3a(d) == r3b(d) : Maybe<&2, Bk.Term>} = (%N.add_zero(d) : {r3a(_) == r3b(_) : Maybe<&2, Bk.Term>}; h3({==}, {==}))
      %Equal.sym(Maybe<&2, Bk.Term>, r2a(d), r2b(d), e2) : {Hp.V.mk2(h => tl => Hp.V.con(h, tl), _, r3a(d)) == Hp.V.mk2(h => tl => Hp.V.con(h, tl), r2b(d), r3b(d)) : Maybe<&2, Bk.Term>}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(h => tl => Hp.V.con(h, tl), r2b(d), z), r3a(d), r3b(d), e3)
    case 23n+_ _ _ _: {==}

def rt.sp.to_nat_from_nat_le(n: Nat, h: N.Le(n, 22n)) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: {==}
    case 6n _: {==}
    case 7n _: {==}
    case 8n _: {==}
    case 9n _: {==}
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: {==}
    case 14n _: {==}
    case 15n _: {==}
    case 16n _: {==}
    case 17n _: {==}
    case 18n _: {==}
    case 19n _: {==}
    case 20n _: {==}
    case 21n _: {==}
    case 22n _: {==}
    case 23n+p h:
      +p0 = p
      Empty.absurd({U32.to_nat(U32.from_nat(23n+p0)) == 23n+p0 : Nat}, h)

def rt.sp.u32_from_to_nat_le22(+tg: U32, +h: {U32.is_le(tg, 22) == True{} : Bool}) -> {U32.from_nat(U32.to_nat(tg)) == tg : U32}:
  RP.pr.u32_to_nat_inj(U32.from_nat(U32.to_nat(tg)), tg,
    rt.sp.to_nat_from_nat_le(U32.to_nat(tg), RP.pr.u32_le_nat(tg, 22, h)))

def rt.sp.v_keep_none(z: Bool, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat) ->
  {Hp.V.keep(z, None{}, x, m, c, d) == None{} : Maybe<&2, Bk.Term>}:
  match z:
    case False{}: {==}
    case True{}: {==}

def rt.sp.v_build_ge23(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  r2: Nat -> Maybe<&2, Bk.Term>, r3: Nat -> Maybe<&2, Bk.Term>,
  r3p: U32 -> Nat -> Nat -> (Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>) -> Maybe<&2, Bk.Term>,
  h: N.Le(23n, tg)) ->
  {Hp.V.build(tg, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}:
  match tg h:
    case 0n h: Empty.absurd({Hp.V.build(0n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 1n h: Empty.absurd({Hp.V.build(1n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 2n h: Empty.absurd({Hp.V.build(2n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 3n h: Empty.absurd({Hp.V.build(3n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 4n h: Empty.absurd({Hp.V.build(4n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 5n h: Empty.absurd({Hp.V.build(5n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 6n h: Empty.absurd({Hp.V.build(6n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 7n h: Empty.absurd({Hp.V.build(7n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 8n h: Empty.absurd({Hp.V.build(8n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 9n h: Empty.absurd({Hp.V.build(9n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 10n h: Empty.absurd({Hp.V.build(10n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 11n h: Empty.absurd({Hp.V.build(11n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 12n h: Empty.absurd({Hp.V.build(12n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 13n h: Empty.absurd({Hp.V.build(13n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 14n h: Empty.absurd({Hp.V.build(14n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 15n h: Empty.absurd({Hp.V.build(15n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 16n h: Empty.absurd({Hp.V.build(16n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 17n h: Empty.absurd({Hp.V.build(17n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 18n h: Empty.absurd({Hp.V.build(18n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 19n h: Empty.absurd({Hp.V.build(19n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 20n h: Empty.absurd({Hp.V.build(20n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 21n h: Empty.absurd({Hp.V.build(21n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 22n h: Empty.absurd({Hp.V.build(22n, x, m, c, d, q, r2, r3, r3p) == None{} : Maybe<&2, Bk.Term>}, h)
    case 23n+_ _: {==}

def rt.sp.nat_not_le_gt(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> N.Le(1n+b, a):
  match a b h:
    case 0n 0n h: K.bool.tf(N.Le(1n, 0n), h)
    case 0n 1n+bp h: K.bool.tf(N.Le(2n+bp, 0n), h)
    case 1n+ap 0n _: N.le_zero(ap)
    case 1n+ap 1n+bp h: rt.sp.nat_not_le_gt(ap, bp, h)

def rt.sp.v_tm_tg_ge23_absurd(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hge: N.Le(23n, U32.to_nat(Hp.Tg(m, c))),
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}:
  match g et:
    case 0n et: rt.sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t, et)
    case 1n et:
      +eb = rt.sp.v_build_ge23(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{}, hge)
      +en = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), None{}, eb),
        rt.sp.v_keep_none(U32.is_zero(c), x, m, c, d))
      rt.sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t,
        Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(1n, x, m, c, d), Some{t}, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), None{}, en), et))
    case 2n+f2 et:
      +f0 = f2
      +p = Hp.Fd(3n, m, c)
      +eb = rt.sp.v_build_ge23(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f0, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f0, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f0, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f0, x, m, Hp.Fd(3n, m, p), d2), k), hge)
      +en = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f0, x, m, c, d), Hp.V.keep(U32.is_zero(c), None{}, x, m, c, d), None{},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f0, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f0, x, m, p, e),
            tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f0, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f0, x, m, Hp.Fd(3n, m, p), d2), k)), None{}, eb),
        rt.sp.v_keep_none(U32.is_zero(c), x, m, c, d))
      rt.sp.none_ne_some(Bk.Term, {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}, t,
        Equal.trans(Maybe<&2, Bk.Term>, None{}, Hp.V.tm(2n+f0, x, m, c, d), Some{t}, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f0, x, m, c, d), None{}, en), et))

def rt.sp.v_tm_tg_le22(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool}:
  K.bool.case(U32.is_le(Hp.Tg(m, c), 22), {U32.is_le(Hp.Tg(m, c), 22) == True{} : Bool},
    +ht => ht,
    +hf =>
      +hnl : {Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool} =
        K.bool.case(Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n), {Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool},
          +hlt => K.bool.tf({Nat.is_le(U32.to_nat(Hp.Tg(m, c)), 22n) == False{} : Bool},
            Equal.trans(Bool, True{}, U32.is_le(Hp.Tg(m, c), 22), False{},
              Equal.sym(Bool, U32.is_le(Hp.Tg(m, c), 22), True{}, RP.pr.u32_le_of_nat(Hp.Tg(m, c), 22, rt.sp.nat_le_to_T(U32.to_nat(Hp.Tg(m, c)), 22n, hlt))), hf)),
          +hlf => hlf)
      rt.sp.v_tm_tg_ge23_absurd(g, x, m, c, d, t, rt.sp.nat_not_le_gt(U32.to_nat(Hp.Tg(m, c)), 22n, hnl), et))

def rt.sp.v_rc_kid_more(+b: U32, r1: Bool, r2: Bool, h: {r1 == True{} : Bool} -> {r2 == True{} : Bool},
  hk: {Hp.V.rc.kid(b, r1) == True{} : Bool}) -> {Hp.V.rc.kid(b, r2) == True{} : Bool}:
  K.bool.case(U32.is_zero(b), {Hp.V.rc.kid(b, r2) == True{} : Bool},
    +hz => (%Equal.sym(Bool, U32.is_zero(b), True{}, hz) : {Bool.or(_, r2) == True{} : Bool}; {==}),
    +hnz =>
      +hr1 : {r1 == True{} : Bool} = (%hnz : {Bool.or(_, r1) == True{} : Bool}; hk)
      %Equal.sym(Bool, U32.is_zero(b), False{}, hnz) : {Bool.or(_, r2) == True{} : Bool}
      h(hr1))

def rt.sp.v_rc_more(g: Nat, +h: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(Nat.add(g, h), m, c, d) == True{} : Bool}:
  match g hrc:
    case 0n hrc:
      K.bool.ff({Hp.V.rc(h, m, c, d) == True{} : Bool}, hrc)
    case 1n+f hrc:
      +f0 = f
      +mk = Hp.V.mask(m, c)
      K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+Nat.add(f0, h), m, c, d) == True{} : Bool},
        +hz =>
          +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
            (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
          h0,
        +hnz =>
          +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
            (%hnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
          rt.sp.and_i(
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            rt.sp.v_rc_kid_more(U32.and(mk, 1),
              Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              +hr => rt.sp.v_rc_more(f0, h, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), hr),
              rt.sp.and_l(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)),
            rt.sp.v_rc_kid_more(U32.and(mk, 2),
              Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              Hp.V.rc(Nat.add(f0, h), m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
              +hr => rt.sp.v_rc_more(f0, h, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), hr),
              rt.sp.and_r(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f0, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f0, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0))))

def rt.sp.has_aux_elim(+tg: U32, -G: Type, +h: {Hp.V.has_aux(tg) == True{} : Bool},
  on14: @+e:{tg == Mc.T.mat() : U32} -> G,
  on16: @+e:{tg == 16 : U32} -> G,
  on18: @+e:{tg == Mc.T.rwt() : U32} -> G) -> G:
  K.bool.case(U32.is_eq(tg, Mc.T.mat()), G,
    +h14 => on14(rt.sp.u32_cmp_eq(tg, Mc.T.mat(), h14)),
    +hn14 =>
      +h1 : {U32.is_eq(tg, 16) || U32.is_eq(tg, Mc.T.rwt()) == True{} : Bool} =
        (%hn14 : {Bool.or(Bool.or(_, U32.is_eq(tg, 16)), U32.is_eq(tg, Mc.T.rwt())) == True{} : Bool}; h)
      K.bool.case(U32.is_eq(tg, 16), G,
        +h16 => on16(rt.sp.u32_cmp_eq(tg, 16, h16)),
        +hn16 =>
          +h18 : {U32.is_eq(tg, Mc.T.rwt()) == True{} : Bool} = (%hn16 : {Bool.or(_, U32.is_eq(tg, Mc.T.rwt())) == True{} : Bool}; h1)
          on18(rt.sp.u32_cmp_eq(tg, Mc.T.rwt(), h18))))

def rt.sp.v_aux_chk_false(+m: Cr.Cir.Cells, +p: U32, +atg: U32,
  r1: Maybe<&2, Bk.Term>, r2: Maybe<&2, Bk.Term>, -k: Bk.Term -> Bk.Term -> Maybe<&2, Bk.Term>,
  +hf: {Hp.V.aux.chk(m, p, atg) == False{} : Bool}) ->
  {Hp.V.aux(m, p, atg, r1, r2, k) == None{} : Maybe<&2, Bk.Term>}:
  match r1 r2:
    case Some{a} Some{b}:
      %Equal.sym(Bool, Hp.V.aux.chk(m, p, atg), False{}, hf) : {Bool.pick(Maybe<&2, Bk.Term>, _, k(a, b), None{}) == None{} : Maybe<&2, Bk.Term>}
      {==}
    case None{} _: {==}
    case Some{_} None{}: {==}

def rt.sp.p_elim(-A: Type, -B: Type, -G: Type, p: Pair(A, B), k: A -> B -> G) -> G:
  match p:
    case Tuple{a, b}: k(a, b)

def rt.sp.len_zero_nil(xs: List<&2, U32>, h: N.Le(List.length(&2, U32, xs), 0n)) -> {xs == [] : List<&2, U32>}:
  match xs h:
    case Nil{} _: {==}
    case Con{+x, +xr} h: Empty.absurd({Con{x, xr} == [] : List<&2, U32>}, h)

def rt.sp.v_rc_kid2(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hb1: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}:
  +htgz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} =
    K.bool.case(U32.is_zero(Hp.Tg(m, c)), {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
      +hz =>
        +et0 = K.u32.is_zero_t(Hp.Tg(m, c), hz)
        K.bool.tf({U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}, (%et0 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb1)),
      +hnz => hnz)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
    (%emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool};
    (%htgz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc))
  +h1 = rt.sp.and_l(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)
  (%hb1 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; h1)

def rt.sp.v_rc_kid3(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +emk: {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hb2: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}:
  +htgz : {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool} =
    K.bool.case(U32.is_zero(Hp.Tg(m, c)), {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
      +hz =>
        +et0 = K.u32.is_zero_t(Hp.Tg(m, c), hz)
        K.bool.tf({U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}, (%et0 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hb2)),
      +hnz => hnz)
  +mk = Hs.Tbl.mask(Hp.Tg(m, c))
  +h0 : {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool} =
    (%emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool};
    (%htgz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc))
  +h2 = rt.sp.and_r(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), h0)
  (%hb2 : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; h2)

def rt.sp.v_aux_tag_nz(t: Bk.Term) -> {U32.is_zero(Hp.V.aux.tag(t)) == False{} : Bool}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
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

def rt.sp.v_aux_bind3(t: Bk.Term) -> {Hs.Tbl.bind(Hp.V.aux.tag(t), 3n) == 0n : Nat}:
  match t:
    case Bk.Term.Rwt{_, _, _}: {==}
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

def rt.sp.v_rc_aux_kids(+f2: Nat, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term,
  +hachk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
  +hrcp: {Hp.V.rc(1n+f2, m, p, d) == True{} : Bool}) ->
  {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} &
  {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}:
  +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
  RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
    {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} &
    {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}, hachk,
    +etgp => +_ =>
      +hnz : {U32.is_zero(Hp.Tg(m, p)) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_zero(_) == False{} : Bool}; rt.sp.v_aux_tag_nz(t))
      +h0 : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))) &&
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))) == True{} : Bool} =
        (%emkp : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n)))) == True{} : Bool};
        (%hnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), d),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 1), Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 2), Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))))) == True{} : Bool}; hrcp))
      +ha : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool} =
        (%etgp : {Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(_, 2n))) == True{} : Bool};
        rt.sp.and_l(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))),
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))), h0))
      +hb0 : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 3n))) == True{} : Bool} =
        (%etgp : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(_, 3n))) == True{} : Bool};
        rt.sp.and_r(Hp.V.rc(f2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n))),
          Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))), h0))
      +hb : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), d) == True{} : Bool} =
        (%N.add_zero(d) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), _) == True{} : Bool};
        (%rt.sp.v_aux_bind3(t) : {Hp.V.rc(f2, m, Hp.Fd(3n, m, p), Nat.add(d, _)) == True{} : Bool}; hb0))
      (ha, hb))

def rt.sp.v_rc_aux_mk(+k2: Nat, +m: Cr.Cir.Cells, +p: U32, +d: Nat, +t: Bk.Term,
  +hachk: {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
  +ha: {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
  +hb: {Hp.V.rc(k2, m, Hp.Fd(3n, m, p), d) == True{} : Bool}) ->
  {Hp.V.rc(1n+k2, m, p, d) == True{} : Bool}:
  +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
  RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t), {Hp.V.rc(1n+k2, m, p, d) == True{} : Bool}, hachk,
    +etgp => +_ =>
      +hnz : {U32.is_zero(Hp.Tg(m, p)) == False{} : Bool} =
        (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_zero(_) == False{} : Bool}; rt.sp.v_aux_tag_nz(t))
      %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, p)), False{}, hnz) :
        {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, p)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, p)), d),
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 1), Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, p), 2), Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n))))) == True{} : Bool}
      %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
        {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 2n)))) &&
          Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, p), 3n)))) == True{} : Bool}
      %Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(_, 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, Hs.Tbl.bind(_, 3n))) == True{} : Bool}
      %Equal.sym(Nat, Hs.Tbl.bind(Hp.V.aux.tag(t), 3n), 0n, rt.sp.v_aux_bind3(t)) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), Nat.add(d, _)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)) :
        {Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) &&
          Hp.V.rc(k2, m, Hp.Fd(3n, m, p), _) == True{} : Bool}
      rt.sp.and_i(Hp.V.rc(k2, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
        Hp.V.rc(k2, m, Hp.Fd(3n, m, p), d), ha, hb))

def rt.sp.v_shrink_h2(+k20: Nat, +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +etg_nat: {U32.from_nat(U32.to_nat(Hp.Tg(m, c))) == Hp.Tg(m, c) : U32},
  o2: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
    {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
  +hb1: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(U32.to_nat(Hp.Tg(m, c)))), 1)) == False{} : Bool}) ->
  {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) ==
   Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>}:
  match o2:
    case Inl{+hz1}:
      +hb1_tg : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} = (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb1)
      K.bool.tf2({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) ==
        Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>},
        U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)), hz1, hb1_tg)
    case Inr{+e2}:
      (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etg_nat) :
        {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>}; e2)

def rt.sp.v_shrink_build(+k20: Nat, +f20: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +etg_nat: {U32.from_nat(U32.to_nat(Hp.Tg(m, c))) == Hp.Tg(m, c) : U32},
  o2: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == True{} : Bool},
    {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
  o3: Or({U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == True{} : Bool},
    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
        {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
          {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool})))))) ->
  {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)) ==
   Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
    e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
    tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)) : Maybe<&2, Bk.Term>}:
  match o3:
    case Inl{+hz2}:
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +p = Hp.Fd(3n, m, c)
      rt.sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
        tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
        e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
        tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
        +hb1 => rt.sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
        +hb2 => +_ =>
          +hb2_tg : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} = (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hb2)
          K.bool.tf2({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) ==
            Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
            U32.is_zero(U32.and(mk, 2)), hz2, hb2_tg),
        +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
          +hax_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax)
          +hb2_tg : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool} =
            rt.sp.has_aux_elim(Hp.Tg(m, c), {U32.is_zero(U32.and(mk, 2)) == False{} : Bool}, hax_tg,
              +e14 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), e14) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}),
              +e16 => (%Equal.sym(U32, Hp.Tg(m, c), 16, e16) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}),
              +e18 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.rwt(), e18) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}))
          K.bool.tf2({Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
            Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
            U32.is_zero(U32.and(mk, 2)), hz2, hb2_tg))
    case Inr{o3b}:
      match o3b:
        case Inl{p3a}:
          +p = Hp.Fd(3n, m, c)
          rt.sp.p_elim(
            {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
            {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
            {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
             Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
            p3a, +hnax => +e3 =>
              rt.sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                +hb1 => rt.sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
                +_ => +_ => (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etg_nat) :
                  {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>}; e3),
                +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
                  +hax_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax)
                  K.bool.tf2({Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                    Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                    Hp.V.has_aux(Hp.Tg(m, c)), hax_tg, hnax)))
        case Inr{p3b}:
          +p = Hp.Fd(3n, m, c)
          rt.sp.p_elim(
            {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
            Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool})),
            {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
             Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
              e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
              tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
            p3b, +hax0 => q1 => rt.sp.p_elim(
              {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}),
              {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
               Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
              q1, +ea_eq => q2 => rt.sp.p_elim(
                {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool},
                {Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                  tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf)) ==
                 Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                  e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                  tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf)) : Maybe<&2, Bk.Term>},
                q2, +eb_eq => +hachk =>
                  rt.sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                    e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, p, e),
                    tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf),
                    e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, p, e),
                    tg => d1 => d2 => kf => Hp.V.aux(m, p, tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                    +hb1 => rt.sp.v_shrink_h2(k20, f20, x, m, c, d, etg_nat, o2, hb1),
                    +_ => +hnaux =>
                      +hnaux_tg : {Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool} = (%etg_nat : {Hp.V.has_aux(_) == False{} : Bool}; hnaux)
                      K.bool.tf2({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) ==
                        Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
                        Hp.V.has_aux(Hp.Tg(m, c)), hax0, hnaux_tg),
                    +_ => +atg => +d1 => +d2 => kf => +ed1 => +ed2 =>
                      K.bool.case(U32.is_eq(atg, Hp.V.aux.tag(t)),
                        {Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                          Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                        +heq =>
                          +eatg = rt.sp.u32_cmp_eq(atg, Hp.V.aux.tag(t), heq)
                          +ed1t : {d1 == Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)) : Nat} =
                            (%eatg : {d1 == Nat.add(d, Hs.Tbl.bind(_, 2n)) : Nat}; ed1)
                          +ea1 : {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1) : Maybe<&2, Bk.Term>} =
                            (%Equal.sym(Nat, d1, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ed1t) :
                              {Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), _) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), _) : Maybe<&2, Bk.Term>}; ea_eq)
                          +eb1 : {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2) : Maybe<&2, Bk.Term>} =
                            (%Equal.sym(Nat, d2, d, ed2) :
                              {Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), _) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), _) : Maybe<&2, Bk.Term>}; eb_eq)
                          %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), ea1) :
                            {Hp.V.aux(m, p, atg, _, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                              Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>}
                          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), z, kf),
                            Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), eb1),
                        +hne =>
                          RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
                            {Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf) ==
                              Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf) : Maybe<&2, Bk.Term>},
                            hachk,
                            +etgp => +_ =>
                              +hneq_p : {U32.is_eq(Hp.Tg(m, p), atg) == False{} : Bool} =
                                (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_eq(_, atg) == False{} : Bool}; RP.pr.u32_ne_sym(atg, Hp.V.aux.tag(t), hne))
                              +hcf : {Hp.V.aux.chk(m, p, atg) == False{} : Bool} =
                                K.bool.case(U32.is_zero(p), {Hp.V.aux.chk(m, p, atg) == False{} : Bool},
                                  +hzp => (%Equal.sym(Bool, U32.is_zero(p), True{}, hzp) :
                                    {Bool.not(_) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}; {==}),
                                  +hnzp =>
                                    %Equal.sym(Bool, U32.is_zero(p), False{}, hnzp) :
                                      {Bool.not(_) && U32.is_eq(Hp.Tg(m, p), atg) && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}
                                    %Equal.sym(Bool, U32.is_eq(Hp.Tg(m, p), atg), False{}, hneq_p) :
                                      {_ && Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p) && Hp.V.st.ok(m, p) == False{} : Bool}
                                    {==})
                              Equal.trans(Maybe<&2, Bk.Term>,
                                Hp.V.aux(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf), None{},
                                Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf),
                                rt.sp.v_aux_chk_false(m, p, atg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d2), kf, hcf),
                                Equal.sym(Maybe<&2, Bk.Term>, Hp.V.aux(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf), None{},
                                  rt.sp.v_aux_chk_false(m, p, atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d2), kf, hcf)))))))))

def rt.sp.v_tm_shrink_go(k: Nat, +S: List<&2, U32>, g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hlen: N.Le(List.length(&2, U32, S), k),
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool},
  +hall: {rt.sp.all_mem(Hp.V.cells(g, m, c), S) == True{} : Bool}) ->
  Pair({Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(k, m, c, d) == True{} : Bool}):
  match k g hlen et hrc hall:
    case _ 0n _ et _ _:
      Tuple{rt.sp.none_ne_some(Bk.Term, {Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, t, et),
            rt.sp.none_ne_some(Bk.Term, {Hp.V.rc(k, m, c, d) == True{} : Bool}, t, et)}
    case 0n 1n+f hlen _ _ hall:
      +f0 = f
      +hcS = rt.sp.and_l(K.Mem(S, c), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(f0, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(f0, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hle_S1 = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, RP.pr.rm_u32(S, c)), 0n,
        Equal.sym(Nat, 1n+List.length(&2, U32, RP.pr.rm_u32(S, c)), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      Tuple{Empty.absurd({Hp.V.tm(0n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, hle_S1),
            Empty.absurd({Hp.V.rc(0n, m, c, d) == True{} : Bool}, hle_S1)}
    case 1n 1n _ et hrc _:
      Tuple{et, hrc}
    case 1n 2n+f2 hlen et hrc hall:
      +f20 = f2
      +hnb = rt.sp.chk_not_build(x, m, c, d, t, Hp.view.chk(2n+f20, x, m, c, d, t, et))
      +emk = rt.sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hcS = rt.sp.and_l(K.Mem(S, c), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hrestS : {rt.sp.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool} =
        (%emk : {rt.sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool};
        rt.sp.and_r(K.Mem(S, c), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall))
      +S1 = RP.pr.rm_u32(S, c)
      +hle_S1 = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, S1), 1n,
        Equal.sym(Nat, 1n+List.length(&2, U32, S1), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      +etg_nat = rt.sp.u32_from_to_nat_le22(Hp.Tg(m, c), rt.sp.v_tm_tg_le22(2n+f20, x, m, c, d, t, et))
      +eS1 = rt.sp.len_zero_nil(S1, hle_S1)
      +hmk1 : {U32.is_zero(U32.and(mk, 1)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(mk, 1)), {U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          +ht => ht,
          +hf =>
            +h2S = rt.sp.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hf, hrestS)
            +hnotc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool} =
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                +hcon =>
                  rt.sp.v_con_elim(1n+f20, x, m, c, d, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                    et, rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                    +hh => +htl => +et_c => +eh => +_ =>
                      rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), d, hh, et, eh,
                        N.le_rw_r(1n+Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                          rt.sp.v_con_sz_lt_h(hh, htl)))),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}; {==})
                  rt.sp.v_kid_elim(1n+f20, x, m, c, d, 2n, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), c) == False{} : Bool},
                    et, hf, hd2,
                    +tk => +evk => +etk =>
                      rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                        et, etk, rt.sp.v_kid_sz_lt(t, 2n, tk, evk))))
            +h2S1 = rt.sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)
            +h2nil : {K.Mem([], Hp.Fd(2n, m, c)) == True{} : Bool} =
              (%eS1 : {K.Mem(_, Hp.Fd(2n, m, c)) == True{} : Bool};
                rt.sp.and_l(K.Mem(S1, Hp.Fd(2n, m, c)), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(2n, m, c)), 1),
                  Hp.V.cells(f20, m, Hp.Fd(2n, m, Hp.Fd(2n, m, c))),
                  Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(2n, m, c)), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, Hp.Fd(2n, m, c))), [])), S1), h2S1))
            K.bool.ff({U32.is_zero(U32.and(mk, 1)) == True{} : Bool}, h2nil))
      +hmk2 : {U32.is_zero(U32.and(mk, 2)) == True{} : Bool} =
        K.bool.case(U32.is_zero(U32.and(mk, 2)), {U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
          +ht => ht,
          +hf =>
            +h3S0 = rt.sp.all_mem_v_app_r(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hrestS)
            +h3S = rt.sp.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [], S, hf, h3S0)
            +h3hd = rt.sp.and_l(K.Mem(S, Hp.Fd(3n, m, c)), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(3n, m, c)), 1),
              Hp.V.cells(f20, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c))),
              Hp.V.app(U32.and(Hp.V.mask(m, Hp.Fd(3n, m, c)), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c))), [])), S), h3S)
            +hne_c3 : {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool} =
              K.bool.case(U32.is_eq(c, Hp.Fd(3n, m, c)), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool},
                +heq =>
                  +ec3 = rt.sp.u32_cmp_eq(c, Hp.Fd(3n, m, c), heq)
                  K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool},
                    +haux =>
                      rt.sp.v_aux_elim(f20, x, m, c, d, t, {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, et, haux,
                        +ta => +tb => +hachk => +_ => +_ => +_ => +_ =>
                          RP.pr.vaux_chk_parts(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t), {U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, hachk,
                            +etgp => +_ =>
                              +haux_c : {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} =
                                (%Equal.sym(U32, c, Hp.Fd(3n, m, c), ec3) : {U32.is_eq(Hp.Tg(m, _), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, _), Mc.T.rwt_pf()) == True{} : Bool};
                                (%Equal.sym(U32, Hp.Tg(m, Hp.Fd(3n, m, c)), Hp.V.aux.tag(t), etgp) :
                                  {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                                rt.sp.v_aux_tag_is_23_24(t)))
                              Empty.absurd({U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, rt.sp.v_tm_not_aux(2n+f20, x, m, c, d, t, et, haux_c)))),
                    +hnaux =>
                      +hnotc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool} =
                        K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                          +hcon =>
                            rt.sp.v_con_elim(1n+f20, x, m, c, d, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                              et, rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon),
                              +hh => +htl => +et_c => +_ => +etl =>
                                rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(3n, m, c), d, htl, et, etl,
                                  N.le_rw_r(1n+Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                                    Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                                    rt.sp.v_con_sz_lt_tl(hh, htl)))),
                          +hncon =>
                            +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                              (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                                {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool};
                              (%Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}; {==}))
                            rt.sp.v_kid_elim(1n+f20, x, m, c, d, 3n, t, {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == False{} : Bool},
                              et, hf, hd3,
                              +tk => +evk => +etk =>
                                rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                                  et, etk, rt.sp.v_kid_sz_lt(t, 3n, tk, evk))))
                      +hmc : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c) == True{} : Bool} =
                        (%Equal.sym(U32, c, Hp.Fd(3n, m, c), ec3) : {K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), _) == True{} : Bool};
                          RP.pr.vcells_head_mem(1n+f20, m, Hp.Fd(3n, m, c), N.le_zero(f20)))
                      K.bool.tf2({U32.is_eq(c, Hp.Fd(3n, m, c)) == False{} : Bool}, K.Mem(Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), c), hmc, hnotc)),
                +hne => hne)
            +h3S1 : {K.Mem(S1, Hp.Fd(3n, m, c)) == True{} : Bool} =
              (%Equal.sym(Bool, K.Mem(S1, Hp.Fd(3n, m, c)), K.Mem(S, Hp.Fd(3n, m, c)), RP.pr.rm_mem_ne(S, c, Hp.Fd(3n, m, c), hne_c3)) : {_ == True{} : Bool}; h3hd)
            +h3nil : {K.Mem([], Hp.Fd(3n, m, c)) == True{} : Bool} = (%eS1 : {K.Mem(_, Hp.Fd(3n, m, c)) == True{} : Bool}; h3S1)
            K.bool.ff({U32.is_zero(U32.and(mk, 2)) == True{} : Bool}, h3nil))
      +eb = rt.sp.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{},
        e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k),
        +h1 => K.bool.tf({None{} == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 2n))) : Maybe<&2, Bk.Term>},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 1)), False{}, Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hmk1),
            (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; h1))),
        +h2 => +_ => K.bool.tf({None{} == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(U32.from_nat(U32.to_nat(Hp.Tg(m, c))), 3n))) : Maybe<&2, Bk.Term>},
          Equal.trans(Bool, True{}, U32.is_zero(U32.and(mk, 2)), False{}, Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hmk2),
            (%etg_nat : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; h2))),
        +hax => +atg => +d1 => +d2 => kf => +_ => +_ =>
          rt.sp.has_aux_elim(Hp.Tg(m, c),
            {None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
            (%etg_nat : {Hp.V.has_aux(_) == True{} : Bool}; hax),
            +e14 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e14 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2)),
            +e16 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e16 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2)),
            +e18 => K.bool.ff({None{} == Hp.V.aux(m, Hp.Fd(3n, m, c), atg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf) : Maybe<&2, Bk.Term>},
              (%e18 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == True{} : Bool}; hmk2))))
      +et1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n, x, m, c, d), Hp.V.tm(2n+f20, x, m, c, d), Some{t},
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}),
          Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
            e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), eb), et)
      +hrc1 : {Hp.V.rc(1n, m, c, d) == True{} : Bool} =
        K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n, m, c, d) == True{} : Bool},
          +hz =>
            +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
              (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+f20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
            (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
              {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), False{}) && Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), False{})) == True{} : Bool}; h0),
          +hnz =>
            %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
              {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), False{}) && Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), False{})) == True{} : Bool}
            %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
              {Hp.V.rc.kid(U32.and(_, 1), False{}) && Hp.V.rc.kid(U32.and(_, 2), False{}) == True{} : Bool}
            %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hmk1) :
              {Bool.or(_, False{}) && Bool.or(U32.is_zero(U32.and(mk, 2)), False{}) == True{} : Bool}
            %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hmk2) : {Bool.or(_, False{}) == True{} : Bool}
            {==})
      Tuple{et1, hrc1}
    case 2n+k2 1n _ et hrc _:
      +k20 = k2
      Tuple{Hp.view.more(1n, 1n+k20, x, m, c, d, t, et), rt.sp.v_rc_more(1n, 1n+k20, m, c, d, hrc)}
    case 2n+k2 2n+f2 hlen et hrc hall:
      +k20 = k2
      +f20 = f2
      +hnb = rt.sp.chk_not_build(x, m, c, d, t, Hp.view.chk(2n+f20, x, m, c, d, t, et))
      +emk = rt.sp.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hcS = rt.sp.and_l(K.Mem(S, c), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall)
      +hrestS : {rt.sp.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool} =
        (%emk : {rt.sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(_, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S) == True{} : Bool};
        rt.sp.and_r(K.Mem(S, c), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), [])), S), hall))
      +S1 = RP.pr.rm_u32(S, c)
      +hle_S1 : N.Le(List.length(&2, U32, S1), 1n+k20) = N.le_rw_l(List.length(&2, U32, S), 1n+List.length(&2, U32, S1), 2n+k20,
        Equal.sym(Nat, 1n+List.length(&2, U32, S1), List.length(&2, U32, S), RP.pr.rm_len_mem(S, c, hcS)), hlen)
      +etg_nat = rt.sp.u32_from_to_nat_le22(Hp.Tg(m, c), rt.sp.v_tm_tg_le22(2n+f20, x, m, c, d, t, et))
      r2 : Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
          {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}) =
        K.bool.case(U32.is_zero(U32.and(mk, 1)),
          Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
            {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
            {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}),
          +hz1 => Tuple{Inl{hz1}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; {==})},
          +hb1 =>
            +h2S = rt.sp.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, Hp.Fd(3n, m, c)), []), S, hb1, hrestS)
            +hrc2 = rt.sp.v_rc_kid2(1n+f20, m, c, d, emk, hrc, hb1)
            p2 : Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}) =
              K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
                Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                  {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                +hcon =>
                  +ec = rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon)
                  +ed2 : {Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)) == d : Nat} =
                    (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.con(), ec) : {Nat.add(d, Hs.Tbl.bind(_, 2n)) == d : Nat}; N.add_zero(d))
                  rt.sp.v_con_elim(1n+f20, x, m, c, d, t,
                    Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                    et, ec,
                    +hh => +htl => +et_c => +eh => +_ =>
                      +hnotc = rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), d, hh, et, eh,
                        N.le_rw_r(1n+Pg.Term.size(hh), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                          Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                          rt.sp.v_con_sz_lt_h(hh, htl)))
                      RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), d), Some{hh},
                        {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), d) == True{} : Bool},
                        Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                        rt.sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, Hp.Fd(2n, m, c), d, hh, hle_S1, eh,
                          (%ed2 : {Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), _) == True{} : Bool}; hrc2),
                          rt.sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)),
                        +etk => +hrck =>
                          Tuple{(%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), d, ed2) :
                              {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), _) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), _) : Maybe<&2, Bk.Term>};
                            Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), d), Some{hh}, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), d),
                              etk, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), d), Some{hh}, eh))),
                           (%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), d, ed2) : {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), _) == True{} : Bool}; hrck)})),
                +hncon =>
                  +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(2n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                    (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) : {Bool.not(_) && True{} == True{} : Bool}; {==})
                  rt.sp.v_kid_elim(1n+f20, x, m, c, d, 2n, t,
                    Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                    et, hb1, hd2,
                    +tk => +evk => +etk =>
                      +hnotc = rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                        et, etk, rt.sp.v_kid_sz_lt(t, 2n, tk, evk))
                      RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{tk},
                        {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
                        Pair({Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool}),
                        rt.sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), tk,
                          hle_S1, etk, hrc2, rt.sp.all_mem_rm(Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)), S, c, h2S, hnotc)),
                        +etk2 => +hrck2 =>
                          Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                            Some{tk}, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
                            etk2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))), Some{tk}, etk)),
                           hrck2})))
            RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))),
              {Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == True{} : Bool},
              Pair(Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
                {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}),
              p2, +et2 => +hr2 =>
                Tuple{Inr{et2}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hb1) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; hr2)}))
      r3 : Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
          Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
              {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
             Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
              Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
               Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
          {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}) =
        K.bool.case(U32.is_zero(U32.and(mk, 2)),
          Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                  {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
            {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
          +hz2 => Tuple{Inl{hz2}, (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) : {Bool.or(_, Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; {==})},
          +hb2 =>
            +p = Hp.Fd(3n, m, c)
            +h3S0 = rt.sp.all_mem_v_app_r(U32.and(mk, 1), Hp.V.cells(1n+f20, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(1n+f20, m, p), []), S, hrestS)
            +h3S = rt.sp.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(1n+f20, m, p), [], S, hb2, h3S0)
            +hrc3 = rt.sp.v_rc_kid3(1n+f20, m, c, d, emk, hrc, hb2)
            K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)),
              Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                    {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                   Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                    Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                     Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                      {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
              +haux =>
                +ebind3 : {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat} =
                  rt.sp.has_aux_elim(Hp.Tg(m, c), {Hs.Tbl.bind(Hp.Tg(m, c), 3n) == 0n : Nat}, haux,
                    +e14 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.mat(), e14) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
                    +e16 => (%Equal.sym(U32, Hp.Tg(m, c), 16, e16) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}),
                    +e18 => (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.rwt(), e18) : {Hs.Tbl.bind(_, 3n) == 0n : Nat}; {==}))
                +hrcp : {Hp.V.rc(1n+f20, m, p, d) == True{} : Bool} =
                  (%N.add_zero(d) : {Hp.V.rc(1n+f20, m, p, _) == True{} : Bool};
                  (%ebind3 : {Hp.V.rc(1n+f20, m, p, Nat.add(d, _)) == True{} : Bool}; hrc3))
                rt.sp.v_aux_elim(f20, x, m, c, d, t,
                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                  et, haux,
                  +ta => +tb => +hachk => +eaa => +ebb => +ea => +eb =>
                    +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
                    +hpS = rt.sp.and_l(K.Mem(S, p), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, p), 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                      Hp.V.app(U32.and(Hp.V.mask(m, p), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S), h3S)
                    +hpkidsS : {rt.sp.all_mem(List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S) == True{} : Bool} =
                      (%emkp : {rt.sp.all_mem(Hp.V.app(U32.and(_, 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        Hp.V.app(U32.and(_, 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S) == True{} : Bool};
                      rt.sp.and_r(K.Mem(S, p), rt.sp.all_mem(Hp.V.app(U32.and(Hp.V.mask(m, p), 1), Hp.V.cells(f20, m, Hp.Fd(2n, m, p)),
                        Hp.V.app(U32.and(Hp.V.mask(m, p), 2), Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [])), S), h3S))
                    +haS = rt.sp.all_mem_app_l(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []), S, hpkidsS)
                    +hbS = rt.sp.all_mem_app_l(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), [], S,
                      rt.sp.all_mem_app_r(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), []), S, hpkidsS))
                    RP.pr.vaux_chk_parts(m, p, Hp.V.aux.tag(t),
                      Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                        Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                            {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                           Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                            Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                             Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                              {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                        {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                      hachk,
                      +etgp => +_ =>
                        +haux_p : {U32.is_eq(Hp.Tg(m, p), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, p), Mc.T.rwt_pf()) == True{} : Bool} =
                          (%Equal.sym(U32, Hp.Tg(m, p), Hp.V.aux.tag(t), etgp) : {U32.is_eq(_, Mc.T.pair()) || U32.is_eq(_, Mc.T.rwt_pf()) == True{} : Bool};
                            rt.sp.v_aux_tag_is_23_24(t))
                        +hne_cp : {U32.is_eq(c, p) == False{} : Bool} =
                          K.bool.case(U32.is_eq(c, p), {U32.is_eq(c, p) == False{} : Bool},
                            +heq =>
                              +ecp = rt.sp.u32_cmp_eq(c, p, heq)
                              +haux_c : {U32.is_eq(Hp.Tg(m, c), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, c), Mc.T.rwt_pf()) == True{} : Bool} =
                                (%Equal.sym(U32, c, p, ecp) : {U32.is_eq(Hp.Tg(m, _), Mc.T.pair()) || U32.is_eq(Hp.Tg(m, _), Mc.T.rwt_pf()) == True{} : Bool}; haux_p)
                              Empty.absurd({U32.is_eq(c, p) == False{} : Bool}, rt.sp.v_tm_not_aux(2n+f20, x, m, c, d, t, et, haux_c)),
                            +hne => hne)
                        +hpS1 : {K.Mem(S1, p) == True{} : Bool} =
                          (%Equal.sym(Bool, K.Mem(S1, p), K.Mem(S, p), RP.pr.rm_mem_ne(S, c, p, hne_cp)) : {_ == True{} : Bool}; hpS)
                        +S2 = RP.pr.rm_u32(S1, p)
                        +hle_S2 : N.Le(List.length(&2, U32, S2), k20) =
                          N.le_rw_l(List.length(&2, U32, S1), 1n+List.length(&2, U32, S2), 1n+k20,
                            Equal.sym(Nat, 1n+List.length(&2, U32, S2), List.length(&2, U32, S1), RP.pr.rm_len_mem(S1, p, hpS1)), hle_S1)
                        +hsz_ab = rt.sp.v_aux_sz_lt(t, ta, tb, eaa, ebb)
                        +hsz_a = N.le_trans(1n+Pg.Term.size(ta), 1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
                          N.le_add_r(Pg.Term.size(ta), Pg.Term.size(tb)), hsz_ab)
                        +hsz_b = N.le_trans(1n+Pg.Term.size(tb), 1n+Nat.add(Pg.Term.size(ta), Pg.Term.size(tb)), Pg.Term.size(t),
                          N.le_add_l(Pg.Term.size(ta), Pg.Term.size(tb)), hsz_ab)
                        +hanotc = rt.sp.v_cells_not_self_kid(2n+f20, f20, x, m, c, d, t, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, et, ea, hsz_a)
                        +hbnotc = rt.sp.v_cells_not_self_kid(2n+f20, f20, x, m, c, d, t, Hp.Fd(3n, m, p), d, tb, et, eb, hsz_b)
                        +hanotp = rt.sp.v_cells_not_aux_l(f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), d, ta, tb, haux_p, ea, eb)
                        +hbnotp = rt.sp.v_cells_not_aux_r(f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), d, ta, tb, haux_p, ea, eb)
                        +haS2 = rt.sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), S1, p, rt.sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(2n, m, p)), S, c, haS, hanotc), hanotp)
                        +hbS2 = rt.sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), S1, p, rt.sp.all_mem_rm(Hp.V.cells(f20, m, Hp.Fd(3n, m, p)), S, c, hbS, hbnotc), hbnotp)
                        rt.sp.pair_elim(
                          {Hp.V.rc(f20, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
                          {Hp.V.rc(f20, m, Hp.Fd(3n, m, p), d) == True{} : Bool},
                          Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                  {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                            {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                          rt.sp.v_rc_aux_kids(f20, m, p, d, t, hachk, hrcp),
                          +hrca => +hrcb =>
                            RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta},
                              {Hp.V.rc(k20, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == True{} : Bool},
                              Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                                Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                    {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                                   Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                    Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                     Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                      {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                                {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                              rt.sp.v_tm_shrink_go(k20, S2, f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, hle_S2, ea, hrca, haS2),
                              +eta2 => +hrca2 =>
                                RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d), Some{tb},
                                  {Hp.V.rc(k20, m, Hp.Fd(3n, m, p), d) == True{} : Bool},
                                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                                  rt.sp.v_tm_shrink_go(k20, S2, f20, x, m, Hp.Fd(3n, m, p), d, tb, hle_S2, eb, hrcb, hbS2),
                                  +etb2 => +hrcb2 =>
                                    +hrcp2 = rt.sp.v_rc_aux_mk(k20, m, p, d, t, hachk, hrca2, hrcb2)
                                    +hrcp2_b : {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool} =
                                      (%Equal.sym(Nat, Hs.Tbl.bind(Hp.Tg(m, c), 3n), 0n, ebind3) : {Hp.V.rc(1n+k20, m, p, Nat.add(d, _)) == True{} : Bool};
                                      (%Equal.sym(Nat, Nat.add(d, 0n), d, N.add_zero(d)) : {Hp.V.rc(1n+k20, m, p, _) == True{} : Bool}; hrcp2))
                                    Tuple{Inr{Inr{Tuple{haux, Tuple{
                                      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                                        Some{ta}, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))),
                                        eta2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))), Some{ta}, ea)),
                                      Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d),
                                        Some{tb}, Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d),
                                        etb2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d), Some{tb}, eb)),
                                       hachk}}}}},
                                     (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hb2) :
                                       {Bool.or(_, Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; hrcp2_b)}))))),
              +hnaux =>
                p3 : Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                    {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}) =
                  K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()),
                    Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                      {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                    +hcon =>
                      +ec = rt.sp.u32_cmp_eq(Hp.Tg(m, c), Mc.T.con(), hcon)
                      +ed3 : {Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)) == d : Nat} =
                        (%Equal.sym(U32, Hp.Tg(m, c), Mc.T.con(), ec) : {Nat.add(d, Hs.Tbl.bind(_, 3n)) == d : Nat}; N.add_zero(d))
                      rt.sp.v_con_elim(1n+f20, x, m, c, d, t,
                        Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                        et, ec,
                        +hh => +htl => +et_c => +_ => +etl =>
                          +hnotc = rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, p, d, htl, et, etl,
                            N.le_rw_r(1n+Pg.Term.size(htl), Pg.Term.size(Hp.V.con(hh, htl)), Pg.Term.size(t),
                              Equal.sym(Nat, Pg.Term.size(t), Pg.Term.size(Hp.V.con(hh, htl)), Equal.cong(Bk.Term, Nat, Pg.Term.size, t, Hp.V.con(hh, htl), et_c)),
                              rt.sp.v_con_sz_lt_tl(hh, htl)))
                          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, d), Some{htl},
                            {Hp.V.rc(1n+k20, m, p, d) == True{} : Bool},
                            Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                              {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                            rt.sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, p, d, htl, hle_S1, etl,
                              (%ed3 : {Hp.V.rc(1n+f20, m, p, _) == True{} : Bool}; hrc3),
                              rt.sp.all_mem_rm(Hp.V.cells(1n+f20, m, p), S, c, h3S, hnotc)),
                            +etk => +hrck =>
                              Tuple{(%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), d, ed3) :
                                  {Hp.V.tm(1n+k20, x, m, p, _) == Hp.V.tm(1n+f20, x, m, p, _) : Maybe<&2, Bk.Term>};
                                Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, d), Some{htl}, Hp.V.tm(1n+f20, x, m, p, d),
                                  etk, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, p, d), Some{htl}, etl))),
                               (%Equal.sym(Nat, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), d, ed3) : {Hp.V.rc(1n+k20, m, p, _) == True{} : Bool}; hrck)})),
                    +hncon =>
                      +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(Nat.is_eq(3n, 3n) && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
                        (%Equal.sym(Bool, U32.is_eq(Hp.Tg(m, c), Mc.T.con()), False{}, hncon) :
                          {Bool.not(_) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool};
                        (%Equal.sym(Bool, Hp.V.has_aux(Hp.Tg(m, c)), False{}, hnaux) : {Bool.not(_) == True{} : Bool}; {==}))
                      rt.sp.v_kid_elim(1n+f20, x, m, c, d, 3n, t,
                        Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                          {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                        et, hb2, hd3,
                        +tk => +evk => +etk =>
                          +hnotc = rt.sp.v_cells_not_self_kid(2n+f20, 1n+f20, x, m, c, d, t, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                            et, etk, rt.sp.v_kid_sz_lt(t, 3n, tk, evk))
                          RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{tk},
                            {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool},
                            Pair({Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>},
                              {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool}),
                            rt.sp.v_tm_shrink_go(1n+k20, S1, 1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), tk,
                              hle_S1, etk, hrc3, rt.sp.all_mem_rm(Hp.V.cells(1n+f20, m, p), S, c, h3S, hnotc)),
                            +etk2 => +hrck2 =>
                              Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                                Some{tk}, Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                                etk2, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))), Some{tk}, etk)),
                               hrck2})))
                RP.pr.p_eq_elim(Maybe<&2, Bk.Term>, Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                  Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))),
                  {Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == True{} : Bool},
                  Pair(Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
                    Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                        {Hp.V.tm(1n+k20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
                       Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                        Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                         Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, p), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, p), d) : Maybe<&2, Bk.Term>},
                          {Hp.V.aux.chk(m, p, Hp.V.aux.tag(t)) == True{} : Bool}))))),
                    {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}),
                  p3, +et3 => +hr3 =>
                    Tuple{Inr{Inl{Tuple{hnaux, et3}}},
                      (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hb2) :
                        {Bool.or(_, Hp.V.rc(1n+k20, m, p, Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; hr3)})))
      rt.sp.p_elim(
        Or({U32.is_zero(U32.and(mk, 1)) == True{} : Bool},
          {Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n))) : Maybe<&2, Bk.Term>}),
        {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool},
        Pair({Hp.V.tm(2n+k20, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool}),
        r2, o2 => +hrk1 =>
        rt.sp.p_elim(
          Or({U32.is_zero(U32.and(mk, 2)) == True{} : Bool},
            Or(Pair({Hp.V.has_aux(Hp.Tg(m, c)) == False{} : Bool},
                {Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) == Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))) : Maybe<&2, Bk.Term>}),
               Pair({Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool},
                Pair({Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) == Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n))) : Maybe<&2, Bk.Term>},
                 Pair({Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) == Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d) : Maybe<&2, Bk.Term>},
                  {Hp.V.aux.chk(m, Hp.Fd(3n, m, c), Hp.V.aux.tag(t)) == True{} : Bool}))))),
          {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool},
          Pair({Hp.V.tm(2n+k20, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}, {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool}),
          r3, o3 => +hrk2 =>
          +eb = rt.sp.v_shrink_build(k20, f20, x, m, c, d, t, etg_nat, o2, o3)
          +et_k = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(2n+k20, x, m, c, d), Hp.V.tm(2n+f20, x, m, c, d), Some{t},
            Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+k20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+k20, x, m, Hp.Fd(3n, m, c), e),
                tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(k20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(k20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)),
              Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
                e => Hp.V.tm(1n+f20, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f20, x, m, Hp.Fd(3n, m, c), e),
                tg => d1 => d2 => kf => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f20, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f20, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), kf)), eb), et)
          +hrc_k : {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool} =
            K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(2n+k20, m, c, d) == True{} : Bool},
              +hz =>
                +h0 : {U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d) == True{} : Bool} =
                  (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+f20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+f20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; hrc)
                (%Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
                  {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}; h0),
              +hnz =>
                %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
                  {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
                %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
                  {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
                    Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
                rt.sp.and_i(
                  Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(1n+k20, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
                  Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(1n+k20, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
                  hrk1, hrk2))
          Tuple{et_k, hrc_k}))

def rt.sp.range_u32(n: Nat, +a: U32) -> List<&2, U32>:
  match n:
    case 0n: []
    case 1n+p: Con{a, rt.sp.range_u32(p, U32.inc(a))}

def rt.sp.nat_le_ne_lt(a: Nat, b: Nat, hle: N.Le(a, b), hne: {Nat.is_eq(a, b) == False{} : Bool}) -> N.Le(1n+a, b):
  match a b hle hne:
    case 0n 0n _ hne: K.bool.tf(N.Le(1n, 0n), hne)
    case 0n 1n+bp _ _: N.le_zero(bp)
    case 1n+ap 0n hle _: Empty.absurd(N.Le(2n+ap, 0n), hle)
    case 1n+ap 1n+bp hle hne: rt.sp.nat_le_ne_lt(ap, bp, hle, hne)

def rt.sp.u32_ne_to_nat_ne(+a: U32, +b: U32, +hne: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
    +ht =>
      +eq = RP.pr.u32_to_nat_inj(a, b, K.nat.is_eq_ok(U32.to_nat(a), U32.to_nat(b), ht))
      K.bool.tf({Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(a, b), False{},
          Equal.sym(Bool, U32.is_eq(a, b), True{}, (%Equal.sym(U32, a, b, eq) : {U32.is_eq(_, b) == True{} : Bool}; rt.sp.u32_eq_refl(b))), hne)),
    +hf => hf)

def rt.sp.range_u32_mem(n: Nat, +a: U32, +u: U32,
  h1: N.Le(U32.to_nat(a), U32.to_nat(u)),
  h2: N.Le(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), n))) ->
  {K.Mem(rt.sp.range_u32(n, a), u) == True{} : Bool}:
  match n h2:
    case 0n h2:
      +h2a = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), 0n), U32.to_nat(a), N.add_zero(U32.to_nat(a)), h2)
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(U32.to_nat(u), N.le_trans(1n+U32.to_nat(u), U32.to_nat(a), U32.to_nat(u), h2a, h1)))
    case 1n+p h2:
      +p0 = p
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, rt.sp.range_u32(p0, U32.inc(a))}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(rt.sp.range_u32(p0, U32.inc(a)), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(rt.sp.range_u32(p0, U32.inc(a)), u)) == True{} : Bool}
          +hlt = rt.sp.nat_le_ne_lt(U32.to_nat(a), U32.to_nat(u), h1, rt.sp.u32_ne_to_nat_ne(a, u, hf))
          +einc = RP.pr.u32_inc_nat(a, u, hlt)
          +h1b = N.le_rw_l(1n+U32.to_nat(a), U32.to_nat(U32.inc(a)), U32.to_nat(u), Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc), hlt)
          +h2b = N.le_rw_r(1n+U32.to_nat(u), Nat.add(U32.to_nat(a), 1n+p0), Nat.add(U32.to_nat(U32.inc(a)), p0),
            Equal.trans(Nat, Nat.add(U32.to_nat(a), 1n+p0), 1n+Nat.add(U32.to_nat(a), p0), Nat.add(U32.to_nat(U32.inc(a)), p0),
              N.add_succ_r(U32.to_nat(a), p0),
              Equal.cong(Nat, Nat, z => Nat.add(z, p0), 1n+U32.to_nat(a), U32.to_nat(U32.inc(a)),
                Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), einc))), h2)
          rt.sp.range_u32_mem(p0, U32.inc(a), u, h1b, h2b))

def rt.sp.S_of(+x: Hp.Cx, +L: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L)

def rt.sp.mem_app_i_l(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +h: {K.Mem(xs, u) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}:
  match xs h:
    case Nil{} h: K.bool.ff({K.Mem(ys, u) == True{} : Bool}, h)
    case Con{+a, +xr} h:
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, List.append(&2, U32, xr, ys)}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}
          rt.sp.mem_app_i_l(xr, ys, u, (%hf : {Bool.or(_, K.Mem(xr, u)) == True{} : Bool}; h)))

def rt.sp.mem_app_i_r(xs: List<&2, U32>, +ys: List<&2, U32>, +u: U32,
  +h: {K.Mem(ys, u) == True{} : Bool}) -> {K.Mem(List.append(&2, U32, xs, ys), u) == True{} : Bool}:
  match xs:
    case Nil{}: h
    case Con{+a, +xr}:
      K.bool.case(U32.is_eq(a, u), {K.Mem(Con{a, List.append(&2, U32, xr, ys)}, u) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_eq(a, u), True{}, ht) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}; {==}),
        +hf =>
          %Equal.sym(Bool, U32.is_eq(a, u), False{}, hf) : {Bool.or(_, K.Mem(List.append(&2, U32, xr, ys), u)) == True{} : Bool}
          rt.sp.mem_app_i_r(xr, ys, u, h))

def rt.sp.v_in_to_mem_S(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hin: {Hp.V.in(x, st, L, u) == True{} : Bool}) -> {K.Mem(rt.sp.S_of(x, L), u) == True{} : Bool}:
  K.bool.case(K.Mem(L, u), {K.Mem(rt.sp.S_of(x, L), u) == True{} : Bool},
    +hmL => rt.sp.mem_app_i_r(rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L, u, hmL),
    +hnmL =>
      +himg : {Hp.V.img(x, Lg.St.cells(st), u) == True{} : Bool} =
        (%hnmL : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), u)) == True{} : Bool}; hin)
      +h12 = rt.sp.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), himg)
      +hnz = rt.sp.not_t(U32.is_zero(u), rt.sp.and_l(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
      +hle = RP.pr.u32_le_nat(u, Hp.Cx.im(x), rt.sp.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h12))
      +hge1 : N.Le(1n, U32.to_nat(u)) =
        rt.sp.nat_le_ne_lt(0n, U32.to_nat(u), N.le_zero(U32.to_nat(u)), rt.sp.u32_ne_to_nat_ne(0, u, RP.pr.u32_ne_sym(u, 0, hnz)))
      rt.sp.mem_app_i_l(rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L, u,
        rt.sp.range_u32_mem(U32.to_nat(Hp.Cx.im(x)), 1, u, hge1, hle)))

def rt.sp.all_in_to_all_mem(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) -> {rt.sp.all_mem(cs, rt.sp.S_of(x, L)) == True{} : Bool}:
  match cs h:
    case Nil{} _: {==}
    case Con{+c, +cr} h:
      rt.sp.and_i(K.Mem(rt.sp.S_of(x, L), c), rt.sp.all_mem(cr, rt.sp.S_of(x, L)),
        rt.sp.v_in_to_mem_S(x, st, L, c, rt.sp.and_l(Hp.V.in(x, st, L, c), Hp.V.all.in(cr, x, st, L), h)),
        rt.sp.all_in_to_all_mem(cr, x, st, L, rt.sp.and_r(Hp.V.in(x, st, L, c), Hp.V.all.in(cr, x, st, L), h)))

def rt.sp.agree_of_not_mem_set(cs: List<&2, U32>, +m: Cr.Cir.Cells, +n: U32, +v: Cr.Cir.Cell,
  +hnm: {K.Mem(cs, n) == False{} : Bool}) -> {Hp.Agree(cs, m, Cr.Cir.Cells.set(m, n, v)) == True{} : Bool}:
  match cs hnm:
    case Nil{} _: {==}
    case Con{+c, +cr} hnm:
      +hne : {U32.is_eq(c, n) == False{} : Bool} =
        K.bool.case(U32.is_eq(c, n), {U32.is_eq(c, n) == False{} : Bool},
          +ht => K.bool.tf({U32.is_eq(c, n) == False{} : Bool}, (%ht : {Bool.or(_, K.Mem(cr, n)) == False{} : Bool}; hnm)),
          +hf => hf)
      +hnmr : {K.Mem(cr, n) == False{} : Bool} = (%hne : {Bool.or(_, K.Mem(cr, n)) == False{} : Bool}; hnm)
      +ecell = rt.sp.u32_get_set_ne(m, n, v, c, RP.pr.u32_ne_sym(c, n, hne))
      +hsame : {Hp.V.same(m, Cr.Cir.Cells.set(m, n, v), c) == True{} : Bool} =
        %Equal.sym(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, v), c), Cr.Cir.Cells.get(m, c), ecell) :
          {U32.is_eq(Cr.Cir.Cell.get(0n, _), Hp.Fd(0n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(2n, _), Hp.Fd(2n, m, c)) && U32.is_eq(Cr.Cir.Cell.get(3n, _), Hp.Fd(3n, m, c)) == True{} : Bool}
        rt.sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
          U32.is_eq(Hp.Fd(3n, m, c), Hp.Fd(3n, m, c)),
          rt.sp.and_i(U32.is_eq(Hp.Fd(0n, m, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m, c), Hp.Fd(2n, m, c)),
            rt.sp.u32_eq_refl(Hp.Fd(0n, m, c)), rt.sp.u32_eq_refl(Hp.Fd(2n, m, c))),
          rt.sp.u32_eq_refl(Hp.Fd(3n, m, c)))
      rt.sp.and_i(Hp.V.same(m, Cr.Cir.Cells.set(m, n, v), c), Hp.Agree(cr, m, Cr.Cir.Cells.set(m, n, v)),
        hsame, rt.sp.agree_of_not_mem_set(cr, m, n, v, hnmr))

def rt.sp.make_kid_ready(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell, +f: Nat, +c: U32, +t: Bk.Term,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hle: N.Le(List.length(&2, U32, rt.sp.S_of(x, L)), f),
  +he: {Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool},
  +hin: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}) ->
  Pair({Hp.V.tm(f, x, Lg.St.cells(R.Make.st(st, r, v)), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
       {Hp.V.rc(f, Lg.St.cells(R.Make.st(st, r, v)), c, 0n) == True{} : Bool}):
  +m = Lg.St.cells(st)
  +m2 = Lg.St.cells(R.Make.st(st, r, v))
  +g = U32.to_nat(Lg.St.next(st))
  +em2 = RP.pr.put_alloc_cells(st, r, v)
  +hnm = RP.pr.all_in_not_mem_fresh(Hp.V.cells(g, m, c), x, st, L, hroom, hin)
  +hag : {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool} =
    (%Equal.sym(Cr.Cir.Cells, m2, Cr.Cir.Cells.set(m, R.Alloc.cell(st), v), em2) : {Hp.Agree(Hp.V.cells(g, m, c), m, _) == True{} : Bool};
      rt.sp.agree_of_not_mem_set(Hp.V.cells(g, m, c), m, R.Alloc.cell(st), v, hnm))
  +he2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m2, c, 0n), Hp.V.tm(g, x, m, c, 0n), Some{t},
    Hp.view.frame(g, x, m, m2, c, 0n, hag), he)
  +hrc2 = Equal.trans(Bool, Hp.V.rc(g, m2, c, 0n), Hp.V.rc(g, m, c, 0n), True{},
    Hp.view.rc_frame(g, m, m2, c, 0n, hag), hrc)
  +ecells = RP.pr.vcells_frame(g, m, m2, c, hag)
  +hall2 : {rt.sp.all_mem(Hp.V.cells(g, m2, c), rt.sp.S_of(x, L)) == True{} : Bool} =
    (%Equal.sym(List<&2, U32>, Hp.V.cells(g, m2, c), Hp.V.cells(g, m, c), ecells) : {rt.sp.all_mem(_, rt.sp.S_of(x, L)) == True{} : Bool};
      rt.sp.all_in_to_all_mem(Hp.V.cells(g, m, c), x, st, L, hin))
  rt.sp.v_tm_shrink_go(f, rt.sp.S_of(x, L), g, x, m2, c, 0n, t, hle, he2, hrc2, hall2)

def rt.sp.h_rts(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Rts(rs, x, st) == True{} : Bool}:
  +a5 = rt.sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)
  +a4 = rt.sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), a5)
  +a3 = rt.sp.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), a4)
  rt.sp.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L), Hp.Rts(rs, x, st), a3)

def rt.sp.h_cov(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hh: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Cov(x, st, L, rs, fs, chs) == True{} : Bool}:
  rt.sp.and_r(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), hh)

def rt.sp.range_u32_len(n: Nat, +a: U32) -> {List.length(&2, U32, rt.sp.range_u32(n, a)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      +p0 = p
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, rt.sp.range_u32(p0, U32.inc(a))), p0, rt.sp.range_u32_len(p0, U32.inc(a)))

def rt.sp.list_len_app(xs: List<&2, U32>, +ys: List<&2, U32>) ->
  {List.length(&2, U32, List.append(&2, U32, xs, ys)) == Nat.add(List.length(&2, U32, xs), List.length(&2, U32, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case Con{_, +xr}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, List.append(&2, U32, xr, ys)),
        Nat.add(List.length(&2, U32, xr), List.length(&2, U32, ys)), rt.sp.list_len_app(xr, ys))

def rt.sp.nat_add_sub(a: Nat, b: Nat, h: N.Le(a, b)) -> {Nat.add(a, Nat.sub(b, a)) == b : Nat}:
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+bp _: {==}
    case 1n+ap 0n h: Empty.absurd({1n+Nat.add(ap, 0n) == 0n : Nat}, h)
    case 1n+ap 1n+bp h:
      +ap0 = ap
      +bp0 = bp
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(ap0, Nat.sub(bp0, ap0)), bp0, rt.sp.nat_add_sub(ap0, bp0, h))

def rt.sp.part_len_L_le(r: Maybe<&2, List<&2, U32>>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {Hp.Part.of(r, x, st, L) == True{} : Bool}) ->
  N.Le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))):
  match r hp:
    case None{} hp:
      K.bool.ff(N.Le(List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp)
    case Some{+F} hp:
      +all = List.append(&2, U32, L, F)
      +eq = K.nat.is_eq_ok(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        rt.sp.and_r(Hp.V.nodup(all) && Hp.V.all.own(all, x, st),
          Nat.is_eq(List.length(&2, U32, all), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp))
      N.le_rw_r(List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, all),
          Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
          Equal.sym(Nat, List.length(&2, U32, all), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), rt.sp.list_len_app(L, F)), eq),
        N.le_add_r(List.length(&2, U32, L), List.length(&2, U32, F)))

def rt.sp.room_S_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, rt.sp.S_of(x, L)), U32.to_nat(Lg.St.next(st))):
  +hp = rt.sp.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = rt.sp.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +him_lt_fi = RP.pr.u32_lt_nat(Hp.Cx.im(x), Hp.Cx.fi(x), RP.pr.fix_im_lt_fi(x, st, hfix))
  +hfi_le_nx = RP.pr.u32_le_nat(Hp.Cx.fi(x), Lg.St.next(st), RP.pr.fix_fi_le_next(x, st, hfix))
  +hL_le = rt.sp.part_len_L_le(Hp.V.free(st), x, st, L, hp)
  +elenS = Equal.trans(Nat, List.length(&2, U32, rt.sp.S_of(x, L)),
    Nat.add(List.length(&2, U32, rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)), List.length(&2, U32, L)),
    Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
    rt.sp.list_len_app(rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1), L),
    Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, L)),
      List.length(&2, U32, rt.sp.range_u32(U32.to_nat(Hp.Cx.im(x)), 1)), U32.to_nat(Hp.Cx.im(x)),
      rt.sp.range_u32_len(U32.to_nat(Hp.Cx.im(x)), 1)))
  +hsum = N.add_mono(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
    List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), him_lt_fi, hL_le)
  N.le_rw_l(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), 1n+List.length(&2, U32, rt.sp.S_of(x, L)), U32.to_nat(Lg.St.next(st)),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), List.length(&2, U32, rt.sp.S_of(x, L)),
      Equal.sym(Nat, List.length(&2, U32, rt.sp.S_of(x, L)), Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), elenS)),
    N.le_rw_r(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
      Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))),
      U32.to_nat(Lg.St.next(st)), rt.sp.nat_add_sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_le_nx), hsum))

def rt.sp.nat_succ_of_le_1(n: Nat, +k: Nat, h: N.Le(1n+k, n)) -> &f:Nat -> Pair({n == 1n+f : Nat}, N.Le(k, f)):
  match n h:
    case 0n h: Empty.absurd(&f:Nat -> Pair({0n == 1n+f : Nat}, N.Le(k, f)), h)
    case 1n+f h: (f, Tuple{{==}, h})

def rt.sp.make_next_succ(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  &f:Nat -> Pair({U32.to_nat(Lg.St.next(R.Make.st(st, r, v))) == 1n+f : Nat}, N.Le(List.length(&2, U32, rt.sp.S_of(x, L)), f)):
  +h1 = rt.sp.room_S_le(x, st, L, hroom)
  +h2 = RP.pr.u32_le_nat(Lg.St.next(st), Lg.St.next(R.Make.st(st, r, v)), RP.pr.fresh_next_le(x, st, L, r, v, hroom))
  rt.sp.nat_succ_of_le_1(U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), List.length(&2, U32, rt.sp.S_of(x, L)),
    N.le_trans(1n+List.length(&2, U32, rt.sp.S_of(x, L)), U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.next(R.Make.st(st, r, v))), h1, h2))

def rt.sp.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n: WNil{}
    case 1n+p: WCon{True{}, rt.sp.word_ones(p)}

def rt.sp.cmp_fin_le_t(b: Bool, c: Cmp, +h: {Cmp.is_le(c) == True{} : Bool}) ->
  {Cmp.is_le(Word.cmp.fin(b, True{}, c)) == True{} : Bool}:
  match b c h:
    case False{} LT{} _: {==}
    case False{} EQ{} _: {==}
    case False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} LT{} _: {==}
    case True{} EQ{} _: {==}
    case True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)

def rt.sp.word_le_ones(n: Nat, w: Word(n)) -> {Cmp.is_le(Word.cmp(n, w, rt.sp.word_ones(n))) == True{} : Bool}:
  match n w:
    case 0n WNil{}: {==}
    case 1n+p WCon{b, wr}:
      +p0 = p
      +wr0 = wr
      rt.sp.cmp_fin_le_t(b, Word.cmp(p0, wr0, rt.sp.word_ones(p0)), rt.sp.word_le_ones(p0, wr0))

def rt.sp.u32_le_max(w: U32) -> {U32.is_le(w, 4294967295) == True{} : Bool}:
  match w:
    case U32{wd}: rt.sp.word_le_ones(32n, wd)

def rt.sp.word_cmp_shr_pad(n: Nat, a: Word(n), b: Word(n)) ->
  {Word.cmp(1n+n, Word.shr.pad(n, a), Word.shr.pad(n, b)) == Word.cmp(n, a, b) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n+p WCon{x, ar} WCon{y, br}:
      +p0 = p
      +ar0 = ar
      +br0 = br
      Equal.cong(Cmp, Cmp, z => Word.cmp.fin(x, y, z),
        Word.cmp(1n+p0, Word.shr.pad(p0, ar0), Word.shr.pad(p0, br0)),
        Word.cmp(p0, ar0, br0), rt.sp.word_cmp_shr_pad(p0, ar0, br0))

def rt.sp.cmp_fin_le_inv(x: Bool, y: Bool, c: Cmp, +h: {Cmp.is_le(Word.cmp.fin(x, y, c)) == True{} : Bool}) ->
  {Cmp.is_le(c) == True{} : Bool}:
  match x y c h:
    case False{} False{} LT{} _: {==}
    case False{} False{} EQ{} _: {==}
    case False{} False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case False{} True{} LT{} _: {==}
    case False{} True{} EQ{} _: {==}
    case False{} True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} False{} LT{} _: {==}
    case True{} False{} EQ{} _: {==}
    case True{} False{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)
    case True{} True{} LT{} _: {==}
    case True{} True{} EQ{} _: {==}
    case True{} True{} GT{} h: K.bool.ff({False{} == True{} : Bool}, h)

def rt.sp.u32_shr_mono(a: U32, b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.shr(a), U32.shr(b)) == True{} : Bool}:
  match a b h:
    case U32{WCon{x, ar}} U32{WCon{y, br}} h:
      +ar0 = ar
      +br0 = br
      %Equal.sym(Cmp, Word.cmp(32n, Word.shr.pad(31n, ar0), Word.shr.pad(31n, br0)),
        Word.cmp(31n, ar0, br0), rt.sp.word_cmp_shr_pad(31n, ar0, br0)) : {Cmp.is_le(_) == True{} : Bool}
      rt.sp.cmp_fin_le_inv(x, y, Word.cmp(31n, ar0, br0), h)

def rt.sp.u32_shrn_mono(n: Nat, +a: U32, +b: U32, +h: {U32.is_le(a, b) == True{} : Bool}) ->
  {U32.is_le(U32.shrn(a, n), U32.shrn(b, n)) == True{} : Bool}:
  match n:
    case 0n: h
    case 1n+p:
      +p0 = p
      rt.sp.u32_shr_mono(U32.shrn(a, p0), U32.shrn(b, p0), rt.sp.u32_shrn_mono(p0, a, b, h))

def rt.sp.fv_le_max(+w: U32) -> {U32.is_le(U32.shrn(w, 13n), 524287) == True{} : Bool}:
  rt.sp.u32_shrn_mono(13n, w, 4294967295, rt.sp.u32_le_max(w))

def rt.sp.u32_max_le(a: U32, b: U32, +k: U32,
  +ha: {U32.is_le(a, k) == True{} : Bool}, +hb: {U32.is_le(b, k) == True{} : Bool}) ->
  {U32.is_le(U32.max(a, b), k) == True{} : Bool}:
  match a b ha hb:
    case U32{+x} U32{+y} ha hb:
      K.bool.case(U32.is_lt(U32{x}, U32{y}), {U32.is_le(Bool.pick(U32, U32.is_lt(U32{x}, U32{y}), U32{y}, U32{x}), k) == True{} : Bool},
        +ht => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), True{}, ht) : {U32.is_le(Bool.pick(U32, _, U32{y}, U32{x}), k) == True{} : Bool}; hb),
        +hf => (%Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), False{}, hf) : {U32.is_le(Bool.pick(U32, _, U32{y}, U32{x}), k) == True{} : Bool}; ha))

def rt.sp.u32_le_lt_trans(+a: U32, +b: U32, +c: U32,
  +h1: {U32.is_le(a, b) == True{} : Bool}, +h2: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  RP.pr.u32_lt_of_nat(a, c,
    N.le_trans(1n+U32.to_nat(a), 1n+U32.to_nat(b), U32.to_nat(c),
      RP.pr.u32_le_nat(a, b, h1), RP.pr.u32_lt_nat(b, c, h2)))

def rt.sp.fv_lt_524288(+fv: U32, +h: {U32.is_le(fv, 524287) == True{} : Bool}) -> {U32.is_lt(fv, 524288) == True{} : Bool}:
  rt.sp.u32_le_lt_trans(fv, 524287, 524288, h, {==})

def rt.sp.u32_get_set_eq(+m: Cr.Cir.Cells, +o: U32, +v: Cr.Cir.Cell) -> {Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o) == v : Cr.Cir.Cell}:
  Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, o, v), o),
    Bool.pick(Cr.Cir.Cell, U32.is_eq(o, o), v, Cr.Cir.Cells.get(m, o)), v,
    Lg.cells.get_set(m, o, v, o),
    (%Equal.sym(Bool, U32.is_eq(o, o), True{}, rt.sp.u32_eq_refl(o)) : {Bool.pick(Cr.Cir.Cell, _, v, Cr.Cir.Cells.get(m, o)) == v : Cr.Cir.Cell}; {==}))

def rt.sp.fresh_nz(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {U32.is_zero(R.Alloc.cell(st)) == False{} : Bool}:
  +hgt = RP.pr.u32_lt_nat(Hp.Cx.im(x), R.Alloc.cell(st), RP.pr.fresh_gt_im(x, st, L, hroom))
  +hne = RP.pr.u32_ne_of_lt(0, R.Alloc.cell(st), RP.pr.u32_lt_of_nat(0, R.Alloc.cell(st),
    N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(R.Alloc.cell(st)), N.le_zero(U32.to_nat(Hp.Cx.im(x))), hgt)))
  RP.pr.u32_ne_sym(0, R.Alloc.cell(st), hne)

def rt.sp.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) ->
  {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r h:
    case None{} h: K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)
    case Some{+u} h: Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))

def rt.sp.v_held_at_parts(+x: Hp.Cx, +st: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +h: {Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool}) ->
  Pair({Hp.V.tm(U32.to_nat(Lg.St.next(st)), x, Lg.St.cells(st), c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
       {Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n) == True{} : Bool}):
  +his = rt.sp.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h)
  +hrc = rt.sp.and_r(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c, 0n), h)
  Tuple{rt.sp.v_is_some(Hp.V.at(x, st, c, 0n), t, his), hrc}

def rt.sp.h_rts_head_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +t: Bk.Term, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}) ->
  Pair({Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
       {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), x, st, L) == True{} : Bool}):
  +h1 = rt.sp.h_rts(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hH)
  +hhead = rt.sp.and_l(((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c)) && Hp.V.held.at(x, st, c, 0n, t),
    Hp.Rts(rs, x, st), h1)
  +hc = rt.sp.and_r((Hp.V.own(x, st, c) || Hp.V.img(x, Lg.St.cells(st), c)) && Lg.St.is_cell(st, c), Hp.V.held.at(x, st, c, 0n, t), hhead)
  +hcov = rt.sp.h_cov(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs, hH)
  +hall = RP.pr.all_in_app_l(Hp.Rts.cells(Con{Hp.Rt{c, 0n, t}, rs}, st),
    List.append(&2, U32, Hp.Frs.cells(fs, st, Lg.St.reg(st, Mc.R.sp())), Hp.Chs.cells(chs, st)), x, st, L,
    rt.sp.and_r(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs)),
      Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), x, st, L),
      rt.sp.and_l(Hp.Cov.go(L, Lg.St.cells(st), Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs)) &&
        Hp.V.all.in(Hp.V.held(st, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs), x, st, L),
        Nat.is_le(Hp.V.stat(L, Lg.St.cells(st)), 6144n), hcov)))
  +hcin = RP.pr.all_in_app_l(Hp.V.cells(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), c), Hp.Rts.cells(rs, st), x, st, L, hall)
  Tuple{hc, hcin}

# a new Tup{q, ta, tb} cell, of two kids that read as ta and tb one level lower
def rt.tp.node_held(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term, +q: Bk.Quan,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +etg: {Hp.Tg(m, n) == Mc.T.tup() : U32},
  +eqn: {Hp.Qn(m, n) == Mc.Img.quan(q) : U32},
  +hmk: {Hp.V.mask(m, n) == 3 : U32},
  +h2: {Hp.Fd(2n, m, n) == ca : U32},
  +h3: {Hp.Fd(3n, m, n) == cb : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Bk.Term.Tup{q, ta, tb}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(g, 1n), x, m, ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(g, 1n), x, m, cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(g, 1n), m, ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(g, 1n), m, cb, 0n) == True{} : Bool}) ->
  {Hp.V.is(Hp.V.tm(g, x, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(g, m, n, 0n) == True{} : Bool}:
  match g:
    case 0n: rt.sp.none_ne_some(Bk.Term, {Hp.V.is(Hp.V.tm(0n, x, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(0n, m, n, 0n) == True{} : Bool}, ta, ha_tm)
    case 1n: rt.sp.none_ne_some(Bk.Term, {Hp.V.is(Hp.V.tm(1n, x, m, n, 0n), Bk.Term.Tup{q, ta, tb}) && Hp.V.rc(1n, m, n, 0n) == True{} : Bool}, ta, ha_tm)
    case 2n++f2:
      +t = {Bk.Term.Tup{q, ta, tb} : Bk.Term}
      +htm : {Hp.V.tm(2n+f2, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>} =
        %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
          {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
          {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
            e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
            tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Qn(m, n), Mc.Img.quan(q), eqn) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(_), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bk.Quan, Hp.V.quan(Mc.Img.quan(q)), q, rt.tupa.v_quan(q)) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{_, a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(1n+f2, x, m, _, 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Hp.V.tm(1n+f2, x, m, ca, 0n), Hp.V.tm(1n+f2, x, m, _, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, ca, 0n), Some{ta}, ha_tm) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, _, Hp.V.tm(1n+f2, x, m, cb, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, cb, 0n), Some{tb}, hb_tm) : {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{q, a, b}, Some{ta}, _), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
        %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) : {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
        {==}
      +hrc : {Hp.V.rc(2n+f2, m, n, 0n) == True{} : Bool} =
        %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), Hs.Tbl.bind(_, 2n))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), Hs.Tbl.bind(_, 3n)))) == True{} : Bool}
        %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
          {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), 0n)) && Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n)) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {Hp.V.rc(1n+f2, m, _, 0n) && Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n) == True{} : Bool}
        %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {Hp.V.rc(1n+f2, m, ca, 0n) && Hp.V.rc(1n+f2, m, _, 0n) == True{} : Bool}
        K.bool.and_i(Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(1n+f2, m, cb, 0n), ha_rc, hb_rc)
      K.bool.and_i(Hp.V.is(Hp.V.tm(2n+f2, x, m, n, 0n), t), Hp.V.rc(2n+f2, m, n, 0n), (%Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(2n+f2, x, m, n, 0n), Some{t}, htm) : {Hp.V.is(_, t) == True{} : Bool}; C.term.is_eq_refl(t)), hrc)

def rt.tp.node(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term, +q: Bk.Quan,
  +dflag: Bool, +fv: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, dflag, 512, 0)), fv), 1, ca, cb} : Cr.Cir.Cell},
  +hfv_lt: {U32.is_lt(fv, 524288) == True{} : Bool},
  +hfv_eq: {fv == U32.max(Hp.Fv(Lg.St.cells(st2), ca), Hp.Fv(Lg.St.cells(st2), cb)) : U32},
  +hd_eq: {dflag == El.Term.is_data(Bk.Term.Tup{q, ta, tb}) : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, ta, tb}, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), cb, 0n) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}], Bk.Term.Tup{q, ta, tb}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +fl = U32.or(256, Bool.pick(U32, dflag, 512, 0))
  +hdr = Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), fl, fv)
  +t = {Bk.Term.Tup{q, ta, tb} : Bk.Term}
  +hfits = rt.tupa.fits(q, dflag, fv, hfv_lt)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +etg = Equal.trans(U32, Hp.Tg(m, n), Hs.Hd.tag(hdr), Mc.T.tup(), Equal.cong(U32, U32, Hs.Hd.tag, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +eqn = Equal.trans(U32, Hp.Qn(m, n), Hs.Hd.q(hdr), Mc.Img.quan(q), Equal.cong(U32, U32, Hs.Hd.q, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.q_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +efv = Equal.trans(U32, Hp.Fv(m, n), Hs.Hd.fv(hdr), fv, Equal.cong(U32, U32, Hs.Hd.fv, Hp.Fd(0n, m, n), hdr, h0), Hs.hd.fv_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.build(), hfits, {==})),
    rt.tupa.fl_build(dflag))
  +est = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.static(), hfits, {==})),
    rt.tupa.fl_static(dflag))
  +edata = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()), dflag,
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), Mc.Img.quan(q), fl, fv, Mc.F.data(), hfits, {==})),
    rt.tupa.fl_data(dflag))
  +hmk : {Hp.V.mask(m, n) == 3 : U32} =
    %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), False{}, ebld) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, n), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, n))) == 3 : U32}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Hs.Tbl.mask(_) == 3 : U32}
    {==}
  +hfv_ok : {Hp.V.fv.ok(m, n) == True{} : Bool} =
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || U32.is_eq(Hp.Fv(m, n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(Hp.Fv(m, n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, ca), 0), Mc.Img.down(Hp.Fv(m, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, ca), 0), Hp.Fv(m, ca), rt.u32.img_down_0(Hp.Fv(m, ca))) : {U32.is_eq(Hp.Fv(m, n), U32.max(_, Mc.Img.down(Hp.Fv(m, cb), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, cb), 0), Hp.Fv(m, cb), rt.u32.img_down_0(Hp.Fv(m, cb))) : {U32.is_eq(Hp.Fv(m, n), U32.max(Hp.Fv(m, ca), _)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m, n), fv, efv) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    %Equal.sym(U32, fv, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)), hfv_eq) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    IP.img.u32.eq_refl(U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)))
  +hb2 : {Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool} =
    %Equal.sym(Bool, Hp.Fl(m, n, Mc.F.data()), dflag, edata) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}
    %Equal.sym(Bool, dflag, El.Term.is_data(t), hd_eq) : {Hp.V.beq(_, El.Term.is_data(t)) == True{} : Bool}
    K.bool.case(El.Term.is_data(t),
      {Hp.V.beq(El.Term.is_data(t), El.Term.is_data(t)) == True{} : Bool},
      ht => (%Equal.sym(Bool, El.Term.is_data(t), True{}, ht) : {Hp.V.beq(_, _) == True{} : Bool}; {==}),
      hf => (%Equal.sym(Bool, El.Term.is_data(t), False{}, hf) : {Hp.V.beq(_, _) == True{} : Bool}; {==}))
  +hchk : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool} =
    K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
      Hp.V.q.ok(Hp.Qn(m, n), t) && True{} && Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n),
      K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t) && True{}, Hp.V.fv.ok(m, n),
        K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t), True{},
          K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
            (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
            (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, n), t),
            K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
              (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
              Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()),
              K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
                Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
                K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())), Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
                  K.bool.not_f(Hp.Fl(m, n, Mc.F.build()), ebld), hb2),
                K.bool.or_r(Bool.not(Hp.Fl(m, n, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hvt)),
              (%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}; {==})),
            (%Equal.sym(U32, Hp.Qn(m, n), Mc.Img.quan(q), eqn) : {U32.is_eq(_, Mc.Img.quan(q)) == True{} : Bool}; IP.img.u32.eq_refl(Mc.Img.quan(q)))), {==}), hfv_ok),
      K.bool.or_l(Bool.not(Hp.Fl(m, n, Mc.F.static())),
        Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(Hp.Tg(m, n))) || Bool.not(U32.is_zero(Hp.Fv(m, n)))),
        K.bool.not_f(Hp.Fl(m, n, Mc.F.static()), est)))
  +hptrs : {R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)) == True{} : Bool} =
    %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {R.Cells.is_eq([ca, cb], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(ca, _) && (U32.is_eq(cb, Hp.Fd(3n, m, n)) && True{}) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(ca, ca) && (U32.is_eq(cb, _) && True{}) == True{} : Bool}
    K.bool.and_i(U32.is_eq(ca, ca), U32.is_eq(cb, cb) && True{}, IP.img.u32.eq_refl(ca), K.bool.and_i(U32.is_eq(cb, cb), True{}, IP.img.u32.eq_refl(cb), {==}))
  +hheld = rt.tp.node_held(U32.to_nat(Lg.St.next(st2)), x, m, n, ca, cb, ta, tb, q, hn0, etg, eqn, hmk, h2, h3, hchk, ha_tm, hb_tm, ha_rc, hb_rc)
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)), hheld, hptrs)

def rt.tp.mk_goal(+x: Hp.Cx, +s: Cr.Cir.State, +r: Nat, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +d: Bool) -> Type:
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, r, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}),
      R.Alloc.cell(s), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool}

# the fallback's new Tup{q, a, v} cell, of the kids ca and foc, is a node
def rt.tp.mk_node(+x: Hp.Cx, +s: Cr.Cir.State, +Ls: List<&2, U32>, +fs: List<&2, A.AF>, +r: Nat,
  +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +d: Bool,
  +hs: {Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hd_eq: {d == El.Term.is_data(Bk.Term.Tup{q, a, v}) : Bool},
  +hvt: {El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{}) == True{} : Bool}) ->
  {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s), R.Alloc.cell(s), Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}), R.Alloc.cell(s)) &&
    R.Node.ok(x, R.Make.st(s, r, Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, d, 512, 0)), U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc))), 1, ca, foc}),
      R.Alloc.cell(s), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool}:
  -G = rt.tp.mk_goal(x, s, r, ca, foc, a, v, q, d)
  +m = Lg.St.cells(s)
  +qv = Mc.Img.quan(q)
  +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
  +fv = U32.max(Hp.Fv(m, ca), Hp.Fv(m, foc))
  +hdr = Mc.Img.header(Mc.T.tup(), qv, fl, fv)
  +cell : Cr.Cir.Cell = Cr.Cir.Cell{hdr, 1, ca, foc}
  +n = R.Alloc.cell(s)
  +st2 = R.Make.st(s, r, cell)
  +m2 = Lg.St.cells(st2)
  +t = {Bk.Term.Tup{q, a, v} : Bk.Term}
  +hroom = rt.h.room(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hs)
  +hfix = K.bool.and_r(Hp.Part(x, s, Ls), Hp.Fix(x, s), hroom)
  +hs_sw = Hp.h.rts_swap(x, s, Ls, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, [], fs, [], hs)
  +hfv_lt = rt.sp.fv_lt_524288(fv, rt.sp.u32_max_le(Hp.Fv(m, ca), Hp.Fv(m, foc), 524287, rt.sp.fv_le_max(Hp.Fd(0n, m, ca)), rt.sp.fv_le_max(Hp.Fd(0n, m, foc))))
  +hfits = rt.tupa.fits(q, d, fv, hfv_lt)
  +em2 = RP.pr.put_alloc_cells(s, r, cell)
  +ecell : {Cr.Cir.Cells.get(m2, n) == cell : Cr.Cir.Cell} =
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m, n, cell), n), cell,
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, mm => Cr.Cir.Cells.get(mm, n), m2, Cr.Cir.Cells.set(m, n, cell), em2),
      rt.sp.u32_get_set_eq(m, n, cell))
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m2, n), cell, ecell)
  +etg = Equal.trans(U32, Hp.Tg(m2, n), Hs.Hd.tag(hdr), Mc.T.tup(), Equal.cong(U32, U32, Hs.Hd.tag, Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), qv, fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), qv, fl, fv, Mc.F.build(), hfits, {==})),
    rt.tupa.fl_build(d))
  +est = Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m2, n), hdr, h0), Hs.hd.has_of(Mc.T.tup(), qv, fl, fv, Mc.F.static(), hfits, {==})),
    rt.tupa.fl_static(d))
  +hcnt : {Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n) == True{} : Bool} =
    %em2 : {Hp.V.counted(_, n) == True{} : Bool}
    %Equal.sym(U32, Hp.Tg(m2, n), Mc.T.tup(), etg) : {U32.is_lt(_, 25) && Bool.not(Hp.Fl(m2, n, Mc.F.static())) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.static()), False{}, est) : {True{} && Bool.not(_) && Bool.not(Hp.Fl(m2, n, Mc.F.build())) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m2, n, Mc.F.build()), False{}, ebld) : {True{} && Bool.not(_) == True{} : Bool}
    {==}
  +hn0 = rt.sp.fresh_nz(x, s, Ls, hroom)
  +hnext_pos = RP.pr.next_pos(x, s, hfix)
  rt.sp.p_elim({Hp.V.held.at(x, s, ca, 0n, a) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls) == True{} : Bool}, G,
    rt.sp.h_rts_head_in(x, s, Ls, ca, a, [Hp.Rt{foc, 0n, v}], fs, [], hs), +ha_held => +ha_in =>
  rt.sp.p_elim({Hp.V.held.at(x, s, foc, 0n, v) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls) == True{} : Bool}, G,
    rt.sp.h_rts_head_in(x, s, Ls, foc, v, [Hp.Rt{ca, 0n, a}], fs, [], hs_sw), +hv_held => +hv_in =>
  rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, ca, 0n) == True{} : Bool}, G,
    rt.sp.v_held_at_parts(x, s, ca, a, ha_held), +ha_tm0 => +ha_rc0 =>
  rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m, foc, 0n) == True{} : Bool}, G,
    rt.sp.v_held_at_parts(x, s, foc, v, hv_held), +hv_tm0 => +hv_rc0 =>
  rt.sp.elim(Nat, f => Pair({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, rt.sp.S_of(x, Ls)), f)), G,
    rt.sp.make_next_succ(x, s, Ls, r, cell, hroom), +f => pf =>
  rt.sp.p_elim({U32.to_nat(Lg.St.next(st2)) == 1n+f : Nat}, N.Le(List.length(&2, U32, rt.sp.S_of(x, Ls)), f), G, pf, +ef => +hle =>
  +hin_a = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, ca), x, s, Ls, ca, ha_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, ca, hnext_pos))
  +hin_v = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m, foc), x, s, Ls, foc, hv_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m, foc, hnext_pos))
  +hne_a = RP.pr.in_ne_fresh(x, s, Ls, ca, hroom, hin_a)
  +hne_v = RP.pr.in_ne_fresh(x, s, Ls, foc, hroom, hin_v)
  +efva : {Hp.Fv(m2, ca) == Hp.Fv(m, ca) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, ca), Cr.Cir.Cells.get(m, ca), RP.pr.fresh_get_ne(s, r, cell, ca, hne_a))
  +efvv : {Hp.Fv(m2, foc) == Hp.Fv(m, foc) : U32} =
    Equal.cong(Cr.Cir.Cell, U32, z => Hs.Hd.fv(Cr.Cir.Cell.get(0n, z)), Cr.Cir.Cells.get(m2, foc), Cr.Cir.Cells.get(m, foc), RP.pr.fresh_get_ne(s, r, cell, foc, hne_v))
  +hfv_eq : {fv == U32.max(Hp.Fv(m2, ca), Hp.Fv(m2, foc)) : U32} =
    %Equal.sym(U32, Hp.Fv(m2, ca), Hp.Fv(m, ca), efva) : {fv == U32.max(_, Hp.Fv(m2, foc)) : U32}
    %Equal.sym(U32, Hp.Fv(m2, foc), Hp.Fv(m, foc), efvv) : {fv == U32.max(Hp.Fv(m, ca), _) : U32}
    {==}
  rt.sp.p_elim({Hp.V.tm(f, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, ca, 0n) == True{} : Bool}, G,
    rt.sp.make_kid_ready(x, s, Ls, r, cell, f, ca, a, hroom, hle, ha_tm0, ha_rc0, ha_in), +ha_tm => +ha_rc =>
  rt.sp.p_elim({Hp.V.tm(f, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(f, m2, foc, 0n) == True{} : Bool}, G,
    rt.sp.make_kid_ready(x, s, Ls, r, cell, f, foc, v, hroom, hle, hv_tm0, hv_rc0, hv_in), +hv_tm => +hv_rc =>
  +ef1 = Equal.sym(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), f,
    Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Nat.sub(1n+f, 1n), f, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), U32.to_nat(Lg.St.next(st2)), 1n+f, ef), rt.nat.sub_zero_r(f)))
  +hno = rt.tp.node(x, st2, n, ca, foc, a, v, q, d, fv, hn0, ecell, hfv_lt, hfv_eq, hd_eq, hvt,
    (%ef1 : {Hp.V.tm(_, x, m2, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}; ha_tm),
    (%ef1 : {Hp.V.tm(_, x, m2, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}; hv_tm),
    (%ef1 : {Hp.V.rc(_, m2, ca, 0n) == True{} : Bool}; ha_rc),
    (%ef1 : {Hp.V.rc(_, m2, foc, 0n) == True{} : Bool}; hv_rc))
  K.bool.and_i(U32.is_eq(1, 1) && Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n),
    R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], t),
    K.bool.and_i(U32.is_eq(1, 1), Hp.V.counted(Cr.Cir.Cells.set(m, n, cell), n), {==}, hcnt), hno)))))))))

# Mv.mv.ret.tupa: shared steps
# ----------------------------

# M.when(c, y): y when c is not 0, else Q at once
def rt.tot_when(+funcs: List<&2, Cr.Cir.Func>, +c: Cr.Cir.Expr, +y: Cr.Cir.Stmt, +st: Cr.Cir.State, +b: Nat,
  -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +v: U32,
  +he: {Cr.Cir.eval(c, st) == Some{v} : Maybe<&2, U32>},
  ty: {U32.is_zero(v) == False{} : Bool} -> Lg.Tot.with(funcs, y, st, b, Q, H),
  tn: {U32.is_zero(v) == True{} : Bool} -> Q(st)) ->
  Lg.Tot.with(funcs, Mc.M.when(c, y), st, b, Q, H):
  Lg.tot.if.go(funcs, False{}, c, y, Cr.Cir.Stmt.nop{}, st, b, Q, H, v, he,
    K.bool.case(U32.is_zero(v), Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, U32.is_zero(v), Cr.Cir.Stmt.nop{}, y), st, b, Q, H),
      hz => (%Equal.sym(Bool, U32.is_zero(v), True{}, hz) : Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, y), st, b, Q, H);
        Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, st, b, _ => z => Q(z), H, tn(hz))),
      hnz => (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) : Lg.Tot.with(funcs, Bool.pick(Cr.Cir.Stmt, _, Cr.Cir.Stmt.nop{}, y), st, b, Q, H);
        ty(hnz))))

# the end state of every path: focus holds Tup{q, a, v}, mode is 1, and the
# own cells grew by at most k <= Need
def rt.tp.next(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +s7: Cr.Cir.State, +L7: List<&2, U32>, +c: U32, +kk: Nat,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +hH7: {Hp.H(x, s7, L7, [Hp.Rt{c, 0n, Bk.Term.Tup{q, a, v}}], fs, []) == True{} : Bool},
  +hfoc7: {Lg.Reg(s7, Mc.R.focus()) == Some{c} : Maybe<&2, U32>},
  +hmod7: {Lg.Reg(s7, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +ef7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hhw7: {R.Hw(st, s7, Hp.Cx.fi(x), kk) == True{} : Bool},
  hk: N.Le(kk, 1n+List.length(&2, U32, Hp.V.Live(st))),
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool}) ->
  Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})(s7):
  +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}} : A.AS}
  +L = Hp.V.Live(st)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}, [], hh)
  +ef1 = rt.fix.fi(x, st, hfix)
  +efoc7 = rt.reg_val(s7, Mc.R.focus(), c, hfoc7)
  +hmod = Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 1), Lg.Reg(s7, Mc.R.mode()), Some{1}, hmod7)
  +hH_live = Equal.trans(Bool, Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{Lg.St.reg(s7, Mc.R.focus()), 0n, Bk.Term.Tup{q, a, v}}], fs, []),
    Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{c, 0n, Bk.Term.Tup{q, a, v}}], fs, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{z, 0n, Bk.Term.Tup{q, a, v}}], fs, []), Lg.St.reg(s7, Mc.R.focus()), c, efoc7),
    Hp.h.live(x, s7, L7, [Hp.Rt{c, 0n, Bk.Term.Tup{q, a, v}}], fs, [], hH7))
  +hk1 = N.le_trans(kk, 1n+List.length(&2, U32, L), Me.Need(Hp.Cx.ds(x), st, s0), hk, rt.need_ge_1(x, st, s0, iv))
  K.bool.and_i(R.MInv(x, s7, A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}), Mv.Next.mem(x, st, s0, s7),
    K.bool.and_i(R.MInv.mode(s7, True{}), Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{Lg.St.reg(s7, Mc.R.focus()), 0n, Bk.Term.Tup{q, a, v}}], fs, []), hmod, hH_live),
    rt.hw_to_next_mem(x, st, s7, s0, kk, ef1, ef7, hhw7, hk1, hstat7))

# after a packing arm (t4 is 1), the fallback make is skipped
def rt.tp.skip(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ht4: {Lg.Reg(s, Mc.R.t4()) == Some{1} : Maybe<&2, U32>},
  q: Q(s)) -> Lg.Tot.with(funcs, Mc.M.do([rt.tp.w2()]), s, bud, Q, H):
  +he : {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t4()), Mc.M.c(0)), s) == Some{0} : Maybe<&2, U32>} =
    rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t4()), Mc.M.c(0), s, 1, 0, ht4, {==})
  rt.tot_nop(funcs, rt.tp.w2(), s, bud, Q, H,
    rt.tot_when(funcs, Mc.M.eq(Mc.M.g(Mc.R.t4()), Mc.M.c(0)), Mc.M.do([
      Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s, bud, Q, H, 0, he, hnz => K.bool.tf(Lg.Tot.with(funcs, Mc.M.do([
      Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
        Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s, bud, Q, H), hnz), _ => q))

# Mv.mv.ret.tupa: the fallback make (t4 is 0)
# -------------------------------------------

# the header expression of the fallback make
def rt.tp.hexpr() -> Cr.Cir.Expr:
  Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13)))

# the header of the fallback's Tup{q, a, v} cell, of the kids ca and foc in s
def rt.tp.hdr(+s: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan) -> U32:
  Mc.Img.header(Mc.T.tup(), Mc.Img.quan(q), U32.or(256, Bool.pick(U32, El.Term.is_data(Bk.Term.Tup{q, a, v}), 512, 0)),
    U32.max(Hp.Fv(Lg.St.cells(s), ca), Hp.Fv(Lg.St.cells(s), foc)))

# the fallback make's expressions give that header, x and focus
def rt.tp.fb_evs(+x: Hp.Cx, +s: Cr.Cir.State, +Ls: List<&2, U32>, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan,
  +fs: List<&2, A.AF>,
  +hH: {Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc: {Lg.Reg(s, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>}) ->
  {R.Evs([rt.tp.hexpr(), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())], x, s, Ls, []) ==
    Some{[rt.tp.hdr(s, ca, foc, a, v, q), ca, foc]} : Maybe<&2, List<&2, U32>>}:
  -G = {R.Evs([rt.tp.hexpr(), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())], x, s, Ls, []) ==
    Some{[rt.tp.hdr(s, ca, foc, a, v, q), ca, foc]} : Maybe<&2, List<&2, U32>>}
  +m5 = Lg.St.cells(s)
  +qv = Mc.Img.quan(q)
  +hs_sw = Hp.h.rts_swap(x, s, Ls, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, [], fs, [], hH)
  +hfix = rt.h.fix(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH)
  +hnext_pos = RP.pr.next_pos(x, s, hfix)
  rt.sp.p_elim({Hp.V.held.at(x, s, ca, 0n, a) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m5, ca), x, s, Ls) == True{} : Bool}, G,
    rt.sp.h_rts_head_in(x, s, Ls, ca, a, [Hp.Rt{foc, 0n, v}], fs, [], hH), +ha_held => +ha_in =>
  rt.sp.p_elim({Hp.V.held.at(x, s, foc, 0n, v) == True{} : Bool}, {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m5, foc), x, s, Ls) == True{} : Bool}, G,
    rt.sp.h_rts_head_in(x, s, Ls, foc, v, [Hp.Rt{ca, 0n, a}], fs, [], hs_sw), +hv_held => +hv_in =>
  rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m5, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m5, ca, 0n) == True{} : Bool}, G,
    rt.sp.v_held_at_parts(x, s, ca, a, ha_held), +eta => +_ =>
  rt.sp.p_elim({Hp.V.tm(U32.to_nat(Lg.St.next(s)), x, m5, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>}, {Hp.V.rc(U32.to_nat(Lg.St.next(s)), m5, foc, 0n) == True{} : Bool}, G,
    rt.sp.v_held_at_parts(x, s, foc, v, hv_held), +etv => +_ =>
  +hca_in = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m5, ca), x, s, Ls, ca, ha_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m5, ca, hnext_pos))
  +hfoc_in = RP.pr.all_in_mem(Hp.V.cells(U32.to_nat(Lg.St.next(s)), m5, foc), x, s, Ls, foc, hv_in, RP.pr.vcells_head_mem(U32.to_nat(Lg.St.next(s)), m5, foc, hnext_pos))
  +ha = Hp.Fd(0n, m5, ca)
  +hv = Hp.Fd(0n, m5, foc)
  +eda = rt.chk.data(x, m5, ca, 0n, a, Hp.view.chk(U32.to_nat(Lg.St.next(s)), x, m5, ca, 0n, a, eta))
  +edv = rt.chk.data(x, m5, foc, 0n, v, Hp.view.chk(U32.to_nat(Lg.St.next(s)), x, m5, foc, 0n, v, etv))
  +ws = {[] : List<&2, Nat>}
  +ev_f0x = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s, Mc.R.x()), Some{ca}, hrx) :
      {R.Ev.field(0n, _, x, s, Ls) == Some{ha} : Maybe<&2, U32>}
    %Equal.sym(Bool, Hp.V.in(x, s, Ls, ca), True{}, hca_in) : {Bool.pick(Maybe<&2, U32>, _, Some{ha}, None{}) == Some{ha} : Maybe<&2, U32>}
    {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s, Ls, ws) == Some{ha} : Maybe<&2, U32>}}
  +ev_f0f = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s, Mc.R.focus()), Some{foc}, hrfoc) :
      {R.Ev.field(0n, _, x, s, Ls) == Some{hv} : Maybe<&2, U32>}
    %Equal.sym(Bool, Hp.V.in(x, s, Ls, foc), True{}, hfoc_in) : {Bool.pick(Maybe<&2, U32>, _, Some{hv}, None{}) == Some{hv} : Maybe<&2, U32>}
    {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws) == Some{hv} : Maybe<&2, U32>}}
  +dflag_raw = U32.and(U32.and(hv, U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0))))), 512)
  +dbool = El.Term.is_data(Bk.Term.Tup{q, a, v})
  +edflag = Equal.trans(U32, dflag_raw,
    Bool.pick(U32, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), Hp.Fl(m5, ca, 512)), Hp.Fl(m5, foc, 512)), 512, 0),
    Bool.pick(U32, dbool, 512, 0),
    rt.u32.data_of_eq(ha, hv, q),
    Equal.cong(Bool, U32, z => Bool.pick(U32, z, 512, 0),
      Bool.and(Bool.or(Bool.not(El.Quan.live(q)), Hp.Fl(m5, ca, 512)), Hp.Fl(m5, foc, 512)), dbool,
      Equal.trans(Bool, Bool.and(Bool.or(Bool.not(El.Quan.live(q)), Hp.Fl(m5, ca, 512)), Hp.Fl(m5, foc, 512)),
        Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), Hp.Fl(m5, foc, 512)), dbool,
        Equal.cong(Bool, Bool, z => Bool.and(Bool.or(Bool.not(El.Quan.live(q)), z), Hp.Fl(m5, foc, 512)), Hp.Fl(m5, ca, 512), El.Term.is_data(a), eda),
        Equal.cong(Bool, Bool, z => Bool.and(Bool.or(Bool.not(El.Quan.live(q)), El.Term.is_data(a)), z), Hp.Fl(m5, foc, 512), El.Term.is_data(v), edv))))
  +fva = U32.shrn(ha, 13n)
  +fvv = U32.shrn(hv, 13n)
  +fvm_raw = U32.or(U32.and(fva, U32.sub(0, Bool.to_u32(U32.is_gt(fva, fvv)))), U32.and(fvv, U32.sub(Bool.to_u32(U32.is_gt(fva, fvv)), 1)))
  +efvm = rt.u32.pick_max(fva, fvv)
  +hdr = U32.or(U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), 256), dflag_raw), U32.shln(fvm_raw, 13n))
  +ehdr : {hdr == rt.tp.hdr(s, ca, foc, a, v, q) : U32} = Equal.trans(U32, hdr,
    U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), U32.or(256, dflag_raw)), U32.shln(fvm_raw, 13n)),
    Mc.Img.header(10, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), U32.max(fva, fvv)),
    Equal.cong(U32, U32, z => U32.or(z, U32.shln(fvm_raw, 13n)),
      U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), 256), dflag_raw), U32.or(U32.or(10, U32.shln(qv, 6n)), U32.or(256, dflag_raw)),
      rt.u32.or_assoc(U32.or(10, U32.shln(qv, 6n)), 256, dflag_raw)),
    Equal.trans(U32, U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), U32.or(256, dflag_raw)), U32.shln(fvm_raw, 13n)),
      U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), U32.or(256, Bool.pick(U32, dbool, 512, 0))), U32.shln(fvm_raw, 13n)),
      Mc.Img.header(10, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), U32.max(fva, fvv)),
      Equal.cong(U32, U32, z => U32.or(U32.or(U32.or(10, U32.shln(qv, 6n)), U32.or(256, z)), U32.shln(fvm_raw, 13n)), dflag_raw, Bool.pick(U32, dbool, 512, 0), edflag),
      Equal.cong(U32, U32, z => Mc.Img.header(10, qv, U32.or(256, Bool.pick(U32, dbool, 512, 0)), z), fvm_raw, U32.max(fva, fvv), efvm)))
  +he_h = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s, Mc.R.q()), Some{qv}, hrq) :
      {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
        Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{}, Some{10}, Cr.Cir.eval.op(Cr.Cir.Op.shl{}, _, Some{6})), Some{256}),
        Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws),
          Cr.Cir.eval.op(Cr.Cir.Op.or{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s, Ls, ws), Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.eq{}, _, Some{0})))), Some{512})),
        Cr.Cir.eval.op(Cr.Cir.Op.shl{}, R.Ev(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), x, s, Ls, ws), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s, Ls, ws), Some{ha}, ev_f0x) :
      {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
        Some{U32.or(U32.or(10, U32.shln(qv, 6n)), 256)},
        Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws),
          Cr.Cir.eval.op(Cr.Cir.Op.or{}, _, Some{U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0)))})), Some{512})),
        Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
          Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}),
            Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws), Some{13})))),
          Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws), Some{13}),
            Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws), Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s, Ls, ws), Some{hv}, ev_f0f) :
      {Cr.Cir.eval.op(Cr.Cir.Op.or{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
        Some{U32.or(U32.or(10, U32.shln(qv, 6n)), 256)},
        Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.and{}, _, Some{U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0))))}), Some{512})),
        Cr.Cir.eval.op(Cr.Cir.Op.shl{}, Cr.Cir.eval.op(Cr.Cir.Op.or{},
          Cr.Cir.eval.op(Cr.Cir.Op.and{}, Some{fva}, Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Some{0}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Some{fva}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13})))),
          Cr.Cir.eval.op(Cr.Cir.Op.and{}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Cr.Cir.Op.sub{}, Cr.Cir.eval.op(Cr.Cir.Op.gt_u{}, Some{fva}, Cr.Cir.eval.op(Cr.Cir.Op.shr_u{}, _, Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    {==}) : {R.Ev(rt.tp.hexpr(), x, s, Ls, ws) == Some{hdr} : Maybe<&2, U32>}}
  %ehdr : {R.Evs([rt.tp.hexpr(), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())], x, s, Ls, []) == Some{[_, ca, foc]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, R.Ev(rt.tp.hexpr(), x, s, Ls, ws), Some{hdr}, he_h) :
    {R.Evs.con(_, R.Evs.con(Lg.Reg(s, Mc.R.x()), R.Evs.con(Lg.Reg(s, Mc.R.focus()), Some{[]}))) == Some{[hdr, ca, foc]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(s, Mc.R.x()), Some{ca}, hrx) :
    {R.Evs.con(Some{hdr}, R.Evs.con(_, R.Evs.con(Lg.Reg(s, Mc.R.focus()), Some{[]}))) == Some{[hdr, ca, foc]} : Maybe<&2, List<&2, U32>>}
  %Equal.sym(Maybe<&2, U32>, Lg.Reg(s, Mc.R.focus()), Some{foc}, hrfoc) :
    {R.Evs.con(Some{hdr}, R.Evs.con(Some{ca}, R.Evs.con(_, Some{[]}))) == Some{[hdr, ca, foc]} : Maybe<&2, List<&2, U32>>}
  {==}))))

# after the fallback make: focus gets the new Tup{q, a, v} cell
def rt.tp.fb_after(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s5: Cr.Cir.State, +s6: Cr.Cir.State, +L5: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +hl5: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrmod5: {Lg.Reg(s5, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +hnx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hfi5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  pm: {s6 == R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{rt.tp.hdr(s5, ca, foc, a, v, q), 1, ca, foc}) : Cr.Cir.State} &
    {U32.is_le(Lg.St.next(s6), 268435456) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s6,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  match pm:
    case (+es6, hnx6):
      +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}} : A.AS}
      +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
      +bud = Me.Budget(x, st, s0)
      +t = {Bk.Term.Tup{q, a, v} : Bk.Term}
      +m5 = Lg.St.cells(s5)
      +qv = Mc.Img.quan(q)
      +d = El.Term.is_data(t)
      +fl = U32.or(256, Bool.pick(U32, d, 512, 0))
      +fv = U32.max(Hp.Fv(m5, ca), Hp.Fv(m5, foc))
      +hdr = rt.tp.hdr(s5, ca, foc, a, v, q)
      +vcell : Cr.Cir.Cell = Cr.Cir.Cell{hdr, 1, ca, foc}
      +s6m = R.Make.st(s5, Mc.R.n(), vcell)
      +n = R.Alloc.cell(s5)
      +hnx_m = {(%es6 : {U32.is_le(Lg.St.next(_), 268435456) == True{} : Bool}; hnx6) : {U32.is_le(Lg.St.next(s6m), 268435456) == True{} : Bool}}
      +hroom5 = rt.h.room(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
      +hfix5 = K.bool.and_r(Hp.Part(x, s5, L5), Hp.Fix(x, s5), hroom5)
      +hr_n = rt.reg_lt(x, s5, Mc.R.n(), hfix5, {==})
      +hrn6m = R.make.regs(s5, Mc.R.n(), vcell, Mc.R.n(), hr_n)
      +hrmod6m = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6m, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1},
        R.make.regs(s5, Mc.R.n(), vcell, Mc.R.mode(), hr_n), hrmod5)
      +hc_node = rt.tp.mk_node(x, s5, L5, fs, Mc.R.n(), ca, foc, a, v, q, d, hH5, {==}, rt.tupa.vals_ok(Hp.Cx.ds(x), q, k, a, b, v, fs, ok))
      +hfv_lt = rt.sp.fv_lt_524288(fv, rt.sp.u32_max_le(Hp.Fv(m5, ca), Hp.Fv(m5, foc), 524287, rt.sp.fv_le_max(Hp.Fd(0n, m5, ca)), rt.sp.fv_le_max(Hp.Fd(0n, m5, foc))))
      +hns : {U32.is_ne(U32.and(hdr, Mc.F.static()), 0) == False{} : Bool} =
        Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
          Hs.hd.has_of(Mc.T.tup(), qv, fl, fv, Mc.F.static(), rt.tupa.fits(q, d, fv, hfv_lt), {==}), rt.tupa.fl_static(d))
      +hH6m = R.h.node(x, s5, L5, [], fs, [], Mc.R.n(), vcell, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], t, hH5, {==}, hnx_m, hc_node)
      +hfix6m = rt.h.fix(x, s6m, Con{n, L5}, [Hp.Rt{n, 0n, t}], fs, [], hH6m)
      +lt_foc6m = rt.reg_lt(x, s6m, Mc.R.focus(), hfix6m, {==})
      +s7 = Lg.St.set(s6m, Mc.R.focus(), n)
      +hH7 = Hp.h.set(x, s6m, Con{n, L5}, [Hp.Rt{n, 0n, t}], fs, [], Mc.R.focus(), n, hH6m, {==})
      +hfoc7 = rt.reg.set_eq(s6m, Mc.R.focus(), n, lt_foc6m)
      +hmod7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6m, Mc.R.mode()), Some{1},
        rt.reg.set_ne(s6m, Mc.R.focus(), n, Mc.R.mode(), lt_foc6m, {==}), hrmod6m)
      +ef7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6m), Lg.St.first(st),
        rt.first.set(s6m, Mc.R.focus(), n), Equal.trans(U32, Lg.St.first(s6m), Lg.St.first(s5), Lg.St.first(st), RP.pr.make_first(s5, Mc.R.n(), vcell), hfi5))
      +hstat7 = Equal.trans(Bool, Nat.is_le(Me.Stat(s7), Me.Stat(st)), Nat.is_le(Me.Stat(s6m), Me.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s7), Me.Stat(s6m), rt.stat.set(s6m, Mc.R.focus(), n)),
        rt.nat.le_trans(Me.Stat(s6m), Me.Stat(s5), Me.Stat(st), RP.pr.stat_make_le(x, s5, L5, Mc.R.n(), vcell, hroom5, hns), hstat5))
      +hhw6m_5 = RP.pr.hw_make(x, s5, L5, Mc.R.n(), vcell, hroom5)
      +hhw7 = {(%Equal.sym(U32, Lg.St.next(s7), Lg.St.next(s6m), Lg.next.set(s6m, Mc.R.focus(), n)) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L5)))) == True{} : Bool};
        (%hnx5 : {Nat.is_le(U32.to_nat(Lg.St.next(s6m)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L5)))) == True{} : Bool}; hhw6m_5)) :
        {R.Hw(st, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L5)) == True{} : Bool}}
      hnext = rt.tp.next(x, st, v, q, k, a, b, fs, s7, Con{n, L5}, n, 1n+List.length(&2, U32, L5), iv, hH7, hfoc7, hmod7, ef7, hhw7,
        N.toLe(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), hl5), hstat7)
      %Equal.sym(Cr.Cir.State, s6, s6m, es6) :
        Lg.Tot.with(funcs, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
      rt.tot_set1(funcs, Mc.R.focus(), Mc.M.g(Mc.R.n()), s6m, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), n, hrn6m, lt_foc6m, hnext)

# the fallback (t4 is 0): a new Tup{q, a, v} cell of x and focus goes to focus
def rt.tp.fallback(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s5: Cr.Cir.State, +L5: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +hl5: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc5: {Lg.Reg(s5, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrq5: {Lg.Reg(s5, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hrmod5: {Lg.Reg(s5, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +hrt4: {Lg.Reg(s5, Mc.R.t4()) == Some{0} : Maybe<&2, U32>},
  +hnx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hfi5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([rt.tp.w2()]), s5,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}} : A.AS}
  +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +hdr = rt.tp.hdr(s5, ca, foc, a, v, q)
  +mk = {Mc.M.make(Mc.R.n(), rt.tp.hexpr(), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus())) : Cr.Cir.Stmt}
  +hroom5 = rt.h.room(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hevs = rt.tp.fb_evs(x, s5, L5, ca, foc, a, v, q, fs, hH5, hrx5, hrfoc5, hrq5)
  +hk1 = N.le_trans(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), hl5), rt.need_ge_1(x, st, s0, iv))
  +hbud_mk = rt.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L5), hk1)
  tmk = R.make.spec(funcs, x, s5, L5, Mc.R.n(), rt.tp.hexpr(), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), hdr, ca, foc, hroom5, {==}, hevs)
  -Qm = {s6 => {s6 == R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}) : Cr.Cir.State} & {U32.is_le(Lg.St.next(s6), 268435456) == True{} : Bool} : Cr.Cir.State -> Type}
  +he_c : {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.t4()), Mc.M.c(0)), s5) == Some{1} : Maybe<&2, U32>} =
    rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.t4()), Mc.M.c(0), s5, 0, 0, hrt4, {==})
  rt.tot_nop(funcs, rt.tp.w2(), s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
    rt.tot_when(funcs, Mc.M.eq(Mc.M.g(Mc.R.t4()), Mc.M.c(0)), Mc.M.do([mk, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
      s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, he_c,
      _ => rt.tot_bind(funcs, mk, Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s5,
        I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L5)), bud, Qm, Mv.Next(x, st, s0, o), Mv.Halt(o), hbud_mk, tmk,
        s6 => pm => rt.tp.fb_after(funcs, x, st, v, q, k, a, b, fs, ca, foc, s5, s6, L5, iv, ok, hl5, hH5, hrmod5, hnx5, hfi5, hstat5, pm)),
      hz => K.bool.ff(Mv.Next(x, st, s0, o)(s5), hz)))


# Mv.mv.ret.tupa: what holds from the pop to the fallback (Pre)
# -------------------------------------------------------------

def rt.tp.P9(+st: Cr.Cir.State, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  Nat.is_le(Me.Stat(s), Me.Stat(st)) && Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st)))

def rt.tp.P8(+st: Cr.Cir.State, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  U32.is_eq(Lg.St.first(s), Lg.St.first(st)) && rt.tp.P9(st, s, Ls)

def rt.tp.P7(+st: Cr.Cir.State, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  U32.is_eq(Lg.St.next(s), Lg.St.next(st)) && rt.tp.P8(st, s, Ls)

def rt.tp.P6(+st: Cr.Cir.State, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  I.Mb.is(Lg.Reg(s, Mc.R.t4()), 0) && rt.tp.P7(st, s, Ls)

def rt.tp.P5(+st: Cr.Cir.State, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  I.Mb.is(Lg.Reg(s, Mc.R.mode()), 1) && rt.tp.P6(st, s, Ls)

def rt.tp.P4(+st: Cr.Cir.State, +q: Bk.Quan, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  I.Mb.is(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q)) && rt.tp.P5(st, s, Ls)

def rt.tp.P3(+st: Cr.Cir.State, +foc: U32, +q: Bk.Quan, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  I.Mb.is(Lg.Reg(s, Mc.R.focus()), foc) && rt.tp.P4(st, q, s, Ls)

def rt.tp.P2(+st: Cr.Cir.State, +ca: U32, +foc: U32, +q: Bk.Quan, +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  I.Mb.is(Lg.Reg(s, Mc.R.x()), ca) && rt.tp.P3(st, foc, q, s, Ls)

# the facts at the pop, and t4 is 0
def rt.tp.Pre(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +s: Cr.Cir.State, +Ls: List<&2, U32>) -> Bool:
  Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && rt.tp.P2(st, ca, foc, q, s, Ls)

def rt.tp.pre_elim(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +s: Cr.Cir.State, +Ls: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, Ls) == True{} : Bool}, -G: Type,
  k: @+hH: {Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool} ->
    @+hrx: {Lg.Reg(s, Mc.R.x()) == Some{ca} : Maybe<&2, U32>} ->
    @+hrfoc: {Lg.Reg(s, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>} ->
    @+hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>} ->
    @+hrmod: {Lg.Reg(s, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} ->
    @+hrt4: {Lg.Reg(s, Mc.R.t4()) == Some{0} : Maybe<&2, U32>} ->
    @+hnx: {Lg.St.next(s) == Lg.St.next(st) : U32} ->
    @+hfi: {Lg.St.first(s) == Lg.St.first(st) : U32} ->
    @+hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool} ->
    @+hl: {Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool} -> G) -> G:
  +hH = K.bool.and_l(Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), rt.tp.P2(st, ca, foc, q, s, Ls), hp)
  +p2 = K.bool.and_r(Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), rt.tp.P2(st, ca, foc, q, s, Ls), hp)
  +hrx = rt.mb_eq(Lg.Reg(s, Mc.R.x()), ca, K.bool.and_l(I.Mb.is(Lg.Reg(s, Mc.R.x()), ca), rt.tp.P3(st, foc, q, s, Ls), p2))
  +p3 = K.bool.and_r(I.Mb.is(Lg.Reg(s, Mc.R.x()), ca), rt.tp.P3(st, foc, q, s, Ls), p2)
  +hrfoc = rt.mb_eq(Lg.Reg(s, Mc.R.focus()), foc, K.bool.and_l(I.Mb.is(Lg.Reg(s, Mc.R.focus()), foc), rt.tp.P4(st, q, s, Ls), p3))
  +p4 = K.bool.and_r(I.Mb.is(Lg.Reg(s, Mc.R.focus()), foc), rt.tp.P4(st, q, s, Ls), p3)
  +hrq = rt.mb_eq(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q), K.bool.and_l(I.Mb.is(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q)), rt.tp.P5(st, s, Ls), p4))
  +p5 = K.bool.and_r(I.Mb.is(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q)), rt.tp.P5(st, s, Ls), p4)
  +hrmod = rt.mb_eq(Lg.Reg(s, Mc.R.mode()), 1, K.bool.and_l(I.Mb.is(Lg.Reg(s, Mc.R.mode()), 1), rt.tp.P6(st, s, Ls), p5))
  +p6 = K.bool.and_r(I.Mb.is(Lg.Reg(s, Mc.R.mode()), 1), rt.tp.P6(st, s, Ls), p5)
  +hrt4 = rt.mb_eq(Lg.Reg(s, Mc.R.t4()), 0, K.bool.and_l(I.Mb.is(Lg.Reg(s, Mc.R.t4()), 0), rt.tp.P7(st, s, Ls), p6))
  +p7 = K.bool.and_r(I.Mb.is(Lg.Reg(s, Mc.R.t4()), 0), rt.tp.P7(st, s, Ls), p6)
  +hnx = SB.U32.eq(Lg.St.next(s), Lg.St.next(st), K.bool.and_l(U32.is_eq(Lg.St.next(s), Lg.St.next(st)), rt.tp.P8(st, s, Ls), p7))
  +p8 = K.bool.and_r(U32.is_eq(Lg.St.next(s), Lg.St.next(st)), rt.tp.P8(st, s, Ls), p7)
  +hfi = SB.U32.eq(Lg.St.first(s), Lg.St.first(st), K.bool.and_l(U32.is_eq(Lg.St.first(s), Lg.St.first(st)), rt.tp.P9(st, s, Ls), p8))
  +p9 = K.bool.and_r(U32.is_eq(Lg.St.first(s), Lg.St.first(st)), rt.tp.P9(st, s, Ls), p8)
  +hstat = K.bool.and_l(Nat.is_le(Me.Stat(s), Me.Stat(st)), Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st))), p9)
  +hl = K.bool.and_r(Nat.is_le(Me.Stat(s), Me.Stat(st)), Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st))), p9)
  k(hH, hrx, hrfoc, hrq, hrmod, hrt4, hnx, hfi, hstat, hl)

def rt.tp.mb_of(+r: Maybe<&2, U32>, +c: U32, +e: {r == Some{c} : Maybe<&2, U32>}) -> {I.Mb.is(r, c) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, r, Some{c}, e) : {I.Mb.is(_, c) == True{} : Bool}
  IP.img.u32.eq_refl(c)

def rt.tp.u32_eq_of(+a: U32, +b: U32, +e: {a == b : U32}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(U32, a, b, e) : {U32.is_eq(_, b) == True{} : Bool}
  IP.img.u32.eq_refl(b)

def rt.tp.pre_intro(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +s: Cr.Cir.State, +Ls: List<&2, U32>,
  +hH: {Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx: {Lg.Reg(s, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc: {Lg.Reg(s, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrq: {Lg.Reg(s, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hrmod: {Lg.Reg(s, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +hrt4: {Lg.Reg(s, Mc.R.t4()) == Some{0} : Maybe<&2, U32>},
  +hnx: {Lg.St.next(s) == Lg.St.next(st) : U32},
  +hfi: {Lg.St.first(s) == Lg.St.first(st) : U32},
  +hstat: {Nat.is_le(Me.Stat(s), Me.Stat(st)) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool}) ->
  {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, Ls) == True{} : Bool}:
  K.bool.and_i(Hp.H(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), rt.tp.P2(st, ca, foc, q, s, Ls), hH,
  K.bool.and_i(I.Mb.is(Lg.Reg(s, Mc.R.x()), ca), rt.tp.P3(st, foc, q, s, Ls), rt.tp.mb_of(Lg.Reg(s, Mc.R.x()), ca, hrx),
  K.bool.and_i(I.Mb.is(Lg.Reg(s, Mc.R.focus()), foc), rt.tp.P4(st, q, s, Ls), rt.tp.mb_of(Lg.Reg(s, Mc.R.focus()), foc, hrfoc),
  K.bool.and_i(I.Mb.is(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q)), rt.tp.P5(st, s, Ls), rt.tp.mb_of(Lg.Reg(s, Mc.R.q()), Mc.Img.quan(q), hrq),
  K.bool.and_i(I.Mb.is(Lg.Reg(s, Mc.R.mode()), 1), rt.tp.P6(st, s, Ls), rt.tp.mb_of(Lg.Reg(s, Mc.R.mode()), 1, hrmod),
  K.bool.and_i(I.Mb.is(Lg.Reg(s, Mc.R.t4()), 0), rt.tp.P7(st, s, Ls), rt.tp.mb_of(Lg.Reg(s, Mc.R.t4()), 0, hrt4),
  K.bool.and_i(U32.is_eq(Lg.St.next(s), Lg.St.next(st)), rt.tp.P8(st, s, Ls), rt.tp.u32_eq_of(Lg.St.next(s), Lg.St.next(st), hnx),
  K.bool.and_i(U32.is_eq(Lg.St.first(s), Lg.St.first(st)), rt.tp.P9(st, s, Ls), rt.tp.u32_eq_of(Lg.St.first(s), Lg.St.first(st), hfi),
  K.bool.and_i(Nat.is_le(Me.Stat(s), Me.Stat(st)), Nat.is_le(List.length(&2, U32, Ls), List.length(&2, U32, Hp.V.Live(st))), hstat, hl)))))))))

# a register outside x, focus, q, mode, t4 and sp gets a value: Pre stays
def rt.tp.pre_set(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan, +fs: List<&2, A.AF>,
  +s: Cr.Cir.State, +Ls: List<&2, U32>, +r: Nat, +w: U32,
  +hr: {Nat.is_lt(r, Mc.Mach.regs()) && Bool.not(Nat.is_eq(r, Mc.R.sp())) == True{} : Bool},
  +hne_x: {Nat.is_eq(r, Mc.R.x()) == False{} : Bool},
  +hne_foc: {Nat.is_eq(r, Mc.R.focus()) == False{} : Bool},
  +hne_q: {Nat.is_eq(r, Mc.R.q()) == False{} : Bool},
  +hne_mod: {Nat.is_eq(r, Mc.R.mode()) == False{} : Bool},
  +hne_t4: {Nat.is_eq(r, Mc.R.t4()) == False{} : Bool},
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, Ls) == True{} : Bool}) ->
  {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, Lg.St.set(s, r, w), Ls) == True{} : Bool}:
  +s2 = Lg.St.set(s, r, w)
  rt.tp.pre_elim(x, st, ca, foc, a, v, q, fs, s, Ls, hp, {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s2, Ls) == True{} : Bool},
    +hH => +hrx => +hrfoc => +hrq => +hrmod => +hrt4 => +hnx => +hfi => +hstat => +hl =>
    +hfix = rt.h.fix(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH)
    +hlt = rt.reg_lt(x, s, r, hfix, K.bool.and_l(Nat.is_lt(r, Mc.Mach.regs()), Bool.not(Nat.is_eq(r, Mc.R.sp())), hr))
    rt.tp.pre_intro(x, st, ca, foc, a, v, q, fs, s2, Ls,
      Hp.h.set(x, s, Ls, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], r, w, hH, hr),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.x()), Lg.Reg(s, Mc.R.x()), Some{ca}, rt.reg.set_ne(s, r, w, Mc.R.x(), hlt, hne_x), hrx),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.focus()), Lg.Reg(s, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s, r, w, Mc.R.focus(), hlt, hne_foc), hrfoc),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.q()), Lg.Reg(s, Mc.R.q()), Some{Mc.Img.quan(q)}, rt.reg.set_ne(s, r, w, Mc.R.q(), hlt, hne_q), hrq),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.mode()), Lg.Reg(s, Mc.R.mode()), Some{1}, rt.reg.set_ne(s, r, w, Mc.R.mode(), hlt, hne_mod), hrmod),
      Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.t4()), Lg.Reg(s, Mc.R.t4()), Some{0}, rt.reg.set_ne(s, r, w, Mc.R.t4(), hlt, hne_t4), hrt4),
      Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s), Lg.St.next(st), Lg.next.set(s, r, w), hnx),
      Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s), Lg.St.first(st), rt.first.set(s, r, w), hfi),
      (%Equal.sym(Nat, Me.Stat(s2), Me.Stat(s), rt.stat.set(s, r, w)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat),
      hl))

# the fallback, from Pre
def rt.tp.fb(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s: Cr.Cir.State, +Ls: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, Ls) == True{} : Bool}) ->
  Lg.Tot.with(funcs, Mc.M.do([rt.tp.w2()]), s,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  rt.tp.pre_elim(x, st, ca, foc, a, v, q, fs, s, Ls, hp,
    Lg.Tot.with(funcs, Mc.M.do([rt.tp.w2()]), s,
      Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
      Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
      Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})),
    +hH => +hrx => +hrfoc => +hrq => +hrmod => +hrt4 => +hnx => +hfi => +hstat => +hl =>
      rt.tp.fallback(funcs, x, st, v, q, k, a, b, fs, ca, foc, s, Ls, iv, ok, hl, hH, hrx, hrfoc, hrq, hrmod, hrt4, hnx, hfi, hstat))


# Mv.mv.ret.tupa: the switch on t3 - 2 (copied from Codegen/sem_tree.bend and the Cir sim files)
# -----------------------------------------------------------------------------------------------

def rt.tp.pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def rt.tp.nat_is_pos(z: Nat) -> Bool:
  match z:
    case 0n:
      False{}
    case 1n+_:
      True{}

def rt.tp.word_adc_sub_id(n: Nat, w: Word(n)) -> {Word.adc(n, w, N.ones(n, 0n), True{}, True{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, +t}:
      %rt.tp.word_adc_sub_id(p, t) : {WCon{False{}, Word.adc(p, t, N.ones(p, 0n), True{}, True{})} == WCon{False{}, _} : Word(1n+p)}
      {==}
    case 1n+p WCon{True{}, +t}:
      %rt.tp.word_adc_sub_id(p, t) : {WCon{True{}, Word.adc(p, t, N.ones(p, 0n), True{}, True{})} == WCon{True{}, _} : Word(1n+p)}
      {==}

def rt.tp.word_sub_bit0(n: Nat, w: Word(1n+n)) ->
  {Word.adc(1n+n, w, N.bit(1n+n, 0n), True{}, True{}) == Word.adc(1n+n, w, N.ones(1n+n, 0n), True{}, False{}) : Word(1n+n)}:
  match w:
    case WCon{False{}, +t}:
      {==}
    case WCon{True{}, +t}:
      {==}

def rt.tp.nat_double_succ_inv(a: Nat, +k: Nat, +e: {Nat.double(a) == 1n+k : Nat}) ->
  &q:Nat -> {a == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat}:
  match a:
    case 0n:
      K.bool.ff(&q:Nat -> {0n == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat},
        Equal.cong(Nat, Bool, rt.tp.nat_is_pos, 0n, 1n+k, e))
    case 1n+q:
      +ek : {1n+Nat.double(q) == k : Nat} =
        Equal.cong(Nat, Nat, z => rt.tp.pred(z), 1n+(1n+Nat.double(q)), 1n+k, e)
      (q, ({==}, Equal.sym(Nat, 1n+Nat.double(q), k, ek)))

def rt.tp.word_dec_step(+p: Nat, +t: Word(p), +k: Nat,
  inv: &q:Nat -> {Word.to_nat(p, t) == 1n+q : Nat} & {k == 1n+Nat.double(q) : Nat},
  rec: @+q:Nat -> {Word.to_nat(p, t) == 1n+q : Nat} -> {Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{})) == q : Nat}) ->
  {1n+Nat.double(Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{}))) == k : Nat}:
  match inv:
    case Tuple{+q, Tuple{+et, +ek}}:
      +ih = rec(q, et)
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{}))), 1n+Nat.double(q), k,
        Equal.cong(Nat, Nat, z => 1n+Nat.double(z), Word.to_nat(p, Word.adc(p, t, N.ones(p, 0n), True{}, False{})), q, ih),
        Equal.sym(Nat, k, 1n+Nat.double(q), ek))

def rt.tp.word_dec_to_nat(+n: Nat, w: Word(n), +k: Nat, +e: {Word.to_nat(n, w) == 1n+k : Nat}) ->
  {Word.to_nat(n, Word.adc(n, w, N.ones(n, 0n), True{}, False{})) == k : Nat}:
  match n w:
    case 0n WNil{}:
      K.bool.ff({0n == k : Nat},
        Equal.cong(Nat, Bool, rt.tp.nat_is_pos, 0n, 1n+k, e))
    case 1n+p WCon{True{}, +t}:
      +ek : {Nat.double(Word.to_nat(p, t)) == k : Nat} =
        Equal.cong(Nat, Nat, z => rt.tp.pred(z), 1n+Nat.double(Word.to_nat(p, t)), 1n+k, e)
      %Equal.sym(Word(p), Word.adc(p, t, N.ones(p, 0n), True{}, True{}), t, rt.tp.word_adc_sub_id(p, t)) :
        {Nat.double(Word.to_nat(p, _)) == k : Nat}
      ek
    case 1n+p WCon{False{}, +t}:
      rt.tp.word_dec_step(p, t, k, rt.tp.nat_double_succ_inv(Word.to_nat(p, t), k, e),
        q => et => rt.tp.word_dec_to_nat(p, t, q, et))

def rt.tp.u32_sub1_to_nat(v: U32, +k: Nat, +e: {U32.to_nat(v) == 1n+k : Nat}) ->
  {U32.to_nat(U32.sub(v, 1)) == k : Nat}:
  match v:
    case U32{+w}:
      %Equal.sym(Word(32n), Word.adc(32n, w, N.bit(32n, 0n), True{}, True{}),
        Word.adc(32n, w, N.ones(32n, 0n), True{}, False{}), rt.tp.word_sub_bit0(31n, w)) :
        {Word.to_nat(32n, _) == k : Nat}
      rt.tp.word_dec_to_nat(32n, w, k, e)

def rt.tp.u32_rel_zero_ok(c: Cmp, +v: U32, r: N.Rel(c, U32.to_nat(v), 0n),
  +e: {U32.to_nat(v) == 0n : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n+_, 0n); r)
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, %e : N.Le(1n, _); r)

def rt.tp.u32_to_nat_zero_ok(+v: U32, +e: {U32.to_nat(v) == 0n : Nat}) -> {U32.is_zero(v) == True{} : Bool}:
  rt.tp.u32_rel_zero_ok(U32.cmp(v, 0), v, N.U32.rel(v, 0), e)

def rt.tp.u32_succ_go(nv: Nat, +v: U32, +j: Nat, +env: {U32.to_nat(v) == nv : Nat},
  +hnz: {U32.is_zero(v) == False{} : Bool}, +ej: {U32.to_nat(U32.sub(v, 1)) == j : Nat}) -> {nv == 1n+j : Nat}:
  match nv:
    case 0n:
      K.bool.tf({0n == 1n+j : Nat},
        Equal.trans(Bool, True{}, U32.is_zero(v), False{}, Equal.sym(Bool, U32.is_zero(v), True{}, rt.tp.u32_to_nat_zero_ok(v, env)), hnz))
    case 1n+kk:
      +ek = rt.tp.u32_sub1_to_nat(v, kk, env)
      Equal.cong(Nat, Nat, z => 1n+z, kk, j, Equal.trans(Nat, kk, U32.to_nat(U32.sub(v, 1)), j, Equal.sym(Nat, U32.to_nat(U32.sub(v, 1)), kk, ek), ej))

# br_table.target(n, v, acc) is acc + to_nat(v) when to_nat(v) < n, else acc + n
def rt.tp.bt_split.go(n: Nat, +v: U32, +acc: Nat, -G: Type, z: Bool,
  +hz: {z == U32.is_zero(v) : Bool},
  hit: @+j: Nat -> @+ej: {U32.to_nat(v) == j : Nat} -> @+hj: {Nat.is_lt(j, n) == True{} : Bool} ->
    @+et: {Cr.Cir.br_table.target(n, v, acc) == Nat.add(j, acc) : Nat} -> G,
  miss: @+et: {Cr.Cir.br_table.target(n, v, acc) == Nat.add(n, acc) : Nat} -> G) -> G:
  match n:
    case 0n:
      miss({==})
    case 1n++p:
      match z:
        case True{}:
          +h1 : {U32.is_zero(v) == True{} : Bool} = Equal.sym(Bool, z, U32.is_zero(v), hz)
          hit(0n, Equal.cong(U32, Nat, w => U32.to_nat(w), v, 0, K.u32.is_zero_t(v, h1)), {==},
            (%Equal.sym(Bool, U32.is_zero(v), True{}, h1) :
              {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == acc : Nat}; {==}))
        case False{}:
          +hnz : {U32.is_zero(v) == False{} : Bool} = Equal.sym(Bool, z, U32.is_zero(v), hz)
          rt.tp.bt_split.go(p, U32.sub(v, 1), 1n+acc, G, U32.is_zero(U32.sub(v, 1)), {==},
            +j => +ej => +hj => +et => hit(1n+j, rt.tp.u32_succ_go(U32.to_nat(v), v, j, {==}, hnz, ej), hj,
              (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
                {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == 1n+Nat.add(j, acc) : Nat};
                Equal.trans(Nat, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), Nat.add(j, 1n+acc), 1n+Nat.add(j, acc), et, rt.nat.add_succ_r(j, acc)))),
            +et => miss(
              (%Equal.sym(Bool, U32.is_zero(v), False{}, hnz) :
                {Bool.pick(Nat, _, acc, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc)) == 1n+Nat.add(p, acc) : Nat};
                Equal.trans(Nat, Cr.Cir.br_table.target(p, U32.sub(v, 1), 1n+acc), Nat.add(p, 1n+acc), 1n+Nat.add(p, acc), et, rt.nat.add_succ_r(p, acc)))))

def rt.tp.bt_split(n: Nat, +v: U32, +acc: Nat, -G: Type,
  hit: @+j: Nat -> @+ej: {U32.to_nat(v) == j : Nat} -> @+hj: {Nat.is_lt(j, n) == True{} : Bool} ->
    @+et: {Cr.Cir.br_table.target(n, v, acc) == Nat.add(j, acc) : Nat} -> G,
  miss: @+et: {Cr.Cir.br_table.target(n, v, acc) == Nat.add(n, acc) : Nat} -> G) -> G:
  rt.tp.bt_split.go(n, v, acc, G, U32.is_zero(v), {==}, hit, miss)

def rt.tp.w_subadd(+n: Nat, +x: Word(n), +p: Word(n), c: Bool) ->
  {Word.adc(n, Word.adc(n, x, p, True{}, c), p, False{}, Bool.not(c)) == x : Word(n)}:
  match n:
    case 0n:
      match x p:
        case WNil{} WNil{}:
          {==}
    case 1n+q:
      match x p c:
        case WCon{False{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rt.tp.w_subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rt.tp.w_subadd(q, xt, pt, True{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rt.tp.w_subadd(q, xt, pt, False{}))
        case WCon{False{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{False{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rt.tp.w_subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rt.tp.w_subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{False{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rt.tp.w_subadd(q, xt, pt, True{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} False{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, False{}), pt, False{}, True{}), xt, rt.tp.w_subadd(q, xt, pt, False{}))
        case WCon{True{}, +xt} WCon{True{}, +pt} True{}:
          Equal.cong(Word(q), Word(1n+q), z => WCon{True{}, z}, Word.adc(q, Word.adc(q, xt, pt, True{}, True{}), pt, False{}, False{}), xt, rt.tp.w_subadd(q, xt, pt, True{}))

def rt.tp.u32_subadd(+x: U32, +p: U32) -> {U32.add(U32.sub(x, p), p) == x : U32}:
  match x p:
    case U32{+xw} U32{+pw}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, Word.adc(32n, xw, pw, True{}, True{}), pw, False{}, False{}), xw, rt.tp.w_subadd(32n, xw, pw, True{}))

def rt.tp.u32_eq_of_nat_go(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), r)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, r)))

def rt.tp.u32_eq_of_nat(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {U32.is_eq(a, b) == True{} : Bool}:
  rt.tp.u32_eq_of_nat_go(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# t3 - 2 reads as c - 2: t3 is c
def rt.tp.t3_of(+t3: U32, +c: U32, +ej: {U32.to_nat(U32.sub(t3, 2)) == U32.to_nat(U32.sub(c, 2)) : Nat}) -> {t3 == c : U32}:
  +e1 = SB.U32.eq(U32.sub(t3, 2), U32.sub(c, 2), rt.tp.u32_eq_of_nat(U32.sub(t3, 2), U32.sub(c, 2), ej))
  Equal.trans(U32, t3, U32.add(U32.sub(t3, 2), 2), c, Equal.sym(U32, U32.add(U32.sub(t3, 2), 2), t3, rt.tp.u32_subadd(t3, 2)),
    Equal.trans(U32, U32.add(U32.sub(t3, 2), 2), U32.add(U32.sub(c, 2), 2), c,
      Equal.cong(U32, U32, z => U32.add(z, 2), U32.sub(t3, 2), U32.sub(c, 2), e1), rt.tp.u32_subadd(c, 2)))


# Mv.mv.ret.tupa: shared arithmetic and image helpers for w1
# ---------------------------------------------------------

def rt.tp.bool_true_of_nz(b: Bool, +h: {U32.is_zero(Bool.to_u32(b)) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: K.bool.tf({False{} == True{} : Bool}, h)

def rt.tp.quan_eq_q1(q: Bk.Quan, +h: {U32.is_eq(Mc.Img.quan(q), 1) == True{} : Bool}) -> {q == Bk.Quan.Q1{} : Bk.Quan}:
  match q:
    case Bk.Quan.Q0{}: K.bool.ff({Bk.Quan.Q0{} == Bk.Quan.Q1{} : Bk.Quan}, h)
    case Bk.Quan.Q1{}: {==}
    case Bk.Quan.Q2{}: K.bool.ff({Bk.Quan.Q2{} == Bk.Quan.Q1{} : Bk.Quan}, h)

def rt.tp.v_is_of_some(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def rt.tp.hw0(+st: Cr.Cir.State, +st2: Cr.Cir.State, +fi: U32,
  +hn: {Lg.St.next(st2) == Lg.St.next(st) : U32}) -> {R.Hw(st, st2, fi, 0n) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Lg.St.next(st2)), U32.to_nat(Lg.St.next(st)),
    Equal.cong(U32, Nat, U32.to_nat, Lg.St.next(st2), Lg.St.next(st), hn)) :
    {Nat.is_le(_, Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(fi), 0n))) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(U32.to_nat(fi), 0n), U32.to_nat(fi), rt.nat.add_zero_r(U32.to_nat(fi))) :
    {Nat.is_le(U32.to_nat(Lg.St.next(st)), Nat.max(U32.to_nat(Lg.St.next(st)), _)) == True{} : Bool}
  rt.nat.le_max_l(U32.to_nat(Lg.St.next(st)), U32.to_nat(fi))

def rt.tp.img_fixed(+x: Hp.Cx, +m: Cr.Cir.Cells, +hi: {Hp.ImgOK(x, m) == True{} : Bool}, -G: Type,
  cont: @+h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool} ->
    @+h_unit_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool} ->
    @+h_con_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.con(), Pg.Program.name.con()) == True{} : Bool} ->
    @+h_wnil_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.wnil(), Pg.Program.name.wnil()) == True{} : Bool} ->
    @+h_wcon_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.wcon(), Pg.Program.name.wcon()) == True{} : Bool} ->
    @+h_true_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.true(), Pg.Program.name.true()) == True{} : Bool} ->
    @+h_false_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.false(), Pg.Program.name.false()) == True{} : Bool} ->
    @+h_u32_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.u32(), Mc.Img.name.u32()) == True{} : Bool} ->
    @+h_zero_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.zero(), Mc.Img.name.zero()) == True{} : Bool} ->
    @+h_succ_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.succ(), Mc.Img.name.succ()) == True{} : Bool} ->
    @+h_wnil_a: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool} ->
    @+h_zero_a: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool} -> G) -> G:
  +g = U32.to_nat(Hp.Cx.im(x))
  +h1 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), g, x, m, Mc.I.book()), hi)
  +h2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m) && Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), h1)
  +h3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(g, x, m), Hp.ImgOK.bytes(256n, 0, m), h2)
  +h307 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), h3)
  +hf = K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(g, x, m), h3)
  +lu = Hp.ImgOK.lab(g, x, m, Mc.N.unit(), Pg.Program.name.unit())
  +ln = Hp.ImgOK.lab(g, x, m, Mc.N.nil(), Pg.Program.name.nil())
  +lc = Hp.ImgOK.lab(g, x, m, Mc.N.con(), Pg.Program.name.con())
  +lwn = Hp.ImgOK.lab(g, x, m, Mc.N.wnil(), Pg.Program.name.wnil())
  +lwc = Hp.ImgOK.lab(g, x, m, Mc.N.wcon(), Pg.Program.name.wcon())
  +ltr = Hp.ImgOK.lab(g, x, m, Mc.N.true(), Pg.Program.name.true())
  +lfa = Hp.ImgOK.lab(g, x, m, Mc.N.false(), Pg.Program.name.false())
  +p7 = lu && ln && lc && lwn && lwc && ltr && lfa
  +p8 = p7 && Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{}))
  +p9 = p8 && Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{}))
  +p10 = p9 && Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{}))
  +p11 = p10 && Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main())
  +p12 = p11 && Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32())
  +p13 = p12 && Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero())
  +p14 = p13 && Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ())
  +p15 = p14 && Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt())
  +p16 = p15 && Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq())
  +p17 = p16 && Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt())
  +p18 = p17 && Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([]))
  +p19 = p18 && Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{}))
  +p20 = p19 && Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{}))
  +p21 = p20 && Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{}))
  +p22 = p21 && Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n))
  +p23 = p22 && Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), []))
  +p24 = p23 && Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), []))
  +p25 = p24 && Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), []))
  +f25 = K.bool.and_l(p25, Hp.ImgOK.at(g, x, m, Mc.I.ref_main(), Bk.Term.Ref{Pg.Program.name.main()}), hf)
  +f24 = K.bool.and_l(p24, Hp.ImgOK.at(g, x, m, Mc.I.gt(), Pg.Program.ctor(Mc.Img.name.gt(), [])), f25)
  +f23 = K.bool.and_l(p23, Hp.ImgOK.at(g, x, m, Mc.I.eq(), Pg.Program.ctor(Mc.Img.name.eq(), [])), f24)
  +f22 = K.bool.and_l(p22, Hp.ImgOK.at(g, x, m, Mc.I.lt(), Pg.Program.ctor(Mc.Img.name.lt(), [])), f23)
  +h_zero_a = K.bool.and_r(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), f22)
  +f21 = K.bool.and_l(p21, Hp.ImgOK.at(g, x, m, Mc.I.zero(), Hp.V.nat(0n)), f22)
  +h_wnil_a = K.bool.and_r(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f21)
  +f20 = K.bool.and_l(p20, Hp.ImgOK.at(g, x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})), f21)
  +f19 = K.bool.and_l(p19, Hp.ImgOK.at(g, x, m, Mc.I.false(), Pg.Program.bit(False{})), f20)
  +f18 = K.bool.and_l(p18, Hp.ImgOK.at(g, x, m, Mc.I.true(), Pg.Program.bit(True{})), f19)
  +f17 = K.bool.and_l(p17, Hp.ImgOK.at(g, x, m, Mc.I.nil(), Pg.Program.bytes([])), f18)
  +f16 = K.bool.and_l(p16, Hp.ImgOK.lab(g, x, m, Mc.N.gt(), Mc.Img.name.gt()), f17)
  +f15 = K.bool.and_l(p15, Hp.ImgOK.lab(g, x, m, Mc.N.eq(), Mc.Img.name.eq()), f16)
  +f14 = K.bool.and_l(p14, Hp.ImgOK.lab(g, x, m, Mc.N.lt(), Mc.Img.name.lt()), f15)
  +h_succ_l = K.bool.and_r(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), f14)
  +f13 = K.bool.and_l(p13, Hp.ImgOK.lab(g, x, m, Mc.N.succ(), Mc.Img.name.succ()), f14)
  +h_zero_l = K.bool.and_r(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), f13)
  +f12 = K.bool.and_l(p12, Hp.ImgOK.lab(g, x, m, Mc.N.zero(), Mc.Img.name.zero()), f13)
  +h_u32_l = K.bool.and_r(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), f12)
  +f11 = K.bool.and_l(p11, Hp.ImgOK.lab(g, x, m, Mc.N.u32(), Mc.Img.name.u32()), f12)
  +f10 = K.bool.and_l(p10, Hp.ImgOK.lab(g, x, m, Mc.N.main(), Pg.Program.name.main()), f11)
  +f9 = K.bool.and_l(p9, Hp.ImgOK.lab(g, x, m, Mc.N.q2(), El.Quan.name(Bk.Quan.Q2{})), f10)
  +f8 = K.bool.and_l(p8, Hp.ImgOK.lab(g, x, m, Mc.N.q1(), El.Quan.name(Bk.Quan.Q1{})), f9)
  +f7 = K.bool.and_l(p7, Hp.ImgOK.lab(g, x, m, Mc.N.q0(), El.Quan.name(Bk.Quan.Q0{})), f8)
  +p6 = lu && ln && lc && lwn && lwc && ltr
  +h_false_l = K.bool.and_r(p6, lfa, f7)
  +f6 = K.bool.and_l(p6, lfa, f7)
  +p5 = lu && ln && lc && lwn && lwc
  +h_true_l = K.bool.and_r(p5, ltr, f6)
  +f5 = K.bool.and_l(p5, ltr, f6)
  +p4 = lu && ln && lc && lwn
  +h_wcon_l = K.bool.and_r(p4, lwc, f5)
  +f4 = K.bool.and_l(p4, lwc, f5)
  +p3 = lu && ln && lc
  +h_wnil_l = K.bool.and_r(p3, lwn, f4)
  +f3 = K.bool.and_l(p3, lwn, f4)
  +p2 = lu && ln
  +h_con_l = K.bool.and_r(p2, lc, f3)
  +f2 = K.bool.and_l(p2, lc, f3)
  +h_unit_l = K.bool.and_l(lu, ln, f2)
  cont(h307, h_unit_l, h_con_l, h_wnil_l, h_wcon_l, h_true_l, h_false_l, h_u32_l, h_zero_l, h_succ_l, h_wnil_a, h_zero_a)

# a STATIC cell whose tag has mask 0 reads with no real variables
def rt.tp.static_rc_mask0(g: Nat, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +c: U32, +tg: U32,
  +hg: N.Le(1n, g), +etg: {Hp.Tg(Lg.St.cells(st), c) == tg : U32},
  +hnz_tg: {U32.is_zero(tg) == False{} : Bool},
  +hmk_tg: {Hs.Tbl.mask(tg) == 0 : U32},
  +himg: {Hp.V.img(x, Lg.St.cells(st), c) == True{} : Bool},
  +hnb: {Hp.Fl(Lg.St.cells(st), c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.rc(g, Lg.St.cells(st), c, 0n) && Hp.V.all.in(Hp.V.cells(g, Lg.St.cells(st), c), x, st, L) == True{} : Bool}:
  match g:
    case 0n: Empty.absurd({Hp.V.rc(0n, Lg.St.cells(st), c, 0n) && Hp.V.all.in(Hp.V.cells(0n, Lg.St.cells(st), c), x, st, L) == True{} : Bool}, hg)
    case 1n++f:
      +m = Lg.St.cells(st)
      +emk = rt.sp.v_mask_not_build(m, c, hnb)
      +hmk_c : {Hp.V.mask(m, c) == 0 : U32} =
        Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 0,
          emk, Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(tg), 0,
            Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), tg, etg), hmk_tg))
      +hrc : {Hp.V.rc(1n+f, m, c, 0n) == True{} : Bool} =
        %Equal.sym(U32, Hp.Tg(m, c), tg, etg) :
          {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
        %Equal.sym(Bool, U32.is_zero(tg), False{}, hnz_tg) :
          {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), 0n),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n))))) == True{} : Bool}
        Equal.trans(Bool,
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n)))) &&
          Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n)))), True{}, True{},
          Equal.cong(U32, Bool, mk =>
            Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(tg, 3n)))),
            Hp.V.mask(m, c), 0, hmk_c),
          {==})
      +ecells = Equal.cong(U32, List<&2, U32>, mk => Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
        Hp.V.mask(m, c), 0, hmk_c)
      +hall = Equal.trans(Bool, Hp.V.all.in(Hp.V.cells(1n+f, m, c), x, st, L), Hp.V.all.in([c], x, st, L), True{},
        Equal.cong(List<&2, U32>, Bool, z => Hp.V.all.in(z, x, st, L), Hp.V.cells(1n+f, m, c), [c], ecells),
        K.bool.and_i(Hp.V.in(x, st, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), himg), {==}))
      K.bool.and_i(Hp.V.rc(1n+f, m, c, 0n), Hp.V.all.in(Hp.V.cells(1n+f, m, c), x, st, L), hrc, hall)

# add a STATIC image constant c (tag tg, mask 0, reading as t) as a root
def rt.tp.h_img_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +tg: U32, +t: Bk.Term, +g: Nat,
  +eg: {g == U32.to_nat(Hp.Cx.im(x)) : Nat},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hc_nz: {U32.is_zero(c) == False{} : Bool},
  +hc_im: {U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool},
  +hH: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +h_at: {Hp.ImgOK.at(g, x, Lg.St.cells(st), c, t) == True{} : Bool},
  +etg: {Hp.Tg(Lg.St.cells(st), c) == tg : U32},
  +hnz_tg: {U32.is_zero(tg) == False{} : Bool},
  +hmk_tg: {Hs.Tbl.mask(tg) == 0 : U32}) ->
  {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +hfix = rt.h.fix(x, st, L, rs, fs, chs, hH)
  +h1 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(g, m, c), x), h_at)
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t), h1)
  +hvis0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(g, x, m, c, 0n), t), h1)
  +htm0g = rt.v_is_some(Hp.V.tm(g, x, m, c, 0n), t, hvis0)
  +htm0 : {Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>} =
    Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n), Hp.V.tm(g, x, m, c, 0n), Some{t},
      Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), U32.to_nat(Hp.Cx.im(x)), g, Equal.sym(Nat, g, U32.to_nat(Hp.Cx.im(x)), eg)),
      htm0g)
  +hchk = Hp.view.chk(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n, t, htm0)
  +hnb = rt.sp.chk_not_build(x, m, c, 0n, t, hchk)
  +himg : {Hp.V.img(x, m, c) == True{} : Bool} =
    K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()),
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), K.bool.not_f(U32.is_zero(c), hc_nz), hc_im), hst)
  +him_fi = RP.pr.fix_im_lt_fi(x, st, hfix)
  +hfi_nx = RP.pr.fix_fi_le_next(x, st, hfix)
  +hle_im_nx = N.le_trans(U32.to_nat(Hp.Cx.im(x)), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
    N.le_succ(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.im(x)), N.le_refl(U32.to_nat(Hp.Cx.im(x)))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
      rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi), rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx)))
  +htm1a = Hp.view.more(U32.to_nat(Hp.Cx.im(x)),
    Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x))), x, m, c, 0n, t, htm0)
  +htm1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.at(x, st, c, 0n),
    Hp.V.tm(Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))), x, m, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), U32.to_nat(Lg.St.next(st)),
      Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))),
      Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.im(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.im(x)))), U32.to_nat(Lg.St.next(st)),
        rt.nat.add_sub(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), hle_im_nx))), htm1a)
  +hvis1 = rt.tp.v_is_of_some(Hp.V.at(x, st, c, 0n), t, htm1)
  +hg1 : N.Le(1n, U32.to_nat(Lg.St.next(st))) =
    N.le_trans(1n, 307n, U32.to_nat(Lg.St.next(st)), Unit{},
      N.le_trans(307n, U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
        rt.u32.le_nat_le(307, Hp.Cx.im(x), h307), hle_im_nx))
  +hrcc = rt.tp.static_rc_mask0(U32.to_nat(Lg.St.next(st)), x, st, L, c, tg, hg1, etg, hnz_tg, hmk_tg, himg, hnb)
  +hrc = K.bool.and_l(Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hrcc)
  +hall = K.bool.and_r(Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L), hrcc)
  +hc = K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, st, c, 0n, t),
    Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(st)), m, c), x, st, L),
    K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, st, c, 0n, t), himg,
      K.bool.and_i(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(Lg.St.next(st)), m, c, 0n), hvis1, hrc)),
    hall)
  Hp.h.static_root(x, st, L, rs, fs, chs, c, 0n, t, hH, hc)


# Mv.mv.ret.tupa: closed term Fv = 0 for image constants
# --------------------------------------------------------

def rt.tp.chk_fv(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hchk: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.fv.ok(m, c) == True{} : Bool}:
  +p6 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  K.bool.and_r(p6, Hp.V.fv.ok(m, c),
    K.bool.and_l(p6 && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hchk))

def rt.tp.compact_cases_go(n: Nat, +tg: U32, -G: Type,
  +en: {U32.to_nat(tg) == n : Nat},
  hlo: N.Le(19n, n), hhi: N.Le(n, 22n),
  f19: @+e: {tg == 19 : U32} -> G, f20: @+e: {tg == 20 : U32} -> G,
  f21: @+e: {tg == 21 : U32} -> G, f22: @+e: {tg == 22 : U32} -> G) -> G:
  match n:
    case 0n: Empty.absurd(G, hlo)
    case 1n: Empty.absurd(G, hlo)
    case 2n: Empty.absurd(G, hlo)
    case 3n: Empty.absurd(G, hlo)
    case 4n: Empty.absurd(G, hlo)
    case 5n: Empty.absurd(G, hlo)
    case 6n: Empty.absurd(G, hlo)
    case 7n: Empty.absurd(G, hlo)
    case 8n: Empty.absurd(G, hlo)
    case 9n: Empty.absurd(G, hlo)
    case 10n: Empty.absurd(G, hlo)
    case 11n: Empty.absurd(G, hlo)
    case 12n: Empty.absurd(G, hlo)
    case 13n: Empty.absurd(G, hlo)
    case 14n: Empty.absurd(G, hlo)
    case 15n: Empty.absurd(G, hlo)
    case 16n: Empty.absurd(G, hlo)
    case 17n: Empty.absurd(G, hlo)
    case 18n: Empty.absurd(G, hlo)
    case 19n: f19(Equal.sym(U32, U32.from_nat(19n), tg, RP.pr.u32_to_nat_inj(U32.from_nat(19n), tg, Equal.sym(Nat, U32.to_nat(tg), 19n, en))))
    case 20n: f20(Equal.sym(U32, U32.from_nat(20n), tg, RP.pr.u32_to_nat_inj(U32.from_nat(20n), tg, Equal.sym(Nat, U32.to_nat(tg), 20n, en))))
    case 21n: f21(Equal.sym(U32, U32.from_nat(21n), tg, RP.pr.u32_to_nat_inj(U32.from_nat(21n), tg, Equal.sym(Nat, U32.to_nat(tg), 21n, en))))
    case 22n: f22(Equal.sym(U32, U32.from_nat(22n), tg, RP.pr.u32_to_nat_inj(U32.from_nat(22n), tg, Equal.sym(Nat, U32.to_nat(tg), 22n, en))))
    case 23n+_: Empty.absurd(G, hhi)

def rt.tp.compact_cases(+tg: U32, -G: Type, +hc: {U32.is_le(19, tg) && U32.is_le(tg, 22) == True{} : Bool},
  f19: @+e: {tg == 19 : U32} -> G, f20: @+e: {tg == 20 : U32} -> G,
  f21: @+e: {tg == 21 : U32} -> G, f22: @+e: {tg == 22 : U32} -> G) -> G:
  +hlo = N.rel_le(U32.cmp(19, tg), 19n, U32.to_nat(tg), N.U32.rel(19, tg),
    N.toT(U32.is_le(19, tg), K.bool.and_l(U32.is_le(19, tg), U32.is_le(tg, 22), hc)))
  +hhi = N.rel_le(U32.cmp(tg, 22), U32.to_nat(tg), 22n, N.U32.rel(tg, 22),
    N.toT(U32.is_le(tg, 22), K.bool.and_r(U32.is_le(19, tg), U32.is_le(tg, 22), hc)))
  rt.tp.compact_cases_go(U32.to_nat(tg), tg, G, {==}, hlo, hhi, f19, f20, f21, f22)

def rt.tp.fv0_mask0(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +g: Nat, +t: Bk.Term,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +htg_nz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hm0: {Hs.Tbl.mask(Hp.Tg(m, c)) == 0 : U32}) -> {Hp.Fv(m, c) == 0 : U32}:
  +hfv_ok = rt.tp.chk_fv(x, m, c, 0n, t, Hp.view.chk(g, x, m, c, 0n, t, etm))
  +hfv_eq = {(%htg_nz :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
      U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv_ok) :
    {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
  +ekids = Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(z, 1)), 0,
      Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
    Bool.pick(U32, U32.is_zero(U32.and(z, 2)), 0,
      Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(Hp.Tg(m, c), 3n))))),
    Hs.Tbl.mask(Hp.Tg(m, c)), 0, hm0)
  Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0,
    SB.U32.eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv_eq), ekids)

def rt.tp.fv0_lab(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +g: Nat, +k: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {Hp.Fv(m, c) == 0 : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{k}, etm)
  +etg = K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 13 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {10 == 13 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 13 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 13), 10, 13, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {Hp.Tg(m, c) == 13 : U32}})
  rt.tp.fv0_mask0(x, m, c, g, Bk.Term.Lab{k}, etm,
    Equal.cong(U32, Bool, z => U32.is_zero(z), Hp.Tg(m, c), 13, etg),
    Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), 13, etg))

def rt.tp.lab2of(t: Bk.Term) -> Maybe<&2, List<&2, Word(8n)>>:
  match t:
    case Bk.Term.Tup{_, a, _}:
      match a:
        case Bk.Term.Lab{k}: Some{k}
        case _: None{}
    case _: None{}

# Fv of a cell reading Tup Q1 (Lab k1) (Lab k2) is 0, when k1 is not "Con"
def rt.tp.fv0_const(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}} : Maybe<&2, Bk.Term>},
  +hneq_con: {Sd.Name.is_eq(k1, Pg.Program.name.con()) == False{} : Bool}) -> {Hp.Fv(m, c) == 0 : U32}:
  match g:
    case 0n: Empty.absurd({Hp.Fv(m, c) == 0 : U32}, (%htm : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n+f:
      +t = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}} : Bk.Term}
      +tg = Hp.Tg(m, c)
      +etg_of = Hp.view.tag(1n+f, x, m, c, 0n, t, htm)
      +hfv_ok = rt.tp.chk_fv(x, m, c, 0n, t, Hp.view.chk(1n+f, x, m, c, 0n, t, htm))
      K.bool.case(U32.is_le(19, tg) && U32.is_le(tg, 22), {Hp.Fv(m, c) == 0 : U32},
        hc => rt.tp.compact_cases(tg, {Hp.Fv(m, c) == 0 : U32}, hc,
          e19 => (
            rt.tp.fv0_mask0(x, m, c, 1n+f, t, htm,
              Equal.trans(Bool, U32.is_zero(tg), U32.is_zero(19), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 19, e19), {==}),
              Equal.trans(U32, Hs.Tbl.mask(tg), Hs.Tbl.mask(19), 0,
                Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 19, e19), {==}))),
          e20 => (
            rt.tp.fv0_mask0(x, m, c, 1n+f, t, htm,
              Equal.trans(Bool, U32.is_zero(tg), U32.is_zero(20), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 20, e20), {==}),
              Equal.trans(U32, Hs.Tbl.mask(tg), Hs.Tbl.mask(20), 0,
                Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 20, e20), {==}))),
          e21 => (
            rt.tp.fv0_mask0(x, m, c, 1n+f, t, htm,
              Equal.trans(Bool, U32.is_zero(tg), U32.is_zero(21), False{},
                Equal.cong(U32, Bool, z => U32.is_zero(z), tg, 21, e21), {==}),
              Equal.trans(U32, Hs.Tbl.mask(tg), Hs.Tbl.mask(21), 0,
                Equal.cong(U32, U32, z => Hs.Tbl.mask(z), tg, 21, e21), {==}))),
          e22 => (
            rt.sp.v_con_elim(f, x, m, c, 0n, t, {Hp.Fv(m, c) == 0 : U32},
              htm, e22,
              +hd => +tl => +et => +eh => +etl =>
                +el : {rt.tp.lab2of(t) == rt.tp.lab2of(Hp.V.con(hd, tl)) : Maybe<&2, List<&2, Word(8n)>>} =
                  Equal.cong(Bk.Term, Maybe<&2, List<&2, Word(8n)>>, z => rt.tp.lab2of(z), t, Hp.V.con(hd, tl), et)
                +es : {Some{k1} == Some{Pg.Program.name.con()} : Maybe<&2, List<&2, Word(8n)>>} =
                  {(%Equal.sym(Maybe<&2, List<&2, Word(8n)>>, rt.tp.lab2of(t), Some{k1}, {==}) :
                    {rt.tp.lab2of(t) == Some{Pg.Program.name.con()} : Maybe<&2, List<&2, Word(8n)>>}; el) : {Some{k1} == Some{Pg.Program.name.con()} : Maybe<&2, List<&2, Word(8n)>>}}
                +ek = rt.sp.some_inj(List<&2, Word(8n)>, k1, Pg.Program.name.con(), es)
                +htrue = Equal.trans(Bool, Sd.Name.is_eq(k1, Pg.Program.name.con()), Sd.Name.is_eq(Pg.Program.name.con(), Pg.Program.name.con()), True{},
                  Equal.cong(List<&2, Word(8n)>, Bool, z => Sd.Name.is_eq(z, Pg.Program.name.con()), k1, Pg.Program.name.con(), ek),
                  rt.name_eq_refl(Pg.Program.name.con()))
                K.bool.ff({Hp.Fv(m, c) == 0 : U32},
                  Equal.trans(Bool, False{}, Sd.Name.is_eq(k1, Pg.Program.name.con()), True{}, Equal.sym(Bool, Sd.Name.is_eq(k1, Pg.Program.name.con()), False{}, hneq_con), htrue))))),
        hnc => (
          +e10 : {tg == 10 : U32} =
            {(%hnc : {Bool.pick(U32, _, 10, tg) == 10 : U32}; etg_of) : {tg == 10 : U32}}
          +e10tg : {Hp.Tg(m, c) == 10 : U32} = e10
          +hb2 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} =
            {(%Equal.sym(U32, Hp.Tg(m, c), 10, e10tg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
          +hb3 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} =
            {(%Equal.sym(U32, Hp.Tg(m, c), 10, e10tg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
          +hdd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
            {(%Equal.sym(U32, Hp.Tg(m, c), 10, e10tg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
          +hdd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
            {(%Equal.sym(U32, Hp.Tg(m, c), 10, e10tg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
          +ea : {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>} =
            {(%e10tg :
              {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>};
              Hp.view.kid(f, x, m, c, 0n, 2n, t, htm, hb2, hdd2)) :
              {Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>}}
          +eb : {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>} =
            {(%e10tg :
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 3n))) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>};
              Hp.view.kid(f, x, m, c, 0n, 3n, t, htm, hb3, hdd3)) :
              {Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>}}
          +ef2 = rt.tp.fv0_lab(x, m, Hp.Fd(2n, m, c), f, k1, ea)
          +ef3 = rt.tp.fv0_lab(x, m, Hp.Fd(3n, m, c), f, k2, eb)
          +hfv_eq = {(%e10 : {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, c)) || U32.is_eq(Hp.Fv(m, c), Hp.V.fv.var(Hp.Fd(2n, m, c))),
              U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c))) == True{} : Bool}; hfv_ok) :
            {U32.is_eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c)) == True{} : Bool}}
          +ekids : {Hp.V.fv.kids(m, c) == 0 : U32} =
            Equal.trans(U32, Hp.V.fv.kids(m, c),
              U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), 0,
              Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 1)), 0,
                  Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 2n)))),
                Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(z), 2)), 0,
                  Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(z, 3n))))),
                tg, 10, e10),
              Equal.trans(U32, U32.max(Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)),
                U32.max(0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), 0,
                Equal.cong(U32, U32, z => U32.max(z, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), 0,
                  Equal.trans(U32, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), 0), Hp.Fv(m, Hp.Fd(2n, m, c)), 0,
                    rt.u32.img_down_0(Hp.Fv(m, Hp.Fd(2n, m, c))), ef2)),
                Equal.trans(U32, U32.max(0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0)), U32.max(0, 0), 0,
                  Equal.cong(U32, U32, z => U32.max(0, z), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0), 0,
                    Equal.trans(U32, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), 0), Hp.Fv(m, Hp.Fd(3n, m, c)), 0,
                      rt.u32.img_down_0(Hp.Fv(m, Hp.Fd(3n, m, c))), ef3)),
                  rt.u32.max_zero_r(0))))
          Equal.trans(U32, Hp.Fv(m, c), Hp.V.fv.kids(m, c), 0, SB.U32.eq(Hp.Fv(m, c), Hp.V.fv.kids(m, c), hfv_eq), ekids)))




# Mv.mv.ret.tupa: image constant cells and roots
# ----------------------------------------------

def rt.tp.btrue(+a: Bool, +b: Bool, +e: {a == b : Bool}, +h: {a == True{} : Bool}) -> {b == True{} : Bool}:
  Equal.trans(Bool, b, a, True{}, Equal.sym(Bool, a, b, e), h)

def rt.tp.chk_st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  +p6 = Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t)
  K.bool.and_r(p6 && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)

def rt.tp.st_ok_ptrs(+m: Cr.Cir.Cells, +c: U32,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hsok: {Hp.V.st.ok(m, c) == True{} : Bool}) -> {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  +h1 = {(%hst :
    {Bool.or(Bool.not(_), Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hsok) :
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool}}
  K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), h1)

def rt.tp.cells_mask0_any(g: Nat, +m: Cr.Cir.Cells, +c: U32, hg: N.Le(1n, g),
  +hm0: {Hp.V.mask(m, c) == 0 : U32}) -> {Hp.V.cells(g, m, c) == [c] : List<&2, U32>}:
  match g hg:
    case 0n h: Empty.absurd({Hp.V.cells(0n, m, c) == [c] : List<&2, U32>}, h)
    case 1n+f _:
      +mk = Hp.V.mask(m, c)
      +e = Equal.cong(U32, List<&2, U32>,
        z => Con{c, Hp.V.app(U32.and(z, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(z, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
        mk, 0, hm0)
      Equal.trans(List<&2, U32>, Hp.V.cells(1n+f, m, c),
        Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))},
        [c], {==}, e)

def rt.tp.lab_tg13(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}) -> {Hp.Tg(m, c) == 13 : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{k}, htm)
  K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 13 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {10 == 13 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 13 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 13), 10, 13, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {Hp.Tg(m, c) == 13 : U32}})

def rt.tp.lab_mask0(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +k: List<&2, Word(8n)>,
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>}, +hg: N.Le(1n, g)) ->
  {Hp.V.mask(m, c) == 0 : U32}:
  +etg = rt.tp.lab_tg13(g, x, m, c, k, htm)
  +hnb = rt.sp.chk_not_build(x, m, c, 0n, Bk.Term.Lab{k}, Hp.view.chk(g, x, m, c, 0n, Bk.Term.Lab{k}, htm))
  +emk = rt.sp.v_mask_not_build(m, c, hnb)
  Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 0, emk,
    Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(13), 0,
      Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), 13, etg), {==}))

def rt.tp.cells_tag10(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32,
  +k1: List<&2, Word(8n)>, +k2: List<&2, Word(8n)>,
  +etg: {Hp.Tg(m, c) == 10 : U32},
  +htm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}} : Maybe<&2, Bk.Term>},
  +hg2: N.Le(2n, g)) ->
  {Hp.V.cells(g, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}:
  match g hg2:
    case 0n h: Empty.absurd({Hp.V.cells(0n, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}, h)
    case 1n h: Empty.absurd({Hp.V.cells(1n, m, c) == [c, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c)] : List<&2, U32>}, N.not_succ_le(1n, h))
    case 2n++f _:
      +ch2 = Hp.Fd(2n, m, c)
      +ch3 = Hp.Fd(3n, m, c)
      +hnb = rt.sp.chk_not_build(x, m, c, 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}},
        Hp.view.chk(g, x, m, c, 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}, htm))
      +emk = rt.sp.v_mask_not_build(m, c, hnb)
      +emk3 : {Hp.V.mask(m, c) == 3 : U32} =
        Equal.trans(U32, Hp.V.mask(m, c), Hs.Tbl.mask(Hp.Tg(m, c)), 3, emk,
          Equal.trans(U32, Hs.Tbl.mask(Hp.Tg(m, c)), Hs.Tbl.mask(10), 3,
            Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m, c), 10, etg), {==}))
      +hb2 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, c), 10, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
      +hb3 : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, c), 10, etg) : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; {==}) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
      +hd2 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, c), 10, etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(False{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
      +hd3 : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool} =
        {(%Equal.sym(U32, Hp.Tg(m, c), 10, etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(_)) == True{} : Bool}; {==}) : {Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) && Bool.not(True{} && Hp.V.has_aux(Hp.Tg(m, c))) == True{} : Bool}}
      +e2 : {Hp.V.tm(1n+f, x, m, ch2, 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>} =
        {(%etg :
          {Hp.V.tm(1n+f, x, m, Hp.Fd(2n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 2n))) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>};
          Hp.view.kid(1n+f, x, m, c, 0n, 2n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}, htm, hb2, hd2)) :
          {Hp.V.tm(1n+f, x, m, ch2, 0n) == Some{Bk.Term.Lab{k1}} : Maybe<&2, Bk.Term>}}
      +e3 : {Hp.V.tm(1n+f, x, m, ch3, 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>} =
        {(%etg :
          {Hp.V.tm(1n+f, x, m, Hp.Fd(3n, m, c), Nat.add(0n, Hs.Tbl.bind(_, 3n))) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>};
          Hp.view.kid(1n+f, x, m, c, 0n, 3n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{k1}, Bk.Term.Lab{k2}}, htm, hb3, hd3)) :
          {Hp.V.tm(1n+f, x, m, ch3, 0n) == Some{Bk.Term.Lab{k2}} : Maybe<&2, Bk.Term>}}
      +hg1f : N.Le(1n, 1n+f) = N.le_add_r(1n, f)
      +hm2 = rt.tp.lab_mask0(1n+f, x, m, ch2, k1, e2, hg1f)
      +hm3 = rt.tp.lab_mask0(1n+f, x, m, ch3, k2, e3, hg1f)
      +hc2 = rt.tp.cells_mask0_any(1n+f, m, ch2, hg1f, hm2)
      +hc3 = rt.tp.cells_mask0_any(1n+f, m, ch3, hg1f, hm3)
      +em0 : {Hp.V.cells(2n+f, m, c) ==
        Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f, m, ch2),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f, m, ch3), []))} : List<&2, U32>} = {==}
      +em = Equal.cong(U32, List<&2, U32>,
        z => Con{c, Hp.V.app(U32.and(z, 1), Hp.V.cells(1n+f, m, ch2),
          Hp.V.app(U32.and(z, 2), Hp.V.cells(1n+f, m, ch3), []))},
        Hp.V.mask(m, c), 3, emk3)
      +e1 = Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, Hp.V.app(U32.and(3, 1), z, Hp.V.app(U32.and(3, 2), Hp.V.cells(1n+f, m, ch3), []))},
        Hp.V.cells(1n+f, m, ch2), [ch2], hc2)
      +e2b = Equal.cong(List<&2, U32>, List<&2, U32>,
        z => Con{c, Hp.V.app(U32.and(3, 1), [ch2], Hp.V.app(U32.and(3, 2), z, []))},
        Hp.V.cells(1n+f, m, ch3), [ch3], hc3)
      Equal.trans(List<&2, U32>, Hp.V.cells(2n+f, m, c),
        Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f, m, ch2),
          Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f, m, ch3), []))},
        [c, ch2, ch3], em0,
        Equal.trans(List<&2, U32>,
          Con{c, Hp.V.app(U32.and(Hp.V.mask(m, c), 1), Hp.V.cells(1n+f, m, ch2),
            Hp.V.app(U32.and(Hp.V.mask(m, c), 2), Hp.V.cells(1n+f, m, ch3), []))},
          Con{c, Hp.V.app(U32.and(3, 1), Hp.V.cells(1n+f, m, ch2),
            Hp.V.app(U32.and(3, 2), Hp.V.cells(1n+f, m, ch3), []))},
          [c, ch2, ch3], em,
          Equal.trans(List<&2, U32>,
            Con{c, Hp.V.app(U32.and(3, 1), Hp.V.cells(1n+f, m, ch2),
              Hp.V.app(U32.and(3, 2), Hp.V.cells(1n+f, m, ch3), []))},
            Con{c, Hp.V.app(U32.and(3, 1), [ch2], Hp.V.app(U32.and(3, 2), Hp.V.cells(1n+f, m, ch3), []))},
            [c, ch2, ch3], e1,
            Equal.trans(List<&2, U32>,
              Con{c, Hp.V.app(U32.and(3, 1), [ch2], Hp.V.app(U32.and(3, 2), Hp.V.cells(1n+f, m, ch3), []))},
              Con{c, Hp.V.app(U32.and(3, 1), [ch2], Hp.V.app(U32.and(3, 2), [ch3], []))},
              [c, ch2, ch3], e2b, {==}))))


# Mv.mv.ret.tupa: static constants as roots (WNil, Zero)

def rt.u.sig_data_elim(-A: Data, -P: @-x:A -> Data, -R: Type, p: &x:A -> P(x),
  k: @+a: A -> @+b: P(a) -> R) -> R:
  match p:
    case Tuple{+a, b}:
      +b2 = {b : P(a)}
      k(a, b2)

# =============================================================================
# Section 1: Basic Bool, Nat, U32, List, with_regs, Tot/WP, Switch, Call
# =============================================================================

def rt.u.fromT(b: Bool, h: N.T(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, h)

def rt.u.or_elim(a: Bool, b: Bool, -G: Type, +h: {Bool.or(a, b) == True{} : Bool},
  fa: @+ha: {a == True{} : Bool} -> G, fb: @+hb: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      fa({==})
    case False{}:
      fb(h)

def rt.u.nat_le_succ_of_lt(a: Nat, b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.bool.ff(N.Le(1n, 0n), h)
    case 0n 1n+q:
      N.le_zero(q)
    case 1n+p 0n:
      K.bool.ff(N.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      rt.u.nat_le_succ_of_lt(p, q, h)

def rt.u.nat_lt_of_le_ne(a: Nat, b: Nat, +hle: {Nat.is_le(a, b) == True{} : Bool}, +hne: {Nat.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.bool.tf({False{} == True{} : Bool}, hne)
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.bool.ff({False{} == True{} : Bool}, hle)
    case 1n+p 1n+q:
      rt.u.nat_lt_of_le_ne(p, q, hle, hne)

def rt.u.rel_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {Cmp.is_eq(c) == True{} : Bool}) -> {x == y : Nat}:
  match c:
    case LT{}:
      K.bool.ff({x == y : Nat}, e)
    case EQ{}:
      h
    case GT{}:
      K.bool.ff({x == y : Nat}, e)

def rt.u.rel_of_eq(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), +e: {x == y : Nat}) -> {Cmp.is_eq(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(x, N.le_rw_r(1n+x, y, x, Equal.sym(Nat, x, y, e), h)))
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_rw_r(1n+y, x, y, e, h)))

def rt.u.u32_eq_ok(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  +en = rt.u.rel_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)
  Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), b,
    Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, Z.from.to(a)),
    Equal.trans(U32, U32.from_nat(U32.to_nat(a)), U32.from_nat(U32.to_nat(b)), b,
      Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), U32.to_nat(b), en), Z.from.to(b)))

def rt.u.u32_eq_of_nat_eq(+a: U32, +b: U32, +e: {U32.to_nat(a) == U32.to_nat(b) : Nat}) -> {a == b : U32}:
  rt.u.u32_eq_ok(a, b, rt.u.rel_of_eq(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e))

def rt.u.u32_eq_refl(+a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  rt.u.rel_of_eq(U32.cmp(a, a), U32.to_nat(a), U32.to_nat(a), N.U32.rel(a, a), {==})

def rt.u.word_has_zero(+n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+p:
      match w:
        case WCon{False{}, _}:
          True{}
        case WCon{True{}, wt}:
          rt.u.word_has_zero(p, wt)

def rt.u.word_inc_nat_hz(+n: Nat, w: Word(n), +hz: {rt.u.word_has_zero(n, w) == True{} : Bool}) ->
  {Word.to_nat(n, Word.inc(n, w)) == 1n+Word.to_nat(n, w) : Nat}:
  match n:
    case 0n:
      K.bool.ff({Word.to_nat(0n, Word.inc(0n, w)) == 1n+Word.to_nat(0n, w) : Nat}, hz)
    case 1n+p:
      match w:
        case WCon{False{}, _}:
          {==}
        case WCon{True{}, +wt}:
          %Equal.sym(Nat, Word.to_nat(p, Word.inc(p, wt)), 1n+Word.to_nat(p, wt), rt.u.word_inc_nat_hz(p, wt, hz)) :
            {Nat.double(_) == 2n+Nat.double(Word.to_nat(p, wt)) : Nat}
          {==}

def rt.u.cmp_fin_lt_true(ub: Bool, c: Cmp, +h: {Cmp.is_lt(Word.cmp.fin(True{}, ub, c)) == True{} : Bool}) ->
  {Cmp.is_lt(c) == True{} : Bool}:
  match ub c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case True{} EQ{}:
      K.bool.ff({False{} == True{} : Bool}, h)
    case _ GT{}:
      K.bool.ff({False{} == True{} : Bool}, h)

def rt.u.word_lt_hz(+n: Nat, w: Word(n), u: Word(n), +h: {Cmp.is_lt(Word.cmp(n, w, u)) == True{} : Bool}) ->
  {rt.u.word_has_zero(n, w) == True{} : Bool}:
  match n:
    case 0n:
      match w u:
        case WNil{} WNil{}:
          K.bool.ff({False{} == True{} : Bool}, h)
    case 1n+p:
      match w u:
        case WCon{False{}, _} _:
          {==}
        case WCon{True{}, +wt} WCon{ub, +ut}:
          rt.u.word_lt_hz(p, wt, ut, rt.u.cmp_fin_lt_true(ub, Word.cmp(p, wt, ut), h))

def rt.u.u32_inc_nat_lt.go(a: U32, b: U32, +hlt: {U32.is_lt(a, b) == True{} : Bool}) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  match a b:
    case U32{+wa} U32{+wb}:
      rt.u.word_inc_nat_hz(32n, wa, rt.u.word_lt_hz(32n, wa, wb, hlt))

def rt.u.u32_inc_nat_lt(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) ->
  {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  rt.u.u32_inc_nat_lt.go(a, b, Z.lt.to(a, b, h))

def rt.u.v_is_some(r: Maybe<&2, Bk.Term>, +t: Bk.Term, +h: {Hp.V.is(r, t) == True{} : Bool}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match r:
    case Some{+u}:
      Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, u, t, C.term.is_eq_ok(u, t, h))
    case None{}:
      K.bool.ff({None{} == Some{t} : Maybe<&2, Bk.Term>}, h)

def rt.u.v_is_of(+r: Maybe<&2, Bk.Term>, +t: Bk.Term, +e: {r == Some{t} : Maybe<&2, Bk.Term>}) -> {Hp.V.is(r, t) == True{} : Bool}:
  %Equal.sym(Maybe<&2, Bk.Term>, r, Some{t}, e) : {Hp.V.is(_, t) == True{} : Bool}
  C.term.is_eq_refl(t)

def rt.u.append_nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      Equal.cong(List<&2, A>, List<&2, A>, z => Con{x, z}, List.append(&2, A, rest, Nil{}), rest, rt.u.append_nil(A, rest))

def rt.u.h_p6(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) && Hp.Chs(chs, x, st), Hp.Cov(x, st, L, rs, fs, chs), h)

def rt.u.h_p5(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st) && Hp.Frs(fs, x, st), Hp.Chs(chs, x, st), rt.u.h_p6(x, st, L, rs, fs, chs, h))

def rt.u.h_p4(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) && Hp.Rts(rs, x, st) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) &&
    Hp.Rts(rs, x, st), Hp.Frs(fs, x, st), rt.u.h_p5(x, st, L, rs, fs, chs, h))

def rt.u.h_p3(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) && Hp.Clo(x, st, L),
    Hp.Rts(rs, x, st), rt.u.h_p4(x, st, L, rs, fs, chs, h))

def rt.u.h_p2(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L) && Hp.Cnt(Lg.St.cells(st), L, rs), Hp.Clo(x, st, L), rt.u.h_p3(x, st, L, rs, fs, chs, h))

def rt.u.h_room(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Room(x, st, L) == True{} : Bool}:
  K.bool.and_l(Hp.Room(x, st, L), Hp.Cnt(Lg.St.cells(st), L, rs), rt.u.h_p2(x, st, L, rs, fs, chs, h))

def rt.u.h_fix(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.Fix(x, st) == True{} : Bool}:
  K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), rt.u.h_room(x, st, L, rs, fs, chs, h))

def rt.u.fix_9(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.free(st)) || Lg.St.is_cell(st, Lg.St.free(st)), hf)

def rt.u.fix_8(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)),
    Hp.V.no_out(Lg.St.out(st)), rt.u.fix_9(x, st, hf))

def rt.u.fix_7(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), rt.u.fix_8(x, st, hf))

def rt.u.fix_nregs(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}:
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
      U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
      Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), rt.u.fix_7(x, st, hf)))

def rt.u.fix_6(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 268435456),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), rt.u.fix_7(x, st, hf))

def rt.u.fix_cap(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Lg.St.next(st), 268435456) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), rt.u.fix_6(x, st, hf))

def rt.u.fix_5(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) &&
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 268435456), rt.u.fix_6(x, st, hf))

def rt.u.fix_fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), rt.u.fix_5(x, st, hf))

def rt.u.fix_4(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) && U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)),
    U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), rt.u.fix_5(x, st, hf))

def rt.u.fix_im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), rt.u.fix_4(x, st, hf))

def rt.u.fix_3(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) &&
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), rt.u.fix_4(x, st, hf))

def rt.u.fix_fi_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.fi(x) == Lg.St.first(st) : U32}:
  rt.u.u32_eq_ok(Hp.Cx.fi(x), Lg.St.first(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
      U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), rt.u.fix_3(x, st, hf)))

def rt.u.fix_2(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)),
    U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)), rt.u.fix_3(x, st, hf))

def rt.u.fix_im_eq(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.Cx.im(x) == Lg.St.image(st) : U32}:
  rt.u.u32_eq_ok(Hp.Cx.im(x), Lg.St.image(st),
    K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), rt.u.fix_2(x, st, hf)))

def rt.u.fix_imgok(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)), U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)), rt.u.fix_2(x, st, hf))

def rt.u.imgok_im_ge(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool}:
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  +p2 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), p3)
  K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)), Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m), p2)

def rt.u.none_some(-A: Data, +x: A, +e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  K.bool.tf(Empty, Equal.cong(Maybe<&2, A>, Bool, m => Maybe.is_none(&2, A, m), None{}, Some{x}, e))

def rt.u.chk_st(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.V.st.ok(m, c) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def rt.u.chk_7(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c), h)

def rt.u.chk_6(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
    Hp.V.fv.ok(m, c), rt.u.chk_7(x, m, c, d, t, h))

def rt.u.chk_leaf(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) == True{} : Bool}:
  K.bool.and_r(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), rt.u.chk_6(x, m, c, d, t, h))

def rt.u.chk_5(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t), rt.u.chk_6(x, m, c, d, t, h))

def rt.u.chk_4(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value())),
    Hp.V.q.ok(Hp.Qn(m, c), t), rt.u.chk_5(x, m, c, d, t, h))

def rt.u.chk_3(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) ->
  {Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) == True{} : Bool}:
  K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
    Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())) || Hp.Fl(m, c, Mc.F.value()), rt.u.chk_4(x, m, c, d, t, h))

def rt.u.chk_nbuild(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +h: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +h2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), rt.u.chk_3(x, m, c, d, t, h))
  K.bool.not_t(Hp.Fl(m, c, Mc.F.build()),
    K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), h2))

def rt.u.v_mask_nbuild(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

# Image agreement & preservation (rt.u.img_keep)
# --------------------------------------------

def rt.u.imgok_agree_go_at(+n: Nat, +start: U32, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree.go(n, start, m, m2) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(c)),
  +hlt: N.Le(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), n))) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(c),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.V.same(m, m2, c) == True{} : Bool}, N.not_succ_le(U32.to_nat(c), h1))
    case 1n+j:
      +hs = K.bool.and_l(Hp.V.same(m, m2, start), I.ImgOK.agree.go(j, U32.inc(start), m, m2), ha)
      +hr = K.bool.and_r(Hp.V.same(m, m2, start), I.ImgOK.agree.go(j, U32.inc(start), m, m2), ha)
      K.bool.case(U32.is_eq(start, c), {Hp.V.same(m, m2, c) == True{} : Bool},
        heq => (
          %rt.u.u32_eq_ok(start, c, heq) : {Hp.V.same(m, m2, _) == True{} : Bool}
          hs),
        hne => (
          +hne_n = K.bool.case(Nat.is_eq(U32.to_nat(start), U32.to_nat(c)), {Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool},
            ht => (
              +eu = rt.u.u32_eq_of_nat_eq(start, c, K.nat.is_eq_ok(U32.to_nat(start), U32.to_nat(c), ht))
              K.bool.tf2({Nat.is_eq(U32.to_nat(start), U32.to_nat(c)) == False{} : Bool}, U32.is_eq(start, c),
                (%eu : {U32.is_eq(start, _) == True{} : Bool}; rt.u.u32_eq_refl(start)), hne)),
            hf => hf)
          +hst_lt = rt.u.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(c),
            rt.u.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(c), rt.u.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(c)), hle), hne_n))
          +einc = rt.u.u32_inc_nat_lt(start, c, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(c),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(c), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          rt.u.imgok_agree_go_at(j, U32.inc(start), m, m2, c, hr, hle2, hlt2)))

def rt.u.imgok_agree_in(+x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Hp.V.same(m, m2, c) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  +hbody = rt.u.or_elim(U32.is_lt(Hp.Cx.im(x), 307),
    I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2),
    {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool}, ha,
    hlt => Empty.absurd(
      {I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2) &&
        I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2) == True{} : Bool},
      N.not_succ_le(U32.to_nat(Hp.Cx.im(x)), N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), 307n, U32.to_nat(Hp.Cx.im(x)),
        Z.lt.of(Hp.Cx.im(x), 307, hlt), h307_n))),
    hr => hr)
  +hg1 = K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2), I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    K.bool.and_l(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
      I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), hbody))
  +hg2 = K.bool.and_r(I.ImgOK.agree.go(282n, 1, m, m2) && I.ImgOK.agree.tbl(25n, Mc.I.table(), m, m2),
    I.ImgOK.agree.go(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2), hbody)
  rt.u.or_elim(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Hp.V.same(m, m2, c) == True{} : Bool}, hin,
    hlow => (
      +h1 = Z.le.of(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +h2 = Z.le.of(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      rt.u.imgok_agree_go_at(282n, 1, m, m2, c, hg1, h1, h2)),
    hhi => (
      +h1 = Z.le.of(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +h2 = Z.le.of(c, Hp.Cx.im(x), K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +esum = Equal.trans(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
        1n+Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)),
        {==},
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), U32.to_nat(Hp.Cx.im(x)),
          Equal.trans(Nat, Nat.add(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
            Nat.add(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), 307n), U32.to_nat(Hp.Cx.im(x)),
            Z.add.comm(307n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), Z.sub.add(U32.to_nat(Hp.Cx.im(x)), 307n, h307_n))))
      +hlt = N.le_rw_r(1n+U32.to_nat(c), 1n+U32.to_nat(Hp.Cx.im(x)), Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)),
        Equal.sym(Nat, Nat.add(308n, Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n)), 1n+U32.to_nat(Hp.Cx.im(x)), esum), h2)
      rt.u.imgok_agree_go_at(Nat.sub(U32.to_nat(Hp.Cx.im(x)), 307n), Mc.I.book(), m, m2, c, hg2, h1, hlt)))

def rt.u.imgok_agree_within(cs: List<&2, U32>, +x: Hp.Cx, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells,
  +ha: {I.ImgOK.agree(x, m, m2) == True{} : Bool},
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool}) ->
  {Hp.Agree(cs, m, m2) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      K.bool.and_i(Hp.V.same(m, m2, c), Hp.Agree(rest, m, m2),
        rt.u.imgok_agree_in(x, m, m2, c, ha, h307, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)),
        rt.u.imgok_agree_within(rest, x, m, m2, ha, h307, K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw)))

def rt.u.img_keep_head_in(+x: Hp.Cx, n1: Nat, +m1: Cr.Cir.Cells, +c: U32,
  +hwi: {Hp.ImgOK.within(Hp.V.cells(n1, m1, c), x) == True{} : Bool},
  p: &f:Nat -> {n1 == 1n+f : Nat}) -> {Hp.ImgOK.in(x, c) == True{} : Bool}:
  rt.u.sig_data_elim(Nat, f => {n1 == 1n+f : Nat}, {Hp.ImgOK.in(x, c) == True{} : Bool}, p,
    f => ef => (
      +hw2 = {(%ef : {Hp.ImgOK.within(Hp.V.cells(_, m1, c), x) == True{} : Bool}; hwi) :
        {Hp.ImgOK.within(Hp.V.cells(1n+f, m1, c), x) == True{} : Bool}}
      K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(Hp.V.app(U32.and(Hp.V.mask(m1, c), 1), Hp.V.cells(f, m1, Hp.Fd(2n, m1, c)),
        Hp.V.app(U32.and(Hp.V.mask(m1, c), 2), Hp.V.cells(f, m1, Hp.Fd(3n, m1, c)), [])), x), hw2)))

def rt.u.nat_case_pos(+n: Nat, -G: Type, f0: @+e: {n == 0n : Nat} -> G,
  fs: @+p: Nat -> @+e: {n == 1n+p : Nat} -> G) -> G:
  match n:
    case 0n:
      f0({==})
    case 1n+p:
      fs(p, {==})

def rt.u.img_keep(+x: Hp.Cx, +st1: Cr.Cir.State, +st2: Cr.Cir.State, +c: U32, +t: Bk.Term,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +himg: {Hp.V.img(x, Lg.St.cells(st1), c) == True{} : Bool},
  +hvis: {Hp.V.is(Hp.V.at(x, st1, c, 0n), t) == True{} : Bool},
  +hwi: {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st1)), Lg.St.cells(st1), c), x) == True{} : Bool},
  +hag: {I.ImgOK.agree(x, Lg.St.cells(st1), Lg.St.cells(st2)) == True{} : Bool},
  +hnx: {U32.is_le(Lg.St.next(st1), Lg.St.next(st2)) == True{} : Bool}) ->
  {Hp.V.img(x, Lg.St.cells(st2), c) == True{} : Bool} &
  ({Hp.V.is(Hp.V.at(x, st2, c, 0n), t) == True{} : Bool} &
   {Hp.ImgOK.within(Hp.V.cells(U32.to_nat(Lg.St.next(st2)), Lg.St.cells(st2), c), x) == True{} : Bool}):
  +m1 = Lg.St.cells(st1)
  +m2 = Lg.St.cells(st2)
  +n1 = U32.to_nat(Lg.St.next(st1))
  +n2 = U32.to_nat(Lg.St.next(st2))
  +etm1 = rt.u.v_is_some(Hp.V.at(x, st1, c, 0n), t, hvis)
  hn1_pos = rt.u.nat_case_pos(n1, &f:Nat -> {n1 == 1n+f : Nat},
    ez => Empty.absurd(&f:Nat -> {n1 == 1n+f : Nat},
      rt.u.none_some(Bk.Term, t, {(%ez : {Hp.V.tm(_, x, m1, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; etm1) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})),
    f => ef => (f, ef))
  +hagr = rt.u.imgok_agree_within(Hp.V.cells(n1, m1, c), x, m1, m2, hag, h307, hwi)
  +etm2_n1 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n1, x, m2, c, 0n), Hp.V.tm(n1, x, m1, c, 0n), Some{t},
    Hp.view.frame(n1, x, m1, m2, c, 0n, hagr), etm1)
  +hn1_le_n2 = Z.le.of(Lg.St.next(st1), Lg.St.next(st2), hnx)
  +en2 = Equal.trans(Nat, Nat.add(n1, Nat.sub(n2, n1)), Nat.add(Nat.sub(n2, n1), n1), n2,
    Z.add.comm(n1, Nat.sub(n2, n1)), Z.sub.add(n2, n1, hn1_le_n2))
  +etm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(n2, x, m2, c, 0n), Hp.V.tm(Nat.add(n1, Nat.sub(n2, n1)), x, m2, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m2, c, 0n), n2, Nat.add(n1, Nat.sub(n2, n1)), Equal.sym(Nat, Nat.add(n1, Nat.sub(n2, n1)), n2, en2)),
    Hp.view.more(n1, Nat.sub(n2, n1), x, m2, c, 0n, t, etm2_n1))
  +ecells2 = Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(n1, m2, c), Hp.V.cells(n1, m1, c),
    Equal.trans(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(Nat.add(n1, Nat.sub(n2, n1)), m2, c), Hp.V.cells(n1, m2, c),
      Equal.cong(Nat, List<&2, U32>, z => Hp.V.cells(z, m2, c), n2, Nat.add(n1, Nat.sub(n2, n1)), Equal.sym(Nat, Nat.add(n1, Nat.sub(n2, n1)), n2, en2)),
      RP.pr.vcells_more(n1, Nat.sub(n2, n1), x, m2, c, 0n, t, etm2_n1)),
    RP.pr.vcells_frame(n1, m1, m2, c, hagr))
  +hwi2 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(n2, m2, c), Hp.V.cells(n1, m1, c), ecells2) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi) :
    {Hp.ImgOK.within(Hp.V.cells(n2, m2, c), x) == True{} : Bool}}
  +hc_in = rt.u.img_keep_head_in(x, n1, m1, c, hwi, hn1_pos)
  +hsame_c = rt.u.imgok_agree_in(x, m1, m2, c, hag, h307, hc_in)
  +ef0 = rt.u.u32_eq_ok(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c),
    K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
      K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m1, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m1, c)), hsame_c)))
  +himg2 = {(%Equal.sym(U32, Hp.Fd(0n, m2, c), Hp.Fd(0n, m1, c), ef0) :
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) && U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; himg) :
    {Hp.V.img(x, m2, c) == True{} : Bool}}
  (himg2, (rt.u.v_is_of(Hp.V.at(x, st2, c, 0n), t, etm2), hwi2))

# Image children (direct 2/3 and Mat aux 2/3)
# -------------------------------------------

def rt.u.img_in_nz_le(+x: Hp.Cx, +c: U32, +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hin: {Hp.ImgOK.in(x, c) == True{} : Bool}) ->
  {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}:
  +h307_n = Z.le.of(307, Hp.Cx.im(x), h307)
  rt.u.or_elim(U32.is_le(1, c) && U32.is_le(c, 282), U32.is_le(Mc.I.book(), c) && U32.is_le(c, Hp.Cx.im(x)),
    {Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)) == True{} : Bool}, hin,
    hlow => (
      +h1 = Z.le.of(1, c, K.bool.and_l(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +h2 = Z.le.of(c, 282, K.bool.and_r(U32.is_le(1, c), U32.is_le(c, 282), hlow))
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, h1))
      +hle = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 282n, U32.to_nat(Hp.Cx.im(x)), h2,
        N.le_trans(282n, 307n, U32.to_nat(Hp.Cx.im(x)), N.toLe(282n, 307n, {==}), h307_n)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, hle)),
    hhi => (
      +h1 = Z.le.of(Mc.I.book(), c, K.bool.and_l(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi))
      +h2 = K.bool.and_r(U32.is_le(Mc.I.book(), c), U32.is_le(c, Hp.Cx.im(x)), hhi)
      +hnz = K.bool.not_f(U32.is_zero(c), RP.pr.u32_nonzero_of_pos(c, N.le_trans(1n, 308n, U32.to_nat(c), N.toLe(1n, 308n, {==}), h1)))
      K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), hnz, h2)))

def rt.u.v_st_ok_ptrs(+m: Cr.Cir.Cells, +c: U32,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +hok: {Hp.V.st.ok(m, c) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.Ptrs(m, c), m) == True{} : Bool}:
  +h1 = {(%hst :
    {Bool.or(Bool.not(_), Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))))) == True{} : Bool}; hok) :
    {Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c)))) == True{} : Bool}}
  K.bool.and_l(Hp.V.all.static(Hp.Ptrs(m, c), m), Bool.not(U32.is_zero(Hp.Tg(m, c))) || Bool.not(U32.is_zero(Hp.Fv(m, c))), h1)

def rt.u.v_all_static_append(xs: List<&2, U32>, +ys: List<&2, U32>, +m: Cr.Cir.Cells,
  +hx: {Hp.V.all.static(xs, m) == True{} : Bool}, +hy: {Hp.V.all.static(ys, m) == True{} : Bool}) ->
  {Hp.V.all.static(List.append(&2, U32, xs, ys), m) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+a, +rest}:
      K.bool.and_i(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(List.append(&2, U32, rest, ys), m),
        K.bool.and_l(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hx),
        rt.u.v_all_static_append(rest, ys, m, K.bool.and_r(Hp.Fl(m, a, Mc.F.static()), Hp.V.all.static(rest, m), hx), hy))

def rt.u.v_all_static_opt3(+mk: U32, +m: Cr.Cir.Cells, +c: U32,
  +hnz2: {U32.is_zero(U32.and(mk, 2)) == False{} : Bool},
  +hpst: {Hp.V.all.static(Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])), m) == True{} : Bool}) ->
  {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool}:
  +h2 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
    {Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m) == True{} : Bool},
    hz1 => {(%hz1 :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
      {Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m) == True{} : Bool}},
    hnz1 => K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m),
      {(%hnz1 :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
        {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}, m) == True{} : Bool}}))
  K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()), True{},
    {(%hnz2 :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], Con{Hp.Fd(3n, m, c), []}), m) == True{} : Bool}; h2) :
      {Hp.V.all.static(Con{Hp.Fd(3n, m, c), []}, m) == True{} : Bool}})

def rt.u.img_within_all_in(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool},
  +hw: {Hp.ImgOK.within(cs, x) == True{} : Bool},
  +hst: {Hp.V.all.static(cs, Lg.St.cells(st)) == True{} : Bool}) ->
  {Hp.V.all.in(cs, x, st, L) == True{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +hin = rt.u.img_in_nz_le(x, c, h307, K.bool.and_l(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw))
      +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), c, Mc.F.static()),
        hin, K.bool.and_l(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st)), hst))
      K.bool.and_i(Hp.V.in(x, st, L, c), Hp.V.all.in(rest, x, st, L),
        K.bool.or_r(K.Mem(L, c), Hp.V.img(x, Lg.St.cells(st), c), himg),
        rt.u.img_within_all_in(rest, x, st, L, h307,
          K.bool.and_r(Hp.ImgOK.in(x, c), Hp.ImgOK.within(rest, x), hw),
          K.bool.and_r(Hp.Fl(Lg.St.cells(st), c, Mc.F.static()), Hp.V.all.static(rest, Lg.St.cells(st)), hst)))

def rt.u.v_all_static_cells_step(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +etm: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  ih2: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} ->
    @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool},
  ih3: @+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} ->
    @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool},
  haux1: @+ha: {Hp.V.has_aux(Hp.Tg(m, c)) == True{} : Bool} ->
    @+hst3: {Hp.Fl(m, Hp.Fd(3n, m, c), Mc.F.static()) == True{} : Bool} ->
    {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool}) ->
  {Hp.V.all.static(Hp.V.cells(1n+f, m, c), m) == True{} : Bool}:
  +hchk = Hp.view.chk(1n+f, x, m, c, d, t, etm)
  +hnb = rt.u.chk_nbuild(x, m, c, d, t, hchk)
  +emk = rt.u.v_mask_nbuild(m, c, hnb)
  +hpst = rt.u.v_st_ok_ptrs(m, c, hst, rt.u.chk_st(x, m, c, d, t, hchk))
  +mk = Hp.V.mask(m, c)
  +hs3 = K.bool.case(U32.is_zero(U32.and(mk, 2)),
    {Hp.V.all.static(Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), m) == True{} : Bool},
    hz2 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool}; {==}),
    hnz2 => (
      %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hnz2) : {Hp.V.all.static(Bool.pick(List<&2, U32>, _, [], List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool}
      +hst3 = rt.u.v_all_static_opt3(mk, m, c, hnz2, hpst)
      +hbit3 = {(%emk : {U32.is_zero(U32.and(_, 2)) == False{} : Bool}; hnz2) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2)) == False{} : Bool}}
      hc3k = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
        hcon => ih3 => RP.pr.vcon_elim(f, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
          etm, rt.u.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon), _ => tl => _ => etl => ih3(Hp.Fd(3n, m, c), d, tl, hst3, etl)),
        hncon => K.bool.case(Hp.V.has_aux(Hp.Tg(m, c)), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
          haux => _ => haux1(haux, hst3),
          hnaux => ih3 => (
            +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), Bool.not(Hp.V.has_aux(Hp.Tg(m, c))),
              K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), K.bool.not_f(Hp.V.has_aux(Hp.Tg(m, c)), hnaux))
            RP.pr.vcells_kid_elim(f, x, m, c, d, 3n, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool},
              etm, hbit3, hd, u => eu => ih3(Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, hst3, eu)))))
      +hc3 : {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(3n, m, c)), m) == True{} : Bool} = hc3k(ih3)
      %Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        rt.u.append_nil(U32, Hp.V.cells(f, m, Hp.Fd(3n, m, c)))) : {Hp.V.all.static(_, m) == True{} : Bool}
      hc3))
  +hs23 = K.bool.case(U32.is_zero(U32.and(mk, 1)),
    {Hp.V.all.static(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m) == True{} : Bool},
    hz1 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) :
      {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
        List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))), m) == True{} : Bool}; hs3),
    hnz1 => (
      %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hnz1) :
        {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []),
          List.append(&2, U32, Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []))), m) == True{} : Bool}
      +hst2 = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, c), Mc.F.static()), Hp.V.all.static(Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), m),
        {(%hnz1 :
          {Hp.V.all.static(Bool.pick(List<&2, U32>, _, Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), []), Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}), m) == True{} : Bool}; hpst) :
          {Hp.V.all.static(Con{Hp.Fd(2n, m, c), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m, c), [])}, m) == True{} : Bool}})
      +hbit2 = {(%emk : {U32.is_zero(U32.and(_, 1)) == False{} : Bool}; hnz1) : {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1)) == False{} : Bool}}
      hc2k = K.bool.case(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), (@+c2: U32 -> @+d2: Nat -> @+t2: Bk.Term -> @+hs2: {Hp.Fl(m, c2, Mc.F.static()) == True{} : Bool} -> @+e2: {Hp.V.tm(f, x, m, c2, d2) == Some{t2} : Maybe<&2, Bk.Term>} -> {Hp.V.all.static(Hp.V.cells(f, m, c2), m) == True{} : Bool}) -> {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
        hcon => ih2 => RP.pr.vcon_elim(f, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
          etm, rt.u.u32_eq_ok(Hp.Tg(m, c), Mc.T.con(), hcon), hd => _ => ehd => _ => ih2(Hp.Fd(2n, m, c), d, hd, hst2, ehd)),
        hncon => ih2 => (
          +hd = K.bool.and_i(Bool.not(U32.is_eq(Hp.Tg(m, c), Mc.T.con())), True{}, K.bool.not_f(U32.is_eq(Hp.Tg(m, c), Mc.T.con()), hncon), {==})
          RP.pr.vcells_kid_elim(f, x, m, c, d, 2n, t, {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool},
            etm, hbit2, hd, u => eu => ih2(Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, hst2, eu))))
      +hc2 : {Hp.V.all.static(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), m) == True{} : Bool} = hc2k(ih2)
      rt.u.v_all_static_append(Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), []), m, hc2, hs3)))
  K.bool.and_i(Hp.Fl(m, c, Mc.F.static()),
    Hp.V.all.static(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), [])), m),
    hst, hs23)

def rt.u.v_all_static_cells(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hst: {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool},
  +etm: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.all.static(Hp.V.cells(g, m, c), m) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, rt.u.none_some(Bk.Term, t, etm))
    case 1n:
      rt.u.v_all_static_cells_step(0n, x, m, c, d, t, hst, etm,
        c2 => d2 => t2 => hs2 => e2 => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, rt.u.none_some(Bk.Term, t2, e2)),
        c2 => d2 => t2 => hs2 => e2 => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, rt.u.none_some(Bk.Term, t2, e2)),
        haux => _ => Empty.absurd({Hp.V.all.static([], m) == True{} : Bool}, Hp.view.aux_deep(x, m, c, d, t, etm, haux)))
    case 2n++f2:
      rt.u.v_all_static_cells_step(1n+f2, x, m, c, d, t, hst, etm,
        c2 => d2 => t2 => hs2 => e2 => rt.u.v_all_static_cells(1n+f2, x, m, c2, d2, t2, hs2, e2),
        c2 => d2 => t2 => hs2 => e2 => rt.u.v_all_static_cells(1n+f2, x, m, c2, d2, t2, hs2, e2),
        haux => hstp => (
          +p = Hp.Fd(3n, m, c)
          RP.pr.vaux_elim(f2, x, m, c, d, t, {Hp.V.all.static(Hp.V.cells(1n+f2, m, p), m) == True{} : Bool},
            etm, haux,
            ta => tb => hachk => ea => eb => (
              +emkp = RP.pr.vaux_mask_3(m, p, t, hachk)
              +hp_st_ok = K.bool.and_r(Bool.not(U32.is_zero(p)) && U32.is_eq(Hp.Tg(m, p), Hp.V.aux.tag(t)) &&
                Bool.not(Hp.Fl(m, p, Mc.F.build())) && Hp.V.fv.ok(m, p), Hp.V.st.ok(m, p), hachk)
              +hpst = rt.u.v_st_ok_ptrs(m, p, hstp, hp_st_ok)
              +hpst3 = {(%emkp : {Hp.V.all.static(Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, p), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, p), [])), m) == True{} : Bool}; hpst) :
                {Hp.V.all.static(Con{Hp.Fd(2n, m, p), Con{Hp.Fd(3n, m, p), []}}, m) == True{} : Bool}}
              +hsta = K.bool.and_l(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.V.all.static(Con{Hp.Fd(3n, m, p), []}, m), hpst3)
              +hstb = K.bool.and_l(Hp.Fl(m, Hp.Fd(3n, m, p), Mc.F.static()), True{},
                K.bool.and_r(Hp.Fl(m, Hp.Fd(2n, m, p), Mc.F.static()), Hp.V.all.static(Con{Hp.Fd(3n, m, p), []}, m), hpst3))
              +iha = rt.u.v_all_static_cells(f2, x, m, Hp.Fd(2n, m, p), Nat.add(d, Hs.Tbl.bind(Hp.V.aux.tag(t), 2n)), ta, hsta, ea)
              +ihb = rt.u.v_all_static_cells(f2, x, m, Hp.Fd(3n, m, p), d, tb, hstb, eb)
              %Equal.sym(U32, Hp.V.mask(m, p), 3, emkp) :
                {Hp.V.all.static(Con{p, Hp.V.app(U32.and(_, 1), Hp.V.cells(f2, m, Hp.Fd(2n, m, p)),
                  Hp.V.app(U32.and(_, 2), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []))}, m) == True{} : Bool}
              +hb2 = {(%Equal.sym(List<&2, U32>, List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), Hp.V.cells(f2, m, Hp.Fd(3n, m, p)),
                rt.u.append_nil(U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)))) : {Hp.V.all.static(_, m) == True{} : Bool}; ihb) :
                {Hp.V.all.static(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m) == True{} : Bool}}
              K.bool.and_i(Hp.Fl(m, p, Mc.F.static()),
                Hp.V.all.static(List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), [])), m),
                hstp, rt.u.v_all_static_append(Hp.V.cells(f2, m, Hp.Fd(2n, m, p)), List.append(&2, U32, Hp.V.cells(f2, m, Hp.Fd(3n, m, p)), []), m, iha, hb2))))))

# Direct image children (field 2 for Lam/App/Prj, field 3 for App) and Mat aux children (p, ch, cm)

def rt.u.v_keep_some(z: Bool, r: Maybe<&2, Bk.Term>, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +e: {Hp.V.keep(z, r, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}) -> {r == Some{t} : Maybe<&2, Bk.Term>}:
  match z r:
    case False{} Some{+u}:
      K.bool.case(Hp.V.chk(x, m, c, d, u), {Some{u} == Some{t} : Maybe<&2, Bk.Term>},
        hc => {(%hc :
          {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {Some{u} == Some{t} : Maybe<&2, Bk.Term>}},
        hnc => Empty.absurd({Some{u} == Some{t} : Maybe<&2, Bk.Term>}, rt.u.none_some(Bk.Term, t,
          {(%hnc :
            {Bool.pick(Maybe<&2, Bk.Term>, _, Some{u}, None{}) == Some{t} : Maybe<&2, Bk.Term>}; e) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})))
    case False{} None{}:
      Empty.absurd({None{} == Some{t} : Maybe<&2, Bk.Term>}, rt.u.none_some(Bk.Term, t, e))
    case True{} _:
      Empty.absurd({r == Some{t} : Maybe<&2, Bk.Term>}, rt.u.none_some(Bk.Term, t, e))

def rt.u.lab_name_or(z: Bk.Term, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match z:
    case Bk.Term.Lab{k}:
      k
    case _:
      d

def rt.u.v_lab_inv(r: Maybe<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>,
  +e: {Hp.V.lab(r) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) -> {r == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match r:
    case Some{+k}:
      Equal.cong(List<&2, Word(8n)>, Maybe<&2, List<&2, Word(8n)>>, z => Some{z}, k, j,
        Equal.cong(Bk.Term, List<&2, Word(8n)>, z => rt.u.lab_name_or(z, j), Bk.Term.Lab{k}, Bk.Term.Lab{j},
          RN.nth.some_eq(Bk.Term, Bk.Term.Lab{k}, Bk.Term.Lab{j}, e)))
    case None{}:
      Empty.absurd({None{} == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, rt.u.none_some(Bk.Term, Bk.Term.Lab{j}, e))

def rt.u.v_lab_name.go(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
  +etgn: {U32.to_nat(Hp.Tg(m, c)) == 13n : Nat},
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}:
  match g:
    case 0n:
      Empty.absurd({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>}, rt.u.none_some(Bk.Term, Bk.Term.Lab{j}, etm))
    case 1n:
      +eb = rt.u.v_keep_some(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, 0n, Bk.Term.Lab{j}, etm)
      +eb2 = {(%etgn : {Hp.V.build(_, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}}
      rt.u.v_lab_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), j, eb2)
    case 2n++f2:
      +p = Hp.Fd(3n, m, c)
      +eb = rt.u.v_keep_some(U32.is_zero(c), Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)),
        x, m, c, 0n, Bk.Term.Lab{j}, etm)
      +eb2 = {(%etgn : {Hp.V.build(_, x, m, c, 0n, Hp.V.quan(Hp.Qn(m, c)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, p, e),
        tg => d1 => d2 => k => Hp.V.aux(m, p, tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, p), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, p), d2), k)) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}; eb) :
        {Hp.V.lab(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c))) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}}
      rt.u.v_lab_inv(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), j, eb2)

def rt.u.v_lab_name(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +j: List<&2, Word(8n)>,
  +etm: {Hp.V.tm(g, x, m, c, 0n) == Some{Bk.Term.Lab{j}} : Maybe<&2, Bk.Term>}) ->
  {Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)) == Some{j} : Maybe<&2, List<&2, Word(8n)>>} &
  {Hp.Fd(2n, m, c) == Mc.Img.id(Hp.Cx.ks(x), j, 0) : U32}:
  +etg_of = Hp.view.tag(g, x, m, c, 0n, Bk.Term.Lab{j}, etm)
  +etg = K.bool.case(U32.is_le(19, Hp.Tg(m, c)) && U32.is_le(Hp.Tg(m, c), 22), {Hp.Tg(m, c) == 13 : U32},
    ht => (
      +e10 = {(%ht : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {10 == 13 : U32}}
      K.bool.ff({Hp.Tg(m, c) == 13 : U32}, Equal.cong(U32, Bool, z => U32.is_eq(z, 13), 10, 13, e10))),
    hf => {(%hf : {Bool.pick(U32, _, 10, Hp.Tg(m, c)) == 13 : U32}; etg_of) : {Hp.Tg(m, c) == 13 : U32}})
  +etgn = Equal.cong(U32, Nat, z => U32.to_nat(z), Hp.Tg(m, c), 13, etg)
  +hleaf = rt.u.chk_leaf(x, m, c, 0n, Bk.Term.Lab{j}, Hp.view.chk(g, x, m, c, 0n, Bk.Term.Lab{j}, etm))
  +eid = rt.u.u32_eq_ok(Hp.Fd(2n, m, c), Mc.Img.id(Hp.Cx.ks(x), j, 0), hleaf)
  (rt.u.v_lab_name.go(g, x, m, c, j, etgn, etm), eid)

def rt.u.img_at_fv_zero(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +t: Bk.Term,
  +etm: {Hp.V.tm(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>},
  +h0: {Hp.Fv(m, c) == 0 : U32}) ->
  {Hp.V.rc(U32.to_nat(Hp.Cx.im(x)), m, c, 0n) == True{} : Bool}:
  Hp.view.rc_fv(U32.to_nat(Hp.Cx.im(x)), x, m, c, 0n, 0n, t,
    (%Equal.sym(U32, Hp.Fv(m, c), 0, h0) : {U32.is_lt(_, 524287) == True{} : Bool}; {==}),
    (%Equal.sym(U32, Hp.Fv(m, c), 0, h0) : {Nat.is_le(U32.to_nat(_), 0n) == True{} : Bool}; {==}), etm)

def rt.u.img_at_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hat: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(sw), c, t) == True{} : Bool},
  +hfv0: {Hp.Fv(Lg.St.cells(sw), c) == 0 : U32}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{c, 0n, t}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +im = Hp.Cx.im(x)
  +nim = U32.to_nat(im)
  +nnx = U32.to_nat(Lg.St.next(sw))
  +hfix = rt.u.h_fix(x, sw, L, rs, fs, chs, hs)
  +h307 = rt.u.imgok_im_ge(x, m, rt.u.fix_imgok(x, sw, hfix))
  +hle = N.le_trans(nim, U32.to_nat(Hp.Cx.fi(x)), nnx,
    N.le_trans(nim, 1n+nim, U32.to_nat(Hp.Cx.fi(x)), N.le_succ(nim, nim, N.le_refl(nim)),
      Z.lt.of(im, Hp.Cx.fi(x), rt.u.fix_im_lt_fi(x, sw, hfix))),
    Z.le.of(Hp.Cx.fi(x), Lg.St.next(sw), rt.u.fix_fi_le_nx(x, sw, hfix)))
  +hst = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +hvis0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat))
  +hwi0 = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), hat)
  +etm0 = rt.u.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis0)
  +esum = Equal.trans(Nat, Nat.add(nim, Nat.sub(nnx, nim)), Nat.add(Nat.sub(nnx, nim), nim), nnx,
    Z.add.comm(nim, Nat.sub(nnx, nim)), Z.sub.add(nnx, nim, hle))
  +etm = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(nnx, x, m, c, 0n), Hp.V.tm(Nat.add(nim, Nat.sub(nnx, nim)), x, m, c, 0n), Some{t},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, c, 0n), nnx, Nat.add(nim, Nat.sub(nnx, nim)), Equal.sym(Nat, Nat.add(nim, Nat.sub(nnx, nim)), nnx, esum)),
    Hp.view.more(nim, Nat.sub(nnx, nim), x, m, c, 0n, t, etm0))
  +hrc0 = rt.u.img_at_fv_zero(x, m, c, t, etm0, hfv0)
  +hrc = {(%esum : {Hp.V.rc(_, m, c, 0n) == True{} : Bool}; Hp.view.rc_more(nim, Nat.sub(nnx, nim), m, c, 0n, hrc0)) : {Hp.V.rc(nnx, m, c, 0n) == True{} : Bool}}
  +ecells = RP.pr.vcells_le(nim, nnx, x, m, c, 0n, t, hle, etm0)
  +hwi = {(%Equal.sym(List<&2, U32>, Hp.V.cells(nnx, m, c), Hp.V.cells(nim, m, c), ecells) : {Hp.ImgOK.within(_, x) == True{} : Bool}; hwi0) :
    {Hp.ImgOK.within(Hp.V.cells(nnx, m, c), x) == True{} : Bool}}
  hn1_pos = rt.u.nat_case_pos(nim, &f:Nat -> {nim == 1n+f : Nat},
    ez => Empty.absurd(&f:Nat -> {nim == 1n+f : Nat}, rt.u.none_some(Bk.Term, t, {(%ez : {Hp.V.tm(_, x, m, c, 0n) == Some{t} : Maybe<&2, Bk.Term>}; etm0) : {None{} == Some{t} : Maybe<&2, Bk.Term>}})),
    f => ef => (f, ef))
  +hc_in = rt.u.img_keep_head_in(x, nim, m, c, hwi0, hn1_pos)
  +himg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, im), Hp.Fl(m, c, Mc.F.static()), rt.u.img_in_nz_le(x, c, h307, hc_in), hst)
  +hall_st = rt.u.v_all_static_cells(nnx, x, m, c, 0n, t, hst, etm)
  +hall_in = rt.u.img_within_all_in(Hp.V.cells(nnx, m, c), x, sw, L, h307, hwi, hall_st)
  +hheld = K.bool.and_i(Hp.V.is(Hp.V.at(x, sw, c, 0n), t), Hp.V.rc(nnx, m, c, 0n), rt.u.v_is_of(Hp.V.at(x, sw, c, 0n), t, etm), hrc)
  Hp.h.static_root(x, sw, L, rs, fs, chs, c, 0n, t, hs,
    K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, sw, c, 0n, t), Hp.V.all.in(Hp.V.cells(nnx, m, c), x, sw, L),
      K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, sw, c, 0n, t), himg, hheld), hall_in))

def rt.u.from_nat_to_nat(+n: Nat, +b: U32, +h: N.Le(n, U32.to_nat(b))) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      +ep = rt.u.from_nat_to_nat(p, b, N.weaken(p, U32.to_nat(b), h))
      +hp = N.le_rw_l(1n+p, 1n+U32.to_nat(U32.from_nat(p)), U32.to_nat(b),
        Equal.cong(Nat, Nat, z => 1n+z, p, U32.to_nat(U32.from_nat(p)), Equal.sym(Nat, U32.to_nat(U32.from_nat(p)), p, ep)), h)
      Equal.trans(Nat, U32.to_nat(U32.inc(U32.from_nat(p))), 1n+U32.to_nat(U32.from_nat(p)), 1n+p,
        rt.u.u32_inc_nat_lt(U32.from_nat(p), b, hp), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.from_nat(p)), p, ep))

def rt.u.nat_sub_0(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.nat_sub_0_l(b: Nat) -> {Nat.sub(0n, b) == 0n : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.nat_pred_succ(n: Nat, h: N.Le(1n, n)) -> {1n+Nat.sub(n, 1n) == n : Nat}:
  match n:
    case 0n:
      Empty.absurd({1n == 0n : Nat}, h)
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.sub(p, 0n), p, rt.u.nat_sub_0(p))

def rt.u.nat_sub_le_mono_l(a: Nat, b: Nat, k: Nat, hab: N.Le(a, b)) -> N.Le(Nat.sub(a, k), Nat.sub(b, k)):
  match a b k:
    case _ _ 0n:
      N.le_rw_l(a, Nat.sub(a, 0n), Nat.sub(b, 0n), Equal.sym(Nat, Nat.sub(a, 0n), a, rt.u.nat_sub_0(a)),
        N.le_rw_r(a, b, Nat.sub(b, 0n), Equal.sym(Nat, Nat.sub(b, 0n), b, rt.u.nat_sub_0(b)), hab))
    case 0n _ 1n+kp:
      N.le_zero(Nat.sub(b, 1n+kp))
    case 1n+ap 0n 1n+kp:
      Empty.absurd(N.Le(Nat.sub(ap, kp), 0n), hab)
    case 1n+ap 1n+bp 1n+kp:
      rt.u.nat_sub_le_mono_l(ap, bp, kp, hab)

def rt.u.nat_sub_sub(a: Nat, b: Nat, +c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      rt.u.nat_sub_0_l(c)
    case 1n+ap 0n:
      {==}
    case 1n+ap 1n+bp:
      rt.u.nat_sub_sub(ap, bp, c)

def rt.u.h_img(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> {Hp.ImgOK(x, Lg.St.cells(st)) == True{} : Bool}:
  RP.pr.fix_img(x, st, rt.u.h_fix(x, st, L, rs, fs, chs, hs))

def rt.u.h_next_pos(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) -> N.Le(1n, U32.to_nat(Lg.St.next(st))):
  +hf = rt.u.h_fix(x, st, L, rs, fs, chs, hs)
  N.le_trans(1n, 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)), N.le_zero(U32.to_nat(Hp.Cx.im(x))),
    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
      Z.lt.of(Hp.Cx.im(x), Hp.Cx.fi(x), rt.u.fix_im_lt_fi(x, st, hf)),
      Z.le.of(Hp.Cx.fi(x), Lg.St.next(st), rt.u.fix_fi_le_nx(x, st, hf))))

def rt.u.imgok_bytes(+x: Hp.Cx, +m: Cr.Cir.Cells, +h: {Hp.ImgOK(x, m) == True{} : Bool}) ->
  {Hp.ImgOK.bytes(256n, 0, m) == True{} : Bool}:
  +p4 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m) && Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()),
    Hp.ImgOK.bodies(Hp.Cx.ds(x), U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.book()), h)
  +p3 = K.bool.and_l(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m) &&
    Hp.ImgOK.bytes(256n, 0, m), Hp.ImgOK.table(Mc.Img.table([]), m, Mc.I.table()), p4)
  K.bool.and_r(U32.is_le(307, Hp.Cx.im(x)) && Hp.ImgOK.fixed(U32.to_nat(Hp.Cx.im(x)), x, m),
    Hp.ImgOK.bytes(256n, 0, m), p3)

# Lifted in_func = True primitives on with_regs(cst, cregs)
# ---------------------------------------------------------

def rt.u.u32_ne_to_nat(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) ->
  {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}:
  K.bool.case(Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool},
    ht => (
      +eu = rt.u.u32_eq_of_nat_eq(a, b, K.nat.is_eq_ok(U32.to_nat(a), U32.to_nat(b), ht))
      K.bool.tf2({Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == False{} : Bool}, U32.is_eq(a, b),
        (%eu : {U32.is_eq(a, _) == True{} : Bool}; rt.u.u32_eq_refl(a)), h)),
    hf => hf)

def rt.u.word_is_data(+n: Nat, +v: U32) -> {El.Term.is_data(Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {El.Term.is_data(Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0))) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {El.Term.is_data(Pg.Program.bit(_)) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))), True{}, rt.u.word_is_data(p, U32.shrn(v, 1n)), {==})),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {El.Term.is_data(Pg.Program.bit(_)) && (El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))) && True{}) == True{} : Bool}
          K.bool.and_i(El.Term.is_data(Hp.V.word(p, U32.shrn(v, 1n))), True{}, rt.u.word_is_data(p, U32.shrn(v, 1n)), {==})))

def rt.u.word_vals(+ds: List<&2, Bk.Def>, +n: Nat, +v: U32) -> {El.Eval.vals(ds, Hp.V.word(n, v), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.case(U32.is_ne(U32.and(v, 1), 0),
        {El.Eval.vals(ds, Pg.Program.bit(U32.is_ne(U32.and(v, 1), 0)), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool},
        ht => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), True{}, ht) :
            {El.Eval.vals(ds, Pg.Program.bit(_), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool}
          K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, rt.u.word_vals(ds, p, U32.shrn(v, 1n)), {==})),
        hf => (
          %Equal.sym(Bool, U32.is_ne(U32.and(v, 1), 0), False{}, hf) :
            {El.Eval.vals(ds, Pg.Program.bit(_), False{}) && (El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}) && True{}) == True{} : Bool}
          K.bool.and_i(El.Eval.vals(ds, Hp.V.word(p, U32.shrn(v, 1n)), False{}), True{}, rt.u.word_vals(ds, p, U32.shrn(v, 1n)), {==})))

def rt.u.nat_is_data(+n: Nat) -> {El.Term.is_data(Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.and_i(El.Term.is_data(Hp.V.nat(p)), True{}, rt.u.nat_is_data(p), {==})

def rt.u.nat_vals(+ds: List<&2, Bk.Def>, +n: Nat) -> {El.Eval.vals(ds, Hp.V.nat(n), False{}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.bool.and_i(El.Eval.vals(ds, Hp.V.nat(p), False{}), True{}, rt.u.nat_vals(ds, p), {==})

def rt.u.bit_is_data(b: Bool) -> {El.Term.is_data(Pg.Program.bit(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.bit_vals(+ds: List<&2, Bk.Def>, b: Bool) -> {El.Eval.vals(ds, Pg.Program.bit(b), False{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.word_ok_byte(+i: U32, +hlt: {U32.is_lt(i, 256) == True{} : Bool}) -> {Hp.V.word.ok(8, i) == True{} : Bool}:
  Equal.cong(U32, Bool, z => U32.is_zero(z), U32.shrn(i, 8n), 0, Hs.mask.shr_low(i, 8n, hlt))

def rt.u.img_bytes_at(+n: Nat, +start: U32, +i: U32, +m: Cr.Cir.Cells,
  +hb: {Hp.ImgOK.bytes(n, start, m) == True{} : Bool},
  +hle: N.Le(U32.to_nat(start), U32.to_nat(i)),
  +hlt: N.Le(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), n))) ->
  {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
  ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}):
  match n:
    case 0n:
      +h1 = N.le_trans(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), 0n), U32.to_nat(i), hlt,
        N.le_rw_l(U32.to_nat(start), Nat.add(U32.to_nat(start), 0n), U32.to_nat(i),
          Equal.sym(Nat, Nat.add(U32.to_nat(start), 0n), U32.to_nat(start), N.add_zero(U32.to_nat(start))), hle))
      Empty.absurd({Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
        ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}), N.not_succ_le(U32.to_nat(i), h1))
    case 1n+j:
      +c = U32.add(Mc.I.cache(), start)
      +h012 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), start),
        Hp.ImgOK.bytes(j, U32.inc(start), m), hb)
      +hrest = K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8) && U32.is_eq(Hp.Fd(3n, m, c), start),
        Hp.ImgOK.bytes(j, U32.inc(start), m), hb)
      K.bool.case(U32.is_eq(start, i),
        {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
        ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}),
        heq => (
          %rt.u.u32_eq_ok(start, i, heq) :
            {Hp.Fd(0n, m, U32.add(Mc.I.cache(), _)) == Mc.M.h.word_static() : U32} &
            ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), _)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), _)) == _ : U32})
          +h01 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8), U32.is_eq(Hp.Fd(3n, m, c), start), h012)
          (rt.u.u32_eq_ok(Hp.Fd(0n, m, c), Mc.M.h.word_static(), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h01)),
           (rt.u.u32_eq_ok(Hp.Fd(2n, m, c), 8, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()), U32.is_eq(Hp.Fd(2n, m, c), 8), h01)),
            rt.u.u32_eq_ok(Hp.Fd(3n, m, c), start, K.bool.and_r(U32.is_eq(Hp.Fd(0n, m, c), Mc.M.h.word_static()) && U32.is_eq(Hp.Fd(2n, m, c), 8), U32.is_eq(Hp.Fd(3n, m, c), start), h012))))),
        hne => (
          +hst_lt = rt.u.nat_le_succ_of_lt(U32.to_nat(start), U32.to_nat(i),
            rt.u.nat_lt_of_le_ne(U32.to_nat(start), U32.to_nat(i), rt.u.fromT(Nat.is_le(U32.to_nat(start), U32.to_nat(i)), hle), rt.u.u32_ne_to_nat(start, i, hne)))
          +einc = rt.u.u32_inc_nat_lt(start, i, hst_lt)
          +hle2 = N.le_rw_l(1n+U32.to_nat(start), U32.to_nat(U32.inc(start)), U32.to_nat(i),
            Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc), hst_lt)
          +hlt2 = N.le_rw_r(1n+U32.to_nat(i), Nat.add(U32.to_nat(start), 1n+j), Nat.add(U32.to_nat(U32.inc(start)), j),
            Equal.trans(Nat, Nat.add(U32.to_nat(start), 1n+j), 1n+Nat.add(U32.to_nat(start), j), Nat.add(U32.to_nat(U32.inc(start)), j),
              N.add_succ_r(U32.to_nat(start), j),
              Equal.cong(Nat, Nat, z => Nat.add(z, j), 1n+U32.to_nat(start), U32.to_nat(U32.inc(start)),
                Equal.sym(Nat, U32.to_nat(U32.inc(start)), 1n+U32.to_nat(start), einc))), hlt)
          rt.u.img_bytes_at(j, U32.inc(start), i, m, hrest, hle2, hlt2)))

def rt.u.img_bytes_at.elim(+i: U32, +m: Cr.Cir.Cells, -R: Type,
  p: {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} &
     ({Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} & {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32}),
  k: @+h0: {Hp.Fd(0n, m, U32.add(Mc.I.cache(), i)) == Mc.M.h.word_static() : U32} ->
     @+h2: {Hp.Fd(2n, m, U32.add(Mc.I.cache(), i)) == 8 : U32} ->
     @+h3: {Hp.Fd(3n, m, U32.add(Mc.I.cache(), i)) == i : U32} -> R) -> R:
  match p:
    case Tuple{+h0, p1}:
      match p1:
        case Tuple{+h2, h3}:
          k(h0, h2, h3)

def rt.u.le_add_both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, hab: N.Le(a, b), hcd: N.Le(c, d)) ->
  N.Le(Nat.add(a, c), Nat.add(b, d)):
  match a b:
    case 0n 0n:
      hcd
    case 0n 1n+bp:
      N.le_trans(c, d, Nat.add(1n+bp, d), hcd, N.le_add_l(1n+bp, d))
    case 1n+ap 0n:
      Empty.absurd(N.Le(1n+Nat.add(ap, c), d), hab)
    case 1n+ap 1n+bp:
      rt.u.le_add_both(ap, bp, c, d, hab, hcd)

def rt.u.u32_add_cache_nat(+i: U32, +hlt: {U32.is_lt(i, 256) == True{} : Bool}) ->
  {U32.to_nat(U32.add(Mc.I.cache(), i)) == Nat.add(27n, U32.to_nat(i)) : Nat}:
  +e1 = Equal.trans(U32, U32.add(27, i), U32.add(U32.from_nat(27n), U32.from_nat(U32.to_nat(i))), U32.from_nat(Nat.add(27n, U32.to_nat(i))),
    Equal.cong(U32, U32, z => U32.add(27, z), i, U32.from_nat(U32.to_nat(i)), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, Z.from.to(i))),
    Z.add.from(27n, U32.to_nat(i)))
  +hsum = N.le_trans(Nat.add(27n, U32.to_nat(i)), Nat.add(27n, 256n), 300n,
    rt.u.le_add_both(27n, 27n, U32.to_nat(i), 256n, N.le_refl(27n), N.weaken(U32.to_nat(i), 256n, Z.lt.of(i, 256, hlt))),
    N.toT(Nat.is_le(283n, 300n), {==}))
  Equal.trans(Nat, U32.to_nat(U32.add(27, i)), U32.to_nat(U32.from_nat(Nat.add(27n, U32.to_nat(i)))), Nat.add(27n, U32.to_nat(i)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.add(27, i), U32.from_nat(Nat.add(27n, U32.to_nat(i))), e1),
    rt.u.from_nat_to_nat(Nat.add(27n, U32.to_nat(i)), 300, hsum))

def rt.u.v_word_q_ok(n: Nat, +v: U32) -> {Hp.V.q.ok(1, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.v_word_leaf_ok(n: Nat, +x: Hp.Cx, +z: Bool, +a: U32, +b: U32, +d: Nat, +v: U32) ->
  {Hp.V.leaf.ok(x, z, a, b, d, Hp.V.word(n, v)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.v_nat_q_ok(n: Nat) -> {Hp.V.q.ok(1, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.v_nat_leaf_ok(n: Nat, +x: Hp.Cx, +z: Bool, +a: U32, +b: U32, +d: Nat) ->
  {Hp.V.leaf.ok(x, z, a, b, d, Hp.V.nat(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rt.u.v_beq_refl(b: Bool) -> {Hp.V.beq(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.v_chk_word_static(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +w: U32, +v: U32,
  +h0: {Hp.Fd(0n, m, c) == Mc.M.h.word_static() : U32}) ->
  {Hp.V.chk(x, m, c, d, Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +t = Hp.V.word(U32.to_nat(w), v)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, rt.u.word_is_data(U32.to_nat(w), v))
  +hv = rt.u.word_vals(Hp.Cx.ds(x), U32.to_nat(w), v)
  +hq = rt.u.v_word_q_ok(U32.to_nat(w), v)
  +hl = rt.u.v_word_leaf_ok(U32.to_nat(w), x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, v)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, c))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, c))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, c)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, c)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, c) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, c), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
      {Hp.V.all.static(
        Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m, c),
        Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
          U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m, c), [])), m) && True{} == True{} : Bool}
    {==}) : {Hp.V.st.ok(m, c) == True{} : Bool}}
  %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
    {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
     (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
     (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
     Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
     Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) &&
     Hp.V.fv.ok(m, c) && Hp.V.st.ok(m, c) == True{} : Bool}
  K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
    Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t) && Hp.V.fv.ok(m, c),
    Hp.V.st.ok(m, c),
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
      Hp.V.fv.ok(m, c),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
        Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d, t),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
          hq),
        hl),
      hfv),
    hst)

def rt.u.v_tm_word_at(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +w: U32, +v: U32,
  +h0: {Hp.Fd(0n, m, c) == Mc.M.h.word_static() : U32},
  +h2: {Hp.Fd(2n, m, c) == w : U32},
  +h3: {Hp.Fd(3n, m, c) == v : U32},
  +hc0: {U32.is_zero(c) == False{} : Bool},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool}) ->
  {Hp.V.tm(1n+g, x, m, c, d) == Some{Hp.V.word(U32.to_nat(w), v)} : Maybe<&2, Bk.Term>}:
  match g:
    case 0n:
      +t = Hp.V.word(U32.to_nat(w), v)
      +hchk = rt.u.v_chk_word_static(x, m, c, d, w, v, h0)
      %Equal.sym(Bool, U32.is_zero(c), False{}, hc0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, c, d, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, c), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, c), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.word(U32.to_nat(w), v)
      +hchk = rt.u.v_chk_word_static(x, m, c, d, w, v, h0)
      %Equal.sym(Bool, U32.is_zero(c), False{}, hc0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, c, d, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, c), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, c), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, c)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, c)), d2), k)), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, c), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, c)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, c))}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, c), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, c, d, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def rt.u.v_rc_leaf(g: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +htg: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hmk: {Hp.V.mask(m, c) == 0 : U32}) -> {Hp.V.rc(1n+g, m, c, d) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, htg) :
    {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
      Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n))))) == True{} : Bool}
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
     Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
  {==}

def rt.u.v_cells_leaf(g: Nat, +m: Cr.Cir.Cells, +c: U32, +hmk: {Hp.V.mask(m, c) == 0 : U32}) ->
  {Hp.V.cells(1n+g, m, c) == [c] : List<&2, U32>}:
  %Equal.sym(U32, Hp.V.mask(m, c), 0, hmk) :
    {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(g, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(g, m, Hp.Fd(3n, m, c)), []))} == [c] : List<&2, U32>}
  {==}

def rt.u.img_cache_root(+x: Hp.Cx, +sw: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +i: U32,
  +hs: {Hp.H(x, sw, L, rs, fs, chs) == True{} : Bool},
  +hlt: {U32.is_lt(i, 256) == True{} : Bool}) ->
  {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), i), 0n, Hp.V.word(8n, i)}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(sw)
  +c = U32.add(Mc.I.cache(), i)
  +himg = rt.u.h_img(x, sw, L, rs, fs, chs, hs)
  +hbytes = rt.u.imgok_bytes(x, m, himg)
  rt.u.img_bytes_at.elim(i, m, {Hp.H(x, sw, L, Con{Hp.Rt{U32.add(Mc.I.cache(), i), 0n, Hp.V.word(8n, i)}, rs}, fs, chs) == True{} : Bool},
    rt.u.img_bytes_at(256n, 0, i, m, hbytes, N.le_zero(U32.to_nat(i)), Z.lt.of(i, 256, hlt)),
    h0 => h2 => h3 => (
      +ecn = rt.u.u32_add_cache_nat(i, hlt)
      +hc0 = K.bool.case(U32.is_zero(c), {U32.is_zero(c) == False{} : Bool},
        ht => (
          +e1 = Equal.trans(Nat, Nat.add(27n, U32.to_nat(i)), U32.to_nat(c), 0n,
            Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(i)), ecn),
            Equal.cong(U32, Nat, z => U32.to_nat(z), c, 0, K.u32.is_zero_t(c, ht)))
          K.bool.ff({U32.is_zero(c) == False{} : Bool}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 27n+U32.to_nat(i), 0n, e1))),
        hf => hf)
      +hcle = Z.le.to(c, Hp.Cx.im(x), N.le_trans(U32.to_nat(c), 307n, U32.to_nat(Hp.Cx.im(x)),
        N.le_rw_l(Nat.add(27n, U32.to_nat(i)), U32.to_nat(c), 307n, Equal.sym(Nat, U32.to_nat(c), Nat.add(27n, U32.to_nat(i)), ecn),
          N.le_trans(Nat.add(27n, U32.to_nat(i)), 283n, 307n,
            rt.u.le_add_both(27n, 27n, U32.to_nat(i), 256n, N.le_refl(27n), N.weaken(U32.to_nat(i), 256n, Z.lt.of(i, 256, hlt))),
            N.toT(Nat.is_le(283n, 307n), {==}))),
        Z.le.of(307, Hp.Cx.im(x), rt.u.imgok_im_ge(x, m, himg))))
      +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) : {U32.is_ne(U32.and(_, Mc.F.static()), 0) == True{} : Bool}; {==}) :
        {Hp.Fl(m, c, Mc.F.static()) == True{} : Bool}}
      +hvimg = K.bool.and_i(Bool.not(U32.is_zero(c)) && U32.is_le(c, Hp.Cx.im(x)), Hp.Fl(m, c, Mc.F.static()),
        K.bool.and_i(Bool.not(U32.is_zero(c)), U32.is_le(c, Hp.Cx.im(x)), K.bool.not_f(U32.is_zero(c), hc0), hcle), hst)
      +hnpos = rt.u.h_next_pos(x, sw, L, rs, fs, chs, hs)
      +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) :
          {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
            U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
            Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, c) == 0 : U32}}
      +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, c), Mc.M.h.word_static(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
        {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}}
      +epred = rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(sw)), hnpos)
      +p = Nat.sub(U32.to_nat(Lg.St.next(sw)), 1n)
      +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, c, 0n), Hp.V.word(8n, i)) && Hp.V.rc(_, m, c, 0n) == True{} : Bool}
        K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, c, 0n), Hp.V.word(8n, i)), Hp.V.rc(1n+p, m, c, 0n),
          rt.u.v_is_of(Hp.V.tm(1n+p, x, m, c, 0n), Hp.V.word(8n, i),
            rt.u.v_tm_word_at(p, x, m, c, 0n, 8, i, h0, h2, h3, hc0, rt.u.word_ok_byte(i, hlt))),
          rt.u.v_rc_leaf(p, m, c, 0n, htg0, hmk))) : {Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)) == True{} : Bool}}
      +hall = {(%epred : {Hp.V.all.in(Hp.V.cells(_, m, c), x, sw, L) == True{} : Bool}
        %Equal.sym(List<&2, U32>, Hp.V.cells(1n+p, m, c), [c], rt.u.v_cells_leaf(p, m, c, hmk)) :
          {Hp.V.all.in(_, x, sw, L) == True{} : Bool}
        K.bool.and_i(Hp.V.in(x, sw, L, c), True{}, K.bool.or_r(K.Mem(L, c), Hp.V.img(x, m, c), hvimg), {==})) :
        {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L) == True{} : Bool}}
      Hp.h.static_root(x, sw, L, rs, fs, chs, c, 0n, Hp.V.word(8n, i), hs,
        K.bool.and_i(Hp.V.img(x, m, c) && Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)),
          Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(sw)), m, c), x, sw, L),
          K.bool.and_i(Hp.V.img(x, m, c), Hp.V.held.at(x, sw, c, 0n, Hp.V.word(8n, i)), hvimg, hheld), hall))))

# Node-construction lemmas for R.Node.ok
# --------------------------------------

def rt.u.node_poison.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == 0 : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(_, 13n)), 0n, U32.to_nat(Hp.Fd(2n, m, n)))}}, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Var{0n}}, None{}) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
        {Hp.V.keep(False{}, Some{Bk.Term.Var{Bool.pick(Nat, U32.is_zero(U32.shrn(_, 13n)), 0n, U32.to_nat(Hp.Fd(2n, m, n)))}}, x, m, n, 0n) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Var{0n}}, None{}) == Some{Bk.Term.Var{0n}} : Maybe<&2, Bk.Term>}
      {==}

def rt.u.node_poison(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.T.var(), 1, 0, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Bk.Term.Var{0n}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +epred = rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{0, 1, 0, 0}, hc)
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), False{}) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Var{0n}, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       True{} && Bool.pick(Bool, U32.is_zero(U32.shrn(_, 13n)), True{}, Nat.is_eq(0n, U32.to_nat(Hp.Fd(2n, m, n)))) &&
       Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
         U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
         U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
         (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n)))))) == True{} : Bool};
    {==}) : {Hp.V.chk(x, m, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}}
  +htm = rt.u.node_poison.tm(p, x, m, n, hn0, h0, hchk)
  +hrc = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)), U32.is_zero(U32.shrn(_, 13n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(p, m, Hp.Fd(2n, m, n), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(p, m, Hp.Fd(3n, m, n), Nat.add(0n, Hs.Tbl.bind(U32.and(_, 63), 3n))))) == True{} : Bool};
    {==}) : {Hp.V.rc(1n+p, m, n, 0n) == True{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.Fd(0n, m, n), 0, h0) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 1), Hp.Fd(2n, m, n),
      Hp.V.opt(U32.and(Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))), Hs.Tbl.mask(U32.and(_, 63))), 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), Bk.Term.Var{0n}) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Var{0n}), Hp.V.rc(1n+p, m, n, 0n),
      rt.u.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), Bk.Term.Var{0n}, htm), hrc)) : {Hp.V.held.at(x, st2, n, 0n, Bk.Term.Var{0n}) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, Bk.Term.Var{0n}), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def rt.u.node_word.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +w: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == Mc.M.h.word() : U32},
  +h2: {Hp.Fd(2n, m, n) == w : U32},
  +h3: {Hp.Fd(3n, m, n) == v : U32},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool},
  +hchk: {Hp.V.chk(x, m, n, 0n, Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Hp.V.word(U32.to_nat(w), v)} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      +t = Hp.V.word(U32.to_nat(w), v)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, n), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.word(U32.to_nat(w), v)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), w, h2) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(_, Hp.Fd(3n, m, n)), Some{Hp.V.word(U32.to_nat(_), Hp.Fd(3n, m, n))}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(3n, m, n), v, h3) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, Hp.V.word.ok(w, _), Some{Hp.V.word(U32.to_nat(w), _)}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.word.ok(w, v), True{}, hw) :
        {Hp.V.keep(False{}, Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def rt.u.node_word(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +w: U32, +v: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.M.h.word(), 1, w, v} : Cr.Cir.Cell},
  +hw: {Hp.V.word.ok(w, v) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.word(U32.to_nat(w), v)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.word(U32.to_nat(w), v)
  +epred = rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.word(), 1, w, v}, hc)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, rt.u.word_is_data(U32.to_nat(w), v))
  +hv = rt.u.word_vals(Hp.Cx.ds(x), U32.to_nat(w), v)
  +hq = rt.u.v_word_q_ok(U32.to_nat(w), v)
  +hl = rt.u.v_word_leaf_ok(U32.to_nat(w), x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, v)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) && Hp.V.fv.ok(m, n),
      Hp.V.st.ok(m, n),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
        Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
        Hp.V.fv.ok(m, n),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
          Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
              K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
            hq),
          hl),
        hfv),
      hst)) : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool}}
  +htm = rt.u.node_word.tm(p, x, m, n, w, v, hn0, h0, h2, h3, hw, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.word(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), t), Hp.V.rc(1n+p, m, n, 0n),
      rt.u.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), t, htm), rt.u.v_rc_leaf(p, m, n, 0n, htg0, hmk))) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def rt.u.node_nat.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == Mc.M.h.nat() : U32},
  +h2: {Hp.Fd(2n, m, n) == k : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Hp.V.nat(U32.to_nat(k))) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Hp.V.nat(U32.to_nat(k))} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      +t = Hp.V.nat(U32.to_nat(k))
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.nat(U32.to_nat(_))}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.nat(U32.to_nat(k))
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.nat(U32.to_nat(_))}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def rt.u.node_nat(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.nat(U32.to_nat(k))) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.nat(U32.to_nat(k))
  +epred = rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.nat(), 1, k, 0}, hc)
  +hd = Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{}, rt.u.nat_is_data(U32.to_nat(k)))
  +hv = rt.u.nat_vals(Hp.Cx.ds(x), U32.to_nat(k))
  +hq = rt.u.v_nat_q_ok(U32.to_nat(k))
  +hl = rt.u.v_nat_leaf_ok(U32.to_nat(k), x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n)
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) && Hp.V.fv.ok(m, n),
      Hp.V.st.ok(m, n),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
        Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
        Hp.V.fv.ok(m, n),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
          Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
              K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
            hq),
          hl),
        hfv),
      hst)) : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool}}
  +htm = rt.u.node_nat.tm(p, x, m, n, k, hn0, h0, h2, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.nat(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), t), Hp.V.rc(1n+p, m, n, 0n),
      rt.u.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), t, htm), rt.u.v_rc_leaf(p, m, n, 0n, htg0, hmk))) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)

def rt.u.rel_gt_zero(c: Cmp, +x: Nat, r: N.Rel(c, x, 0n), +hnz: {Nat.is_eq(x, 0n) == False{} : Bool}) ->
  {Cmp.is_gt(c) == True{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(0n, N.le_trans(1n, 1n+x, 0n, N.le_zero(x), r)))
    case EQ{}:
      K.bool.tf({False{} == True{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_eq(x, 0n), False{},
          Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, x, Equal.sym(Nat, x, 0n, r)), hnz))
    case GT{}:
      {==}

def rt.u.u32_gt_zero(+fv: U32, +hnz: {U32.is_zero(fv) == False{} : Bool}) -> {U32.is_gt(fv, 0) == True{} : Bool}:
  rt.u.rel_gt_zero(U32.cmp(fv, 0), U32.to_nat(fv), N.U32.rel(fv, 0), rt.u.u32_ne_to_nat(fv, 0, hnz))

def rt.u.u32_sub_zero(fv: U32) -> {U32.sub(fv, 0) == fv : U32}:
  match fv:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.adc(32n, w, N.ones(32n, 0n), True{}, True{}), w, RN.nth.adc_zero_t(32n, w))

def rt.u.u32_img_down_0(+fv: U32) -> {Mc.Img.down(fv, 0) == fv : U32}:
  K.bool.case(U32.is_eq(fv, 524287), {Mc.Img.down(fv, 0) == fv : U32},
    ht => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), True{}, ht) :
        {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      Equal.sym(U32, fv, 524287, rt.u.u32_eq_ok(fv, 524287, ht))),
    hf => (
      %Equal.sym(Bool, U32.is_eq(fv, 524287), False{}, hf) :
        {Bool.pick(U32, _, 524287, Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0)) == fv : U32}
      K.bool.case(U32.is_zero(fv), {Bool.pick(U32, U32.is_gt(fv, 0), U32.sub(fv, 0), 0) == fv : U32},
        hz => (
          +e0 = K.u32.is_zero_t(fv, hz)
          %Equal.sym(U32, fv, 0, e0) : {Bool.pick(U32, U32.is_gt(_, 0), U32.sub(_, 0), 0) == _ : U32}
          {==}),
        hnz => (
          %Equal.sym(Bool, U32.is_gt(fv, 0), True{}, rt.u.u32_gt_zero(fv, hnz)) : {Bool.pick(U32, _, U32.sub(fv, 0), 0) == fv : U32}
          rt.u.u32_sub_zero(fv)))))

def rt.u.node_tup_val.fl_fits(dflag: Bool) ->
  {U32.is_lt(Mc.T.tup(), 64) && U32.is_lt(1, 4) && U32.is_eq(U32.and(Bool.pick(U32, dflag, 768, 256), 4294959359), 0) == True{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.node_tup_val.fl_nbld(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.build()) == False{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.node_tup_val.fl_nst(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.static()) == False{} : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.node_tup_val.fl_data(dflag: Bool) -> {Hs.Hd.has(Bool.pick(U32, dflag, 768, 256), Mc.F.data()) == dflag : Bool}:
  match dflag:
    case True{}:
      {==}
    case False{}:
      {==}

def rt.u.node_tup_val(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +dflag: Bool, +fv: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnge2: N.Le(2n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.Img.header(Mc.T.tup(), 1, Bool.pick(U32, dflag, 768, 256), fv), 1, ca, cb} : Cr.Cir.Cell},
  +hfv_lt: {U32.is_lt(fv, 524288) == True{} : Bool},
  +hfv_eq: {fv == U32.max(Hp.Fv(Lg.St.cells(st2), ca), Hp.Fv(Lg.St.cells(st2), cb)) : U32},
  +hd_eq: {dflag == (El.Term.is_data(ta) && El.Term.is_data(tb)) : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), cb, 0n) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}], Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +fl = Bool.pick(U32, dflag, 768, 256)
  +hdr = Mc.Img.header(Mc.T.tup(), 1, fl, fv)
  +t : Bk.Term = Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}
  +hfits = K.bool.and_i(U32.is_lt(Mc.T.tup(), 64) && U32.is_lt(1, 4) && U32.is_eq(U32.and(fl, 4294959359), 0),
    U32.is_lt(fv, 524288), rt.u.node_tup_val.fl_fits(dflag), hfv_lt)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +h3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{hdr, 1, ca, cb}, hc)
  +etg = Equal.trans(U32, Hp.Tg(m, n), Hs.Hd.tag(hdr), Mc.T.tup(),
    Equal.cong(U32, U32, z => Hs.Hd.tag(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.tag_of(Mc.T.tup(), 1, fl, fv, hfits))
  +eqn = Equal.trans(U32, Hp.Qn(m, n), Hs.Hd.q(hdr), 1,
    Equal.cong(U32, U32, z => Hs.Hd.q(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.q_of(Mc.T.tup(), 1, fl, fv, hfits))
  +efv = Equal.trans(U32, Hp.Fv(m, n), Hs.Hd.fv(hdr), fv,
    Equal.cong(U32, U32, z => Hs.Hd.fv(z), Hp.Fd(0n, m, n), hdr, h0), Hs.hd.fv_of(Mc.T.tup(), 1, fl, fv, hfits))
  +ebld = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.build(), hfits, {==})),
    rt.u.node_tup_val.fl_nbld(dflag))
  +est = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.static(), hfits, {==})),
    rt.u.node_tup_val.fl_nst(dflag))
  +edata = Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()), dflag,
    Equal.trans(Bool, Hp.Fl(m, n, Mc.F.data()), Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m, n), hdr, h0),
      Hs.hd.has_of(Mc.T.tup(), 1, fl, fv, Mc.F.data(), hfits, {==})),
    rt.u.node_tup_val.fl_data(dflag))
  +hmk = {(%Equal.sym(Bool, Hp.Fl(m, n, Mc.F.build()), False{}, ebld) :
      {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, n)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, n), 24576), 13n))), Hs.Tbl.mask(Hp.Tg(m, n))) == 3 : U32}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Hs.Tbl.mask(_) == 3 : U32}
    {==}) : {Hp.V.mask(m, n) == 3 : U32}}
  +hfv_ok = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_),
        U32.is_zero(Hp.Fv(m, n)) || U32.is_eq(Hp.Fv(m, n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(Hp.Fv(m, n), U32.max(
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 2n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)), 0, Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(_, 3n))))))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, _), 0), Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), 0))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Mc.Img.down(Hp.Fv(m, ca), 0), Mc.Img.down(Hp.Fv(m, _), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, ca), 0), Hp.Fv(m, ca), rt.u.u32_img_down_0(Hp.Fv(m, ca))) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(_, Mc.Img.down(Hp.Fv(m, cb), 0))) == True{} : Bool}
    %Equal.sym(U32, Mc.Img.down(Hp.Fv(m, cb), 0), Hp.Fv(m, cb), rt.u.u32_img_down_0(Hp.Fv(m, cb))) :
      {U32.is_eq(Hp.Fv(m, n), U32.max(Hp.Fv(m, ca), _)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fv(m, n), fv, efv) : {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    %Equal.sym(U32, fv, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)), hfv_eq) :
      {U32.is_eq(_, U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb))) == True{} : Bool}
    rt.u.u32_eq_refl(U32.max(Hp.Fv(m, ca), Hp.Fv(m, cb)))) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hb1 = K.bool.not_f(Hp.Fl(m, n, Mc.F.build()), ebld)
  +hb2 = {(%Equal.sym(Bool, Hp.Fl(m, n, Mc.F.data()), dflag, edata) : {Hp.V.beq(_, El.Term.is_data(ta) && El.Term.is_data(tb)) == True{} : Bool}
    %Equal.sym(Bool, dflag, El.Term.is_data(ta) && El.Term.is_data(tb), hd_eq) : {Hp.V.beq(_, El.Term.is_data(ta) && El.Term.is_data(tb)) == True{} : Bool}
    rt.u.v_beq_refl(El.Term.is_data(ta) && El.Term.is_data(tb))) : {Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) == True{} : Bool}}
  +hb3 = K.bool.or_r(Bool.not(Hp.Fl(m, n, Mc.F.value())), El.Eval.vals(Hp.Cx.ds(x), ta, False{}) && El.Eval.vals(Hp.Cx.ds(x), tb, False{}),
    K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), ta, False{}), El.Eval.vals(Hp.Cx.ds(x), tb, False{}), hva, hvb))
  +hb4 = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) : {Bool.not(U32.is_eq(_, Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}; {==}) :
    {Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()) == True{} : Bool}}
  +hb5 = {(%Equal.sym(U32, Hp.Qn(m, n), 1, eqn) : {U32.is_eq(_, 1) == True{} : Bool}; {==}) : {Hp.V.q.ok(Hp.Qn(m, n), t) == True{} : Bool}}
  +hb8 = K.bool.or_l(Bool.not(Hp.Fl(m, n, Mc.F.static())),
    Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(Hp.Tg(m, n))) || Bool.not(U32.is_zero(Hp.Fv(m, n)))),
    K.bool.not_f(Hp.Fl(m, n, Mc.F.static()), est))
  +hchk = K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
    (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
    Hp.V.q.ok(Hp.Qn(m, n), t) && True{} && Hp.V.fv.ok(m, n), Hp.V.st.ok(m, n),
    K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
      (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
      (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) &&
      Hp.V.q.ok(Hp.Qn(m, n), t) && True{}, Hp.V.fv.ok(m, n),
      K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
        (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
        (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())) && Hp.V.q.ok(Hp.Qn(m, n), t), True{},
        K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
          (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
          (Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value())), Hp.V.q.ok(Hp.Qn(m, n), t),
          K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)) &&
            (Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})),
            Bool.not(U32.is_eq(Hp.Tg(m, n), Mc.T.con())) || Hp.Fl(m, n, Mc.F.value()),
            K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)),
              Bool.not(Hp.Fl(m, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}),
              K.bool.and_i(Bool.not(Hp.Fl(m, n, Mc.F.build())), Hp.V.beq(Hp.Fl(m, n, Mc.F.data()), El.Term.is_data(t)), hb1, hb2), hb3),
            hb4),
          hb5),
        {==}),
      hfv_ok),
    hb8)
  +f2 = Nat.sub(U32.to_nat(Lg.St.next(st2)), 2n)
  +ep1 = rt.u.nat_pred_succ(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n),
    N.le_rw_l(Nat.sub(2n, 1n), 1n, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), {==},
      rt.u.nat_sub_le_mono_l(2n, U32.to_nat(Lg.St.next(st2)), 1n, hnge2)))
  +ef1 = Equal.trans(Nat, 1n+f2, 1n+Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n), Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n),
    Equal.cong(Nat, Nat, z => 1n+z, f2, Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n),
      Equal.sym(Nat, Nat.sub(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), 1n), f2, rt.u.nat_sub_sub(U32.to_nat(Lg.St.next(st2)), 1n, 1n))),
    ep1)
  +e2p = Equal.trans(Nat, 2n+f2, 1n+Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), U32.to_nat(Lg.St.next(st2)),
    Equal.cong(Nat, Nat, z => 1n+z, 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1),
    rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), N.weaken(1n, U32.to_nat(Lg.St.next(st2)), hnge2)))
  +ha_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, ca, 0n), Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, m, ca, 0n), Some{ta},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, ca, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), ha_tm)
  +hb_tm2 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, cb, 0n), Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, m, cb, 0n), Some{tb},
    Equal.cong(Nat, Maybe<&2, Bk.Term>, z => Hp.V.tm(z, x, m, cb, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), hb_tm)
  +ha_rc2 = Equal.trans(Bool, Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), m, ca, 0n), True{},
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m, ca, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), ha_rc)
  +hb_rc2 = Equal.trans(Bool, Hp.V.rc(1n+f2, m, cb, 0n), Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), m, cb, 0n), True{},
    Equal.cong(Nat, Bool, z => Hp.V.rc(z, m, cb, 0n), 1n+f2, Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), ef1), hb_rc)
  +htm = {(%Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
        e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
        tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Qn(m, n), 1, eqn) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Hp.V.quan(_), a, b}, Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+f2, x, m, _, 0n), Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Hp.V.tm(1n+f2, x, m, ca, 0n), Hp.V.tm(1n+f2, x, m, _, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, ca, 0n), Some{ta}, ha_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, _, Hp.V.tm(1n+f2, x, m, cb, 0n)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(1n+f2, x, m, cb, 0n), Some{tb}, hb_tm2) :
      {Hp.V.keep(False{}, Hp.V.mk2(a => b => Bk.Term.Tup{Bk.Quan.Q1{}, a, b}, Some{ta}, _), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
    %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
    {==}) : {Hp.V.tm(2n+f2, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}}
  +hrc = {(%Equal.sym(U32, Hp.Tg(m, n), Mc.T.tup(), etg) :
      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, n)), 0n),
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
        Hp.V.rc.kid(U32.and(Hp.V.mask(m, n), 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), Nat.add(0n, Hs.Tbl.bind(_, 3n))))) == True{} : Bool}
    %Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(1n+f2, m, Hp.Fd(2n, m, n), 0n)) &&
       Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n)) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) :
      {Hp.V.rc(1n+f2, m, _, 0n) && Hp.V.rc(1n+f2, m, Hp.Fd(3n, m, n), 0n) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) :
      {Hp.V.rc(1n+f2, m, ca, 0n) && Hp.V.rc(1n+f2, m, _, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.rc(1n+f2, m, ca, 0n), Hp.V.rc(1n+f2, m, cb, 0n), ha_rc2, hb_rc2)) : {Hp.V.rc(2n+f2, m, n, 0n) == True{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 3, hmk) :
      {R.Cells.is_eq([ca, cb], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(2n, m, n), ca, h2) : {U32.is_eq(ca, _) && (U32.is_eq(cb, Hp.Fd(3n, m, n)) && True{}) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(3n, m, n), cb, h3) : {U32.is_eq(ca, ca) && (U32.is_eq(cb, _) && True{}) == True{} : Bool}
    K.bool.and_i(U32.is_eq(ca, ca), U32.is_eq(cb, cb) && True{}, rt.u.u32_eq_refl(ca), K.bool.and_i(U32.is_eq(cb, cb), True{}, rt.u.u32_eq_refl(cb), {==}))) :
    {R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%e2p : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(2n+f2, x, m, n, 0n), t), Hp.V.rc(2n+f2, m, n, 0n),
      rt.u.v_is_of(Hp.V.tm(2n+f2, x, m, n, 0n), t, htm), hrc)) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([ca, cb], Hp.Ptrs(m, n)), hheld, hptrs)

def rt.u.node_tup_data(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +ca: U32, +cb: U32, +ta: Bk.Term, +tb: Bk.Term,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnge2: N.Le(2n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{842, 1, ca, cb} : Cr.Cir.Cell},
  +hfva: {Hp.Fv(Lg.St.cells(st2), ca) == 0 : U32},
  +hfvb: {Hp.Fv(Lg.St.cells(st2), cb) == 0 : U32},
  +hda: {El.Term.is_data(ta) == True{} : Bool},
  +hdb: {El.Term.is_data(tb) == True{} : Bool},
  +hva: {El.Eval.vals(Hp.Cx.ds(x), ta, False{}) == True{} : Bool},
  +hvb: {El.Eval.vals(Hp.Cx.ds(x), tb, False{}) == True{} : Bool},
  +ha_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), ca, 0n) == Some{ta} : Maybe<&2, Bk.Term>},
  +hb_tm: {Hp.V.tm(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), x, Lg.St.cells(st2), cb, 0n) == Some{tb} : Maybe<&2, Bk.Term>},
  +ha_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), ca, 0n) == True{} : Bool},
  +hb_rc: {Hp.V.rc(Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n), Lg.St.cells(st2), cb, 0n) == True{} : Bool}) ->
  {R.Node.ok(x, st2, n, [Hp.Rt{ca, 0n, ta}, Hp.Rt{cb, 0n, tb}], Bk.Term.Tup{Bk.Quan.Q1{}, ta, tb}) == True{} : Bool}:
  +hfv_eq = {(%Equal.sym(U32, Hp.Fv(Lg.St.cells(st2), ca), 0, hfva) : {0 == U32.max(_, Hp.Fv(Lg.St.cells(st2), cb)) : U32}
    %Equal.sym(U32, Hp.Fv(Lg.St.cells(st2), cb), 0, hfvb) : {0 == U32.max(0, _) : U32}
    {==}) : {0 == U32.max(Hp.Fv(Lg.St.cells(st2), ca), Hp.Fv(Lg.St.cells(st2), cb)) : U32}}
  +hd_eq = Equal.sym(Bool, El.Term.is_data(ta) && El.Term.is_data(tb), True{}, K.bool.and_i(El.Term.is_data(ta), El.Term.is_data(tb), hda, hdb))
  rt.u.node_tup_val(x, st2, n, ca, cb, ta, tb, True{}, 0, hn0, hnge2, hc, {==}, hfv_eq, hd_eq, hva, hvb, ha_tm, hb_tm, ha_rc, hb_rc)

def rt.tp.node_u32.tm(+p: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +h0: {Hp.Fd(0n, m, n) == Mc.M.h.u32() : U32},
  +h2: {Hp.Fd(2n, m, n) == k : U32},
  +hchk: {Hp.V.chk(x, m, n, 0n, Hp.V.u32(k)) == True{} : Bool}) ->
  {Hp.V.tm(1n+p, x, m, n, 0n) == Some{Hp.V.u32(k)} : Maybe<&2, Bk.Term>}:
  match p:
    case 0n:
      +t = Hp.V.u32(k)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)), e => None{}, e => None{}, tg => d1 => d2 => k => None{}), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.u32(_)}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}
    case 1n+f2:
      +t = Hp.V.u32(k)
      %Equal.sym(Bool, U32.is_zero(n), False{}, hn0) :
        {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m, n)), x, m, n, 0n, Hp.V.quan(Hp.Qn(m, n)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
        {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(U32.and(_, 63)), x, m, n, 0n, Hp.V.quan(U32.and(U32.shrn(_, 6n), 3)),
          e => Hp.V.tm(1n+f2, x, m, Hp.Fd(2n, m, n), e), e => Hp.V.tm(1n+f2, x, m, Hp.Fd(3n, m, n), e),
          tg => d1 => d2 => k => Hp.V.aux(m, Hp.Fd(3n, m, n), tg, Hp.V.tm(f2, x, m, Hp.Fd(2n, m, Hp.Fd(3n, m, n)), d1), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, Hp.Fd(3n, m, n)), d2), k)), x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(U32, Hp.Fd(2n, m, n), k, h2) :
        {Hp.V.keep(False{}, Some{Hp.V.u32(_)}, x, m, n, 0n) == Some{t} : Maybe<&2, Bk.Term>}
      %Equal.sym(Bool, Hp.V.chk(x, m, n, 0n, t), True{}, hchk) :
        {Bool.pick(Maybe<&2, Bk.Term>, _, Some{t}, None{}) == Some{t} : Maybe<&2, Bk.Term>}
      {==}

def rt.tp.node_u32(+x: Hp.Cx, +st2: Cr.Cir.State, +n: U32, +k: U32,
  +hn0: {U32.is_zero(n) == False{} : Bool},
  +hnpos: N.Le(1n, U32.to_nat(Lg.St.next(st2))),
  +hc: {Cr.Cir.Cells.get(Lg.St.cells(st2), n) == Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0} : Cr.Cir.Cell}) ->
  {R.Node.ok(x, st2, n, [], Hp.V.u32(k)) == True{} : Bool}:
  +m = Lg.St.cells(st2)
  +t = Hp.V.u32(k)
  +epred = rt.u.nat_pred_succ(U32.to_nat(Lg.St.next(st2)), hnpos)
  +p = Nat.sub(U32.to_nat(Lg.St.next(st2)), 1n)
  +h0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}, hc)
  +h2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m, n), Cr.Cir.Cell{Mc.M.h.u32(), 1, k, 0}, hc)
  +hd : {Hp.V.beq(True{}, El.Term.is_data(t)) == True{} : Bool} =
    Equal.cong(Bool, Bool, z => Hp.V.beq(True{}, z), El.Term.is_data(t), True{},
      K.bool.and_i(El.Term.is_data(Hp.V.word(32n, k)), True{}, rt.u.word_is_data(32n, k), {==}))
  +hv : {El.Eval.vals(Hp.Cx.ds(x), t, False{}) == True{} : Bool} =
    K.bool.and_i(El.Eval.vals(Hp.Cx.ds(x), Hp.V.word(32n, k), False{}), True{}, rt.u.word_vals(Hp.Cx.ds(x), 32n, k), {==})
  +hq : {Hp.V.q.ok(1, t) == True{} : Bool} = {==}
  +hl : {Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) == True{} : Bool} = {==}
  +hfv = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
      {Bool.pick(Bool, U32.is_zero(U32.and(_, 63)),
        U32.is_zero(U32.shrn(_, 13n)) || U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.var(Hp.Fd(2n, m, n))),
        U32.is_eq(U32.shrn(_, 13n), Hp.V.fv.kids(m, n))) == True{} : Bool}
    %Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
      {U32.is_eq(0, U32.max(
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 1)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(2n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 2n)))),
        Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(U32.and(_, 63)), 2)), 0,
          Mc.Img.down(Hp.Fv(m, Hp.Fd(3n, m, n)), U32.from_nat(Hs.Tbl.bind(U32.and(_, 63), 3n)))))) == True{} : Bool}
    {==}) : {Hp.V.fv.ok(m, n) == True{} : Bool}}
  +hst = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.static()), 0)) ||
        (Hp.V.all.static(Hp.Ptrs(m, n), m) && (Bool.not(U32.is_zero(U32.and(_, 63))) || Bool.not(U32.is_zero(U32.shrn(_, 13n))))) == True{} : Bool};
    {==}) : {Hp.V.st.ok(m, n) == True{} : Bool}}
  +hchk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
      {Bool.not(U32.is_ne(U32.and(_, Mc.F.build()), 0)) && Hp.V.beq(U32.is_ne(U32.and(_, Mc.F.data()), 0), El.Term.is_data(t)) &&
       (Bool.not(U32.is_ne(U32.and(_, Mc.F.value()), 0)) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) &&
       (Bool.not(U32.is_eq(U32.and(_, 63), Mc.T.con())) || U32.is_ne(U32.and(_, Mc.F.value()), 0)) &&
       Hp.V.q.ok(U32.and(U32.shrn(_, 6n), 3), t) &&
       Hp.V.leaf.ok(x, U32.is_zero(U32.shrn(_, 13n)), Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) &&
       Hp.V.fv.ok(m, n) && Hp.V.st.ok(m, n) == True{} : Bool}
    K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
      Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t) && Hp.V.fv.ok(m, n),
      Hp.V.st.ok(m, n),
      K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} &&
        Hp.V.q.ok(1, t) && Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
        Hp.V.fv.ok(m, n),
        K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{} && Hp.V.q.ok(1, t),
          Hp.V.leaf.ok(x, True{}, Hp.Fd(2n, m, n), Hp.Fd(3n, m, n), 0n, t),
          K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}) && True{}, Hp.V.q.ok(1, t),
            K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)) && El.Eval.vals(Hp.Cx.ds(x), t, False{}), True{},
              K.bool.and_i(Hp.V.beq(True{}, El.Term.is_data(t)), El.Eval.vals(Hp.Cx.ds(x), t, False{}), hd, hv), {==}),
            hq),
          hl),
        hfv),
      hst)) : {Hp.V.chk(x, m, n, 0n, t) == True{} : Bool}}
  +htm = rt.tp.node_u32.tm(p, x, m, n, k, hn0, h0, h2, hchk)
  +hmk = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) :
      {Bool.pick(U32, U32.is_ne(U32.and(_, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(_, 63)), U32.not(U32.shrn(U32.and(_, 24576), 13n))),
        Hs.Tbl.mask(U32.and(_, 63))) == 0 : U32}; {==}) : {Hp.V.mask(m, n) == 0 : U32}}
  +htg0 = {(%Equal.sym(U32, Hp.Fd(0n, m, n), Mc.M.h.u32(), h0) : {U32.is_zero(U32.and(_, 63)) == False{} : Bool}; {==}) :
    {U32.is_zero(Hp.Tg(m, n)) == False{} : Bool}}
  +hptrs = {(%Equal.sym(U32, Hp.V.mask(m, n), 0, hmk) :
      {R.Cells.is_eq([], Hp.V.opt(U32.and(_, 1), Hp.Fd(2n, m, n), Hp.V.opt(U32.and(_, 2), Hp.Fd(3n, m, n), []))) == True{} : Bool};
    {==}) : {R.Cells.is_eq([], Hp.Ptrs(m, n)) == True{} : Bool}}
  +hheld = {(%epred : {Hp.V.is(Hp.V.tm(_, x, m, n, 0n), t) && Hp.V.rc(_, m, n, 0n) == True{} : Bool}
    K.bool.and_i(Hp.V.is(Hp.V.tm(1n+p, x, m, n, 0n), t), Hp.V.rc(1n+p, m, n, 0n),
      rt.u.v_is_of(Hp.V.tm(1n+p, x, m, n, 0n), t, htm), rt.u.v_rc_leaf(p, m, n, 0n, htg0, hmk))) : {Hp.V.held.at(x, st2, n, 0n, t) == True{} : Bool}}
  K.bool.and_i(Hp.V.held.at(x, st2, n, 0n, t), R.Cells.is_eq([], Hp.Ptrs(m, n)), hheld, hptrs)


def rt.tp.wnil_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +h_at: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool}) ->
  {Hp.H(x, st, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +c = Mc.I.wnil()
  +nim = U32.to_nat(Hp.Cx.im(x))
  +t = {Pg.Program.word(0n, WNil{}) : Bk.Term}
  +h1 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), h_at)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), h1)
  +etm : {Hp.V.tm(nim, x, m, c, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}}} : Maybe<&2, Bk.Term>} =
    rt.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis)
  +hneq : {Sd.Name.is_eq(Pg.Program.name.wnil(), Pg.Program.name.con()) == False{} : Bool} = {==}
  +hfv = rt.tp.fv0_const(nim, x, m, c, Pg.Program.name.wnil(), Pg.Program.name.unit(), etm, hneq)
  rt.u.img_at_root(x, st, L, rs, fs, chs, c, t, hs, h_at, hfv)

def rt.tp.zero_root(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hs: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool},
  +h_at: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(st), Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool}) ->
  {Hp.H(x, st, L, Con{Hp.Rt{Mc.I.zero(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool}:
  +m = Lg.St.cells(st)
  +c = Mc.I.zero()
  +nim = U32.to_nat(Hp.Cx.im(x))
  +t = {Hp.V.nat(0n) : Bk.Term}
  +h1 = K.bool.and_l(Hp.Fl(m, c, Mc.F.static()) && Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t),
    Hp.ImgOK.within(Hp.V.cells(nim, m, c), x), h_at)
  +hvis = K.bool.and_r(Hp.Fl(m, c, Mc.F.static()), Hp.V.is(Hp.V.tm(nim, x, m, c, 0n), t), h1)
  +etm : {Hp.V.tm(nim, x, m, c, 0n) == Some{Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, Bk.Term.Lab{Pg.Program.name.unit()}}} : Maybe<&2, Bk.Term>} =
    rt.v_is_some(Hp.V.tm(nim, x, m, c, 0n), t, hvis)
  +hneq : {Sd.Name.is_eq(Mc.Img.name.zero(), Pg.Program.name.con()) == False{} : Bool} = {==}
  +hfv = rt.tp.fv0_const(nim, x, m, c, Mc.Img.name.zero(), Pg.Program.name.unit(), etm, hneq)
  rt.u.img_at_root(x, st, L, rs, fs, chs, c, t, hs, h_at, hfv)


# Mv.mv.ret.tupa: small helpers for w1

def rt.tp.term_lab_elim(t: Bk.Term, +h: {U32.is_eq(Hp.V.tag(t), Mc.T.lab()) == True{} : Bool}, -G: Type,
  cont: @+k: List<&2, Word(8n)> -> @+e: {t == Bk.Term.Lab{k} : Bk.Term} -> G) -> G:
  match t:
    case Bk.Term.Var{_}: K.bool.ff(G, h)
    case Bk.Term.Ref{_}: K.bool.ff(G, h)
    case Bk.Term.Ann{_, _}: K.bool.ff(G, h)
    case Bk.Term.Let{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Typ{_}: K.bool.ff(G, h)
    case Bk.Term.Min{_, _}: K.bool.ff(G, h)
    case Bk.Term.All{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Lam{_, _}: K.bool.ff(G, h)
    case Bk.Term.App{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Sig{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Tup{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Prj{_}: K.bool.ff(G, h)
    case Bk.Term.Enu{_}: K.bool.ff(G, h)
    case Bk.Term.Lab{+k}: cont(k, {==})
    case Bk.Term.Mat{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Efq{}: K.bool.ff(G, h)
    case Bk.Term.Eql{_, _, _}: K.bool.ff(G, h)
    case Bk.Term.Rfl{}: K.bool.ff(G, h)
    case Bk.Term.Rwt{_, _, _}: K.bool.ff(G, h)

def rt.tp.out_st(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  RO.Out.St(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st), st):
  +hfix = rt.h.fix(x, st, L, rs, fs, chs, hH)
  +enr = rt.u.fix_nregs(x, st, hfix)
  ({==}, ({==}, ({==}, ({==}, (enr, rt.u.fix_cap(x, st, hfix))))))

def rt.tp.out_ok(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rtail: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +c: U32, +t: Bk.Term,
  +hH: {Hp.H(x, st, L, Con{Hp.Rt{c, 0n, t}, rtail}, fs, chs) == True{} : Bool}) ->
  RO.Out.OkCell(x, Lg.St.cells(st), Lg.St.next(st), Lg.St.first(st), Lg.St.image(st),
    U32.to_nat(Lg.St.next(st)), c, t):
  +m = Lg.St.cells(st)
  +nx = Lg.St.next(st)
  +fi = Lg.St.first(st)
  +im = Lg.St.image(st)
  +hfix = rt.h.fix(x, st, L, Con{Hp.Rt{c, 0n, t}, rtail}, fs, chs, hH)
  +hroom = rt.h.room(x, st, L, Con{Hp.Rt{c, 0n, t}, rtail}, fs, chs, hH)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hheld = rt.sp.p_elim({Hp.V.held.at(x, st, c, 0n, t) == True{} : Bool},
    {Hp.V.all.in(Hp.V.cells(U32.to_nat(nx), m, c), x, st, L) == True{} : Bool},
    RO.Out.OkCell(x, m, nx, fi, im, U32.to_nat(nx), c, t), rt.sp.h_rts_head_in(x, st, L, c, t, rtail, fs, chs, hH),
    +hh => +hin => (
      +his = K.bool.and_l(Hp.V.is(Hp.V.at(x, st, c, 0n), t), Hp.V.rc(U32.to_nat(nx), m, c, 0n), hh)
      +htm = rt.v_is_some(Hp.V.at(x, st, c, 0n), t, his)
      +hown = RO.out.part_all_own(x, st, L, Hp.V.free(st), hpart)
      +hac = RO.out.all_in_to_all_cell(Hp.V.cells(U32.to_nat(nx), m, c), x, st, L, hown,
        rt.u.fix_im_eq(x, st, hfix), rt.u.fix_fi_eq(x, st, hfix), hin)
      (htm, hac)))
  hheld

# One dec step inside a sequence: dec(r) then rest
def rt.tp.dec_step(+extra: List<&2, Cr.Cir.Func>,
  +x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>, +r: Nat, +c: U32, +d: Nat, +t: Bk.Term,
  +b: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type, +rest: Cr.Cir.Stmt,
  +hH: {Hp.H(x, s, L, Con{Hp.Rt{c, d, t}, rs}, fs, chs) == True{} : Bool},
  +hr: {Lg.Reg(s, r) == Some{c} : Maybe<&2, U32>},
  cont: @+s2: Cr.Cir.State -> @+L2: List<&2, U32> ->
    @+hH2: {Hp.H(x, s2, L2, rs, fs, chs) == True{} : Bool} ->
    @+hkept: {R.Kept(s, s2, L2, []) == True{} : Bool} ->
    @+hshrunk: {R.Shrunk(L2, L) == True{} : Bool} ->
    @+hnx: {U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) == True{} : Bool} ->
    @+hstat: {Nat.is_le(R.Stat(s2), R.Stat(s)) == True{} : Bool} ->
    @+hag: {I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), rest, s2, b, Q, H)) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.seq{Mc.M.dec(r), rest}, s, b, Q, H):
  +funcs = R.Funcs(extra)
  dd = R.dec.spec(extra, x, s, L, rs, fs, chs, r, c, d, t, hH, hr)
  -Q2 = {s2 => &L2:List<&2, U32> -> {Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
    U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) && Nat.is_le(R.Stat(s2), R.Stat(s)) &&
    I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(funcs, Mc.M.dec(r), rest, s, 0n, b, Q2, Q, H, rt.nat.le_0(b), dd,
    s2 => q => rt.ex_elim(List<&2, U32>,
      L2 => {Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) && Nat.is_le(R.Stat(s2), R.Stat(s)) &&
        I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)) == True{} : Bool},
      Lg.Tot.with(funcs, rest, s2, b, Q, H), q, L2 => p0 => (
      +p = {p0 : {Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) && Nat.is_le(R.Stat(s2), R.Stat(s)) &&
        I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)) == True{} : Bool}}
      +p5 = K.bool.and_l(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) && Nat.is_le(R.Stat(s2), R.Stat(s)), I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)), p)
      +p4 = K.bool.and_l(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)), Nat.is_le(R.Stat(s2), R.Stat(s)), p5)
      +p3 = K.bool.and_l(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L),
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []), R.Shrunk(L2, L), p3)
      +hH2 = K.bool.and_l(Hp.H(x, s2, L2, rs, fs, chs), R.Kept(s, s2, L2, []), p2)
      +hkept = K.bool.and_r(Hp.H(x, s2, L2, rs, fs, chs), R.Kept(s, s2, L2, []), p2)
      +hshrunk = K.bool.and_r(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []), R.Shrunk(L2, L), p3)
      +hnx_b = K.bool.and_r(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L), U32.is_eq(Lg.St.next(s2), Lg.St.next(s)), p4)
      +hstat_b = K.bool.and_r(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)), Nat.is_le(R.Stat(s2), R.Stat(s)), p5)
      +hag = K.bool.and_r(Hp.H(x, s2, L2, rs, fs, chs) && R.Kept(s, s2, L2, []) && R.Shrunk(L2, L) &&
        U32.is_eq(Lg.St.next(s2), Lg.St.next(s)) && Nat.is_le(R.Stat(s2), R.Stat(s)), I.ImgOK.agree(x, Lg.St.cells(s), Lg.St.cells(s2)), p)
      cont(s2, L2, hH2, hkept, hshrunk, hnx_b, hstat_b, hag))))


def rt.tp.bool_false_of_z(b: Bool, +h: {U32.is_zero(Bool.to_u32(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: K.bool.ff({True{} == False{} : Bool}, h)
    case False{}: {==}

def rt.tp.is_lab_eq_true(t: Bk.Term, +name: List<&2, Word(8n)>,
  +h: {RO.out.is_lab_eq(t, name) == True{} : Bool}) -> {t == Bk.Term.Lab{name} : Bk.Term}:
  match t:
    case Bk.Term.Var{_}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Ref{_}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Ann{_, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Let{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Typ{_}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Min{_, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.All{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Lam{_, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.App{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Sig{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Tup{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Prj{_}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Enu{_}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Lab{+k}:
      Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, k, name, RO.out.name_eq_ok(k, name, h))
    case Bk.Term.Mat{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Efq{}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Eql{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Rfl{}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)
    case Bk.Term.Rwt{_, _, _}: K.bool.ff({t == Bk.Term.Lab{name} : Bk.Term}, h)

# a cell of tag Lab whose field 2 is idx, with image name idx = name, reads as Lab{name}
def rt.tp.a_lab_of_field(+g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +ca: U32, +a: Bk.Term,
  +htm: {Hp.V.tm(g, x, m, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +htag: {U32.is_eq(Hp.Tg(m, ca), Mc.T.lab()) == True{} : Bool},
  +idx: U32, +name: List<&2, Word(8n)>, +hk: RO.Out.KLab.ok(Hp.Cx.ks(x), idx, name),
  +ef2: {Hp.Fd(2n, m, ca) == idx : U32},
  -G: Type, cont: @+e: {a == Bk.Term.Lab{name} : Bk.Term} -> G) -> G:
  (hnm2, hid2) = hk
  +etg = rt.u.u32_eq_ok(Hp.Tg(m, ca), Mc.T.lab(), htag)
  +etago = Hp.view.tag(g, x, m, ca, 0n, a, htm)
  +etag : {13 == Hp.V.tag(a) : U32} =
    Equal.trans(U32, 13, Hp.V.tag.of(13), Hp.V.tag(a), {==},
      Equal.trans(U32, Hp.V.tag.of(13), Hp.V.tag.of(Hp.Tg(m, ca)), Hp.V.tag(a),
        Equal.cong(U32, U32, z => Hp.V.tag.of(z), 13, Hp.Tg(m, ca), Equal.sym(U32, Hp.Tg(m, ca), 13, etg)), etago))
  +htag_a : {U32.is_eq(Hp.V.tag(a), Mc.T.lab()) == True{} : Bool} =
    Equal.trans(Bool, U32.is_eq(Hp.V.tag(a), Mc.T.lab()), U32.is_eq(Mc.T.lab(), Mc.T.lab()), True{},
      Equal.cong(U32, Bool, z => U32.is_eq(z, Mc.T.lab()), Hp.V.tag(a), Mc.T.lab(), Equal.sym(U32, Mc.T.lab(), Hp.V.tag(a), etag)), {==})
  rt.tp.term_lab_elim(a, htag_a, G, k => ek => (
    +etm_lab : {Hp.V.tm(g, x, m, ca, 0n) == Some{Bk.Term.Lab{k}} : Maybe<&2, Bk.Term>} =
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m, ca, 0n), Some{a}, Some{Bk.Term.Lab{k}},
        htm, Equal.cong(Bk.Term, Maybe<&2, Bk.Term>, z => Some{z}, a, Bk.Term.Lab{k}, ek))
    vp = rt.u.v_lab_name(g, x, m, ca, k, etm_lab)
    rt.sp.p_elim({Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, ca)) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
      {Hp.Fd(2n, m, ca) == Mc.Img.id(Hp.Cx.ks(x), k, 0) : U32},
      G, vp, +enm => +eid => (
      +enm_i : {Hp.V.name(Hp.Cx.ks(x), idx) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} =
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), idx), Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, ca)), Some{k},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, ca)), Hp.V.name(Hp.Cx.ks(x), idx),
            Equal.cong(U32, Maybe<&2, List<&2, Word(8n)>>, z => Hp.V.name(Hp.Cx.ks(x), z), Hp.Fd(2n, m, ca), idx, ef2)),
          enm)
      +esk : {Some{k} == Some{name} : Maybe<&2, List<&2, Word(8n)>>} =
        Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Some{k}, Hp.V.name(Hp.Cx.ks(x), idx), Some{name},
          Equal.sym(Maybe<&2, List<&2, Word(8n)>>, Hp.V.name(Hp.Cx.ks(x), idx), Some{k}, enm_i), hnm2)
      +ekk = rt.sp.some_inj(List<&2, Word(8n)>, k, name, esk)
      +ea : {Bk.Term.Lab{k} == Bk.Term.Lab{name} : Bk.Term} =
        Equal.cong(List<&2, Word(8n)>, Bk.Term, z => Bk.Term.Lab{z}, k, name, ekk)
      cont(Equal.trans(Bk.Term, a, Bk.Term.Lab{k}, Bk.Term.Lab{name}, ek, ea))))))


def rt.tp.img_fixed_get(+x: Hp.Cx, +m: Cr.Cir.Cells, +hi: {Hp.ImgOK(x, m) == True{} : Bool}, -G: Type,
  cont: @+h307: {U32.is_le(307, Hp.Cx.im(x)) == True{} : Bool} ->
    @+h_unit_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.unit(), Pg.Program.name.unit()) == True{} : Bool} ->
    @+h_wnil_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.wnil(), Pg.Program.name.wnil()) == True{} : Bool} ->
    @+h_zero_l: {Hp.ImgOK.lab(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.N.zero(), Mc.Img.name.zero()) == True{} : Bool} ->
    @+h_wnil_a: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.wnil(), Pg.Program.word(0n, WNil{})) == True{} : Bool} ->
    @+h_zero_a: {Hp.ImgOK.at(U32.to_nat(Hp.Cx.im(x)), x, m, Mc.I.zero(), Hp.V.nat(0n)) == True{} : Bool} -> G) -> G:
  rt.tp.img_fixed(x, m, hi, G,
    h307 => h_unit_l => h_con_l => h_wnil_l => h_wcon_l => h_true_l => h_false_l => h_u32_l => h_zero_l => h_succ_l => h_wnil_a => h_zero_a =>
      cont(h307, h_unit_l, h_wnil_l, h_zero_l, h_wnil_a, h_zero_a))

def rt.tp.kunit_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, s, L, rs, fs, chs) == True{} : Bool}) ->
  RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.unit(), Pg.Program.name.unit()):
  +hfix = rt.h.fix(x, s, L, rs, fs, chs, hH)
  +hi = rt.u.fix_imgok(x, s, hfix)
  rt.tp.img_fixed_get(x, Lg.St.cells(s), hi, RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.unit(), Pg.Program.name.unit()),
    h307 => h_unit_l => _ => _ => _ => _ =>
      RO.out.klab_of(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.unit(), Pg.Program.name.unit(), h_unit_l))

def rt.tp.kwnil_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, s, L, rs, fs, chs) == True{} : Bool}) ->
  RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.wnil(), Pg.Program.name.wnil()):
  +hfix = rt.h.fix(x, s, L, rs, fs, chs, hH)
  +hi = rt.u.fix_imgok(x, s, hfix)
  rt.tp.img_fixed_get(x, Lg.St.cells(s), hi, RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.wnil(), Pg.Program.name.wnil()),
    h307 => _ => h_wnil_l => _ => _ => _ =>
      RO.out.klab_of(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.wnil(), Pg.Program.name.wnil(), h_wnil_l))

def rt.tp.kzero_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, s, L, rs, fs, chs) == True{} : Bool}) ->
  RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.zero(), Mc.Img.name.zero()):
  +hfix = rt.h.fix(x, s, L, rs, fs, chs, hH)
  +hi = rt.u.fix_imgok(x, s, hfix)
  rt.tp.img_fixed_get(x, Lg.St.cells(s), hi, RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.zero(), Mc.Img.name.zero()),
    h307 => _ => _ => h_zero_l => _ => _ =>
      RO.out.klab_of(U32.to_nat(Hp.Cx.im(x)), x, Lg.St.cells(s), Mc.N.zero(), Mc.Img.name.zero(), h_zero_l))

def rt.tp.wnil_root_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, s, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, s, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool}:
  +hfix = rt.h.fix(x, s, L, rs, fs, chs, hH)
  +hi = rt.u.fix_imgok(x, s, hfix)
  rt.tp.img_fixed_get(x, Lg.St.cells(s), hi,
    {Hp.H(x, s, L, Con{Hp.Rt{Mc.I.wnil(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool},
    h307 => _ => _ => _ => h_wnil_a => _ =>
      rt.tp.wnil_root(x, s, L, rs, fs, chs, hH, h_wnil_a))

def rt.tp.zero_root_at(+x: Hp.Cx, +s: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>,
  +fs: List<&2, A.AF>, +chs: List<&2, Hp.Ch>,
  +hH: {Hp.H(x, s, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, s, L, Con{Hp.Rt{Mc.I.zero(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool}:
  +hfix = rt.h.fix(x, s, L, rs, fs, chs, hH)
  +hi = rt.u.fix_imgok(x, s, hfix)
  rt.tp.img_fixed_get(x, Lg.St.cells(s), hi,
    {Hp.H(x, s, L, Con{Hp.Rt{Mc.I.zero(), 0n, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, Bk.Term.Lab{Pg.Program.name.unit()}}}, rs}, fs, chs) == True{} : Bool},
    h307 => _ => _ => _ => _ => h_zero_a =>
      rt.tp.zero_root(x, s, L, rs, fs, chs, hH, h_zero_a))

def rt.tp.armQ(+funcs: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>) -> Cr.Cir.State -> Type:
  z => Lg.Tot.with(funcs, Mc.M.do([rt.tp.w2()]), z,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}))

def rt.tp.arm_const_go(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool},
  +htag_x: {U32.is_eq(Hp.Tg(Lg.St.cells(s), ca), Mc.T.lab()) == True{} : Bool},
  +hqt: {U32.is_eq(Mc.Img.quan(q), 1) == True{} : Bool},
  +idx: U32, +c_const: U32, +name_const: List<&2, Word(8n)>, +t_const: Bk.Term,
  +ht_const: {t_const == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term},
  +ef2: {Hp.Fd(2n, Lg.St.cells(s), ca) == idx : U32},
  +h_kconst: RO.Out.KLab.ok(Hp.Cx.ks(x), idx, name_const),
  +h_kunit: RO.Out.KLab.ok(Hp.Cx.ks(x), Mc.N.unit(), Pg.Program.name.unit()),
  rootf: @+s2: Cr.Cir.State -> @+L2: List<&2, U32> ->
    @+hH2: {Hp.H(x, s2, L2, [], fs, []) == True{} : Bool} ->
    {Hp.H(x, s2, L2, Con{Hp.Rt{c_const, 0n, t_const}, []}, fs, []) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
    Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.c(c_const)),
    Mc.M.set(Mc.R.t4(), Mc.M.c(1))])), s, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +m = Lg.St.cells(s)
  +nx = Lg.St.next(s)
  +fi = Lg.St.first(s)
  +im = Lg.St.image(s)
  +rtail = {Hp.Rt{foc, 0n, v} : Hp.Rt}
  -Q1 = rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs)
  rt.tp.pre_elim(x, st, ca, foc, a, v, q, fs, s, L, hp,
    Lg.Tot.with(funcs, Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.c(c_const)),
      Mc.M.set(Mc.R.t4(), Mc.M.c(1))])), s, bud, Q1, Lg.No),
    +hH => +hrx => +hrfoc => +hrq => +hrmod => +hrt4 => +hnx0 => +hfi0 => +hstat0 => +hl0 => (
    +hks = rt.tp.out_st(x, s, L, [Hp.Rt{ca, 0n, a}, rtail], fs, [], hH)
    +ho_ca = rt.tp.out_ok(x, s, L, Con{rtail, []}, fs, [], ca, a, hH)
    +htm_ca = RO.out.ok_tm(x, m, nx, fi, im, U32.to_nat(nx), ca, a, ho_ca)
    +hksw = Hp.h.rts_swap(x, s, L, [], Hp.Rt{ca, 0n, a}, rtail, [], fs, [], hH)
    +ho_foc = rt.tp.out_ok(x, s, L, Con{Hp.Rt{ca, 0n, a}, []}, fs, [], foc, v, hksw)
    +he_lab = RO.out.eval_is_lab_expr(x, m, nx, fi, im, s, Mc.M.g(Mc.R.focus()), U32.to_nat(nx),
      foc, v, Mc.N.unit(), Pg.Program.name.unit(), hks, hrfoc, ho_foc, h_kunit)
    +hqv = rt.tp.quan_eq_q1(q, hqt)
    rt.tot_when(funcs, Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
      Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.c(c_const)),
      Mc.M.set(Mc.R.t4(), Mc.M.c(1))]), s, bud, Q1, Lg.No,
      Bool.to_u32(RO.out.is_lab_eq(v, Pg.Program.name.unit())), he_lab,
      hnz => (
        +hbt = rt.tp.bool_true_of_nz(RO.out.is_lab_eq(v, Pg.Program.name.unit()), hnz)
        +hv_lab = rt.tp.is_lab_eq_true(v, Pg.Program.name.unit(), hbt)
        +ha_lab = rt.tp.a_lab_of_field(U32.to_nat(nx), x, m, ca, a, htm_ca, htag_x, idx, name_const, h_kconst, ef2,
          {a == Bk.Term.Lab{name_const} : Bk.Term}, e => e)
        +heroot_lit : {Bk.Term.Tup{q, a, v} == Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term} =
          Equal.trans(Bk.Term, Bk.Term.Tup{q, a, v},
            Bk.Term.Tup{Bk.Quan.Q1{}, a, v},
            Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}},
            Equal.cong(Bk.Quan, Bk.Term, z => Bk.Term.Tup{z, a, v}, q, Bk.Quan.Q1{}, hqv),
            Equal.trans(Bk.Term, Bk.Term.Tup{Bk.Quan.Q1{}, a, v},
              Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, v},
              Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}},
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{Bk.Quan.Q1{}, z, v}, a, Bk.Term.Lab{name_const}, ha_lab),
              Equal.cong(Bk.Term, Bk.Term, z => Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, z}, v, Bk.Term.Lab{Pg.Program.name.unit()}, hv_lab)))
        +heroot : {Bk.Term.Tup{q, a, v} == t_const : Bk.Term} =
          Equal.trans(Bk.Term, Bk.Term.Tup{q, a, v},
            Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}},
            t_const, heroot_lit,
            Equal.sym(Bk.Term, t_const, Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{name_const}, Bk.Term.Lab{Pg.Program.name.unit()}}, ht_const))
        rt.tp.dec_step(extra, x, s, L, [rtail], fs, [], Mc.R.x(), ca, 0n, a, bud, Q1, Lg.No,
          Cr.Cir.Stmt.seq{Mc.M.dec(Mc.R.focus()), Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.c(c_const)), Mc.M.do([Mc.M.set(Mc.R.t4(), Mc.M.c(1))])}},
          hH, hrx,
          s1 => L1 => hH1 => hkept1 => hshrunk1 => hnx1 => hstat1 => hag1 => (
            +same1 = K.bool.and_r(Hp.Agree(L1, Lg.St.cells(s), Lg.St.cells(s1)), R.Same(s, s1, []), hkept1)
            +hfix1 = rt.h.fix(x, s1, L1, [rtail], fs, [], hH1)
            +hrfoc1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.focus()), Lg.Reg(s, Mc.R.focus()), Some{foc},
              rt.same.reg(s, s1, [], Mc.R.focus(), same1, {==}), hrfoc)
            rt.tp.dec_step(extra, x, s1, L1, [], fs, [], Mc.R.focus(), foc, 0n, v, bud, Q1, Lg.No,
              Cr.Cir.Stmt.seq{Mc.M.set(Mc.R.focus(), Mc.M.c(c_const)), Mc.M.do([Mc.M.set(Mc.R.t4(), Mc.M.c(1))])},
              hH1, hrfoc1,
              s2 => L2 => hH2 => hkept2 => hshrunk2 => hnx2 => hstat2 => hag2 => (
                +same2 = K.bool.and_r(Hp.Agree(L2, Lg.St.cells(s1), Lg.St.cells(s2)), R.Same(s1, s2, []), hkept2)
                +enx1 : {Lg.St.next(s1) == Lg.St.next(s) : U32} = SB.U32.eq(Lg.St.next(s1), Lg.St.next(s), hnx1)
                +enx2 : {Lg.St.next(s2) == Lg.St.next(s1) : U32} = SB.U32.eq(Lg.St.next(s2), Lg.St.next(s1), hnx2)
                +nx_s2 : {Lg.St.next(s2) == Lg.St.next(s) : U32} = Equal.trans(U32, Lg.St.next(s2), Lg.St.next(s1), Lg.St.next(s), enx2, enx1)
                +fi_s1 : {Lg.St.first(s1) == Lg.St.first(st) : U32} =
                  Equal.trans(U32, Lg.St.first(s1), Lg.St.first(s), Lg.St.first(st), rt.same.first(s, s1, [], same1), hfi0)
                +fi_s2 : {Lg.St.first(s2) == Lg.St.first(st) : U32} =
                  Equal.trans(U32, Lg.St.first(s2), Lg.St.first(s1), Lg.St.first(st), rt.same.first(s1, s2, [], same2), fi_s1)
                +stat_s1 : {Nat.is_le(R.Stat(s1), R.Stat(st)) == True{} : Bool} =
                  rt.nat.le_trans(R.Stat(s1), R.Stat(s), R.Stat(st), hstat1, hstat0)
                +stat_s2 : {Nat.is_le(R.Stat(s2), R.Stat(st)) == True{} : Bool} =
                  rt.nat.le_trans(R.Stat(s2), R.Stat(s1), R.Stat(st), hstat2, stat_s1)
                +hfix2 = rt.h.fix(x, s2, L2, [], fs, [], hH2)
                +lt_foc2 : {Nat.is_lt(Mc.R.focus(), Lg.St.nregs(s2)) == True{} : Bool} =
                  rt.reg_lt(x, s2, Mc.R.focus(), hfix2, {==})
                +hmod1 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s1, Mc.R.mode()), Lg.Reg(s, Mc.R.mode()), Some{1},
                  rt.same.reg(s, s1, [], Mc.R.mode(), same1, {==}), hrmod)
                +hmod2 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s2, Mc.R.mode()), Lg.Reg(s1, Mc.R.mode()), Some{1},
                  rt.same.reg(s1, s2, [], Mc.R.mode(), same2, {==}), hmod1)
                +hroot2 = rootf(s2, L2, hH2)
                +rootsq = {[Hp.Rt{c_const, 0n, Bk.Term.Tup{q, a, v}}] : List<&2, Hp.Rt>}
                +eqf : {Hp.H(x, s2, L2, Con{Hp.Rt{c_const, 0n, t_const}, []}, fs, []) ==
                  Hp.H(x, s2, L2, rootsq, fs, []) : Bool} =
                  Equal.cong(Bk.Term, Bool, z => Hp.H(x, s2, L2, Con{Hp.Rt{c_const, 0n, z}, []}, fs, []),
                    t_const, Bk.Term.Tup{q, a, v}, Equal.sym(Bk.Term, Bk.Term.Tup{q, a, v}, t_const, heroot))
                +hroot2q : {Hp.H(x, s2, L2, rootsq, fs, []) == True{} : Bool} =
                  Equal.trans(Bool, Hp.H(x, s2, L2, rootsq, fs, []),
                    Hp.H(x, s2, L2, Con{Hp.Rt{c_const, 0n, t_const}, []}, fs, []), True{},
                    Equal.sym(Bool, Hp.H(x, s2, L2, Con{Hp.Rt{c_const, 0n, t_const}, []}, fs, []), Hp.H(x, s2, L2, rootsq, fs, []), eqf), hroot2)
                +s3 = Lg.St.set(s2, Mc.R.focus(), c_const)
                +hH3 = Hp.h.set(x, s2, L2, rootsq, fs, [], Mc.R.focus(), c_const, hroot2q, {==})
                +hfix3 = rt.h.fix(x, s3, L2, rootsq, fs, [], hH3)
                +lt_t43 : {Nat.is_lt(Mc.R.t4(), Lg.St.nregs(s3)) == True{} : Bool} =
                  rt.reg_lt(x, s3, Mc.R.t4(), hfix3, {==})
                +s4 = Lg.St.set(s3, Mc.R.t4(), 1)
                +hH4 = Hp.h.set(x, s3, L2, rootsq, fs, [], Mc.R.t4(), 1, hH3, {==})
                +hrfoc3 = rt.reg.set_eq(s2, Mc.R.focus(), c_const, lt_foc2)
                +hrfoc4 : {Lg.Reg(s4, Mc.R.focus()) == Some{c_const} : Maybe<&2, U32>} =
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Some{c_const},
                    rt.reg.set_ne(s3, Mc.R.t4(), 1, Mc.R.focus(), lt_t43, {==}), hrfoc3)
                +hmod3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.mode()), Lg.Reg(s2, Mc.R.mode()), Some{1},
                  rt.reg.set_ne(s2, Mc.R.focus(), c_const, Mc.R.mode(), lt_foc2, {==}), hmod2)
                +hmod4 : {Lg.Reg(s4, Mc.R.mode()) == Some{1} : Maybe<&2, U32>} =
                  Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(s3, Mc.R.mode()), Some{1},
                    rt.reg.set_ne(s3, Mc.R.t4(), 1, Mc.R.mode(), lt_t43, {==}), hmod3)
                +nx_s3 : {Lg.St.next(s3) == Lg.St.next(s) : U32} =
                  Equal.trans(U32, Lg.St.next(s3), Lg.St.next(s2), Lg.St.next(s), Lg.next.set(s2, Mc.R.focus(), c_const), nx_s2)
                +nx_s4 : {Lg.St.next(s4) == Lg.St.next(s) : U32} =
                  Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(s), Lg.next.set(s3, Mc.R.t4(), 1), nx_s3)
                +nx_s4_st : {Lg.St.next(s4) == Lg.St.next(st) : U32} =
                  Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s), Lg.St.next(st), nx_s4, hnx0)
                +fi_s3 : {Lg.St.first(s3) == Lg.St.first(st) : U32} =
                  Equal.trans(U32, Lg.St.first(s3), Lg.St.first(s2), Lg.St.first(st), rt.first.set(s2, Mc.R.focus(), c_const), fi_s2)
                +fi_s4 : {Lg.St.first(s4) == Lg.St.first(st) : U32} =
                  Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.t4(), 1), fi_s3)
                +stat_s3 : {Nat.is_le(R.Stat(s3), R.Stat(st)) == True{} : Bool} =
                  (%Equal.sym(Nat, R.Stat(s3), R.Stat(s2), rt.stat.set(s2, Mc.R.focus(), c_const)) :
                    {Nat.is_le(_, R.Stat(st)) == True{} : Bool}
                   stat_s2)
                +stat_s4 : {Nat.is_le(R.Stat(s4), R.Stat(st)) == True{} : Bool} =
                  (%Equal.sym(Nat, R.Stat(s4), R.Stat(s3), rt.stat.set(s3, Mc.R.t4(), 1)) :
                    {Nat.is_le(_, R.Stat(st)) == True{} : Bool}
                   stat_s3)
                +hhw0 = rt.tp.hw0(st, s4, Hp.Cx.fi(x), nx_s4_st)
                hnext = rt.tp.next(x, st, v, q, k, a, b, fs, s4, L2, c_const, 0n, iv, hH4, hrfoc4, hmod4,
                  fi_s4, hhw0, N.le_zero(1n+List.length(&2, U32, Hp.V.Live(st))), stat_s4)
                +ht4_4 = rt.reg.set_eq(s3, Mc.R.t4(), 1, lt_t43)
                hskip = rt.tp.skip(funcs, s4, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ht4_4, hnext)
                t_rest3 = rt.tot_set1(funcs, Mc.R.t4(), Mc.M.c(1), s3, bud, Q1, Lg.No, 1, {==}, lt_t43, hskip)
                t_rest2 = rt.tot_set(funcs, Mc.R.focus(), Mc.M.c(c_const), Mc.M.do([Mc.M.set(Mc.R.t4(), Mc.M.c(1))]),
                  s2, bud, Q1, Lg.No, c_const, {==}, lt_foc2, t_rest3)
                t_rest2))))),
      hz => rt.tp.fb(funcs, x, st, v, q, k, a, b, fs, ca, foc, s, L, iv, ok, hp))))



def rt.tp.hH_of_pre(+x: Hp.Cx, +st: Cr.Cir.State, +ca: U32, +foc: U32, +a: Bk.Term, +v: Bk.Term, +q: Bk.Quan,
  +fs: List<&2, A.AF>, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool}) ->
  {Hp.H(x, s, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool}:
  K.bool.and_l(Hp.H(x, s, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), rt.tp.P2(st, ca, foc, q, s, L), hp)

def rt.tp.arm_wnil(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool},
  +htag_x: {U32.is_eq(Hp.Tg(Lg.St.cells(s), ca), Mc.T.lab()) == True{} : Bool},
  +hqt: {U32.is_eq(Mc.Img.quan(q), 1) == True{} : Bool},
  +ef2: {Hp.Fd(2n, Lg.St.cells(s), ca) == Mc.N.wnil() : U32}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
    Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.c(Mc.I.wnil())),
    Mc.M.set(Mc.R.t4(), Mc.M.c(1))])), s, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  +hH = rt.tp.hH_of_pre(x, st, ca, foc, a, v, q, fs, s, L, hp)
  +rs = {[Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}] : List<&2, Hp.Rt>}
  +hku = rt.tp.kunit_at(x, s, L, rs, fs, [], hH)
  +hkw = rt.tp.kwnil_at(x, s, L, rs, fs, [], hH)
  +tt = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Pg.Program.name.wnil()}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  rt.tp.arm_const_go(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp, htag_x, hqt,
    Mc.N.wnil(), Mc.I.wnil(), Pg.Program.name.wnil(), tt, {==}, ef2, hkw, hku,
    s2 => L2 => hH2 => rt.tp.wnil_root_at(x, s2, L2, [], fs, [], hH2))

def rt.tp.arm_zero(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool},
  +htag_x: {U32.is_eq(Hp.Tg(Lg.St.cells(s), ca), Mc.T.lab()) == True{} : Bool},
  +hqt: {U32.is_eq(Mc.Img.quan(q), 1) == True{} : Bool},
  +ef2: {Hp.Fd(2n, Lg.St.cells(s), ca) == Mc.N.zero() : U32}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.when(Mc.M.is_lab(Mc.M.g(Mc.R.focus()), Mc.N.unit()), Mc.M.do([
    Mc.M.dec(Mc.R.x()), Mc.M.dec(Mc.R.focus()), Mc.M.set(Mc.R.focus(), Mc.M.c(Mc.I.zero())),
    Mc.M.set(Mc.R.t4(), Mc.M.c(1))])), s, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  +hH = rt.tp.hH_of_pre(x, st, ca, foc, a, v, q, fs, s, L, hp)
  +rs = {[Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}] : List<&2, Hp.Rt>}
  +hku = rt.tp.kunit_at(x, s, L, rs, fs, [], hH)
  +hkz = rt.tp.kzero_at(x, s, L, rs, fs, [], hH)
  +tt = {Bk.Term.Tup{Bk.Quan.Q1{}, Bk.Term.Lab{Mc.Img.name.zero()}, Bk.Term.Lab{Pg.Program.name.unit()}} : Bk.Term}
  rt.tp.arm_const_go(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp, htag_x, hqt,
    Mc.N.zero(), Mc.I.zero(), Mc.Img.name.zero(), tt, {==}, ef2, hkz, hku,
    s2 => L2 => hH2 => rt.tp.zero_root_at(x, s2, L2, [], fs, [], hH2))

def rt.tp.idx_of_hit(+t3val: U32, +idx: U32, +j: Nat,
  +hsub: {U32.to_nat(U32.sub(idx, 2)) == j : Nat},
  +ej: {U32.to_nat(U32.sub(t3val, 2)) == j : Nat}) -> {t3val == idx : U32}:
  rt.tp.t3_of(t3val, idx, Equal.trans(Nat, U32.to_nat(U32.sub(t3val, 2)), j, U32.to_nat(U32.sub(idx, 2)),
    ej, Equal.sym(Nat, U32.to_nat(U32.sub(idx, 2)), j, hsub)))

def rt.tp.nop_arm(+funcs: List<&2, Cr.Cir.Func>, +s: Cr.Cir.State, +b: Nat, -Q: Cr.Cir.State -> Type,
  -H: U32 -> Cr.Cir.State -> Type, q: Q(s)) -> Lg.Tot.with(funcs, Cr.Cir.Stmt.nop{}, s, b, Q, H):
  Lg.tot.of_wp.go(funcs, False{}, Cr.Cir.Stmt.nop{}, s, b, _ => z => Q(z), H, q)

def rt.tp.dispatch_pair(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool},
  +body: Cr.Cir.Stmt,
  run: @+htag: {Hp.Tg(Lg.St.cells(s), foc) == 10 : U32} ->
    @+hq1: {RO.out.is_q1_tup(v) == True{} : Bool} ->
    Lg.Tot.with(R.Funcs(extra), body, s,
      Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
      rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.when(Mc.M.pair(Mc.R.focus()), body), s,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  +funcs = R.Funcs(extra)
  +bud = Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}})
  -Q = rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs)
  +m = Lg.St.cells(s)
  +nx = Lg.St.next(s)
  +fi = Lg.St.first(s)
  +im = Lg.St.image(s)
  rt.tp.pre_elim(x, st, ca, foc, a, v, q, fs, s, L, hp,
    Lg.Tot.with(funcs, Mc.M.when(Mc.M.pair(Mc.R.focus()), body), s, bud, Q, Lg.No),
    +hH => +hrx => +hrfoc => +hrq => +hrmod => +hrt4 => +hnx => +hfi => +hstat => +hl => (
      +hks = rt.tp.out_st(x, s, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH)
      +hsw = Hp.h.rts_swap(x, s, L, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, [], fs, [], hH)
      +ho = rt.tp.out_ok(x, s, L, [Hp.Rt{ca, 0n, a}], fs, [], foc, v, hsw)
      +he = RO.out.eval_pair_reg(x, m, nx, fi, im, s, Mc.R.focus(), U32.to_nat(nx), foc, v, hks, hrfoc, ho)
      rt.tot_when(funcs, Mc.M.pair(Mc.R.focus()), body, s, bud, Q, Lg.No,
        Bool.to_u32(RO.out.is_tup_cell(m, foc)), he,
        hnz => RO.out.pair_true(x, m, U32.to_nat(nx), foc, v,
          RO.out.ok_tm(x, m, nx, fi, im, U32.to_nat(nx), foc, v, ho),
          rt.tp.bool_true_of_nz(RO.out.is_tup_cell(m, foc), hnz),
          Lg.Tot.with(funcs, body, s, bud, Q, Lg.No), run),
        _ => rt.tp.fb(funcs, x, st, v, q, k, a, b, fs, ca, foc, s, L, iv, ok, hp))))

def rt.tp.dispatch_nop(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Cr.Cir.Stmt.nop{}, s,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  -Q1 = rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs)
  hnop = rt.tp.fb(funcs, x, st, v, q, k, a, b, fs, ca, foc, s, L, iv, ok, hp)
  rt.tp.nop_arm(funcs, s, bud, Q1, Lg.No, hnop)

def rt.tp.dispatch_j(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool},
  +htag_x: {U32.is_eq(Hp.Tg(Lg.St.cells(s), ca), Mc.T.lab()) == True{} : Bool},
  +hqt: {U32.is_eq(Mc.Img.quan(q), 1) == True{} : Bool},
  j: Nat,
  +ej: {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(s), ca), 2)) == j : Nat},
  +hj: {Nat.is_lt(j, 12n) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), rt.switch.pick(rt.tp.arms(), Mc.M.nop(), j), s,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No):
  match j:
    case 0n:
      rt.tp.dispatch_pair(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp,
        rt.tp.pack_con(), +htag => +hq1 => ?TODO)
    case 1n:
      +hsub : {U32.to_nat(U32.sub(Mc.N.wnil(), 2)) == 1n : Nat} = {==}
      +ei = rt.tp.idx_of_hit(Hp.Fd(2n, Lg.St.cells(s), ca), Mc.N.wnil(), 1n, hsub, ej)
      rt.tp.arm_wnil(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp, htag_x, hqt, ei)
    case 2n:
      rt.tp.dispatch_pair(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp,
        rt.tp.pack_wcon(), +htag => +hq1 => ?TODO)
    case 3n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 4n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 5n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 6n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 7n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 8n: rt.tp.dispatch_nop(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp)
    case 9n:
      rt.tp.dispatch_pair(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp,
        rt.tp.pack_u32(), +htag => +hq1 => ?TODO)
    case 10n:
      +hsub : {U32.to_nat(U32.sub(Mc.N.zero(), 2)) == 10n : Nat} = {==}
      +ei = rt.tp.idx_of_hit(Hp.Fd(2n, Lg.St.cells(s), ca), Mc.N.zero(), 10n, hsub, ej)
      rt.tp.arm_zero(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp, htag_x, hqt, ei)
    case 11n:
      rt.tp.dispatch_pair(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s, L, hp,
        rt.tp.pack_succ(), +htag => +hq1 => ?TODO)
    case 12n: K.bool.ff(Lg.Tot.with(R.Funcs(extra), rt.switch.pick(rt.tp.arms(), Mc.M.nop(), 12n), s,
      Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
      rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No), hj)
    case 13n+p: K.bool.ff(Lg.Tot.with(R.Funcs(extra), rt.switch.pick(rt.tp.arms(), Mc.M.nop(), 13n+p), s,
      Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
      rt.tp.armQ(R.Funcs(extra), x, st, v, q, k, a, b, fs), Lg.No), hj)


def rt.tp.w1_prove(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan,
  +k: Bool, +a: Bk.Term, +b: Bk.Term, +fs: List<&2, A.AF>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ca: U32, +foc: U32, +s: Cr.Cir.State, +L: List<&2, U32>,
  +hp: {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s, L) == True{} : Bool}) ->
  Lg.Tot.with(R.Funcs(extra), Mc.M.do([rt.tp.w1(), rt.tp.w2()]), s,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  +funcs = R.Funcs(extra)
  +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +m = Lg.St.cells(s)
  +nx = Lg.St.next(s)
  +fi = Lg.St.first(s)
  +im = Lg.St.image(s)
  -Q1 = rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs)
  +cond = {Mc.M.and(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(1)), Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab()))) : Cr.Cir.Expr}
  +body = {Mc.M.do([Mc.M.set(Mc.R.t3(), Mc.M.f(2n, Mc.M.g(Mc.R.x()))),
    Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), rt.tp.arms(), Mc.M.nop())]) : Cr.Cir.Stmt}
  rt.tp.pre_elim(x, st, ca, foc, a, v, q, fs, s, L, hp,
    Lg.Tot.with(funcs, Mc.M.do([rt.tp.w1(), rt.tp.w2()]), s, bud,
      Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}},
        A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
      Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})),
    +hH => +hrx => +hrfoc => +hrq => +hrmod => +hrt4 => +hnx0 => +hfi0 => +hstat0 => +hl0 => (
    +hfix = rt.h.fix(x, s, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH)
    +hks = rt.tp.out_st(x, s, L, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH)
    +ho_ca = rt.tp.out_ok(x, s, L, [Hp.Rt{foc, 0n, v}], fs, [], ca, a, hH)
    +hcell_ca = RO.out.st_is_cell(x, m, nx, fi, im, s, ca, hks, RO.out.ok_is_cell(x, m, nx, fi, im, U32.to_nat(nx), ca, a, ho_ca))
    +he_bq = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(1), s, Mc.Img.quan(q), 1, hrq, {==})
    +he_tag = rt.eval.tag(Mc.M.g(Mc.R.x()), s, ca, hrx, hcell_ca)
    +he_bx = rt.eval.op(Cr.Cir.Op.eq{}, Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab()), s, Hp.Tg(m, ca), 13, he_tag, {==})
    +bq = U32.is_eq(Mc.Img.quan(q), 1)
    +bx = U32.is_eq(Hp.Tg(m, ca), Mc.T.lab())
    +he_and_raw = rt.eval.op(Cr.Cir.Op.and{}, Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(1)),
      Mc.M.eq(Mc.M.tag(Mc.M.g(Mc.R.x())), Mc.M.c(Mc.T.lab())), s, Bool.to_u32(bq), Bool.to_u32(bx), he_bq, he_bx)
    +he_cond : {Cr.Cir.eval(cond, s) == Some{Bool.to_u32(Bool.and(bq, bx))} : Maybe<&2, U32>} =
      Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(cond, s),
        Some{U32.and(Bool.to_u32(bq), Bool.to_u32(bx))}, Some{Bool.to_u32(Bool.and(bq, bx))},
        he_and_raw, Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.and(Bool.to_u32(bq), Bool.to_u32(bx)),
          Bool.to_u32(Bool.and(bq, bx)), rt.and_bool(bq, bx)))
    rt.tot_bind(funcs, rt.tp.w1(), Mc.M.do([rt.tp.w2()]), s, bud, bud, Q1,
      Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_refl(bud),
      rt.tot_when(funcs, cond, body, s, bud, Q1, Lg.No, Bool.to_u32(Bool.and(bq, bx)), he_cond,
      hnz => (
        +hb = rt.tp.bool_true_of_nz(Bool.and(bq, bx), hnz)
        +hbq = K.bool.and_l(bq, bx, hb)
        +hbx : {U32.is_eq(Hp.Tg(m, ca), Mc.T.lab()) == True{} : Bool} = K.bool.and_r(bq, bx, hb)
        +t3v = Hp.Fd(2n, m, ca)
        +he_f2 = rt.eval.field(2n, Mc.M.g(Mc.R.x()), s, ca, hrx, hcell_ca)
        +lt_t3 : {Nat.is_lt(Mc.R.t3(), Lg.St.nregs(s)) == True{} : Bool} = rt.reg_lt(x, s, Mc.R.t3(), hfix, {==})
        +hp3 = rt.tp.pre_set(x, st, ca, foc, a, v, q, fs, s, L, Mc.R.t3(), t3v, {==}, {==}, {==}, {==}, {==}, {==}, hp)
        +s3 = Lg.St.set(s, Mc.R.t3(), t3v)
        +ecells = Lg.cells.set(s, Mc.R.t3(), t3v)
        +htag3 : {U32.is_eq(Hp.Tg(Lg.St.cells(s3), ca), Mc.T.lab()) == True{} : Bool} =
          %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s3), m, ecells) : {U32.is_eq(Hp.Tg(_, ca), Mc.T.lab()) == True{} : Bool}
          hbx
        +hp3b : {rt.tp.Pre(x, st, ca, foc, a, v, q, fs, s3, L) == True{} : Bool} = hp3
        +vsw = U32.sub(t3v, 2)
        +he_sw : {Cr.Cir.eval(Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), s3) == Some{vsw} : Maybe<&2, U32>} =
          rt.eval.op(Cr.Cir.Op.sub{}, Mc.M.g(Mc.R.t3()), Mc.M.c(2), s3, t3v, 2, rt.reg.set_eq(s, Mc.R.t3(), t3v, lt_t3), {==})
        +hregs3 = rt.reg.set_eq(s, Mc.R.t3(), t3v, lt_t3)
        t_sw = rt.tot.switch(funcs, Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), rt.tp.arms(), Mc.M.nop(), s3, bud, Q1, Lg.No,
          vsw, he_sw,
          rt.tp.bt_split(12n, vsw, 0n,
            Lg.Tot.with(funcs, rt.switch.pick(rt.tp.arms(), Mc.M.nop(), Cr.Cir.br_table.target(12n, vsw, 0n)), s3, bud,
              rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs), Lg.No),
            (j => ej => hj => et => (
              +target = Cr.Cir.br_table.target(12n, vsw, 0n)
              +etj : {target == j : Nat} = Equal.trans(Nat, target, Nat.add(j, 0n), j, et, rt.nat.add_zero_r(j))
              +ej3 : {U32.to_nat(U32.sub(Hp.Fd(2n, Lg.St.cells(s3), ca), 2)) == j : Nat} =
                %Equal.sym(Cr.Cir.Cells, Lg.St.cells(s3), m, ecells) : {U32.to_nat(U32.sub(Hp.Fd(2n, _, ca), 2)) == j : Nat}
                ej
              tj = rt.tp.dispatch_j(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s3, L, hp3b, htag3, hbq, j, ej3, hj)
              %Equal.sym(Nat, target, j, etj) :
                Lg.Tot.with(funcs, rt.switch.pick(rt.tp.arms(), Mc.M.nop(), _), s3, bud,
                  rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs), Lg.No)
              tj)),
            et => (
              +target = Cr.Cir.br_table.target(12n, vsw, 0n)
              +et12 : {target == 12n : Nat} = Equal.trans(Nat, target, Nat.add(12n, 0n), 12n, et, rt.nat.add_zero_r(12n))
              hnn = rt.tp.fb(funcs, x, st, v, q, k, a, b, fs, ca, foc, s3, L, iv, ok, hp3b)
              tno = rt.tp.nop_arm(funcs, s3, bud, Q1, Lg.No, hnn)
              %Equal.sym(Nat, target, 12n, et12) :
                Lg.Tot.with(funcs, rt.switch.pick(rt.tp.arms(), Mc.M.nop(), _), s3, bud,
                  rt.tp.armQ(funcs, x, st, v, q, k, a, b, fs), Lg.No)
              tno)))
        t_rest = rt.tot_nop(funcs, Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), rt.tp.arms(), Mc.M.nop()),
          s3, bud, Q1, Lg.No, t_sw)
        rt.tot_set(funcs, Mc.R.t3(), Mc.M.f(2n, Mc.M.g(Mc.R.x())), Mc.M.do([Mc.M.switch(Mc.M.sub(Mc.M.g(Mc.R.t3()), Mc.M.c(2)), rt.tp.arms(), Mc.M.nop())]),
          s, bud, Q1, Lg.No, t3v, he_f2, lt_t3, t_rest)),
      hz => rt.tp.fb(funcs, x, st, v, q, k, a, b, fs, ca, foc, s, L, iv, ok, hp)),
        x => q => q)))


def Mv.mv.ret.tupa(extra, x, st, v, q, k, a, b, fs, iv, ok):
  +funcs = R.Funcs(extra)
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}} : A.AO}
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 37, qv)
  +foc = Lg.St.reg(st, Mc.R.focus())
  +sp = Lg.St.reg(st, Mc.R.sp())
  +m = Lg.St.cells(st)
  +ca = Hp.Fd(2n, m, sp)
  +hmod0 = rt.mb_eq(Lg.Reg(st, Mc.R.mode()), 1, K.bool.and_l(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv))
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hh)
  +hn = rt.fix.nregs(x, st, hfix)
  +hq3 = rt.st3.reg_q(st, 37, qv, hn)
  +hcell = rt.top_frame.cell(x, st, L, [Hp.Rt{foc, 0n, v}], fr, fs, hh)
  +hH3 = rt.st3.h(x, st, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], 37, qv, hh)
  +hfix3 = rt.h.fix(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], hH3)
  +lt_x3 = rt.reg_lt(x, s3, Mc.R.x(), hfix3, {==})
  +hrh3 = rt.st3.reg_h(st, 37, qv, hn)
  +hcell3 = Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, 37, qv, sp), hcell)
  +em3 = rt.st3.cells(st, 37, qv)
  +he_x = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.f(2n, Mc.M.g(Mc.R.h())), s3), Some{Hp.Fd(2n, Lg.St.cells(s3), sp)}, Some{ca},
    rt.eval.field(2n, Mc.M.g(Mc.R.h()), s3, sp, hrh3, hcell3),
    Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Fd(2n, z, sp)}, Lg.St.cells(s3), m, em3))
  +s4 = Lg.St.set(s3, Mc.R.x(), ca)
  +hH4 = Hp.h.set(x, s3, L, [Hp.Rt{foc, 0n, v}], Con{fr, fs}, [], Mc.R.x(), ca, hH3, {==})
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), m, Lg.cells.set(s3, Mc.R.x(), ca), em3)
  +hrsp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.sp(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.sp(), hn, {==}, {==}, {==}, {==}))
  +esp4 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), hrsp4)
  +eca4 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s4, Mc.R.sp())), ca,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s4, Mc.R.sp())), Lg.St.cells(s4), m, em4),
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s4, Mc.R.sp()), sp, esp4))
  +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
      rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.focus(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.focus(), hn, {==}, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hrx4 = rt.reg.set_eq(s3, Mc.R.x(), ca, lt_x3)
  +hrq4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{qv}, rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.q(), lt_x3, {==}), hq3)
  +hrmod4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(s3, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()),
      rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.mode(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.mode(), hn, {==}, {==}, {==}, {==})), hmod0)
  +hnx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.x(), ca), rt.st3.next(st, 37, qv))
  +hfi4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.x(), ca), rt.st3.first(st, 37, qv))
  +hstat4 = Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), rt.stat.set(s3, Mc.R.x(), ca), rt.st3.stat(st, 37, qv))
  pp = R.pop.spec(funcs, x, s4, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hH4)
  -Qp = {s5 => &L5:List<&2, U32> -> {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
    R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool} : Cr.Cir.State -> Type}
  +rest = {Mc.M.do([Mc.M.set(Mc.R.t4(), Mc.M.c(0)), rt.tp.w1(), rt.tp.w2()]) : Cr.Cir.Stmt}
  t4 = rt.tot_bind(funcs, Mc.M.pop(), rest, s4, 0n, bud, Qp, Mv.Next(x, st, s0, o), Mv.Halt(o),
    rt.nat.le_0(bud), pp,
    s5 => q0 => rt.ex_elim(List<&2, U32>,
      L5 => {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool},
      Lg.Tot.with(funcs, rest, s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
      q0, L5 => p0 => (
      +p = {p0 : {Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool}}
      +p4 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p)
      +p3 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()), R.Shrunk(L5, L), p3)
      +hsh5 = K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, R.Pop.scr()), R.Shrunk(L5, L), p3)
      +hl5 = K.bool.and_r(R.Live.sub(L5, L), Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L)), hsh5)
      +hH5a = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        R.Kept(s4, s5, L5, R.Pop.scr()), p2)
      +hH5 = Equal.trans(Bool, Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), True{},
        Equal.cong(U32, Bool, z => Hp.H(x, s5, L5, [Hp.Rt{z, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), ca, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())),
          Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), ca, eca4)), hH5a)
      +hsame5 = K.bool.and_r(Hp.Agree(L5, Lg.St.cells(s4), Lg.St.cells(s5)), R.Same(s4, s5, R.Pop.scr()),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
          R.Kept(s4, s5, L5, R.Pop.scr()), p2))
      +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{ca}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.x(), hsame5, {==}), hrx4)
      +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{foc}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.focus(), hsame5, {==}), hrfoc4)
      +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.q(), hsame5, {==}), hrq4)
      +hrmod5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, rt.same.reg(s4, s5, R.Pop.scr(), Mc.R.mode(), hsame5, {==}), hrmod4)
      +hnx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s5), Lg.St.next(s4), K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)), hnx4)
      +hfi5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), rt.same.first(s4, s5, R.Pop.scr(), hsame5), hfi4)
      +hstat5 = Equal.trans(Bool, Nat.is_le(Me.Stat(s5), Me.Stat(st)), Nat.is_le(Me.Stat(s5), Me.Stat(s4)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s5), z), Me.Stat(st), Me.Stat(s4), Equal.sym(Nat, Me.Stat(s4), Me.Stat(st), hstat4)),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, R.Pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p))
      +r = Mc.R.t4()
      +s6 = Lg.St.set(s5, r, 0)
      +hf5 = rt.h.fix(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
      +hlt = rt.reg_lt(x, s5, r, hf5, {==})
      +hp6 = rt.tp.pre_intro(x, st, ca, foc, a, v, q, fs, s6, L5,
        Hp.h.set(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], r, 0, hH5, {==}),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.x()), Lg.Reg(s5, Mc.R.x()), Some{ca}, rt.reg.set_ne(s5, r, 0, Mc.R.x(), hlt, {==}), hrx5),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.focus()), Lg.Reg(s5, Mc.R.focus()), Some{foc}, rt.reg.set_ne(s5, r, 0, Mc.R.focus(), hlt, {==}), hrfoc5),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.q()), Lg.Reg(s5, Mc.R.q()), Some{Mc.Img.quan(q)}, rt.reg.set_ne(s5, r, 0, Mc.R.q(), hlt, {==}), hrq5),
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1}, rt.reg.set_ne(s5, r, 0, Mc.R.mode(), hlt, {==}), hrmod5),
        rt.reg.set_eq(s5, r, 0, hlt),
        Equal.trans(U32, Lg.St.next(s6), Lg.St.next(s5), Lg.St.next(st), Lg.next.set(s5, r, 0), hnx5),
        Equal.trans(U32, Lg.St.first(s6), Lg.St.first(s5), Lg.St.first(st), rt.first.set(s5, r, 0), hfi5),
        (%Equal.sym(Nat, Me.Stat(s6), Me.Stat(s5), rt.stat.set(s5, r, 0)) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}; hstat5),
        hl5)
      rt.tot_set(funcs, r, Mc.M.c(0), Mc.M.do([rt.tp.w1(), rt.tp.w2()]), s5, bud,
        Mv.Next(x, st, s0, o), Mv.Halt(o), 0, {==}, hlt,
        rt.tp.w1_prove(extra, x, st, v, q, k, a, b, fs, iv, ok, ca, foc, s6, L5, hp6)))))
  ttup = rt.tot_set(funcs, Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())), Mc.M.do([Mc.M.pop(), Mc.M.set(Mc.R.t4(), Mc.M.c(0)), rt.tp.w1(), rt.tp.w2()]),
    s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ca, he_x, lt_x3, t4)
  rt.enter_noij(funcs, x, st, v, A.FK.tupa{}, q, k, a, b, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv, {==}, ttup)


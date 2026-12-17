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
# import ../routines/dec.bend as RD
# import ../routines/copy.bend as RC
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
    case 2n+p:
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
      N.le_rw_l(Nat.add(1n+Me.Half(p), 1n+Me.Half(p)), 2n+Nat.add(Me.Half(p), Me.Half(p)), 2n+p,
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Me.Half(p), 1n+Me.Half(p)), 1n+Nat.add(Me.Half(p), Me.Half(p)), N.add_succ_r(Me.Half(p), Me.Half(p))),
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

def rt.let.finish(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +u: Bk.Term, +fs: List<&2, A.AF>, +nr: U32,
  +s10: Cr.Cir.State, +L10: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_10: {Lg.St.first(s10) == Lg.St.first(st) : U32},
  +hH10: {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) == True{} : Bool},
  +hrn10: {Lg.Reg(s10, Mc.R.n()) == Some{nr} : Maybe<&2, U32>},
  +hhw10: {R.Hw(st, s10, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  +hstat10: {Nat.is_le(Me.Stat(s10), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s10, bud,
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
  rt.tot_set(Mc.R.focus(), Mc.M.g(Mc.R.n()), Mc.M.do([Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s10, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}), nr, hrn10, lt_foc10,
    rt.tot_set1(Mc.R.mode(), Mc.M.c(0), s11, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
      0, {==}, lt_mod11, hnext))

def rt.let.after_rel(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +cf: U32, +f: Bk.Term, +nr: U32, +u: Bk.Term,
  +fs: List<&2, A.AF>, +na: U32, +s8: Cr.Cir.State, +s9: Cr.Cir.State, +L8: List<&2, U32>, +L9: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_8: {Lg.St.first(s8) == Lg.St.first(st) : U32},
  +hrz8: {Lg.Reg(s8, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hrn8: {Lg.Reg(s8, Mc.R.n()) == Some{nr} : Maybe<&2, U32>},
  +hhw8: {R.Hw(st, s8, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  +hstat8: {Nat.is_le(Me.Stat(s8), Me.Stat(st)) == True{} : Bool},
  +hrel: {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
    R.Kept(s8, s9, L9, Mc.M.release.arg.scr()) && R.Shrunk(L9, L8) &&
    U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
    I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s9, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})):
  +c0 = Hp.Fd(1n, Lg.St.cells(s8), na)
  +r2 = Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]) && R.Kept(s8, s9, L9, Mc.M.release.arg.scr())
  +r3 = r2 && R.Shrunk(L9, L8)
  +r4 = r3 && U32.is_eq(Lg.St.next(s9), Lg.St.next(s8))
  +r5 = r4 && Nat.is_le(R.Stat(s9), R.Stat(s8))
  +hr = K.bool.and_l(r5, I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)), hrel)
  +hstat9_8 = K.bool.and_r(r4, Nat.is_le(R.Stat(s9), R.Stat(s8)), hr)
  +hr4 = K.bool.and_l(r4, Nat.is_le(R.Stat(s9), R.Stat(s8)), hr)
  +enx9_8 = SB.U32.eq(Lg.St.next(s9), Lg.St.next(s8), K.bool.and_r(r3, U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), hr4))
  +hr2 = K.bool.and_l(r2, R.Shrunk(L9, L8), K.bool.and_l(r3, U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)), hr4))
  +hH9a = rt.h_drop_empty_ch(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, c0,
    K.bool.and_l(Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]), R.Kept(s8, s9, L9, Mc.M.release.arg.scr()), hr2))
  +hH9 = Hp.h.rts_swap(x, s9, L9, [], Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}, [], fs, [], hH9a)
  +hsame9 = K.bool.and_r(Hp.Agree(L9, Lg.St.cells(s8), Lg.St.cells(s9)), R.Same(s8, s9, Mc.M.release.arg.scr()),
    K.bool.and_r(Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{c0, []}]), R.Kept(s8, s9, L9, Mc.M.release.arg.scr()), hr2))
  +hrz9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.z()), Lg.Reg(s8, Mc.R.z()), Some{cf}, rt.same.reg(s8, s9, Mc.M.release.arg.scr(), Mc.R.z(), hsame9, {==}), hrz8)
  +hrn9 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s9, Mc.R.n()), Lg.Reg(s8, Mc.R.n()), Some{nr}, rt.same.reg(s8, s9, Mc.M.release.arg.scr(), Mc.R.n(), hsame9, {==}), hrn8)
  +ef_9 = Equal.trans(U32, Lg.St.first(s9), Lg.St.first(s8), Lg.St.first(st), rt.same.first(s8, s9, Mc.M.release.arg.scr(), hsame9), ef_8)
  +hhw9 = {(%Equal.sym(U32, Lg.St.next(s9), Lg.St.next(s8), enx9_8) :
    {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)))) == True{} : Bool}; hhw8) :
    {R.Hw(st, s9, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool}}
  +hstat9 = rt.nat.le_trans(Me.Stat(s9), Me.Stat(s8), Me.Stat(st), hstat9_8, hstat8)
  td = R.dec.spec(x, s9, L9, [Hp.Rt{nr, 0n, u}], fs, [], Mc.R.z(), cf, 1n, f, hH9, hrz9, {==})
  -Qd = {s10 => &L10:List<&2, U32> -> {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, Mc.M.dec.scr()) &&
    R.Shrunk(L10, L9) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
    I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(Mc.M.dec(Mc.R.z()), Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s9, 0n, bud, Qd, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    rt.nat.le_0(bud), td,
    s10 => q0 => rt.ex_elim(List<&2, U32>,
      L10 => {Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, Mc.M.dec.scr()) &&
        R.Shrunk(L10, L9) && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)) && Nat.is_le(R.Stat(s10), R.Stat(s9)) &&
        I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]), s10, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, L10 => hd0 => (
      +d2 = Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []) && R.Kept(s9, s10, L10, Mc.M.dec.scr())
      +d3 = d2 && R.Shrunk(L10, L9)
      +d4 = d3 && U32.is_eq(Lg.St.next(s10), Lg.St.next(s9))
      +d5 = d4 && Nat.is_le(R.Stat(s10), R.Stat(s9))
      +hd = K.bool.and_l(d5, I.ImgOK.agree(x, Lg.St.cells(s9), Lg.St.cells(s10)), hd0)
      +hstat10_9 = K.bool.and_r(d4, Nat.is_le(R.Stat(s10), R.Stat(s9)), hd)
      +hd4 = K.bool.and_l(d4, Nat.is_le(R.Stat(s10), R.Stat(s9)), hd)
      +enx10_9 = SB.U32.eq(Lg.St.next(s10), Lg.St.next(s9), K.bool.and_r(d3, U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), hd4))
      +hd2 = K.bool.and_l(d2, R.Shrunk(L10, L9), K.bool.and_l(d3, U32.is_eq(Lg.St.next(s10), Lg.St.next(s9)), hd4))
      +hH10 = K.bool.and_l(Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []), R.Kept(s9, s10, L10, Mc.M.dec.scr()), hd2)
      +hsame10 = K.bool.and_r(Hp.Agree(L10, Lg.St.cells(s9), Lg.St.cells(s10)), R.Same(s9, s10, Mc.M.dec.scr()),
        K.bool.and_r(Hp.H(x, s10, L10, [Hp.Rt{nr, 0n, u}], fs, []), R.Kept(s9, s10, L10, Mc.M.dec.scr()), hd2))
      +hrn10 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s10, Mc.R.n()), Lg.Reg(s9, Mc.R.n()), Some{nr}, rt.same.reg(s9, s10, Mc.M.dec.scr(), Mc.R.n(), hsame10, {==}), hrn9)
      +ef_10 = Equal.trans(U32, Lg.St.first(s10), Lg.St.first(s9), Lg.St.first(st), rt.same.first(s9, s10, Mc.M.dec.scr(), hsame10), ef_9)
      +hhw10 = {(%Equal.sym(U32, Lg.St.next(s10), Lg.St.next(s9), enx10_9) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), Me.Need(Hp.Cx.ds(x), st, s0)))) == True{} : Bool}; hhw9) :
        {R.Hw(st, s10, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool}}
      +hstat10 = rt.nat.le_trans(Me.Stat(s10), Me.Stat(s9), Me.Stat(st), hstat10_9, hstat9)
      rt.let.finish(x, st, s0, u, fs, nr, s10, L10, bud, ef1, ef_10, hH10, hrn10, hhw10, hstat10))))

def rt.let.after_copy(+x: Hp.Cx, +st: Cr.Cir.State, +s0: A.AS, +v: Bk.Term, +cf: U32, +f: Bk.Term, +fs: List<&2, A.AF>,
  +na: U32, +s7: Cr.Cir.State, +s8: Cr.Cir.State, +L7: List<&2, U32>, +nr: U32, +L8: List<&2, U32>, +bud: Nat,
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_7: {Lg.St.first(s7) == Lg.St.first(st) : U32},
  +hrz7: {Lg.Reg(s7, Mc.R.z()) == Some{cf} : Maybe<&2, U32>},
  +hwa7: {Lg.Reg(s7, Mc.R.wa()) == Some{na} : Maybe<&2, U32>},
  +hhw7: {R.Hw(st, s7, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0)) == True{} : Bool},
  hk2: N.Le(Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f))), Me.Need(Hp.Cx.ds(x), st, s0)),
  +hstat7: {Nat.is_le(Me.Stat(s7), Me.Stat(st)) == True{} : Bool},
  +hc: {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
    Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])}, Hp.Rt{cf, 1n, f}], fs,
      [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
    Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f))) &&
    R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f)))) &&
    Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s8, bud,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +kcopy = Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f)))
  +w2 = I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) && Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}])
  +w3 = w2 && R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()})
  +w4 = w3 && Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f)))
  +w5 = w4 && R.Hw(s7, s8, Hp.Cx.fi(x), kcopy)
  +hstat8_7 = K.bool.and_r(w5, Nat.is_le(R.Stat(s8), R.Stat(s7)), hc)
  +hw5 = K.bool.and_l(w5, Nat.is_le(R.Stat(s8), R.Stat(s7)), hc)
  +hhw8_7 = K.bool.and_r(w4, R.Hw(s7, s8, Hp.Cx.fi(x), kcopy), hw5)
  +hw4 = K.bool.and_l(w4, R.Hw(s7, s8, Hp.Cx.fi(x), kcopy), hw5)
  +hw3 = K.bool.and_l(w3, Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f))), hw4)
  +hsame8 = K.bool.and_r(Hp.Agree(L7, Lg.St.cells(s7), Lg.St.cells(s8)), R.Same(s7, s8, Con{Mc.R.n(), Mc.M.copy.scr()}),
    K.bool.and_r(w2, R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}), hw3))
  +hw2 = K.bool.and_l(w2, R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}), hw3)
  +hH8 = K.bool.and_r(I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr), Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), hw2)
  +hrn8 = rt.mb_eq(Lg.Reg(s8, Mc.R.n()), nr,
    K.bool.and_l(I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr), Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), hw2))
  +hrz8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.z()), Lg.Reg(s7, Mc.R.z()), Some{cf},
    rt.same.reg(s7, s8, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.z(), hsame8, {==}), hrz7)
  +hwa8 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s8, Mc.R.wa()), Lg.Reg(s7, Mc.R.wa()), Some{na},
    rt.same.reg(s7, s8, Con{Mc.R.n(), Mc.M.copy.scr()}, Mc.R.wa(), hsame8, {==}), hwa7)
  +ef_8 = Equal.trans(U32, Lg.St.first(s8), Lg.St.first(s7), Lg.St.first(st),
    rt.same.first(s7, s8, Con{Mc.R.n(), Mc.M.copy.scr()}, hsame8), ef_7)
  +hhw8 = rt.hw_chain(st, s7, s8, Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s0), kcopy, Me.Need(Hp.Cx.ds(x), st, s0),
    hhw7, hhw8_7, N.le_refl(Me.Need(Hp.Cx.ds(x), st, s0)), hk2)
  +hstat8 = rt.nat.le_trans(Me.Stat(s8), Me.Stat(s7), Me.Stat(st), hstat8_7, hstat7)
  trel = R.release_arg.spec(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [], Mc.R.wa(), na, A.Ag{Bk.Quan.Q0{}, False{}, v}, [], hH8, hwa8, {==})
  -Qr = {s9 => &L9:List<&2, U32> -> {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
    R.Kept(s8, s9, L9, Mc.M.release.arg.scr()) && R.Shrunk(L9, L8) &&
    U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
    I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(Mc.M.release.arg(Mc.R.wa()),
    Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s8, 0n, bud, Qr, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    rt.nat.le_0(bud), trel,
    s9 => q0 => rt.ex_elim(List<&2, U32>,
      L9 => {Hp.H(x, s9, L9, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{Hp.Fd(1n, Lg.St.cells(s8), na), []}]) &&
        R.Kept(s8, s9, L9, Mc.M.release.arg.scr()) && R.Shrunk(L9, L8) &&
        U32.is_eq(Lg.St.next(s9), Lg.St.next(s8)) && Nat.is_le(R.Stat(s9), R.Stat(s8)) &&
        I.ImgOK.agree(x, Lg.St.cells(s8), Lg.St.cells(s9)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s9, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, L9 => hrel => rt.let.after_rel(x, st, s0, cf, f, nr, u, fs, na, s8, s9, L8, L9, bud, ef1, ef_8, hrz8, hrn8, hhw8, hstat8, hrel)))

def rt.let.after_one(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +cf: U32, +f: Bk.Term, +b: Bk.Term,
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
    R.Kept(s6, s7, L6, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
    R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +es = {[A.Ag{Bk.Quan.Q0{}, False{}, v}] : List<&2, A.Ag>}
  +u = A.AM.copy(f, es)
  +q3 = I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1)
  +q4 = q3 && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}])
  +q5 = q4 && R.Kept(s6, s7, L6, Mc.M.one.scr())
  +q6 = q5 && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6))
  +q7 = q6 && R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6))
  +hstat7_6 = K.bool.and_r(q7, Nat.is_le(R.Stat(s7), R.Stat(s6)), ho)
  +h7 = K.bool.and_l(q7, Nat.is_le(R.Stat(s7), R.Stat(s6)), ho)
  +hhw7_6 = K.bool.and_r(q6, R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), h7)
  +h6 = K.bool.and_l(q6, R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), h7)
  +hl7_6 = K.bool.and_r(q5, Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)), h6)
  +h5 = K.bool.and_l(q5, Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)), h6)
  +hsame7 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(s6), Lg.St.cells(s7)), R.Same(s6, s7, Mc.M.one.scr()),
    K.bool.and_r(q4, R.Kept(s6, s7, L6, Mc.M.one.scr()), h5))
  +h4 = K.bool.and_l(q4, R.Kept(s6, s7, L6, Mc.M.one.scr()), h5)
  +hH7 = K.bool.and_r(q3, Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), h4)
  +h3 = K.bool.and_l(q3, Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]), h4)
  +hclen7 = K.bool.and_r(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1), h3)
  +h2 = K.bool.and_l(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1), h3)
  +hcenv7 = K.bool.and_r(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na), I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), h2)
  +hwa7 = rt.mb_eq(Lg.Reg(s7, Mc.R.wa()), na, K.bool.and_l(I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na), I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na), h2))
  +hrz7 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.z()), Lg.Reg(s6, Mc.R.z()), Some{cf}, rt.same.reg(s6, s7, Mc.M.one.scr(), Mc.R.z(), hsame7, {==}), hrz6)
  +ef_7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6), Lg.St.first(st), rt.same.first(s6, s7, Mc.M.one.scr(), hsame7), ef_6)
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
  +hbud_copy = rt.bytes_le_budget(x, st, s0, Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f))), hk2)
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
  tcopy = R.copy.spec(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [], False{}, cf, f, na, es, hH7, hc7, he7, {==})
  -Qc = {s8 => &nr:U32 -> &L8:List<&2, U32> -> {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
    Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
    R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
    Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f))) &&
    R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f)))) &&
    Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(Mc.M.copy(Mc.R.n(), Mc.R.z()),
    Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s7, R.Copy.budget(x, L7, f, es), bud, Qc, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    hbud_copy, tcopy,
    s8 => q0 => rt.ex_elim(U32,
      nr => &L8:List<&2, U32> -> {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
        Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
        R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
        Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f))) &&
        R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f)))) &&
        Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s8, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, nr => q1 => rt.ex_elim(List<&2, U32>,
        L8 => {I.Mb.is(Lg.Reg(s8, Mc.R.n()), nr) &&
          Hp.H(x, s8, L8, [Hp.Rt{nr, 0n, u}, Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, es}]) &&
          R.Kept(s7, s8, L7, Con{Mc.R.n(), Mc.M.copy.scr()}) &&
          Nat.is_le(List.length(&2, U32, L8), Nat.add(List.length(&2, U32, L7), Pg.Term.size(f))) &&
          R.Hw(s7, s8, Hp.Cx.fi(x), Nat.add(List.length(&2, U32, L7), Nat.add(1n, Pg.Term.size(f)))) &&
          Nat.is_le(R.Stat(s8), R.Stat(s7)) == True{} : Bool},
        Lg.Tot(Mc.M.do([Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()), Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s8, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
        q1, L8 => hc => rt.let.after_copy(x, st, s0, v, cf, f, fs, na, s7, s8, L7, nr, L8, bud, ef1, ef_7, hrz7, hwa7, hhw7, hk2, hstat7, hc))))

def rt.let.after_pop(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +cf: U32, +f: Bk.Term, +b: Bk.Term,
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
  Lg.Tot(Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s6, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}, A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}}),
    Mv.Halt(A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}})):
  +fr = {A.AF{A.FK.let{}, q, k, f, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +u = A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}])
  +hH6s = Hp.h.rts_swap(x, s6, L6, [], Hp.Rt{cf, 1n, f}, Hp.Rt{foc, 0n, v}, [], fs, [], hH6)
  +hk1 = N.le_trans(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, L6), 1n+List.length(&2, U32, Hp.V.Live(st)), hl6), rt.need_ge_1(x, st, s0, iv))
  +hbud_one = rt.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L6), hk1)
  tone = R.one.spec(x, s6, L6, [Hp.Rt{cf, 1n, f}], fs, [], Mc.R.focus(), foc, v, hH6s, hrfoc6, {==})
  -Qo = {s7 => &na:U32 -> &L7:List<&2, U32> -> {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
    I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
    R.Kept(s6, s7, L6, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
    R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(Mc.M.one(Mc.R.focus()),
    Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
      Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
    s6, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)), bud, Qo,
    Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
    hbud_one, tone,
    s7 => q0 => rt.ex_elim(U32,
      na => &L7:List<&2, U32> -> {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
        I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
        R.Kept(s6, s7, L6, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
        R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
      Lg.Tot(Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
        s7, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
      q0, na => q1 => rt.ex_elim(List<&2, U32>,
        L7 => {I.Mb.is(Lg.Reg(s7, Mc.R.wa()), na) && I.Mb.is(Lg.Reg(s7, Mc.R.cenv()), na) &&
          I.Mb.is(Lg.Reg(s7, Mc.R.clen()), 1) && Hp.H(x, s7, L7, [Hp.Rt{cf, 1n, f}], fs, [Hp.Ch{na, [A.Ag{Bk.Quan.Q0{}, False{}, v}]}]) &&
          R.Kept(s6, s7, L6, Mc.M.one.scr()) && Nat.is_le(List.length(&2, U32, L7), 1n+List.length(&2, U32, L6)) &&
          R.Hw(s6, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L6)) && Nat.is_le(R.Stat(s7), R.Stat(s6)) == True{} : Bool},
        Lg.Tot(Mc.M.do([Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          s7, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
        q1, L7 => ho => rt.let.after_one(x, st, v, q, k, cf, f, b, fs, s6, s7, L6, na, L7, iv, ef1, ef_6, enx6, hl6, hrz6, hstat6, ho))))

def rt.let.after_when(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +f: Bk.Term, +b: Bk.Term,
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
  Lg.Tot(Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
    Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
    Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    sw, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.let{}, q, k, f, b}, fs}},
      A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs})),
    Mv.Halt(A.AM.need(El.Quan.fits(q, v), A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}))):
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
  rt.tot_nop(Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, o), Mv.Halt(o),
    K.bool.case(El.Quan.fits(q, v),
      Lg.Tot(Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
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
        pp = R.pop.spec(x, sz, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hHz)
        -Qp = {s6 => &L6:List<&2, U32> -> {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
          R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool} : Cr.Cir.State -> Type}
        tpop = rt.tot_bind(Mc.M.pop(),
          Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
            Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
          sz, 0n, bud, Qp, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
          rt.nat.le_0(bud), pp,
          s6 => q0 => rt.ex_elim(List<&2, U32>,
            L6 => {Hp.H(x, s6, L6, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool},
            Lg.Tot(Mc.M.do([Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
              s6, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}})),
            q0, L6 => p0 => (
            +p = {p0 : {Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)) && Nat.is_le(R.Stat(s6), R.Stat(sz)) == True{} : Bool}}
            +p4 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), Nat.is_le(R.Stat(s6), R.Stat(sz)), p)
            +p3 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), p4)
            +p2 = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()), R.Shrunk(L6, L), p3)
            +hsh6 = K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) &&
              R.Kept(sz, s6, L6, Mc.M.pop.scr()), R.Shrunk(L6, L), p3)
            +hl6 = K.bool.and_r(R.Live.sub(L6, L), Nat.is_le(List.length(&2, U32, L6), List.length(&2, U32, L)), hsh6)
            +hH6a = K.bool.and_l(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
              R.Kept(sz, s6, L6, Mc.M.pop.scr()), p2)
            +hH6 = Equal.trans(Bool, Hp.H(x, s6, L6, [Hp.Rt{cf, 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
              Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []), True{},
              Equal.cong(U32, Bool, z => Hp.H(x, s6, L6, [Hp.Rt{z, 1n, f}, Hp.Rt{foc, 0n, v}], fs, []), cf, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())),
                Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), cf, ecfz)), hH6a)
            +hsame6 = K.bool.and_r(Hp.Agree(L6, Lg.St.cells(sz), Lg.St.cells(s6)), R.Same(sz, s6, Mc.M.pop.scr()),
              K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []),
                R.Kept(sz, s6, L6, Mc.M.pop.scr()), p2))
            +hrfoc6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.focus()), Lg.Reg(sz, Mc.R.focus()), Some{foc}, rt.same.reg(sz, s6, Mc.M.pop.scr(), Mc.R.focus(), hsame6, {==}), hrfocz)
            +hrz6 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6, Mc.R.z()), Lg.Reg(sz, Mc.R.z()), Some{cf}, rt.same.reg(sz, s6, Mc.M.pop.scr(), Mc.R.z(), hsame6, {==}), hrzz)
            +enx6 = Equal.trans(U32, Lg.St.next(s6), Lg.St.next(sz), Lg.St.next(st),
              SB.U32.eq(Lg.St.next(s6), Lg.St.next(sz), K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L), U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), p4)), hnxz)
            +ef_6 = Equal.trans(U32, Lg.St.first(s6), Lg.St.first(sz), Lg.St.first(st), rt.same.first(sz, s6, Mc.M.pop.scr(), hsame6), hfiz)
            +hstat6 = Equal.trans(Bool, Nat.is_le(Me.Stat(s6), Me.Stat(st)), Nat.is_le(Me.Stat(s6), Me.Stat(sz)), True{},
              Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s6), z), Me.Stat(st), Me.Stat(sz), Equal.sym(Nat, Me.Stat(sz), Me.Stat(st), hstatz)),
              K.bool.and_r(Hp.H(x, s6, L6, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(sz), Lg.St.reg(sz, Mc.R.sp())), 1n, f}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(sz, s6, L6, Mc.M.pop.scr()) && R.Shrunk(L6, L) && U32.is_eq(Lg.St.next(s6), Lg.St.next(sz)), Nat.is_le(R.Stat(s6), R.Stat(sz)), p))
            rt.let.after_pop(x, st, v, q, k, cf, f, b, fs, foc, s6, L6, iv, ef1, ef_6, enx6, hl6, hH6, hrfoc6, hrz6, hstat6))))
        %Equal.sym(A.AO, o, A.AO.next{A.AS{False{}, u, fs}}, eo) :
          Lg.Tot(Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
        Lg.tot.if(Mc.M.g(Mc.R.wok()), body, Mc.M.halt(2), sw, bud,
          Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
          1, hw1,
          rt.tot_set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h())),
            Mc.M.do([Mc.M.pop(), Mc.M.one(Mc.R.focus()), Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]),
            sw, bud, Mv.Next(x, st, s0, A.AO.next{A.AS{False{}, u, fs}}), Mv.Halt(A.AO.next{A.AS{False{}, u, fs}}),
            cf, he_z, lt_zw, tpop))),
      hf => (
        +hw0 = Equal.trans(Maybe<&2, U32>, Lg.Reg(sw, Mc.R.wok()), Some{Bool.to_u32(El.Quan.fits(q, v))}, Some{0},
          hwok, Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, El.Quan.fits(q, v), False{}, hf))
        +eo = Equal.cong(Bool, A.AO, z => A.AM.need(z, A.AS{False{}, u, fs}), El.Quan.fits(q, v), False{}, hf)
        %Equal.sym(A.AO, o, A.AO.halt{2, []}, eo) :
          Lg.Tot(Mc.M.need(Mc.M.g(Mc.R.wok()), body), sw, bud, Mv.Next(x, st, s0, _), Mv.Halt(_))
        Lg.tot.if(Mc.M.g(Mc.R.wok()), body, Mc.M.halt(2), sw, bud,
          Mv.Next(x, st, s0, A.AO.halt{2, []}), Mv.Halt(A.AO.halt{2, []}),
          0, hw0, Lg.tot.of_wp(Mc.M.halt(2), sw, bud, _ => z => Mv.Next(x, st, s0, A.AO.halt{2, []}, z), Mv.Halt(A.AO.halt{2, []}), {==})))))

def rt.let.when_q(q: Bk.Quan, +x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +k: Bool, +f: Bk.Term, +b: Bk.Term,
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
  Lg.Tot(Mc.M.do([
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
      +s4 = Lg.St.set(rt.st3(st, 35, 0), Mc.R.wok(), 1)
      +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q0{}, k, f, b}, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +o = {A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}} : A.AO}
      +he_q = rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 0, 2, hrq4, {==})
      tw = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s4 : Cr.Cir.State}, Lg.No, 0, he_q,
        Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, s4, 0n, _ => z => {z == s4 : Cr.Cir.State}, Lg.No, {==}))
      rt.tot_bind(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s4 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s4, esw) :
            Lg.Tot(Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(x, st, v, Bk.Quan.Q0{}, k, f, b, fs, s4, iv, ef1, hH4, hrwok4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4)))
    case Bk.Quan.Q1{}:
      +s4 = Lg.St.set(rt.st3(st, 35, 1), Mc.R.wok(), 1)
      +s0 = {A.AS{True{}, v, Con{A.AF{A.FK.let{}, Bk.Quan.Q1{}, k, f, b}, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +o = {A.AO.next{A.AS{False{}, A.AM.copy(f, [A.Ag{Bk.Quan.Q0{}, False{}, v}]), fs}} : A.AO}
      +he_q = rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 1, 2, hrq4, {==})
      tw = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s4 : Cr.Cir.State}, Lg.No, 0, he_q,
        Lg.tot.of_wp(Cr.Cir.Stmt.nop{}, s4, 0n, _ => z => {z == s4 : Cr.Cir.State}, Lg.No, {==}))
      rt.tot_bind(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s4 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s4, esw) :
            Lg.Tot(Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(x, st, v, Bk.Quan.Q1{}, k, f, b, fs, s4, iv, ef1, hH4, hrwok4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4)))
    case Bk.Quan.Q2{}:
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
      +he_q = rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.q()), Mc.M.c(2), s4, 2, 2, hrq4, {==})
      tw = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), Cr.Cir.Stmt.nop{},
        s4, 0n, sw => {sw == s5 : Cr.Cir.State}, Lg.No, 1, he_q,
        Lg.tot.of_wp(Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data())), s4, 0n, _ => z => {z == s5 : Cr.Cir.State}, Lg.No,
          Lg.wp.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()), s4, 0n, _ => z => {z == s5 : Cr.Cir.State}, Lg.No,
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
      rt.tot_bind(Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
        Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
          Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
          Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
          Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
        s4, 0n, bud, sw => {sw == s5 : Cr.Cir.State}, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), tw,
        sw => esw => (
          %Equal.sym(Cr.Cir.State, sw, s5, esw) :
            Lg.Tot(Mc.M.do([Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
              Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
              Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
              Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
              _, bud, Mv.Next(x, st, s0, o), Mv.Halt(o))
          rt.let.after_when(x, st, v, Bk.Quan.Q2{}, k, f, b, fs, s5, iv, ef1, hH5, hrwok5, hrh5, hrfoc5, hrsp5, em5, hcell5, hnx5, hfi5, hstat5)))

def Mv.mv.ret.let(x, st, v, q, k, f, b, fs, iv):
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
  +ht = rt.st3.reg_tag(st, 35, qv, hn)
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
      rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.focus(), lt_wok3, {==}), rt.st3.reg(st, 35, qv, Mc.R.focus(), hn, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hrsp4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.sp()), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.reg.set_ne(s3, Mc.R.wok(), 1, Mc.R.sp(), lt_wok3, {==}), rt.st3.reg(st, 35, qv, Mc.R.sp(), hn, {==}, {==}, {==}))
  +em4 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(s4), Lg.St.cells(s3), Lg.St.cells(st), Lg.cells.set(s3, Mc.R.wok(), 1), rt.st3.cells(st, 35, qv))
  +hcell4 = Equal.trans(Bool, Lg.St.is_cell(s4, sp), Lg.St.is_cell(s3, sp), True{},
    rt.is_cell.set(s3, Mc.R.wok(), 1, sp),
    Equal.trans(Bool, Lg.St.is_cell(s3, sp), Lg.St.is_cell(st, sp), True{}, rt.st3.is_cell(st, 35, qv, sp), hcell))
  +hnx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.wok(), 1), rt.st3.next(st, 35, qv))
  +hfi4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.wok(), 1), rt.st3.first(st, 35, qv))
  +hstat4 = Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), rt.stat.set(s3, Mc.R.wok(), 1), rt.st3.stat(st, 35, qv))
  tlet = rt.tot_set(Mc.R.wok(), Mc.M.c(1),
    Mc.M.do([
      Mc.M.when(Mc.M.eq(Mc.M.g(Mc.R.q()), Mc.M.c(2)), Mc.M.set(Mc.R.wok(), Mc.M.flag(Mc.M.g(Mc.R.focus()), Mc.F.data()))),
      Mc.M.need(Mc.M.g(Mc.R.wok()), Mc.M.do([
        Mc.M.set(Mc.R.z(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.one(Mc.R.focus()),
        Mc.M.copy(Mc.R.n(), Mc.R.z()), Mc.M.release.arg(Mc.R.wa()), Mc.M.dec(Mc.R.z()),
        Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n())), Mc.M.set(Mc.R.mode(), Mc.M.c(0))]))]),
    s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), 1, {==}, lt_wok3,
    rt.let.when_q(q, x, st, v, k, f, b, fs, iv, ef1, hH4, hrwok4, hrq4, hrh4, hrfoc4, hrsp4, em4, hcell4, hnx4, hfi4, hstat4))
  rt.enter(x, st, v, A.FK.let{}, q, k, f, b, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv,
    rt.branch.let(s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ht, tlet))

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

def rt.v_tm_eq_size_go(tg: Nat, +f1: Nat, +f2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat,
  +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.build(tg, x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)), e => Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), e)) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.build(tg, x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)), e => Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), e)) == Some{t2} : Maybe<&2, Bk.Term>},
  rec2: @+da1: Nat -> @+da2: Nat -> @+a1: Bk.Term -> @+a2: Bk.Term ->
    @+ea1: {Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), da1) == Some{a1} : Maybe<&2, Bk.Term>} ->
    @+ea2: {Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), da2) == Some{a2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(a1) == Pg.Term.size(a2) : Nat},
  rec3: @+db1: Nat -> @+db2: Nat -> @+b1: Bk.Term -> @+b2: Bk.Term ->
    @+eb1: {Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), db1) == Some{b1} : Maybe<&2, Bk.Term>} ->
    @+eb2: {Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), db2) == Some{b2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(b1) == Pg.Term.size(b2) : Nat},
  rec4: @+du1: Nat -> @+du2: Nat -> @+u1: Bk.Term -> @+u2: Bk.Term ->
    @+eu1: {Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), du1) == Some{u1} : Maybe<&2, Bk.Term>} ->
    @+eu2: {Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), du2) == Some{u2} : Maybe<&2, Bk.Term>} -> {Pg.Term.size(u1) == Pg.Term.size(u2) : Nat}) ->
  {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match tg:
    case 0n:
      +s1 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t1, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))},
        Equal.sym(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t1, rt.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d1, U32.to_nat(Hp.Fd(2n, m, c)))}, t1, e1)))
      +s2 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t2, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))},
        Equal.sym(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}, t2, rt.some_inj(Bk.Term, Bk.Term.Var{Bool.pick(Nat, U32.is_zero(Hp.Fv(m, c)), d2, U32.to_nat(Hp.Fd(2n, m, c)))}, t2, e2)))
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2), s1, Equal.sym(Nat, Pg.Term.size(t2), 1n, s2))
    case 1n:
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2),
        rt.v_ref_some(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t1, e1),
        Equal.sym(Nat, Pg.Term.size(t2), 1n, rt.v_ref_some(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t2, e2)))
    case 2n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.Ann{a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, d1, d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(d1, d2))
    case 3n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.Let{Hp.V.quan(Hp.Qn(m, c)), a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, 1n+d1, d2, 1n+d2, t1, t2, e1, e2, rec2(d1, d2), rec3(1n+d1, 1n+d2))
    case 4n:
      rt.v_tm_eq_size_mk1(a => Bk.Term.Typ{a}, a1 => a2 => sa => Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), sa),
        f1, f2, x, m, Hp.Fd(2n, m, c), d1, d2, t1, t2, e1, e2, rec2(d1, d2))
    case 5n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.Min{a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, d1, d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(d1, d2))
    case 6n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.All{Hp.V.quan(Hp.Qn(m, c)), a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, 1n+d1, d2, 1n+d2, t1, t2, e1, e2, rec2(d1, d2), rec3(1n+d1, 1n+d2))
    case 7n:
      rt.v_tm_eq_size_mk1(a => Bk.Term.Lam{Hp.V.quan(Hp.Qn(m, c)), a}, a1 => a2 => sa => Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), sa),
        f1, f2, x, m, Hp.Fd(2n, m, c), 1n+d1, 1n+d2, t1, t2, e1, e2, rec2(1n+d1, 1n+d2))
    case 8n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.App{Hp.V.quan(Hp.Qn(m, c)), a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, d1, d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(d1, d2))
    case 9n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.Sig{Hp.V.quan(Hp.Qn(m, c)), a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, 1n+d1, d2, 1n+d2, t1, t2, e1, e2, rec2(d1, d2), rec3(1n+d1, 1n+d2))
    case 10n:
      rt.v_tm_eq_size_mk2(a => b => Bk.Term.Tup{Hp.V.quan(Hp.Qn(m, c)), a, b}, a1 => a2 => b1 => b2 => sa => sb => rt.add2_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), sa, sb),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), d1, d1, d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(d1, d2))
    case 11n:
      rt.v_tm_eq_size_mk1(a => Bk.Term.Prj{a}, a1 => a2 => sa => Equal.cong(Nat, Nat, z => 1n+z, Pg.Term.size(a1), Pg.Term.size(a2), sa),
        f1, f2, x, m, Hp.Fd(2n, m, c), d1, d2, t1, t2, e1, e2, rec2(d1, d2))
    case 12n:
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2),
        rt.v_enu_some(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t1, e1),
        Equal.sym(Nat, Pg.Term.size(t2), 1n, rt.v_enu_some(U32.is_le(c, Hp.Cx.im(x)), Hp.V.img.at(Hp.Cx.img(x), c), t2, e2)))
    case 13n:
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2),
        rt.v_lab_size_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t1, e1),
        Equal.sym(Nat, Pg.Term.size(t2), 1n, rt.v_lab_size_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), t2, e2)))
    case 14n:
      p1 = rt.v_mat_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d1), Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d1), t1, e1)
      p2 = rt.v_mat_some(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d2), Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d2), t2, e2)
      rt.ex_elim(Bk.Term, a1 => &b1:Bk.Term -> ({Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d1) == Some{a1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d1) == Some{b1} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t1) == 1n+Nat.add(Pg.Term.size(a1), Pg.Term.size(b1)) : Nat})),
        {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, p1, a1 => q1 =>
        rt.ex_elim(Bk.Term, b1 => ({Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), d1) == Some{a1} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), d1) == Some{b1} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t1) == 1n+Nat.add(Pg.Term.size(a1), Pg.Term.size(b1)) : Nat})),
          {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, q1, b1 => r1 =>
          rt.ex_elim(Bk.Term, a2 => &b2:Bk.Term -> ({Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d2) == Some{a2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d2) == Some{b2} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t2) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat})),
            {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, p2, a2 => q2 =>
            rt.ex_elim(Bk.Term, b2 => ({Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), d2) == Some{a2} : Maybe<&2, Bk.Term>} & ({Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), d2) == Some{b2} : Maybe<&2, Bk.Term>} & {Pg.Term.size(t2) == 1n+Nat.add(Pg.Term.size(a2), Pg.Term.size(b2)) : Nat})),
              {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, q2, b2 => r2 =>
              rt.v_tm_eq_size_mat_k(f1, f2, x, m, Hp.Fd(3n, m, c), Hp.Fd(4n, m, c), d1, d2, t1, t2, a1, b1, a2, b2, rec3(d1, d2), rec4(d1, d2), r1, r2)))))
    case 15n:
      +s1 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t1, Bk.Term.Efq{}, Equal.sym(Bk.Term, Bk.Term.Efq{}, t1, rt.some_inj(Bk.Term, Bk.Term.Efq{}, t1, e1)))
      +s2 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t2, Bk.Term.Efq{}, Equal.sym(Bk.Term, Bk.Term.Efq{}, t2, rt.some_inj(Bk.Term, Bk.Term.Efq{}, t2, e2)))
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2), s1, Equal.sym(Nat, Pg.Term.size(t2), 1n, s2))
    case 16n:
      rt.v_tm_eq_size_mk3(a => b => u => Bk.Term.Eql{a, b, u}, a1 => a2 => b1 => b2 => u1 => u2 => sa => sb => su => rt.add3_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), Pg.Term.size(u1), Pg.Term.size(u2), sa, sb, su),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), Hp.Fd(4n, m, c), d1, d1, d1, d2, d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(d1, d2), rec4(d1, d2))
    case 17n:
      +s1 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t1, Bk.Term.Rfl{}, Equal.sym(Bk.Term, Bk.Term.Rfl{}, t1, rt.some_inj(Bk.Term, Bk.Term.Rfl{}, t1, e1)))
      +s2 = Equal.cong(Bk.Term, Nat, z => Pg.Term.size(z), t2, Bk.Term.Rfl{}, Equal.sym(Bk.Term, Bk.Term.Rfl{}, t2, rt.some_inj(Bk.Term, Bk.Term.Rfl{}, t2, e2)))
      Equal.trans(Nat, Pg.Term.size(t1), 1n, Pg.Term.size(t2), s1, Equal.sym(Nat, Pg.Term.size(t2), 1n, s2))
    case 18n:
      rt.v_tm_eq_size_mk3(a => b => u => Bk.Term.Rwt{a, b, u}, a1 => a2 => b1 => b2 => u1 => u2 => sa => sb => su => rt.add3_cong(Pg.Term.size(a1), Pg.Term.size(a2), Pg.Term.size(b1), Pg.Term.size(b2), Pg.Term.size(u1), Pg.Term.size(u2), sa, sb, su),
        f1, f2, x, m, Hp.Fd(2n, m, c), Hp.Fd(3n, m, c), Hp.Fd(4n, m, c), d1, 2n+d1, d1, d2, 2n+d2, d2, t1, t2, e1, e2, rec2(d1, d2), rec3(2n+d1, 2n+d2), rec4(d1, d2))
    case 19n+_:
      Empty.absurd({Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, (%e1 : K.maybe.T(Bk.Term, _); Unit{}))

def rt.v_tm_eq_size(g1: Nat, g2: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d1: Nat, +d2: Nat,
  +t1: Bk.Term, +t2: Bk.Term,
  +e1: {Hp.V.tm(g1, x, m, c, d1) == Some{t1} : Maybe<&2, Bk.Term>},
  +e2: {Hp.V.tm(g2, x, m, c, d2) == Some{t2} : Maybe<&2, Bk.Term>}) -> {Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}:
  match g1 g2:
    case 0n _:
      Empty.absurd({Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, (%e1 : K.maybe.T(Bk.Term, _); Unit{}))
    case _ 0n:
      Empty.absurd({Pg.Term.size(t1) == Pg.Term.size(t2) : Nat}, (%e2 : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f1 1n++f2:
      +b1 = rt.v_tm_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d1, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f1, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f1, x, m, Hp.Fd(4n, m, c), e)),
        x, m, c, d1, t1, e1)
      +b2 = rt.v_tm_keep_some(U32.is_zero(c),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d2, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f2, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f2, x, m, Hp.Fd(4n, m, c), e)),
        x, m, c, d2, t2, e2)
      rt.v_tm_eq_size_go(U32.to_nat(Hp.Tg(m, c)), f1, f2, x, m, c, d1, d2, t1, t2, b1, b2,
        da1 => da2 => a1 => a2 => ea1 => ea2 => rt.v_tm_eq_size(f1, f2, x, m, Hp.Fd(2n, m, c), da1, da2, a1, a2, ea1, ea2),
        db1 => db2 => b1 => b2 => eb1 => eb2 => rt.v_tm_eq_size(f1, f2, x, m, Hp.Fd(3n, m, c), db1, db2, b1, b2, eb1, eb2),
        du1 => du2 => u1 => u2 => eu1 => eu2 => rt.v_tm_eq_size(f1, f2, x, m, Hp.Fd(4n, m, c), du1, du2, u1, u2, eu1, eu2))

def rt.chk.not_build(+x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  +hc: {Hp.V.chk(x, m, c, d, t) == True{} : Bool}) -> {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}:
  +c6 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t) && Hp.V.fv.ok(m, c), Hp.V.st.ok(m, c), hc)
  +c5 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t) &&
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), Hp.V.fv.ok(m, c), c6)
  +c4 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})) && Hp.V.q.ok(Hp.Qn(m, c), t),
    Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m, c)), Hp.Fd(2n, m, c), d, t), c5)
  +c3 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)) &&
    (Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{})), Hp.V.q.ok(Hp.Qn(m, c), t), c4)
  +c2 = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())) && Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)),
    Bool.not(Hp.Fl(m, c, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), t, False{}), c3)
  +nb = K.bool.and_l(Bool.not(Hp.Fl(m, c, Mc.F.build())), Hp.V.beq(Hp.Fl(m, c, Mc.F.data()), El.Term.is_data(t)), c2)
  K.bool.case(Hp.Fl(m, c, Mc.F.build()), {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
    ht => K.bool.ff({Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}, (%ht : {Bool.not(_) == True{} : Bool}; nb)),
    hf => hf)

def rt.v_mask_not_build(+m: Cr.Cir.Cells, +c: U32, +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool}) ->
  {Hp.V.mask(m, c) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}:
  %Equal.sym(Bool, Hp.Fl(m, c, Mc.F.build()), False{}, hnb) :
    {Bool.pick(U32, _, U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), U32.not(U32.shrn(U32.and(Hp.Fd(0n, m, c), 57344), 13n))), Hs.Tbl.mask(Hp.Tg(m, c))) == Hs.Tbl.mask(Hp.Tg(m, c)) : U32}
  {==}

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

def rt.kid_some_lt_3(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 2)) == False{} : Bool}) ->
  &u:Bk.Term -> ({Hp.V.kid(t, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))):
  match t:
    case Bk.Term.Var{+n}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Var{n}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ref{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Ref{s}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ann{+a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Let{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Typ{+a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Typ{a}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Typ{a}))), hk)
    case Bk.Term.Min{+a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.All{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Lam{+q, +a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Lam{q, a}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Lam{q, a}))), hk)
    case Bk.Term.App{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Sig{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Tup{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Prj{+a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Prj{a}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Prj{a}))), hk)
    case Bk.Term.Enu{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Enu{s}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Lab{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Lab{s}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Mat{_, +a, +b}: Tuple{a, Tuple{{==}, N.le_add_r(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Efq{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Efq{}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Eql{+a, +b, +u}: Tuple{b, Tuple{{==}, N.le_trans(Pg.Term.size(b), Nat.add(Pg.Term.size(b), Pg.Term.size(u)), Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))), N.le_add_r(Pg.Term.size(b), Pg.Term.size(u)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))))}}
    case Bk.Term.Rfl{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Rfl{}, 3n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Rwt{+a, +b, +u}: Tuple{b, Tuple{{==}, N.le_trans(Pg.Term.size(b), Nat.add(Pg.Term.size(b), Pg.Term.size(u)), Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))), N.le_add_r(Pg.Term.size(b), Pg.Term.size(u)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))))}}

def rt.kid_some_lt_4(t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 4)) == False{} : Bool}) ->
  &u:Bk.Term -> ({Hp.V.kid(t, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))):
  match t:
    case Bk.Term.Var{+n}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Var{n}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ref{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Ref{s}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Ann{+a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Ann{a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Ann{a, b}))), hk)
    case Bk.Term.Let{+q, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Let{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Let{q, a, b}))), hk)
    case Bk.Term.Typ{+a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Typ{a}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Typ{a}))), hk)
    case Bk.Term.Min{+a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Min{a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Min{a, b}))), hk)
    case Bk.Term.All{+q, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.All{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.All{q, a, b}))), hk)
    case Bk.Term.Lam{+q, +a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Lam{q, a}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Lam{q, a}))), hk)
    case Bk.Term.App{+q, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.App{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.App{q, a, b}))), hk)
    case Bk.Term.Sig{+q, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Sig{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Sig{q, a, b}))), hk)
    case Bk.Term.Tup{+q, +a, +b}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Tup{q, a, b}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Tup{q, a, b}))), hk)
    case Bk.Term.Prj{+a}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Prj{a}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(Bk.Term.Prj{a}))), hk)
    case Bk.Term.Enu{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Enu{s}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Lab{+s}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Lab{s}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Mat{_, +a, +b}: Tuple{b, Tuple{{==}, N.le_add_l(Pg.Term.size(a), Pg.Term.size(b))}}
    case Bk.Term.Efq{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Efq{}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Eql{+a, +b, +u}: Tuple{u, Tuple{{==}, N.le_trans(Pg.Term.size(u), Nat.add(Pg.Term.size(b), Pg.Term.size(u)), Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))), N.le_add_l(Pg.Term.size(b), Pg.Term.size(u)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))))}}
    case Bk.Term.Rfl{}: K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(Bk.Term.Rfl{}, 4n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), 1n)), hk)
    case Bk.Term.Rwt{+a, +b, +u}: Tuple{u, Tuple{{==}, N.le_trans(Pg.Term.size(u), Nat.add(Pg.Term.size(b), Pg.Term.size(u)), Nat.add(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))), N.le_add_l(Pg.Term.size(b), Pg.Term.size(u)), N.le_add_l(Pg.Term.size(a), Nat.add(Pg.Term.size(b), Pg.Term.size(u))))}}

def rt.kid_some_lt_k(k: Nat, +t: Bk.Term, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  &u:Bk.Term -> ({Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))):
  match k:
    case 0n:
      K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(t, 0n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))),
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, rt.u32.and_zero_r(Hs.Tbl.mask(Hp.V.tag(t))))), hk))
    case 1n:
      K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(t, 1n) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))),
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, rt.u32.and_zero_r(Hs.Tbl.mask(Hp.V.tag(t))))), hk))
    case 2n:
      rt.kid_some_lt_2(t, hk)
    case 3n:
      rt.kid_some_lt_3(t, hk)
    case 4n:
      rt.kid_some_lt_4(t, hk)
    case 5n+p:
      K.bool.tf(&u:Bk.Term -> ({Hp.V.kid(t, 5n+p) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))),
        Equal.trans(Bool, True{}, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), False{},
          Equal.sym(Bool, U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0)), True{},
            Equal.cong(U32, Bool, z => U32.is_zero(z), U32.and(Hs.Tbl.mask(Hp.V.tag(t)), 0), 0, rt.u32.and_zero_r(Hs.Tbl.mask(Hp.V.tag(t))))), hk))

def rt.kid_some_lt(+t: Bk.Term, +k: Nat, +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}) ->
  &u:Bk.Term -> ({Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))):
  rt.kid_some_lt_k(k, t, hk)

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

def rt.v_tm_in_cells_kid(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +k: Nat, +w: U32,
  +et: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hm: {K.Mem(Hp.V.cells(f, m, Hp.Fd(k, m, c)), w) == True{} : Bool},
  rec: @+u: Bk.Term -> @+eu: {Hp.V.tm(f, x, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == Some{u} : Maybe<&2, Bk.Term>} ->
    &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(u)))) ->
  &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))):
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, et)
  +hkt = {(%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(k))) == False{} : Bool}; hk) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(k))) == False{} : Bool}}
  +ekid = Hp.view.kid(f, x, m, c, d, k, t, et, hk)
  rt.ex_elim(Bk.Term, u => ({Hp.V.kid(t, k) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))),
    &g:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))),
    rt.kid_some_lt(t, k, hkt), u => p => rt.v_tm_in_cells_kid_k(f, x, m, c, d, t, k, w, u, ekid, hm, rec(u), p))

def rt.v_tm_in_cells(g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +w: U32,
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hm: {K.Mem(Hp.V.cells(g, m, c), w) == True{} : Bool}) ->
  &g2:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g2, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))):
  match g:
    case 0n:
      Empty.absurd(&g2:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g2, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))),
        (%et : K.maybe.T(Bk.Term, _); Unit{}))
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +hnb = rt.chk.not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, et))
      +emk = rt.v_mask_not_build(m, c, hnb)
      +hm2 = {(%emk : {K.Mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, w) == True{} : Bool}; hm) :
        {K.Mem(Con{c, Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, w) == True{} : Bool}}
      -G = {&g2:Nat -> &dw:Nat -> &tw:Bk.Term -> ({Hp.V.tm(g2, x, m, w, dw) == Some{tw} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tw), Pg.Term.size(t))) : Type}
      K.bool.case(U32.is_eq(c, w), G,
        heq => (
          +ecw = SB.U32.eq(c, w, heq)
          +etw = {(%ecw : {Hp.V.tm(1n+f, x, m, _, d) == Some{t} : Maybe<&2, Bk.Term>}; et) : {Hp.V.tm(1n+f, x, m, w, d) == Some{t} : Maybe<&2, Bk.Term>}}
          Tuple{1n+f, Tuple{d, Tuple{t, Tuple{etw, N.le_refl(Pg.Term.size(t))}}}}),
        hne => (
          +hrest = {(%hne : {Bool.or(_, K.Mem(Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), w)) == True{} : Bool}; hm2) :
            {K.Mem(Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), w) == True{} : Bool}}
          rt.mem_v_app_elim(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
            w, G, hrest,
            hb2 => hm_2 => rt.v_tm_in_cells_kid(f, x, m, c, d, t, 2n, w, et, hb2, hm_2, u => eu => rt.v_tm_in_cells(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, w, eu, hm_2)),
            hr2 => rt.mem_v_app_elim(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
              w, G, hr2,
              hb3 => hm_3 => rt.v_tm_in_cells_kid(f, x, m, c, d, t, 3n, w, et, hb3, hm_3, u => eu => rt.v_tm_in_cells(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, w, eu, hm_3)),
              hr3 => rt.mem_v_app_elim(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [],
                w, G, hr3,
                hb4 => hm_4 => rt.v_tm_in_cells_kid(f, x, m, c, d, t, 4n, w, et, hb4, hm_4, u => eu => rt.v_tm_in_cells(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, w, eu, hm_4)),
                hr4 => K.bool.ff(G, hr4))))))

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

def rt.v_rc_unfold_kid_go(k: Nat, +f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat,
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +h2: {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  match k:
    case 2n:
      +ha = K.bool.and_l(Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
        Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        K.bool.and_l(Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
          Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), h2))
      (%hk : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; ha)
    case 3n:
      +ha = K.bool.and_r(Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
        Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        K.bool.and_l(Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
          Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
          Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), h2))
      (%hk : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; ha)
    case 4n:
      +ha = K.bool.and_r(Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
        Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
        Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))), h2)
      (%hk : {Bool.or(_, Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}; ha)
    case 0n: K.bool.tf({Hp.V.rc(f, m, Hp.Fd(0n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 0n))) == True{} : Bool}, (%Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, c))) : {U32.is_zero(_) == False{} : Bool}; hk))
    case 1n: K.bool.tf({Hp.V.rc(f, m, Hp.Fd(1n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 1n))) == True{} : Bool}, (%Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, c))) : {U32.is_zero(_) == False{} : Bool}; hk))
    case 5n+p: K.bool.tf({Hp.V.rc(f, m, Hp.Fd(5n+p, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 5n+p))) == True{} : Bool}, (%Hs.mask.and_zero(Hs.Tbl.mask(Hp.Tg(m, c))) : {U32.is_zero(_) == False{} : Bool}; hk))

def rt.v_rc_unfold_kid(+f: Nat, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +k: Nat,
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hnz: {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
  +hk: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(k))) == False{} : Bool},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool}) ->
  {Hp.V.rc(f, m, Hp.Fd(k, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), k))) == True{} : Bool}:
  +emk = rt.v_mask_not_build(m, c, hnb)
  +h1 = {(%hnz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hrc) :
    {Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
    Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}}
  +h2 = {(%emk : {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
    Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}; h1) :
    {Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
    Hp.V.rc.kid(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}}
  rt.v_rc_unfold_kid_go(k, f, m, c, d, hk, h2)

def rt.v_build_ext_go(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  -r2a: Nat -> Maybe<&2, Bk.Term>, -r3a: Nat -> Maybe<&2, Bk.Term>, -r4a: Nat -> Maybe<&2, Bk.Term>,
  -r2b: Nat -> Maybe<&2, Bk.Term>, -r3b: Nat -> Maybe<&2, Bk.Term>, -r4b: Nat -> Maybe<&2, Bk.Term>,
  +e0: {Nat.add(d, 0n) == d : Nat}, +e1d: {Nat.add(d, 1n) == 1n+d : Nat}, +e2: {Nat.add(d, 2n) == 2n+d : Nat},
  h2: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 1)) == False{} : Bool} ->
    {r2b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) == r2a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) : Maybe<&2, Bk.Term>},
  h3: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 2)) == False{} : Bool} ->
    {r3b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) == r3a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) : Maybe<&2, Bk.Term>},
  h4: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 4)) == False{} : Bool} ->
    {r4b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 4n))) == r4a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 4n))) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tg, x, m, c, d, q, r2b, r3b, r4b) == Hp.V.build(tg, x, m, c, d, q, r2a, r3a, r4a) : Maybe<&2, Bk.Term>}:
  match tg:
    case 0n: {==}
    case 1n: {==}
    case 2n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.Ann{x0, y0}, r2b(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Ann{x0, y0}, r2a(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Ann{x0, y0}, r2a(d), r3a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Ann{x0, y0}, z, r3b(d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Ann{x0, y0}, r2a(d), z), r3b(d), r3a(d), b))
    case 3n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e1d : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(1n+d) == r3a(1n+d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.Let{q, x0, y0}, r2b(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.Let{q, x0, y0}, r2a(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.Let{q, x0, y0}, r2a(d), r3a(1n+d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Let{q, x0, y0}, z, r3b(1n+d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Let{q, x0, y0}, r2a(d), z), r3b(1n+d), r3a(1n+d), b))
    case 4n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(x0 => Bk.Term.Typ{x0}, z), r2b(d), r2a(d), a)
    case 5n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.Min{x0, y0}, r2b(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Min{x0, y0}, r2a(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Min{x0, y0}, r2a(d), r3a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Min{x0, y0}, z, r3b(d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Min{x0, y0}, r2a(d), z), r3b(d), r3a(d), b))
    case 6n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e1d : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(1n+d) == r3a(1n+d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.All{q, x0, y0}, r2b(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.All{q, x0, y0}, r2a(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.All{q, x0, y0}, r2a(d), r3a(1n+d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.All{q, x0, y0}, z, r3b(1n+d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.All{q, x0, y0}, r2a(d), z), r3b(1n+d), r3a(1n+d), b))
    case 7n:
      +a = {(%e1d : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(1n+d) == r2a(1n+d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(x0 => Bk.Term.Lam{q, x0}, z), r2b(1n+d), r2a(1n+d), a)
    case 8n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.App{q, x0, y0}, r2b(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.App{q, x0, y0}, r2a(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.App{q, x0, y0}, r2a(d), r3a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.App{q, x0, y0}, z, r3b(d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.App{q, x0, y0}, r2a(d), z), r3b(d), r3a(d), b))
    case 9n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e1d : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(1n+d) == r3a(1n+d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.Sig{q, x0, y0}, r2b(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.Sig{q, x0, y0}, r2a(d), r3b(1n+d)), Hp.V.mk2(x0 => y0 => Bk.Term.Sig{q, x0, y0}, r2a(d), r3a(1n+d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Sig{q, x0, y0}, z, r3b(1n+d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Sig{q, x0, y0}, r2a(d), z), r3b(1n+d), r3a(1n+d), b))
    case 10n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, r2b(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, r2a(d), r3b(d)), Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, r2a(d), r3a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, z, r3b(d)), r2b(d), r2a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, r2a(d), z), r3b(d), r3a(d), b))
    case 11n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk1(x0 => Bk.Term.Prj{x0}, z), r2b(d), r2a(d), a)
    case 12n: {==}
    case 13n: {==}
    case 14n:
      +a = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r4b(_) == r4a(_) : Maybe<&2, Bk.Term>}; h4({==})) : {r4b(d) == r4a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3b(d), r4b(d)),
        Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3a(d), r4b(d)), Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3a(d), r4a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), z, r4b(d)), r3b(d), r3a(d), a),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mat(Hp.V.name(Hp.Cx.ks(x), Hp.Fd(2n, m, c)), r3a(d), z), r4b(d), r4a(d), b))
    case 15n: {==}
    case 16n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e0 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(d) == r3a(d) : Maybe<&2, Bk.Term>}}
      +u = {(%e0 : {r4b(_) == r4a(_) : Maybe<&2, Bk.Term>}; h4({==})) : {r4b(d) == r4a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2b(d), r3b(d), r4b(d)),
        Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3b(d), r4b(d)),
        Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3a(d), r4a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, z, r3b(d), r4b(d)), r2b(d), r2a(d), a),
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3b(d), r4b(d)),
          Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3a(d), r4b(d)),
          Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3a(d), r4a(d)),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), z, r4b(d)), r3b(d), r3a(d), b),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Eql{x0, y0, z0}, r2a(d), r3a(d), z), r4b(d), r4a(d), u)))
    case 17n: {==}
    case 18n:
      +a = {(%e0 : {r2b(_) == r2a(_) : Maybe<&2, Bk.Term>}; h2({==})) : {r2b(d) == r2a(d) : Maybe<&2, Bk.Term>}}
      +b = {(%e2 : {r3b(_) == r3a(_) : Maybe<&2, Bk.Term>}; h3({==})) : {r3b(2n+d) == r3a(2n+d) : Maybe<&2, Bk.Term>}}
      +u = {(%e0 : {r4b(_) == r4a(_) : Maybe<&2, Bk.Term>}; h4({==})) : {r4b(d) == r4a(d) : Maybe<&2, Bk.Term>}}
      Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2b(d), r3b(2n+d), r4b(d)),
        Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3b(2n+d), r4b(d)),
        Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3a(2n+d), r4a(d)),
        Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, z, r3b(2n+d), r4b(d)), r2b(d), r2a(d), a),
        Equal.trans(Maybe<&2, Bk.Term>, Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3b(2n+d), r4b(d)),
          Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3a(2n+d), r4b(d)),
          Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3a(2n+d), r4a(d)),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), z, r4b(d)), r3b(2n+d), r3a(2n+d), b),
          Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.mk3(x0 => y0 => z0 => Bk.Term.Rwt{x0, y0, z0}, r2a(d), r3a(2n+d), z), r4b(d), r4a(d), u)))
    case 19n+_: {==}

def rt.v_build_ext(tg: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +q: Bk.Quan,
  -r2a: Nat -> Maybe<&2, Bk.Term>, -r3a: Nat -> Maybe<&2, Bk.Term>, -r4a: Nat -> Maybe<&2, Bk.Term>,
  -r2b: Nat -> Maybe<&2, Bk.Term>, -r3b: Nat -> Maybe<&2, Bk.Term>, -r4b: Nat -> Maybe<&2, Bk.Term>,
  h2: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 1)) == False{} : Bool} ->
    {r2b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) == r2a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 2n))) : Maybe<&2, Bk.Term>},
  h3: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 2)) == False{} : Bool} ->
    {r3b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) == r3a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 3n))) : Maybe<&2, Bk.Term>},
  h4: @+hb: {U32.is_zero(U32.and(Hs.Tbl.mask(U32.from_nat(tg)), 4)) == False{} : Bool} ->
    {r4b(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 4n))) == r4a(Nat.add(d, Hs.Tbl.bind(U32.from_nat(tg), 4n))) : Maybe<&2, Bk.Term>}) ->
  {Hp.V.build(tg, x, m, c, d, q, r2b, r3b, r4b) == Hp.V.build(tg, x, m, c, d, q, r2a, r3a, r4a) : Maybe<&2, Bk.Term>}:
  +e0 = rt.nat.add_zero_r(d)
  +e1 = rt.nat.add_succ_r(d, 0n)
  +e2 = Equal.trans(Nat, Nat.add(d, 2n), 1n+Nat.add(d, 1n), 2n+d, rt.nat.add_succ_r(d, 1n),
    Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, 1n), 1n+d, Equal.trans(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), 1n+d, rt.nat.add_succ_r(d, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, 0n), d, e0))))
  +e1d = Equal.trans(Nat, Nat.add(d, 1n), 1n+Nat.add(d, 0n), 1n+d, e1, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(d, 0n), d, e0))
  rt.v_build_ext_go(tg, x, m, c, d, q, r2a, r3a, r4a, r2b, r3b, r4b, e0, e1d, e2, h2, h3, h4)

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

def rt.v_shrink_cycle_absurd(+f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +pj: U32, +dj: Nat, +u: Bk.Term,
  +et: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +eu: {Hp.V.tm(f, x, m, pj, dj) == Some{u} : Maybe<&2, Bk.Term>},
  hlt: N.Le(1n+Pg.Term.size(u), Pg.Term.size(t)),
  r: &g2:Nat -> &dc:Nat -> &tc:Bk.Term -> ({Hp.V.tm(g2, x, m, c, dc) == Some{tc} : Maybe<&2, Bk.Term>} & N.Le(Pg.Term.size(tc), Pg.Term.size(u)))) ->
  Empty:
  match r:
    case Tuple{+g2, r1}:
      match r1:
        case Tuple{+dc, r2}:
          match r2:
            case Tuple{+tc, r3}:
              match r3:
                case Tuple{+etc, hle}:
                  +eqsz = rt.v_tm_eq_size(g2, 1n+f, x, m, c, dc, d, tc, t, etc, et)
                  +hlt2 = N.le_trans(1n+Pg.Term.size(tc), 1n+Pg.Term.size(u), Pg.Term.size(t), hle, hlt)
                  +hlt3 = {(%eqsz : N.Le(1n+_, Pg.Term.size(t)); hlt2) : N.Le(1n+Pg.Term.size(t), Pg.Term.size(t))}
                  rt.nat.not_lt_self(Pg.Term.size(t), hlt3)

def rt.v_shrink_kid_k2(+kp: Nat, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +pj: U32, +dj: Nat, +u: Bk.Term,
  +eu: {Hp.V.tm(f, x, m, pj, dj) == Some{u} : Maybe<&2, Bk.Term>},
  r: ({Hp.V.tm(kp, x, m, pj, dj) == Some{u} : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, pj, dj) == True{} : Bool})) ->
  ({Hp.V.tm(kp, x, m, pj, dj) == Hp.V.tm(f, x, m, pj, dj) : Maybe<&2, Bk.Term>} & {Hp.V.rc(kp, m, pj, dj) == True{} : Bool}):
  match r:
    case Tuple{+ekp, hrc_kp}:
      Tuple{Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(kp, x, m, pj, dj), Some{u}, Hp.V.tm(f, x, m, pj, dj),
        ekp, Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, pj, dj), Some{u}, eu)), hrc_kp}

def rt.v_shrink_kid_k(+kp: Nat, +S: List<&2, U32>, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +j: Nat, +u: Bk.Term,
  hlenp: N.Le(List.length(&2, U32, rt.remove(S, c)), kp),
  +et: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +ekid: {Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == Hp.V.kid(t, j) : Maybe<&2, Bk.Term>},
  +hrcj: {Hp.V.rc(f, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool},
  +hall_j: {rt.all_mem(Hp.V.cells(f, m, Hp.Fd(j, m, c)), S) == True{} : Bool},
  rec: N.Le(List.length(&2, U32, rt.remove(S, c)), kp) ->
    @+eu: {Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == Some{u} : Maybe<&2, Bk.Term>} ->
    @+hrcu: {Hp.V.rc(f, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool} ->
    @+hallu: {rt.all_mem(Hp.V.cells(f, m, Hp.Fd(j, m, c)), rt.remove(S, c)) == True{} : Bool} ->
    ({Hp.V.tm(kp, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == Some{u} : Maybe<&2, Bk.Term>} &
     {Hp.V.rc(kp, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool}),
  p: {Hp.V.kid(t, j) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))) ->
  ({Hp.V.tm(kp, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) ==
    Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) : Maybe<&2, Bk.Term>} &
   {Hp.V.rc(kp, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool}):
  match p:
    case Tuple{+eku, hlt}:
      +pj = Hp.Fd(j, m, c)
      +dj = Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))
      +eu = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(f, x, m, pj, dj), Hp.V.kid(t, j), Some{u}, ekid, eku)
      +hnotc = K.bool.case(K.Mem(Hp.V.cells(f, m, pj), c), {K.Mem(Hp.V.cells(f, m, pj), c) == False{} : Bool},
        hc_in => Empty.absurd({K.Mem(Hp.V.cells(f, m, pj), c) == False{} : Bool},
          rt.v_shrink_cycle_absurd(f, x, m, c, d, t, pj, dj, u, et, eu, hlt, rt.v_tm_in_cells(f, x, m, pj, dj, u, c, eu, hc_in))),
        hf => hf)
      +hall_j2 = rt.all_mem_remove(Hp.V.cells(f, m, pj), S, c, hall_j, hnotc)
      rt.v_shrink_kid_k2(kp, f, x, m, pj, dj, u, eu, rec(hlenp, eu, hrcj, hall_j2))

def rt.v_shrink_kid(+kp: Nat, +S: List<&2, U32>, +f: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term, +j: Nat,
  hlenp: N.Le(List.length(&2, U32, rt.remove(S, c)), kp),
  +et: {Hp.V.tm(1n+f, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(1n+f, m, c, d) == True{} : Bool},
  +hnb: {Hp.Fl(m, c, Mc.F.build()) == False{} : Bool},
  +hj: {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.Tg(m, c)), Hp.V.bit(j))) == False{} : Bool},
  +hall_j: {rt.all_mem(Hp.V.cells(f, m, Hp.Fd(j, m, c)), S) == True{} : Bool},
  rec: @+u: Bk.Term -> N.Le(List.length(&2, U32, rt.remove(S, c)), kp) ->
    @+eu: {Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == Some{u} : Maybe<&2, Bk.Term>} ->
    @+hrcu: {Hp.V.rc(f, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool} ->
    @+hallu: {rt.all_mem(Hp.V.cells(f, m, Hp.Fd(j, m, c)), rt.remove(S, c)) == True{} : Bool} ->
    ({Hp.V.tm(kp, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == Some{u} : Maybe<&2, Bk.Term>} &
     {Hp.V.rc(kp, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool})) ->
  ({Hp.V.tm(kp, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) ==
    Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) : Maybe<&2, Bk.Term>} &
   {Hp.V.rc(kp, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool}):
  +etg = Hp.view.tag(1n+f, x, m, c, d, t, et)
  +hjt = {(%etg : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(j))) == False{} : Bool}; hj) :
    {U32.is_zero(U32.and(Hs.Tbl.mask(Hp.V.tag(t)), Hp.V.bit(j))) == False{} : Bool}}
  +hnz = K.bool.case(U32.is_zero(Hp.Tg(m, c)), {U32.is_zero(Hp.Tg(m, c)) == False{} : Bool},
    hz => (
      +e0 = K.u32.is_zero_t(Hp.Tg(m, c), hz)
      +hbad = {(%e0 : {U32.is_zero(U32.and(Hs.Tbl.mask(_), Hp.V.bit(j))) == False{} : Bool}; hj) :
        {U32.is_zero(U32.and(0, Hp.V.bit(j))) == False{} : Bool}}
      K.bool.tf({U32.is_zero(Hp.Tg(m, c)) == False{} : Bool}, (%Hs.mask.zero_and(Hp.V.bit(j)) : {U32.is_zero(_) == False{} : Bool}; hbad))),
    hf => hf)
  +ekid = Hp.view.kid(f, x, m, c, d, j, t, et, hj)
  +hrcj = rt.v_rc_unfold_kid(f, m, c, d, j, hnb, hnz, hj, hrc)
  rt.ex_elim(Bk.Term, u => ({Hp.V.kid(t, j) == Some{u} : Maybe<&2, Bk.Term>} & N.Le(1n+Pg.Term.size(u), Pg.Term.size(t))),
    ({Hp.V.tm(kp, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) ==
      Hp.V.tm(f, x, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) : Maybe<&2, Bk.Term>} &
     {Hp.V.rc(kp, m, Hp.Fd(j, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), j))) == True{} : Bool}),
    rt.kid_some_lt(t, j, hjt), u => p => rt.v_shrink_kid_k(kp, S, f, x, m, c, d, t, j, u, hlenp, et, ekid, hrcj, hall_j, rec(u), p))

def rt.v_tm_shrink(k: Nat, +S: List<&2, U32>, g: Nat, +x: Hp.Cx, +m: Cr.Cir.Cells, +c: U32, +d: Nat, +t: Bk.Term,
  hlen: N.Le(List.length(&2, U32, S), k),
  +et: {Hp.V.tm(g, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>},
  +hrc: {Hp.V.rc(g, m, c, d) == True{} : Bool},
  +hall: {rt.all_mem(Hp.V.cells(g, m, c), S) == True{} : Bool}) ->
  ({Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.rc(k, m, c, d) == True{} : Bool}):
  match k g:
    case _ 0n:
      Empty.absurd(({Hp.V.tm(k, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.rc(k, m, c, d) == True{} : Bool}),
        (%et : K.maybe.T(Bk.Term, _); Unit{}))
    case 0n 1n++f:
      +hnb = rt.chk.not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, et))
      +emk = rt.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hall2 = {(%emk : {rt.all_mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, S) == True{} : Bool}; hall) :
        {rt.all_mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, S) == True{} : Bool}}
      +hc_mem = K.bool.and_l(K.Mem(S, c), rt.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), S), hall2)
      Empty.absurd(({Hp.V.tm(0n, x, m, c, d) == Some{t} : Maybe<&2, Bk.Term>} & {Hp.V.rc(0n, m, c, d) == True{} : Bool}),
        N.le_trans(1n+List.length(&2, U32, rt.remove(S, c)), List.length(&2, U32, S), 0n, rt.remove_len_lt(S, c, hc_mem), hlen))
    case 1n++kp 1n++f:
      +hnb = rt.chk.not_build(x, m, c, d, t, Hp.view.chk(1n+f, x, m, c, d, t, et))
      +emk = rt.v_mask_not_build(m, c, hnb)
      +mk = Hs.Tbl.mask(Hp.Tg(m, c))
      +hall2 = {(%emk : {rt.all_mem(Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, S) == True{} : Bool}; hall) :
        {rt.all_mem(Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))}, S) == True{} : Bool}}
      +hc_mem = K.bool.and_l(K.Mem(S, c), rt.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), S), hall2)
      +hrest = K.bool.and_r(K.Mem(S, c), rt.all_mem(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), S), hall2)
      +hlen_rem = N.le_trans(1n+List.length(&2, U32, rt.remove(S, c)), List.length(&2, U32, S), 1n+kp, rt.remove_len_lt(S, c, hc_mem), hlen)
      +etg = Hp.view.tag(1n+f, x, m, c, d, t, et)
      +etgn = Equal.trans(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), U32.from_nat(U32.to_nat(Hp.V.tag(t))), Hp.Tg(m, c),
        Equal.cong(U32, U32, z => U32.from_nat(U32.to_nat(z)), Hp.Tg(m, c), Hp.V.tag(t), etg),
        Equal.trans(U32, U32.from_nat(U32.to_nat(Hp.V.tag(t))), Hp.V.tag(t), Hp.Tg(m, c), rt.v_tag_from_nat(t), Equal.sym(U32, Hp.Tg(m, c), Hp.V.tag(t), etg)))
      +hrest34 = rt.all_mem_v_app_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), S, hrest)
      +hrest4 = rt.all_mem_v_app_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), S, hrest34)
      +etm_eq = Equal.cong(Maybe<&2, Bk.Term>, Maybe<&2, Bk.Term>, z => Hp.V.keep(U32.is_zero(c), z, x, m, c, d),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(kp, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(kp, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(kp, x, m, Hp.Fd(4n, m, c), e)),
        Hp.V.build(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e)),
        rt.v_build_ext(U32.to_nat(Hp.Tg(m, c)), x, m, c, d, Hp.V.quan(Hp.Qn(m, c)),
          e => Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), e),
          e => Hp.V.tm(kp, x, m, Hp.Fd(2n, m, c), e), e => Hp.V.tm(kp, x, m, Hp.Fd(3n, m, c), e), e => Hp.V.tm(kp, x, m, Hp.Fd(4n, m, c), e),
          hb2 => (
            +hb2m = {(%etgn : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 1)) == False{} : Bool}; hb2) : {U32.is_zero(U32.and(mk, 1)) == False{} : Bool}}
            +ha2 = rt.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
              Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), S, hb2m, hrest)
            res2 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 2n, hlen_rem, et, hrc, hnb, hb2m, ha2,
              u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, hl, eu, hu, ha))
            +e2a = rt.fst_tm(kp, f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), res2)
            (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etgn) :
              {Hp.V.tm(kp, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) == Hp.V.tm(f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(_, 2n))) : Maybe<&2, Bk.Term>}; e2a)),
          hb3 => (
            +hb3m = {(%etgn : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 2)) == False{} : Bool}; hb3) : {U32.is_zero(U32.and(mk, 2)) == False{} : Bool}}
            +ha3 = rt.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), S, hb3m, hrest34)
            res3 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 3n, hlen_rem, et, hrc, hnb, hb3m, ha3,
              u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, hl, eu, hu, ha))
            +e3a = rt.fst_tm(kp, f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), res3)
            (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etgn) :
              {Hp.V.tm(kp, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) == Hp.V.tm(f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(_, 3n))) : Maybe<&2, Bk.Term>}; e3a)),
          hb4 => (
            +hb4m = {(%etgn : {U32.is_zero(U32.and(Hs.Tbl.mask(_), 4)) == False{} : Bool}; hb4) : {U32.is_zero(U32.and(mk, 4)) == False{} : Bool}}
            +ha4 = rt.all_mem_v_app_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], S, hb4m, hrest4)
            res4 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 4n, hlen_rem, et, hrc, hnb, hb4m, ha4,
              u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, hl, eu, hu, ha))
            +e4a = rt.fst_tm(kp, f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), res4)
            (%Equal.sym(U32, U32.from_nat(U32.to_nat(Hp.Tg(m, c))), Hp.Tg(m, c), etgn) :
              {Hp.V.tm(kp, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) == Hp.V.tm(f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(_, 4n))) : Maybe<&2, Bk.Term>}; e4a))))
      +etm_kp = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(1n+kp, x, m, c, d), Hp.V.tm(1n+f, x, m, c, d), Some{t}, etm_eq, et)
      +hrc_kp = K.bool.case(U32.is_zero(Hp.Tg(m, c)), {Hp.V.rc(1n+kp, m, c, d) == True{} : Bool},
        hz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), True{}, hz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          (%hz : {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(f, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(f, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
            Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(f, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}; hrc)),
        hnz => (
          %Equal.sym(Bool, U32.is_zero(Hp.Tg(m, c)), False{}, hnz) :
            {Bool.pick(Bool, _, U32.is_zero(Hp.Fv(m, c)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m, c)), d),
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
              Hp.V.rc.kid(U32.and(Hp.V.mask(m, c), 4), Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n))))) == True{} : Bool}
          %Equal.sym(U32, Hp.V.mask(m, c), mk, emk) :
            {Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
             Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) &&
             Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}
          +r2 = K.bool.case(U32.is_zero(U32.and(mk, 1)), {Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool},
            hz1 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), True{}, hz1) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}; {==}),
            hnz1 => (
              +ha2 = rt.all_mem_v_app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
                Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), S, hnz1, hrest)
              res2 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 2n, hlen_rem, et, hrc, hnb, hnz1, ha2,
                u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), u, hl, eu, hu, ha))
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 1)), False{}, hnz1) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) == True{} : Bool}
              rt.snd_rc(kp, f, x, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)), res2)))
          +r3 = K.bool.case(U32.is_zero(U32.and(mk, 2)), {Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool},
            hz2 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), True{}, hz2) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}; {==}),
            hnz2 => (
              +ha3 = rt.all_mem_v_app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), S, hnz2, hrest34)
              res3 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 3n, hlen_rem, et, hrc, hnb, hnz2, ha3,
                u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), u, hl, eu, hu, ha))
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 2)), False{}, hnz2) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))) == True{} : Bool}
              rt.snd_rc(kp, f, x, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)), res3)))
          +r4 = K.bool.case(U32.is_zero(U32.and(mk, 4)), {Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool},
            hz4 => (%Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), True{}, hz4) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}; {==}),
            hnz4 => (
              +ha4 = rt.all_mem_v_app_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], S, hnz4, hrest4)
              res4 = rt.v_shrink_kid(kp, S, f, x, m, c, d, t, 4n, hlen_rem, et, hrc, hnb, hnz4, ha4,
                u => hl => eu => hu => ha => rt.v_tm_shrink(kp, rt.remove(S, c), f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), u, hl, eu, hu, ha))
              %Equal.sym(Bool, U32.is_zero(U32.and(mk, 4)), False{}, hnz4) : {Bool.or(_, Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))) == True{} : Bool}
              rt.snd_rc(kp, f, x, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)), res4)))
          K.bool.and_i(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))) &&
            Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))),
            Hp.V.rc.kid(U32.and(mk, 4), Hp.V.rc(kp, m, Hp.Fd(4n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 4n)))),
            K.bool.and_i(Hp.V.rc.kid(U32.and(mk, 1), Hp.V.rc(kp, m, Hp.Fd(2n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 2n)))),
              Hp.V.rc.kid(U32.and(mk, 2), Hp.V.rc(kp, m, Hp.Fd(3n, m, c), Nat.add(d, Hs.Tbl.bind(Hp.Tg(m, c), 3n)))), r2, r3), r4)))
      Tuple{etm_kp, hrc_kp}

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

def rt.fix.im_le_max(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.im(x), 214748364) == True{} : Bool}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +f6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  +hnx_max = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), f6)
  +f5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), f6)
  +hfi_nx = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f5)
  +him_fi = rt.fix.im_lt_fi(x, st, hf)
  +him_le_fi = rt.u32.le_of_nat(Hp.Cx.im(x), Hp.Cx.fi(x), N.le_trans(U32.to_nat(Hp.Cx.im(x)), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)),
    N.le_succ(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.im(x)), N.le_refl(U32.to_nat(Hp.Cx.im(x)))), rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi)))
  rt.u32.le_trans(Hp.Cx.im(x), Hp.Cx.fi(x), 214748364, him_le_fi, rt.u32.le_trans(Hp.Cx.fi(x), Lg.St.next(st), 214748364, hfi_nx, hnx_max))

def rt.fix.fi_le_nx(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +f6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  +f5 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), f6)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)), U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), f5)

def rt.fix.nx_le_max(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_le(Lg.St.next(st), 214748364) == True{} : Bool}:
  +f9 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +f6 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)), U32.is_le(Lg.St.next(st), 214748364), f6)

def rt.alloc_cell_ne_in_k(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32, +F: List<&2, U32>,
  +him_fi: {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool},
  +hfi_nx: {U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) == True{} : Bool},
  +hu: {Hp.V.in(x, st, L, u) == True{} : Bool},
  p: {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
      Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}) ->
  {U32.is_eq(u, R.Alloc.cell(st)) == False{} : Bool}:
  match p:
    case Tuple{+ef, hp3}:
      +hp2 = K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st),
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp3)
      +hnd = K.bool.and_l(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, st), hp2)
      +hown_all = K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, F)), Hp.V.all.own(List.append(&2, U32, L, F), x, st), hp2)
      +fr = Lg.St.reg(st, Mc.R.free())
      K.bool.case(U32.is_zero(fr), {U32.is_eq(u, R.Alloc.cell(st)) == False{} : Bool},
        hz => (
          %Equal.sym(Bool, U32.is_zero(fr), True{}, hz) : {U32.is_eq(u, Bool.pick(U32, _, Lg.St.next(st), fr)) == False{} : Bool}
          +hlt = K.bool.case(K.Mem(L, u), N.Le(1n+U32.to_nat(u), U32.to_nat(Lg.St.next(st))),
            hml => (
              +ho = rt.all_own_mem(List.append(&2, U32, L, F), x, st, u, hown_all, rt.mem_app_l_i(L, F, u, hml))
              rt.u32.lt_nat_le(u, Lg.St.next(st), K.bool.and_r(U32.is_le(Hp.Cx.fi(x), u), U32.is_lt(u, Lg.St.next(st)), ho))),
            hnml => (
              +himg = {(%hnml : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), u)) == True{} : Bool}; hu) : {Hp.V.img(x, Lg.St.cells(st), u) == True{} : Bool}}
              +h2 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), himg)
              +hle = K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h2)
              N.le_trans(1n+U32.to_nat(u), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Lg.St.next(st)),
                rt.u32.le_nat_le(u, Hp.Cx.im(x), hle),
                N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)),
                  rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi), rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx)))))
          K.bool.case(U32.is_eq(u, Lg.St.next(st)), {U32.is_eq(u, Lg.St.next(st)) == False{} : Bool},
            heq => Empty.absurd({U32.is_eq(u, Lg.St.next(st)) == False{} : Bool},
              rt.nat.not_lt_self(U32.to_nat(Lg.St.next(st)), (%SB.U32.eq(u, Lg.St.next(st), heq) : N.Le(1n+U32.to_nat(_), U32.to_nat(Lg.St.next(st))); hlt))),
            hf => hf)),
        hnz => (
          %Equal.sym(Bool, U32.is_zero(fr), False{}, hnz) : {U32.is_eq(u, Bool.pick(U32, _, Lg.St.next(st), fr)) == False{} : Bool}
          rt.ex_elim(List<&2, U32>, F2 => {F == Con{fr, F2} : List<&2, U32>}, {U32.is_eq(u, fr) == False{} : Bool},
            rt.free_list_cons(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), fr, F, hnz, ef),
            F2 => ef2 => (
              +hfr_in_F = {(%Equal.sym(List<&2, U32>, F, Con{fr, F2}, ef2) : {K.Mem(_, fr) == True{} : Bool};
                (%Equal.sym(Bool, U32.is_eq(fr, fr), True{}, rt.u32.eq_of_nat(fr, fr, {==})) : {Bool.or(_, K.Mem(F2, fr)) == True{} : Bool}; {==})) :
                {K.Mem(F, fr) == True{} : Bool}}
              K.bool.case(K.Mem(L, u), {U32.is_eq(u, fr) == False{} : Bool},
                hml => rt.nodup_app_disj(L, F, u, fr, hnd, hml, hfr_in_F),
                hnml => (
                  +himg = {(%hnml : {Bool.or(_, Hp.V.img(x, Lg.St.cells(st), u)) == True{} : Bool}; hu) : {Hp.V.img(x, Lg.St.cells(st), u) == True{} : Bool}}
                  +h2 = K.bool.and_l(Bool.not(U32.is_zero(u)) && U32.is_le(u, Hp.Cx.im(x)), Hp.Fl(Lg.St.cells(st), u, Mc.F.static()), himg)
                  +hle = K.bool.and_r(Bool.not(U32.is_zero(u)), U32.is_le(u, Hp.Cx.im(x)), h2)
                  +hfr_own = rt.all_own_mem(List.append(&2, U32, L, F), x, st, fr, hown_all, rt.mem_app_r_i(L, F, fr, hfr_in_F))
                  +hfi_fr = K.bool.and_l(U32.is_le(Hp.Cx.fi(x), fr), U32.is_lt(fr, Lg.St.next(st)), hfr_own)
                  +hlt = N.le_trans(1n+U32.to_nat(u), 1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(fr),
                    rt.u32.le_nat_le(u, Hp.Cx.im(x), hle),
                    N.le_trans(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(fr),
                      rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), him_fi), rt.u32.le_nat_le(Hp.Cx.fi(x), fr, hfi_fr)))
                  K.bool.case(U32.is_eq(u, fr), {U32.is_eq(u, fr) == False{} : Bool},
                    heq => Empty.absurd({U32.is_eq(u, fr) == False{} : Bool},
                      rt.nat.not_lt_self(U32.to_nat(fr), (%SB.U32.eq(u, fr, heq) : N.Le(1n+U32.to_nat(_), U32.to_nat(fr)); hlt))),
                    hf => hf)))))))

def rt.alloc_cell_ne_in(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +u: U32,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +hu: {Hp.V.in(x, st, L, u) == True{} : Bool}) ->
  {U32.is_eq(u, R.Alloc.cell(st)) == False{} : Bool}:
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +him_fi = rt.fix.im_lt_fi(x, st, hfix)
  +hfi_nx = rt.fix.fi_le_nx(x, st, hfix)
  rt.ex_elim(List<&2, U32>,
    F => ({Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
      {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}),
    {U32.is_eq(u, R.Alloc.cell(st)) == False{} : Bool},
    rt.part_extract(Hp.V.free(st), x, st, L, hpart),
    F => p => rt.alloc_cell_ne_in_k(x, st, L, u, F, him_fi, hfi_nx, hu, p))

def rt.not_mem_alloc_cell(cs: List<&2, U32>, +x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}, +ha: {Hp.V.all.in(cs, x, st, L) == True{} : Bool}) ->
  {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      +hu = K.bool.and_l(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), ha)
      +hr = K.bool.and_r(Hp.V.in(x, st, L, u), Hp.V.all.in(rest, x, st, L), ha)
      +hune = rt.alloc_cell_ne_in(x, st, L, u, hroom, hu)
      %Equal.sym(Bool, U32.is_eq(u, R.Alloc.cell(st)), False{}, hune) : {Bool.or(_, K.Mem(rest, R.Alloc.cell(st))) == False{} : Bool}
      rt.not_mem_alloc_cell(rest, x, st, L, hroom, hr)

def rt.alloc_put_cells(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Alloc.put(st, c, v)) == Cr.Cir.Cells.set(Lg.St.cells(st), c, v) : Cr.Cir.Cells}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.alloc_put_next(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) ->
  {Lg.St.next(R.Alloc.put(st, c, v)) == Lg.St.next(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.alloc_put_first(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) ->
  {Lg.St.first(R.Alloc.put(st, c, v)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.alloc_put_nregs(st: Cr.Cir.State, +c: U32, v: Cr.Cir.Cell) ->
  {Lg.St.nregs(R.Alloc.put(st, c, v)) == Lg.St.nregs(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.alloc_st_cells_eq(+st: Cr.Cir.State, +r: Nat) ->
  {Lg.St.cells(R.Alloc.st(st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}:
  +fr = Lg.St.reg(st, Mc.R.free())
  K.bool.case(U32.is_zero(fr), {Lg.St.cells(R.Alloc.st(st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()) : Cr.Cir.Cells},
    hz => (
      %Equal.sym(Bool, U32.is_zero(fr), True{}, hz) :
        {Lg.St.cells(R.Alloc.st.of(_, st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), fr), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
      Lg.cells.alloc(st, r, R.Alloc.pages(st))),
    hnz => (
      %Equal.sym(Bool, U32.is_zero(fr), False{}, hnz) :
        {Lg.St.cells(R.Alloc.st.of(_, st, r)) == Cr.Cir.Cells.set(Lg.St.cells(st), Bool.pick(U32, _, Lg.St.next(st), fr), Cr.Cir.Cell.zero()) : Cr.Cir.Cells}
      +st1 = Lg.St.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr))
      Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Alloc.put(st1, fr, Cr.Cir.Cell.zero())),
        Cr.Cir.Cells.set(Lg.St.cells(st1), fr, Cr.Cir.Cell.zero()), Cr.Cir.Cells.set(Lg.St.cells(st), fr, Cr.Cir.Cell.zero()),
        rt.alloc_put_cells(st1, fr, Cr.Cir.Cell.zero()),
        Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, fr, Cr.Cir.Cell.zero()), Lg.St.cells(st1), Lg.St.cells(st),
          Equal.trans(Cr.Cir.Cells, Lg.St.cells(st1), Lg.St.cells(Lg.St.set(st, r, fr)), Lg.St.cells(st),
            Lg.cells.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr)), Lg.cells.set(st, r, fr))))))

def rt.make_st_cells(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.cells(R.Make.st(st, r, v)) == Cr.Cir.Cells.set(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()), R.Alloc.cell(st), v) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(R.Make.st(st, r, v)),
    Cr.Cir.Cells.set(Lg.St.cells(R.Alloc.st(st, r)), R.Alloc.cell(st), v),
    Cr.Cir.Cells.set(Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()), R.Alloc.cell(st), v),
    rt.alloc_put_cells(R.Alloc.st(st, r), R.Alloc.cell(st), v),
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cells, z => Cr.Cir.Cells.set(z, R.Alloc.cell(st), v),
      Lg.St.cells(R.Alloc.st(st, r)), Cr.Cir.Cells.set(Lg.St.cells(st), R.Alloc.cell(st), Cr.Cir.Cell.zero()), rt.alloc_st_cells_eq(st, r)))

def rt.make_st_agree(+cs: List<&2, U32>, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hn: {K.Mem(cs, R.Alloc.cell(st)) == False{} : Bool}) ->
  {Hp.Agree(cs, Lg.St.cells(st), Lg.St.cells(R.Make.st(st, r, v))) == True{} : Bool}:
  +n = R.Alloc.cell(st)
  +m = Lg.St.cells(st)
  +m1 = Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.zero())
  +m2 = Cr.Cir.Cells.set(m1, n, v)
  +ha = Hp.agree.trans(cs, m, m1, m2, Hp.agree.put(cs, m, n, Cr.Cir.Cell.zero(), hn), Hp.agree.put(cs, m1, n, v, hn))
  %Equal.sym(Cr.Cir.Cells, Lg.St.cells(R.Make.st(st, r, v)), m2, rt.make_st_cells(st, r, v)) : {Hp.Agree(cs, m, _) == True{} : Bool}
  ha

def rt.alloc_first(st: Cr.Cir.State, +r: Nat, +p: U32) -> {Lg.St.first(Lg.St.alloc(st, r, p)) == Lg.St.first(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.make_st_first(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell) ->
  {Lg.St.first(R.Make.st(st, r, v)) == Lg.St.first(st) : U32}:
  +fr = Lg.St.reg(st, Mc.R.free())
  Equal.trans(U32, Lg.St.first(R.Make.st(st, r, v)), Lg.St.first(R.Alloc.st(st, r)), Lg.St.first(st),
    rt.alloc_put_first(R.Alloc.st(st, r), R.Alloc.cell(st), v),
    K.bool.case(U32.is_zero(fr), {Lg.St.first(R.Alloc.st(st, r)) == Lg.St.first(st) : U32},
      hz => (
        %Equal.sym(Bool, U32.is_zero(fr), True{}, hz) : {Lg.St.first(R.Alloc.st.of(_, st, r)) == Lg.St.first(st) : U32}
        rt.alloc_first(st, r, R.Alloc.pages(st))),
      hnz => (
        %Equal.sym(Bool, U32.is_zero(fr), False{}, hnz) : {Lg.St.first(R.Alloc.st.of(_, st, r)) == Lg.St.first(st) : U32}
        +st1 = Lg.St.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr))
        Equal.trans(U32, Lg.St.first(R.Alloc.put(st1, fr, Cr.Cir.Cell.zero())), Lg.St.first(st1), Lg.St.first(st),
          rt.alloc_put_first(st1, fr, Cr.Cir.Cell.zero()),
          Equal.trans(U32, Lg.St.first(st1), Lg.St.first(Lg.St.set(st, r, fr)), Lg.St.first(st),
            rt.first.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr)), rt.first.set(st, r, fr))))))

def rt.make_st_next_zero(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == True{} : Bool}) ->
  {Lg.St.next(R.Make.st(st, r, v)) == U32.inc(Lg.St.next(st)) : U32}:
  Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(R.Alloc.st(st, r)), U32.inc(Lg.St.next(st)),
    rt.alloc_put_next(R.Alloc.st(st, r), R.Alloc.cell(st), v),
    (%Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) : {Lg.St.next(R.Alloc.st.of(_, st, r)) == U32.inc(Lg.St.next(st)) : U32};
      Lg.next.alloc(st, r, R.Alloc.pages(st))))

def rt.make_st_next_nz(+st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool}) ->
  {Lg.St.next(R.Make.st(st, r, v)) == Lg.St.next(st) : U32}:
  +fr = Lg.St.reg(st, Mc.R.free())
  +st1 = Lg.St.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr))
  Equal.trans(U32, Lg.St.next(R.Make.st(st, r, v)), Lg.St.next(R.Alloc.st(st, r)), Lg.St.next(st),
    rt.alloc_put_next(R.Alloc.st(st, r), R.Alloc.cell(st), v),
    (%Equal.sym(Bool, U32.is_zero(fr), False{}, hnz) : {Lg.St.next(R.Alloc.st.of(_, st, r)) == Lg.St.next(st) : U32};
      Equal.trans(U32, Lg.St.next(R.Alloc.put(st1, fr, Cr.Cir.Cell.zero())), Lg.St.next(st1), Lg.St.next(st),
        rt.alloc_put_next(st1, fr, Cr.Cir.Cell.zero()),
        Equal.trans(U32, Lg.St.next(st1), Lg.St.next(Lg.St.set(st, r, fr)), Lg.St.next(st),
          Lg.next.set(Lg.St.set(st, r, fr), Mc.R.free(), Hp.Fd(1n, Lg.St.cells(st), fr)), Lg.next.set(st, r, fr)))))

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

def rt.make_st_stat_le(+x: Hp.Cx, +st: Cr.Cir.State, +r: Nat, +v: Cr.Cir.Cell,
  +hfix: {Hp.Fix(x, st) == True{} : Bool},
  +hns: {U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0) == False{} : Bool}) ->
  {Nat.is_le(Me.Stat(R.Make.st(st, r, v)), Me.Stat(st)) == True{} : Bool}:
  +s6 = R.Make.st(st, r, v)
  +m = Lg.St.cells(st)
  +n = R.Alloc.cell(st)
  +m1 = Cr.Cir.Cells.set(m, n, Cr.Cir.Cell.zero())
  +m2 = Cr.Cir.Cells.set(m1, n, v)
  +em6 = rt.make_st_cells(st, r, v)
  +ef6 = rt.make_st_first(st, r, v)
  +efi = rt.fix.fi(x, st, hfix)
  +hfi_nx = rt.fix.fi_le_nx(x, st, hfix)
  +hnx_max = rt.fix.nx_le_max(x, st, hfix)
  +hstep = rt.nat.le_trans(R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), m2, Lg.St.first(st)),
    R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), m1, Lg.St.first(st)),
    R.Stat.go(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), m, Lg.St.first(st)),
    rt.stat_go_set_nonstat(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), m1, Lg.St.first(st), n, v, hns),
    rt.stat_go_set_nonstat(Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), m, Lg.St.first(st), n, Cr.Cir.Cell.zero(), {==}))
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())), {Nat.is_le(Me.Stat(s6), Me.Stat(st)) == True{} : Bool},
    hz => (
      +enx6 = rt.make_st_next_zero(st, r, v, hz)
      +einc = rt.u32.to_nat_inc(Lg.St.next(st), hnx_max)
      +hfi_le = {(%efi : N.Le(U32.to_nat(_), U32.to_nat(Lg.St.next(st))); rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx)) :
        N.Le(U32.to_nat(Lg.St.first(st)), U32.to_nat(Lg.St.next(st)))}
      +k0 = Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st)))
      +ediff = Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.first(s6))),
        Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))), 1n+k0,
        Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.first(s6))),
          Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(s6))), Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st))),
          Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(Lg.St.first(s6))), U32.to_nat(Lg.St.next(s6)), 1n+U32.to_nat(Lg.St.next(st)),
            Equal.trans(Nat, U32.to_nat(Lg.St.next(s6)), U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)),
              Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s6), U32.inc(Lg.St.next(st)), enx6), einc)),
          Equal.cong(U32, Nat, z => Nat.sub(1n+U32.to_nat(Lg.St.next(st)), U32.to_nat(z)), Lg.St.first(s6), Lg.St.first(st), ef6)),
        rt.nat.sub_succ_l(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st)), hfi_le))
      +eadd = rt.nat.add_sub(U32.to_nat(Lg.St.first(st)), U32.to_nat(Lg.St.next(st)), hfi_le)
      +hadd_max = {(%Equal.sym(Nat, Nat.add(U32.to_nat(Lg.St.first(st)), k0), U32.to_nat(Lg.St.next(st)), eadd) : N.Le(_, U32.to_nat(Lg.St.next(st))); N.le_refl(U32.to_nat(Lg.St.next(st)))) :
        N.Le(Nat.add(U32.to_nat(Lg.St.first(st)), k0), U32.to_nat(Lg.St.next(st)))}
      +etop_nat = Equal.trans(Nat, U32.to_nat(rt.u32_inc_n(k0, Lg.St.first(st))), Nat.add(U32.to_nat(Lg.St.first(st)), k0), U32.to_nat(Lg.St.next(st)),
        rt.u32_inc_n_to_nat(k0, Lg.St.first(st), Lg.St.next(st), hnx_max, hadd_max), eadd)
      +en_eq = {(%Equal.sym(Bool, U32.is_zero(Lg.St.reg(st, Mc.R.free())), True{}, hz) : {Bool.pick(U32, _, Lg.St.next(st), Lg.St.reg(st, Mc.R.free())) == Lg.St.next(st) : U32}; {==}) : {n == Lg.St.next(st) : U32}}
      +etop = SB.U32.eq(rt.u32_inc_n(k0, Lg.St.first(st)), n,
        rt.u32.eq_of_nat(rt.u32_inc_n(k0, Lg.St.first(st)), n,
          Equal.trans(Nat, U32.to_nat(rt.u32_inc_n(k0, Lg.St.first(st))), U32.to_nat(Lg.St.next(st)), U32.to_nat(n), etop_nat,
            Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(st), n, Equal.sym(U32, n, Lg.St.next(st), en_eq)))))
      +eget_n = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m2, n), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, n), v, Cr.Cir.Cells.get(m1, n)), v,
        Lg.cells.get_set(m1, n, v, n),
        Equal.cong(Bool, Cr.Cir.Cell, b => Bool.pick(Cr.Cir.Cell, b, v, Cr.Cir.Cells.get(m1, n)), U32.is_eq(n, n), True{}, rt.u32.eq_of_nat(n, n, {==})))
      +efl_top = Equal.trans(Bool, Hp.Fl(m2, rt.u32_inc_n(k0, Lg.St.first(st)), Mc.F.static()), Hp.Fl(m2, n, Mc.F.static()), False{},
        Equal.cong(U32, Bool, z => Hp.Fl(m2, z, Mc.F.static()), rt.u32_inc_n(k0, Lg.St.first(st)), n, etop),
        Equal.trans(Bool, Hp.Fl(m2, n, Mc.F.static()), U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, v), Mc.F.static()), 0), False{},
          Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0), Cr.Cir.Cells.get(m2, n), v, eget_n), hns))
      +es6 = Equal.trans(Nat, Me.Stat(s6), R.Stat.go(1n+k0, m2, Lg.St.first(st)), R.Stat.go(k0, m2, Lg.St.first(st)),
        Equal.trans(Nat, Me.Stat(s6), R.Stat.go(1n+k0, Lg.St.cells(s6), Lg.St.first(s6)), R.Stat.go(1n+k0, m2, Lg.St.first(st)),
          Equal.cong(Nat, Nat, z => R.Stat.go(z, Lg.St.cells(s6), Lg.St.first(s6)), Nat.sub(U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.first(s6))), 1n+k0, ediff),
          Equal.trans(Nat, R.Stat.go(1n+k0, Lg.St.cells(s6), Lg.St.first(s6)), R.Stat.go(1n+k0, m2, Lg.St.first(s6)), R.Stat.go(1n+k0, m2, Lg.St.first(st)),
            Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(1n+k0, z, Lg.St.first(s6)), Lg.St.cells(s6), m2, em6),
            Equal.cong(U32, Nat, z => R.Stat.go(1n+k0, m2, z), Lg.St.first(s6), Lg.St.first(st), ef6))),
        Equal.trans(Nat, R.Stat.go(1n+k0, m2, Lg.St.first(st)),
          Nat.add(R.Stat.go(k0, m2, Lg.St.first(st)), Bool.pick(Nat, Hp.Fl(m2, rt.u32_inc_n(k0, Lg.St.first(st)), Mc.F.static()), 1n, 0n)),
          R.Stat.go(k0, m2, Lg.St.first(st)),
          rt.stat_go_succ(k0, m2, Lg.St.first(st)),
          Equal.trans(Nat, Nat.add(R.Stat.go(k0, m2, Lg.St.first(st)), Bool.pick(Nat, Hp.Fl(m2, rt.u32_inc_n(k0, Lg.St.first(st)), Mc.F.static()), 1n, 0n)),
            Nat.add(R.Stat.go(k0, m2, Lg.St.first(st)), 0n), R.Stat.go(k0, m2, Lg.St.first(st)),
            Equal.cong(Bool, Nat, b => Nat.add(R.Stat.go(k0, m2, Lg.St.first(st)), Bool.pick(Nat, b, 1n, 0n)),
              Hp.Fl(m2, rt.u32_inc_n(k0, Lg.St.first(st)), Mc.F.static()), False{}, efl_top),
            rt.nat.add_zero_r(R.Stat.go(k0, m2, Lg.St.first(st))))))
      %Equal.sym(Nat, Me.Stat(s6), R.Stat.go(k0, m2, Lg.St.first(st)), es6) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}
      hstep),
    hnz => (
      +enx6 = rt.make_st_next_nz(st, r, v, hnz)
      +k0 = Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(st)))
      +ediff = Equal.trans(Nat, Nat.sub(U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.first(s6))),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Lg.St.first(s6))), k0,
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(z), U32.to_nat(Lg.St.first(s6))), Lg.St.next(s6), Lg.St.next(st), enx6),
        Equal.cong(U32, Nat, z => Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(z)), Lg.St.first(s6), Lg.St.first(st), ef6))
      +es6 = Equal.trans(Nat, Me.Stat(s6), R.Stat.go(k0, Lg.St.cells(s6), Lg.St.first(s6)), R.Stat.go(k0, m2, Lg.St.first(st)),
        Equal.cong(Nat, Nat, z => R.Stat.go(z, Lg.St.cells(s6), Lg.St.first(s6)), Nat.sub(U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.first(s6))), k0, ediff),
        Equal.trans(Nat, R.Stat.go(k0, Lg.St.cells(s6), Lg.St.first(s6)), R.Stat.go(k0, m2, Lg.St.first(s6)), R.Stat.go(k0, m2, Lg.St.first(st)),
          Equal.cong(Cr.Cir.Cells, Nat, z => R.Stat.go(k0, z, Lg.St.first(s6)), Lg.St.cells(s6), m2, em6),
          Equal.cong(U32, Nat, z => R.Stat.go(k0, m2, z), Lg.St.first(s6), Lg.St.first(st), ef6)))
      %Equal.sym(Nat, Me.Stat(s6), R.Stat.go(k0, m2, Lg.St.first(st)), es6) : {Nat.is_le(_, Me.Stat(st)) == True{} : Bool}
      hstep))

def rt.make_st_hw(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +r: Nat, +v: Cr.Cir.Cell,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool}) ->
  {R.Hw(st, R.Make.st(st, r, v), Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool}:
  +s6 = R.Make.st(st, r, v)
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfi_nx = rt.fix.fi_le_nx(x, st, hfix)
  +hnx_max = rt.fix.nx_le_max(x, st, hfix)
  K.bool.case(U32.is_zero(Lg.St.reg(st, Mc.R.free())),
    {R.Hw(st, s6, Hp.Cx.fi(x), 1n+List.length(&2, U32, L)) == True{} : Bool},
    hz => (
      +enx6 = rt.make_st_next_zero(st, r, v, hz)
      +einc = rt.u32.to_nat_inc(Lg.St.next(st), hnx_max)
      +ef = rt.free_list_nil(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), hz)
      +hp0 = {(%ef : {Hp.Part.of(_, x, st, L) == True{} : Bool}; hpart) :
        {Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st) &&
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}}
      +heqlen = K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, [])) && Hp.V.all.own(List.append(&2, U32, L, []), x, st),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, [])), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp0))
      +eapp0 = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, L, [])), Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L),
        rt.len_app(L, []), rt.nat.add_zero_r(List.length(&2, U32, L)))
      +elen = Equal.trans(Nat, List.length(&2, U32, L), List.length(&2, U32, List.append(&2, U32, L, [])),
        Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, [])), List.length(&2, U32, L), eapp0), heqlen)
      +esum = Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        1n+Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), 1n+U32.to_nat(Lg.St.next(st)),
        rt.nat.add_succ_r(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)),
          Equal.trans(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), List.length(&2, U32, L)),
            Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
            Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(Hp.Cx.fi(x)), z), List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elen),
            rt.nat.add_sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), hfi_nx)))))
      +enx6_nat = Equal.trans(Nat, U32.to_nat(Lg.St.next(s6)), U32.to_nat(U32.inc(Lg.St.next(st))), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s6), U32.inc(Lg.St.next(st)), enx6),
        Equal.trans(Nat, U32.to_nat(U32.inc(Lg.St.next(st))), 1n+U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)),
          einc, Equal.sym(Nat, Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), 1n+U32.to_nat(Lg.St.next(st)), esum)))
      %Equal.sym(Nat, U32.to_nat(Lg.St.next(s6)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)), enx6_nat) :
        {Nat.is_le(_, Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
      rt.nat.le_max_r(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))),
    hnz => (
      +enx6 = rt.make_st_next_nz(st, r, v, hnz)
      %Equal.sym(U32, Lg.St.next(s6), Lg.St.next(st), enx6) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))) == True{} : Bool}
      rt.nat.le_max_l(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L)))))

# Mv.mv.ret.tupa
# --------------

def rt.branch.tupa(+st: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ht: {Lg.Reg(st, Mc.R.tag()) == Some{37} : Maybe<&2, U32>},
  t: Lg.Tot(Mc.M.ret.tup(), st, bud, Q, H)) ->
  Lg.Tot(rt.dispatch(), st, bud, Q, H):
  t5 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())),
    st, bud, Q, H, 1, rt.eval_tag_eq(st, 37, 37, ht), t)
  t4 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 37, 36, ht), t5)
  t3 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 37, 35, ht), t4)
  t2 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(34)),
    Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 37, 34, ht), t3)
  Lg.tot.if(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(33))),
    Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
      Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
      Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()])),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(34)),
      Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))))),
    st, bud, Q, H, 0, rt.eval_tag_or(st, 37, ht), t2)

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

def rt.tupa.free_nz_S_le_k(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +F: List<&2, U32>,
  him_fi: N.Le(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x))),
  hfi_nx: N.Le(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st))),
  +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool},
  p: {Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
    {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
      Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)), U32.to_nat(Lg.St.next(st))):
  match p:
    case Tuple{+ef, hp3}:
      +heq = K.nat.is_eq_ok(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
        K.bool.and_r(Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st),
          Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), hp3))
      rt.ex_elim(List<&2, U32>, F2 => {F == Con{Lg.St.reg(st, Mc.R.free()), F2} : List<&2, U32>},
        N.Le(1n+List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)), U32.to_nat(Lg.St.next(st))),
        rt.free_list_cons(U32.to_nat(Lg.St.next(st)), Lg.St.cells(st), Lg.St.reg(st, Mc.R.free()), F, hnz, ef),
        F2 => ef2 => (
          +elF = Equal.trans(Nat, Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
            Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))),
            Equal.cong(List<&2, U32>, Nat, z => Nat.add(List.length(&2, U32, L), List.length(&2, U32, z)), Con{Lg.St.reg(st, Mc.R.free()), F2}, F, Equal.sym(List<&2, U32>, F, Con{Lg.St.reg(st, Mc.R.free()), F2}, ef2)),
            Equal.trans(Nat, Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), List.length(&2, U32, List.append(&2, U32, L, F)),
              Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, L, F)), Nat.add(List.length(&2, U32, L), List.length(&2, U32, F)), rt.len_app(L, F)), heq))
          +hL_lt = N.le_rw_r(1n+List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
            Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), elF,
            N.le_rw_l(Nat.add(List.length(&2, U32, L), 1n), 1n+List.length(&2, U32, L), Nat.add(List.length(&2, U32, L), 1n+List.length(&2, U32, F2)),
              Equal.trans(Nat, Nat.add(List.length(&2, U32, L), 1n), 1n+Nat.add(List.length(&2, U32, L), 0n), 1n+List.length(&2, U32, L),
                rt.nat.add_succ_r(List.length(&2, U32, L), 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(List.length(&2, U32, L), 0n), List.length(&2, U32, L), rt.nat.add_zero_r(List.length(&2, U32, L)))),
              N.add_mono(List.length(&2, U32, L), List.length(&2, U32, L), 1n, 1n+List.length(&2, U32, F2), N.le_refl(List.length(&2, U32, L)), N.toLe(0n, List.length(&2, U32, F2), rt.nat.le_0(List.length(&2, U32, F2))))))
          +hsum = N.add_mono(1n+U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x))), him_fi, hL_lt)
          +hsum2 = N.le_rw_r(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), 1n+List.length(&2, U32, L)),
            Nat.add(U32.to_nat(Hp.Cx.fi(x)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))), U32.to_nat(Lg.St.next(st)),
            rt.nat.add_sub(U32.to_nat(Hp.Cx.fi(x)), U32.to_nat(Lg.St.next(st)), hfi_nx), hsum)
          +hsum3 = N.le_trans(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), 1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), 1n+List.length(&2, U32, L)), U32.to_nat(Lg.St.next(st)),
            N.add_mono(U32.to_nat(Hp.Cx.im(x)), U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L), 1n+List.length(&2, U32, L),
              N.le_refl(U32.to_nat(Hp.Cx.im(x))), N.le_succ(List.length(&2, U32, L), List.length(&2, U32, L), N.le_refl(List.length(&2, U32, L)))), hsum2)
          +elenS = Equal.trans(Nat, List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)),
            Nat.add(List.length(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1)), List.length(&2, U32, L)),
            Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
            rt.len_app(rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L),
            Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, U32, L)),
              List.length(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1)), U32.to_nat(Hp.Cx.im(x)), rt.u32_range_len(U32.to_nat(Hp.Cx.im(x)), 1)))
          N.le_rw_l(1n+Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
            1n+List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)),
            U32.to_nat(Lg.St.next(st)),
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)),
              List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)),
              Equal.sym(Nat, List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)), Nat.add(U32.to_nat(Hp.Cx.im(x)), List.length(&2, U32, L)), elenS)),
            hsum3)))

def rt.tupa.free_nz_S_le(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>,
  +hroom: {Hp.Room(x, st, L) == True{} : Bool},
  +hnz: {U32.is_zero(Lg.St.reg(st, Mc.R.free())) == False{} : Bool}) ->
  N.Le(1n+List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)), U32.to_nat(Lg.St.next(st))):
  +hpart = K.bool.and_l(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +hfix = K.bool.and_r(Hp.Part(x, st, L), Hp.Fix(x, st), hroom)
  +him_fi = rt.u32.lt_nat_le(Hp.Cx.im(x), Hp.Cx.fi(x), rt.fix.im_lt_fi(x, st, hfix))
  +hfi_nx = rt.u32.le_nat_le(Hp.Cx.fi(x), Lg.St.next(st), rt.fix.fi_le_nx(x, st, hfix))
  rt.ex_elim(List<&2, U32>,
    F => ({Hp.V.free(st) == Some{F} : Maybe<&2, List<&2, U32>>} &
      {Hp.V.nodup(List.append(&2, U32, L, F)) && Hp.V.all.own(List.append(&2, U32, L, F), x, st) &&
        Nat.is_eq(List.length(&2, U32, List.append(&2, U32, L, F)), Nat.sub(U32.to_nat(Lg.St.next(st)), U32.to_nat(Hp.Cx.fi(x)))) == True{} : Bool}),
    N.Le(1n+List.length(&2, U32, List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L)), U32.to_nat(Lg.St.next(st))),
    rt.part_extract(Hp.V.free(st), x, st, L, hpart),
    F => p => rt.tupa.free_nz_S_le_k(x, st, L, F, him_fi, hfi_nx, hnz, p))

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

def rt.v_cells_frame(g: Nat, +m: Cr.Cir.Cells, +m2: Cr.Cir.Cells, +c: U32,
  +ha: {Hp.Agree(Hp.V.cells(g, m, c), m, m2) == True{} : Bool}) ->
  {Hp.V.cells(g, m2, c) == Hp.V.cells(g, m, c) : List<&2, U32>}:
  match g:
    case 0n:
      {==}
    case 1n++f:
      +mk = Hp.V.mask(m, c)
      +hsame = K.bool.and_l(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +hrest = K.bool.and_r(Hp.V.same(m, m2, c), Hp.Agree(Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))), m, m2), ha)
      +s3 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)),
        U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), hsame)
      +s2 = K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)),
        U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), s3)
      +e0 = SB.U32.eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), K.bool.and_l(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), s2))
      +e2 = SB.U32.eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)), U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), s2))
      +e3 = SB.U32.eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)), U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), s3))
      +e4 = SB.U32.eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), K.bool.and_r(U32.is_eq(Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c)) && U32.is_eq(Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c)) && U32.is_eq(Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c)), U32.is_eq(Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c)), hsame))
      +emk = Equal.cong(U32, U32, f0 => Bool.pick(U32, U32.is_ne(U32.and(f0, Mc.F.build()), 0),
        U32.and(Hs.Tbl.mask(U32.and(f0, 63)), U32.not(U32.shrn(U32.and(f0, 57344), 13n))), Hs.Tbl.mask(U32.and(f0, 63))),
        Hp.Fd(0n, m2, c), Hp.Fd(0n, m, c), e0)
      +hrest34 = rt.agree_v_app_r(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
        Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, hrest)
      +hrest4 = rt.agree_v_app_r(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
        Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, hrest34)
      %Equal.sym(U32, Hp.V.mask(m2, c), mk, emk) :
        {Con{c, Hp.V.app(U32.and(_, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m2, c)), Hp.V.app(U32.and(_, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.app(U32.and(_, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(2n, m2, c), Hp.Fd(2n, m, c), e2) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, _), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m2, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(3n, m2, c), Hp.Fd(3n, m, c), e3) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, _), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m2, c)), [])))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      %Equal.sym(U32, Hp.Fd(4n, m2, c), Hp.Fd(4n, m, c), e4) :
        {Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, _), [])))} ==
         Con{c, Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])))} : List<&2, U32>}
      Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{c, z},
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []))),
        Hp.V.app(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)), Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []))),
        rt.v_app_cong(U32.and(mk, 1), Hp.V.cells(f, m2, Hp.Fd(2n, m, c)), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), [])),
          Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])),
          hb1 => rt.v_cells_frame(f, m, m2, Hp.Fd(2n, m, c), rt.agree_v_app_l(U32.and(mk, 1), Hp.V.cells(f, m, Hp.Fd(2n, m, c)),
            Hp.V.app(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [])), m, m2, hb1, hrest)),
          rt.v_app_cong(U32.and(mk, 2), Hp.V.cells(f, m2, Hp.Fd(3n, m, c)), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
            Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), []), Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []),
            hb2 => rt.v_cells_frame(f, m, m2, Hp.Fd(3n, m, c), rt.agree_v_app_l(U32.and(mk, 2), Hp.V.cells(f, m, Hp.Fd(3n, m, c)),
              Hp.V.app(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), []), m, m2, hb2, hrest34)),
            rt.v_app_cong(U32.and(mk, 4), Hp.V.cells(f, m2, Hp.Fd(4n, m, c)), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], [],
              hb4 => rt.v_cells_frame(f, m, m2, Hp.Fd(4n, m, c), rt.agree_v_app_l(U32.and(mk, 4), Hp.V.cells(f, m, Hp.Fd(4n, m, c)), [], m, m2, hb4, hrest4)), {==}))))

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

def rt.tupa.kids_in_s6_nz(g5: Nat, +x: Hp.Cx, +s5: Cr.Cir.State, +s6: Cr.Cir.State, +S: List<&2, U32>,
  +ca: U32, +a: Bk.Term, +foc: U32, +v: Bk.Term,
  +eg5: {U32.to_nat(Lg.St.next(s5)) == g5 : Nat},
  +enx: {Lg.St.next(s6) == Lg.St.next(s5) : U32},
  +hSle: N.Le(1n+List.length(&2, U32, S), g5),
  +eta6: {Hp.V.tm(g5, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +hrca6: {Hp.V.rc(g5, Lg.St.cells(s6), ca, 0n) == True{} : Bool},
  +ham_a6: {rt.all_mem(Hp.V.cells(g5, Lg.St.cells(s6), ca), S) == True{} : Bool},
  +etv6: {Hp.V.tm(g5, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +hrcv6: {Hp.V.rc(g5, Lg.St.cells(s6), foc, 0n) == True{} : Bool},
  +ham_v6: {rt.all_mem(Hp.V.cells(g5, Lg.St.cells(s6), foc), S) == True{} : Bool}) ->
  &g:Nat -> ({U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
    ({Hp.V.tm(g, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
     ({Hp.V.rc(g, Lg.St.cells(s6), ca, 0n) == True{} : Bool} &
      ({Hp.V.tm(g, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
       {Hp.V.rc(g, Lg.St.cells(s6), foc, 0n) == True{} : Bool})))):
  match g5:
    case 0n:
      Empty.absurd(&g:Nat -> ({U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
        ({Hp.V.tm(g, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
         ({Hp.V.rc(g, Lg.St.cells(s6), ca, 0n) == True{} : Bool} &
          ({Hp.V.tm(g, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
           {Hp.V.rc(g, Lg.St.cells(s6), foc, 0n) == True{} : Bool})))), hSle)
    case 1n++gp:
      +eg = Equal.trans(Nat, U32.to_nat(Lg.St.next(s6)), U32.to_nat(Lg.St.next(s5)), 1n+gp,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s6), Lg.St.next(s5), enx), eg5)
      rt.tupa.kids_in_s6_nz_k(gp, x, s6, ca, a, foc, v, eg,
        rt.v_tm_shrink(gp, S, 1n+gp, x, Lg.St.cells(s6), ca, 0n, a, hSle, eta6, hrca6, ham_a6),
        rt.v_tm_shrink(gp, S, 1n+gp, x, Lg.St.cells(s6), foc, 0n, v, hSle, etv6, hrcv6, ham_v6))

def rt.tupa.kids_in_s6(+x: Hp.Cx, +s5: Cr.Cir.State, +L5: List<&2, U32>, +vcell: Cr.Cir.Cell,
  +ca: U32, +a: Bk.Term, +foc: U32, +v: Bk.Term,
  +hroom5: {Hp.Room(x, s5, L5) == True{} : Bool},
  +eta: {Hp.V.at(x, s5, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>},
  +hrca: {Hp.V.rc(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), ca, 0n) == True{} : Bool},
  +hain_a: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), ca), x, s5, L5) == True{} : Bool},
  +etv: {Hp.V.at(x, s5, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>},
  +hrcv: {Hp.V.rc(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), foc, 0n) == True{} : Bool},
  +hain_v: {Hp.V.all.in(Hp.V.cells(U32.to_nat(Lg.St.next(s5)), Lg.St.cells(s5), foc), x, s5, L5) == True{} : Bool}) ->
  &g:Nat -> ({U32.to_nat(Lg.St.next(R.Make.st(s5, Mc.R.n(), vcell))) == 1n+g : Nat} &
    ({Hp.V.tm(g, x, Lg.St.cells(R.Make.st(s5, Mc.R.n(), vcell)), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
     ({Hp.V.rc(g, Lg.St.cells(R.Make.st(s5, Mc.R.n(), vcell)), ca, 0n) == True{} : Bool} &
      ({Hp.V.tm(g, x, Lg.St.cells(R.Make.st(s5, Mc.R.n(), vcell)), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
       {Hp.V.rc(g, Lg.St.cells(R.Make.st(s5, Mc.R.n(), vcell)), foc, 0n) == True{} : Bool})))) :
  +s6 = R.Make.st(s5, Mc.R.n(), vcell)
  +m5 = Lg.St.cells(s5)
  +m6 = Lg.St.cells(s6)
  +g5 = U32.to_nat(Lg.St.next(s5))
  +hfix5 = K.bool.and_r(Hp.Part(x, s5, L5), Hp.Fix(x, s5), hroom5)
  +hnx_max = rt.fix.nx_le_max(x, s5, hfix5)
  +him_max = rt.fix.im_le_max(x, s5, hfix5)
  +hagree_a = rt.make_st_agree(Hp.V.cells(g5, m5, ca), s5, Mc.R.n(), vcell, rt.not_mem_alloc_cell(Hp.V.cells(g5, m5, ca), x, s5, L5, hroom5, hain_a))
  +hagree_v = rt.make_st_agree(Hp.V.cells(g5, m5, foc), s5, Mc.R.n(), vcell, rt.not_mem_alloc_cell(Hp.V.cells(g5, m5, foc), x, s5, L5, hroom5, hain_v))
  +eta6 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g5, x, m6, ca, 0n), Hp.V.tm(g5, x, m5, ca, 0n), Some{a}, Hp.view.frame(g5, x, m5, m6, ca, 0n, hagree_a), eta)
  +hrca6 = Equal.trans(Bool, Hp.V.rc(g5, m6, ca, 0n), Hp.V.rc(g5, m5, ca, 0n), True{}, Hp.view.rc_frame(g5, m5, m6, ca, 0n, hagree_a), hrca)
  +etv6 = Equal.trans(Maybe<&2, Bk.Term>, Hp.V.tm(g5, x, m6, foc, 0n), Hp.V.tm(g5, x, m5, foc, 0n), Some{v}, Hp.view.frame(g5, x, m5, m6, foc, 0n, hagree_v), etv)
  +hrcv6 = Equal.trans(Bool, Hp.V.rc(g5, m6, foc, 0n), Hp.V.rc(g5, m5, foc, 0n), True{}, Hp.view.rc_frame(g5, m5, m6, foc, 0n, hagree_v), hrcv)
  K.bool.case(U32.is_zero(Lg.St.reg(s5, Mc.R.free())),
    &g:Nat -> ({U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
      ({Hp.V.tm(g, x, m6, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
       ({Hp.V.rc(g, m6, ca, 0n) == True{} : Bool} &
        ({Hp.V.tm(g, x, m6, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
         {Hp.V.rc(g, m6, foc, 0n) == True{} : Bool})))),
    hz => (
      +eg = Equal.trans(Nat, U32.to_nat(Lg.St.next(s6)), U32.to_nat(U32.inc(Lg.St.next(s5))), 1n+g5,
        Equal.cong(U32, Nat, z => U32.to_nat(z), Lg.St.next(s6), U32.inc(Lg.St.next(s5)), rt.make_st_next_zero(s5, Mc.R.n(), vcell, hz)),
        rt.u32.to_nat_inc(Lg.St.next(s5), hnx_max))
      Tuple{g5, Tuple{eg, Tuple{eta6, Tuple{hrca6, Tuple{etv6, hrcv6}}}}}),
    hnz => (
      +enx = rt.make_st_next_nz(s5, Mc.R.n(), vcell, hnz)
      +S = List.append(&2, U32, rt.u32_range(U32.to_nat(Hp.Cx.im(x)), 1), L5)
      +hSle = rt.tupa.free_nz_S_le(x, s5, L5, hroom5, hnz)
      +ham_a = rt.all_in_to_all_mem(Hp.V.cells(g5, m5, ca), x, s5, L5, him_max, hain_a)
      +ham_v = rt.all_in_to_all_mem(Hp.V.cells(g5, m5, foc), x, s5, L5, him_max, hain_v)
      +ecells_a = rt.v_cells_frame(g5, m5, m6, ca, hagree_a)
      +ecells_v = rt.v_cells_frame(g5, m5, m6, foc, hagree_v)
      +ham_a6 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(g5, m6, ca), Hp.V.cells(g5, m5, ca), ecells_a) : {rt.all_mem(_, S) == True{} : Bool}; ham_a) :
        {rt.all_mem(Hp.V.cells(g5, m6, ca), S) == True{} : Bool}}
      +ham_v6 = {(%Equal.sym(List<&2, U32>, Hp.V.cells(g5, m6, foc), Hp.V.cells(g5, m5, foc), ecells_v) : {rt.all_mem(_, S) == True{} : Bool}; ham_v) :
        {rt.all_mem(Hp.V.cells(g5, m6, foc), S) == True{} : Bool}}
      rt.tupa.kids_in_s6_nz(g5, x, s5, s6, S, ca, a, foc, v, {==}, enx, hSle, eta6, hrca6, ham_a6, etv6, hrcv6, ham_v6)))

def rt.v_beq_refl(b: Bool) -> {Hp.V.beq(b, b) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def rt.tupa.node_ok_held(+x: Hp.Cx, +s6: Cr.Cir.State, +n: U32, +q: Bk.Quan, +a: Bk.Term, +v: Bk.Term, +ca: U32, +foc: U32, +g: Nat,
  +etg6: {Hp.Tg(Lg.St.cells(s6), n) == 10 : U32},
  +eqn6: {Hp.Qn(Lg.St.cells(s6), n) == Mc.Img.quan(q) : U32},
  +ef2: {Hp.Fd(2n, Lg.St.cells(s6), n) == ca : U32},
  +ef3: {Hp.Fd(3n, Lg.St.cells(s6), n) == foc : U32},
  +emk6: {Hp.V.mask(Lg.St.cells(s6), n) == 3 : U32},
  +hn_nz: {U32.is_zero(n) == False{} : Bool},
  +hchk6: {Hp.V.chk(x, Lg.St.cells(s6), n, 0n, Bk.Term.Tup{q, a, v}) == True{} : Bool},
  p: {U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
    ({Hp.V.tm(g, x, Lg.St.cells(s6), ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
     ({Hp.V.rc(g, Lg.St.cells(s6), ca, 0n) == True{} : Bool} &
      ({Hp.V.tm(g, x, Lg.St.cells(s6), foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
       {Hp.V.rc(g, Lg.St.cells(s6), foc, 0n) == True{} : Bool})))) ->
  {Hp.V.held.at(x, s6, n, 0n, Bk.Term.Tup{q, a, v}) == True{} : Bool}:
  match p:
    case Tuple{+eg, p1}:
      match p1:
        case Tuple{+ea, p2}:
          match p2:
            case Tuple{+hra, p3}:
              match p3:
                case Tuple{+ev, hrv}:
                  +m6 = Lg.St.cells(s6)
                  +etm = {(
                    %Equal.sym(Nat, U32.to_nat(Lg.St.next(s6)), 1n+g, eg) : {Hp.V.tm(_, x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(Bool, U32.is_zero(n), False{}, hn_nz) :
                      {Hp.V.keep(_, Hp.V.build(U32.to_nat(Hp.Tg(m6, n)), x, m6, n, 0n, Hp.V.quan(Hp.Qn(m6, n)),
                        e => Hp.V.tm(g, x, m6, Hp.Fd(2n, m6, n), e), e => Hp.V.tm(g, x, m6, Hp.Fd(3n, m6, n), e), e => Hp.V.tm(g, x, m6, Hp.Fd(4n, m6, n), e)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(U32, Hp.Tg(m6, n), 10, etg6) :
                      {Hp.V.keep(False{}, Hp.V.build(U32.to_nat(_), x, m6, n, 0n, Hp.V.quan(Hp.Qn(m6, n)),
                        e => Hp.V.tm(g, x, m6, Hp.Fd(2n, m6, n), e), e => Hp.V.tm(g, x, m6, Hp.Fd(3n, m6, n), e), e => Hp.V.tm(g, x, m6, Hp.Fd(4n, m6, n), e)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(U32, Hp.Qn(m6, n), Mc.Img.quan(q), eqn6) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{Hp.V.quan(_), x0, y0}, Hp.V.tm(g, x, m6, Hp.Fd(2n, m6, n), 0n), Hp.V.tm(g, x, m6, Hp.Fd(3n, m6, n), 0n)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(Bk.Quan, Hp.V.quan(Mc.Img.quan(q)), q, rt.tupa.v_quan(q)) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{_, x0, y0}, Hp.V.tm(g, x, m6, Hp.Fd(2n, m6, n), 0n), Hp.V.tm(g, x, m6, Hp.Fd(3n, m6, n), 0n)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(U32, Hp.Fd(2n, m6, n), ca, ef2) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, Hp.V.tm(g, x, m6, _, 0n), Hp.V.tm(g, x, m6, Hp.Fd(3n, m6, n), 0n)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(U32, Hp.Fd(3n, m6, n), foc, ef3) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, Hp.V.tm(g, x, m6, ca, 0n), Hp.V.tm(g, x, m6, _, 0n)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m6, ca, 0n), Some{a}, ea) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, _, Hp.V.tm(g, x, m6, foc, 0n)),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(Maybe<&2, Bk.Term>, Hp.V.tm(g, x, m6, foc, 0n), Some{v}, ev) :
                      {Hp.V.keep(False{}, Hp.V.mk2(x0 => y0 => Bk.Term.Tup{q, x0, y0}, Some{a}, _),
                        x, m6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    %Equal.sym(Bool, Hp.V.chk(x, m6, n, 0n, Bk.Term.Tup{q, a, v}), True{}, hchk6) :
                      {Bool.pick(Maybe<&2, Bk.Term>, _, Some{Bk.Term.Tup{q, a, v}}, None{}) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}
                    {==}) : {Hp.V.at(x, s6, n, 0n) == Some{Bk.Term.Tup{q, a, v}} : Maybe<&2, Bk.Term>}}
                  +hvis = Equal.trans(Bool, Hp.V.is(Hp.V.at(x, s6, n, 0n), Bk.Term.Tup{q, a, v}), Hp.V.is(Some{Bk.Term.Tup{q, a, v}}, Bk.Term.Tup{q, a, v}), True{},
                    Equal.cong(Maybe<&2, Bk.Term>, Bool, z => Hp.V.is(z, Bk.Term.Tup{q, a, v}), Hp.V.at(x, s6, n, 0n), Some{Bk.Term.Tup{q, a, v}}, etm),
                    C.term.is_eq_refl(Bk.Term.Tup{q, a, v}))
                  +hrc = {(
                    %Equal.sym(Nat, U32.to_nat(Lg.St.next(s6)), 1n+g, eg) : {Hp.V.rc(_, m6, n, 0n) == True{} : Bool}
                    %Equal.sym(U32, Hp.V.mask(m6, n), 3, emk6) :
                      {Bool.pick(Bool, U32.is_zero(Hp.Tg(m6, n)), U32.is_zero(Hp.Fv(m6, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m6, n)), 0n),
                        Hp.V.rc.kid(U32.and(_, 1), Hp.V.rc(g, m6, Hp.Fd(2n, m6, n), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m6, n), 2n)))) &&
                        Hp.V.rc.kid(U32.and(_, 2), Hp.V.rc(g, m6, Hp.Fd(3n, m6, n), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m6, n), 3n)))) &&
                        Hp.V.rc.kid(U32.and(_, 4), Hp.V.rc(g, m6, Hp.Fd(4n, m6, n), Nat.add(0n, Hs.Tbl.bind(Hp.Tg(m6, n), 4n))))) == True{} : Bool}
                    %Equal.sym(U32, Hp.Tg(m6, n), 10, etg6) :
                      {Bool.pick(Bool, U32.is_zero(_), U32.is_zero(Hp.Fv(m6, n)) || Nat.is_lt(U32.to_nat(Hp.Fd(2n, m6, n)), 0n),
                        Hp.V.rc.kid(U32.and(3, 1), Hp.V.rc(g, m6, Hp.Fd(2n, m6, n), Nat.add(0n, Hs.Tbl.bind(_, 2n)))) &&
                        Hp.V.rc.kid(U32.and(3, 2), Hp.V.rc(g, m6, Hp.Fd(3n, m6, n), Nat.add(0n, Hs.Tbl.bind(_, 3n)))) &&
                        Hp.V.rc.kid(U32.and(3, 4), Hp.V.rc(g, m6, Hp.Fd(4n, m6, n), Nat.add(0n, Hs.Tbl.bind(_, 4n))))) == True{} : Bool}
                    %Equal.sym(U32, Hp.Fd(2n, m6, n), ca, ef2) :
                      {Hp.V.rc(g, m6, _, 0n) && Hp.V.rc(g, m6, Hp.Fd(3n, m6, n), 0n) && True{} == True{} : Bool}
                    %Equal.sym(U32, Hp.Fd(3n, m6, n), foc, ef3) :
                      {Hp.V.rc(g, m6, ca, 0n) && Hp.V.rc(g, m6, _, 0n) && True{} == True{} : Bool}
                    K.bool.and_i(Hp.V.rc(g, m6, ca, 0n) && Hp.V.rc(g, m6, foc, 0n), True{},
                      K.bool.and_i(Hp.V.rc(g, m6, ca, 0n), Hp.V.rc(g, m6, foc, 0n), hra, hrv), {==})) : {Hp.V.rc(U32.to_nat(Lg.St.next(s6)), m6, n, 0n) == True{} : Bool}}
                  K.bool.and_i(Hp.V.is(Hp.V.at(x, s6, n, 0n), Bk.Term.Tup{q, a, v}), Hp.V.rc(U32.to_nat(Lg.St.next(s6)), m6, n, 0n), hvis, hrc)

def rt.tupa.node_ok(+x: Hp.Cx, +s5: Cr.Cir.State, +L5: List<&2, U32>, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +v: Bk.Term, +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +hdr: U32,
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ehdr: {hdr == Mc.Img.header(10, Mc.Img.quan(q), U32.or(256, Bool.pick(U32, El.Term.is_data(Bk.Term.Tup{q, a, v}), 512, 0)),
    U32.max(Hp.Fv(Lg.St.cells(s5), ca), Hp.Fv(Lg.St.cells(s5), foc))) : U32}) ->
  ({U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{hdr, 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s5), R.Alloc.cell(s5), Cr.Cir.Cell{hdr, 1, ca, foc}), R.Alloc.cell(s5)) &&
    R.Node.ok(x, R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}), R.Alloc.cell(s5), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool} &
   {U32.is_ne(U32.and(hdr, Mc.F.static()), 0) == False{} : Bool}):
  +m5 = Lg.St.cells(s5)
  +n = R.Alloc.cell(s5)
  +vcell = {Cr.Cir.Cell{hdr, 1, ca, foc} : Cr.Cir.Cell}
  +s6 = R.Make.st(s5, Mc.R.n(), vcell)
  +m6 = Lg.St.cells(s6)
  +qv = Mc.Img.quan(q)
  +dbool = El.Term.is_data(Bk.Term.Tup{q, a, v})
  +fl = U32.or(256, Bool.pick(U32, dbool, 512, 0))
  +fva = Hp.Fv(m5, ca)
  +fvv = Hp.Fv(m5, foc)
  +fvm = U32.max(fva, fvv)
  +hfits = rt.tupa.fits(q, dbool, fvm, rt.u32.max_lt(fva, fvv, 524288, rt.u32.shrn13_lt(Hp.Fd(0n, m5, ca)), rt.u32.shrn13_lt(Hp.Fd(0n, m5, foc))))
  +htg_h = Equal.trans(U32, Hs.Hd.tag(hdr), Hs.Hd.tag(Mc.Img.header(10, qv, fl, fvm)), 10,
    Equal.cong(U32, U32, z => Hs.Hd.tag(z), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.tag_of(10, qv, fl, fvm, hfits))
  +hqn_h = Equal.trans(U32, Hs.Hd.q(hdr), Hs.Hd.q(Mc.Img.header(10, qv, fl, fvm)), qv,
    Equal.cong(U32, U32, z => Hs.Hd.q(z), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.q_of(10, qv, fl, fvm, hfits))
  +hfv_h = Equal.trans(U32, Hs.Hd.fv(hdr), Hs.Hd.fv(Mc.Img.header(10, qv, fl, fvm)), fvm,
    Equal.cong(U32, U32, z => Hs.Hd.fv(z), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.fv_of(10, qv, fl, fvm, hfits))
  +hbd_h = Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()), False{},
    Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.build()), Hs.Hd.has(Mc.Img.header(10, qv, fl, fvm), Mc.F.build()), Hs.Hd.has(fl, Mc.F.build()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.has_of(10, qv, fl, fvm, Mc.F.build(), hfits, {==})),
    rt.tupa.fl_build(dbool))
  +hst_h = Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()), False{},
    Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.static()), Hs.Hd.has(Mc.Img.header(10, qv, fl, fvm), Mc.F.static()), Hs.Hd.has(fl, Mc.F.static()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.has_of(10, qv, fl, fvm, Mc.F.static(), hfits, {==})),
    rt.tupa.fl_static(dbool))
  +hvl_h = Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.value()), Hs.Hd.has(fl, Mc.F.value()), True{},
    Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.value()), Hs.Hd.has(Mc.Img.header(10, qv, fl, fvm), Mc.F.value()), Hs.Hd.has(fl, Mc.F.value()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.value()), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.has_of(10, qv, fl, fvm, Mc.F.value(), hfits, {==})),
    rt.tupa.fl_value(dbool))
  +hda_h = Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()), dbool,
    Equal.trans(Bool, Hs.Hd.has(hdr, Mc.F.data()), Hs.Hd.has(Mc.Img.header(10, qv, fl, fvm), Mc.F.data()), Hs.Hd.has(fl, Mc.F.data()),
      Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), hdr, Mc.Img.header(10, qv, fl, fvm), ehdr), Hs.hd.has_of(10, qv, fl, fvm, Mc.F.data(), hfits, {==})),
    rt.tupa.fl_data(dbool))
  +mset = Cr.Cir.Cells.set(m5, n, vcell)
  +eget_set = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(mset, n), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, n), vcell, Cr.Cir.Cells.get(m5, n)), vcell,
    Lg.cells.get_set(m5, n, vcell, n),
    Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, vcell, Cr.Cir.Cells.get(m5, n)), U32.is_eq(n, n), True{}, rt.u32.eq_of_nat(n, n, {==})))
  +hcnt = Equal.trans(Bool, Hp.V.counted(mset, n),
    U32.is_lt(Hs.Hd.tag(hdr), 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())), True{},
    Equal.cong(Cr.Cir.Cell, Bool, z => U32.is_lt(U32.and(Cr.Cir.Cell.get(0n, z), 63), 19) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.static()), 0)) && Bool.not(U32.is_ne(U32.and(Cr.Cir.Cell.get(0n, z), Mc.F.build()), 0)),
      Cr.Cir.Cells.get(mset, n), vcell, eget_set),
    Equal.trans(Bool, U32.is_lt(Hs.Hd.tag(hdr), 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())),
      U32.is_lt(10, 19) && Bool.not(False{}) && Bool.not(False{}), True{},
      Equal.trans(Bool, U32.is_lt(Hs.Hd.tag(hdr), 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())),
        U32.is_lt(10, 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())),
        U32.is_lt(10, 19) && Bool.not(False{}) && Bool.not(False{}),
        Equal.cong(U32, Bool, z => U32.is_lt(z, 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())), Hs.Hd.tag(hdr), 10, htg_h),
        Equal.trans(Bool, U32.is_lt(10, 19) && Bool.not(Hs.Hd.has(hdr, Mc.F.static())) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())),
          U32.is_lt(10, 19) && Bool.not(False{}) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())),
          U32.is_lt(10, 19) && Bool.not(False{}) && Bool.not(False{}),
          Equal.cong(Bool, Bool, z => U32.is_lt(10, 19) && Bool.not(z) && Bool.not(Hs.Hd.has(hdr, Mc.F.build())), Hs.Hd.has(hdr, Mc.F.static()), False{}, hst_h),
          Equal.cong(Bool, Bool, z => U32.is_lt(10, 19) && Bool.not(False{}) && Bool.not(z), Hs.Hd.has(hdr, Mc.F.build()), False{}, hbd_h))),
      {==}))
  +m1 = Cr.Cir.Cells.set(m5, n, Cr.Cir.Cell.zero())
  +eget6 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, n), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), n), vcell,
    Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, n), m6, Cr.Cir.Cells.set(m1, n, vcell), rt.make_st_cells(s5, Mc.R.n(), vcell)),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), n), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, n), vcell, Cr.Cir.Cells.get(m1, n)), vcell,
      Lg.cells.get_set(m1, n, vcell, n),
      Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, vcell, Cr.Cir.Cells.get(m1, n)), U32.is_eq(n, n), True{}, rt.u32.eq_of_nat(n, n, {==}))))
  +ef0 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(0n, z), Cr.Cir.Cells.get(m6, n), vcell, eget6)
  +ef2 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(2n, z), Cr.Cir.Cells.get(m6, n), vcell, eget6)
  +ef3 = Equal.cong(Cr.Cir.Cell, U32, z => Cr.Cir.Cell.get(3n, z), Cr.Cir.Cells.get(m6, n), vcell, eget6)
  +etg6 = Equal.trans(U32, Hp.Tg(m6, n), Hs.Hd.tag(hdr), 10, Equal.cong(U32, U32, z => Hs.Hd.tag(z), Hp.Fd(0n, m6, n), hdr, ef0), htg_h)
  +eqn6 = Equal.trans(U32, Hp.Qn(m6, n), Hs.Hd.q(hdr), qv, Equal.cong(U32, U32, z => Hs.Hd.q(z), Hp.Fd(0n, m6, n), hdr, ef0), hqn_h)
  +efv6 = Equal.trans(U32, Hp.Fv(m6, n), Hs.Hd.fv(hdr), fvm, Equal.cong(U32, U32, z => Hs.Hd.fv(z), Hp.Fd(0n, m6, n), hdr, ef0), hfv_h)
  +ebd6 = Equal.trans(Bool, Hp.Fl(m6, n, Mc.F.build()), Hs.Hd.has(hdr, Mc.F.build()), False{}, Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.build()), Hp.Fd(0n, m6, n), hdr, ef0), hbd_h)
  +est6 = Equal.trans(Bool, Hp.Fl(m6, n, Mc.F.static()), Hs.Hd.has(hdr, Mc.F.static()), False{}, Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.static()), Hp.Fd(0n, m6, n), hdr, ef0), hst_h)
  +evl6 = Equal.trans(Bool, Hp.Fl(m6, n, Mc.F.value()), Hs.Hd.has(hdr, Mc.F.value()), True{}, Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.value()), Hp.Fd(0n, m6, n), hdr, ef0), hvl_h)
  +eda6 = Equal.trans(Bool, Hp.Fl(m6, n, Mc.F.data()), Hs.Hd.has(hdr, Mc.F.data()), dbool, Equal.cong(U32, Bool, z => Hs.Hd.has(z, Mc.F.data()), Hp.Fd(0n, m6, n), hdr, ef0), hda_h)
  +hroom5 = rt.h.room(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hfix5 = K.bool.and_r(Hp.Part(x, s5, L5), Hp.Fix(x, s5), hroom5)
  +hrts5 = rt.h.rts(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +ha_rt = K.bool.and_l((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca) && Hp.V.held.at(x, s5, ca, 0n, a), Hp.Rts([Hp.Rt{foc, 0n, v}], x, s5), hrts5)
  +hrts5b = K.bool.and_r((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca) && Hp.V.held.at(x, s5, ca, 0n, a), Hp.Rts([Hp.Rt{foc, 0n, v}], x, s5), hrts5)
  +hv_rt = K.bool.and_l((Hp.V.own(x, s5, foc) || Hp.V.img(x, m5, foc)) && Lg.St.is_cell(s5, foc) && Hp.V.held.at(x, s5, foc, 0n, v), True{}, hrts5b)
  +hheld_a = K.bool.and_r((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca), Hp.V.held.at(x, s5, ca, 0n, a), ha_rt)
  +hheld_v = K.bool.and_r((Hp.V.own(x, s5, foc) || Hp.V.img(x, m5, foc)) && Lg.St.is_cell(s5, foc), Hp.V.held.at(x, s5, foc, 0n, v), hv_rt)
  +eta = rt.v_is_some(Hp.V.at(x, s5, ca, 0n), a, K.bool.and_l(Hp.V.is(Hp.V.at(x, s5, ca, 0n), a), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, ca, 0n), hheld_a))
  +hrca = K.bool.and_r(Hp.V.is(Hp.V.at(x, s5, ca, 0n), a), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, ca, 0n), hheld_a)
  +etv = rt.v_is_some(Hp.V.at(x, s5, foc, 0n), v, K.bool.and_l(Hp.V.is(Hp.V.at(x, s5, foc, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, foc, 0n), hheld_v))
  +hrcv = K.bool.and_r(Hp.V.is(Hp.V.at(x, s5, foc, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, foc, 0n), hheld_v)
  +hain_a = rt.first_rt_cells_in(x, s5, L5, ca, 0n, a, [Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hH5s = Hp.h.rts_swap(x, s5, L5, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, [], fs, [], hH5)
  +hain_v = rt.first_rt_cells_in(x, s5, L5, foc, 0n, v, [Hp.Rt{ca, 0n, a}], fs, [], hH5s)
  +hca_in = rt.v_cells_head_in(U32.to_nat(Lg.St.next(s5)), x, s5, L5, ca, 0n, a, eta, hain_a)
  +hfoc_in = rt.v_cells_head_in(U32.to_nat(Lg.St.next(s5)), x, s5, L5, foc, 0n, v, etv, hain_v)
  +hca_ne_n = rt.alloc_cell_ne_in(x, s5, L5, ca, hroom5, hca_in)
  +hfoc_ne_n = rt.alloc_cell_ne_in(x, s5, L5, foc, hroom5, hfoc_in)
  +hn_ne_ca = K.bool.case(U32.is_eq(n, ca), {U32.is_eq(n, ca) == False{} : Bool},
    ht => K.bool.tf({U32.is_eq(n, ca) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(ca, n), False{},
      Equal.sym(Bool, U32.is_eq(ca, n), True{}, rt.u32.eq_of_nat(ca, n, Equal.cong(U32, Nat, z => U32.to_nat(z), ca, n, Equal.sym(U32, n, ca, SB.U32.eq(n, ca, ht))))), hca_ne_n)), hf => hf)
  +hn_ne_foc = K.bool.case(U32.is_eq(n, foc), {U32.is_eq(n, foc) == False{} : Bool},
    ht => K.bool.tf({U32.is_eq(n, foc) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(foc, n), False{},
      Equal.sym(Bool, U32.is_eq(foc, n), True{}, rt.u32.eq_of_nat(foc, n, Equal.cong(U32, Nat, z => U32.to_nat(z), foc, n, Equal.sym(U32, n, foc, SB.U32.eq(n, foc, ht))))), hfoc_ne_n)), hf => hf)
  +eca6 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, ca), Cr.Cir.Cells.get(m1, ca), Cr.Cir.Cells.get(m5, ca),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, ca), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), ca), Cr.Cir.Cells.get(m1, ca),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, ca), m6, Cr.Cir.Cells.set(m1, n, vcell), rt.make_st_cells(s5, Mc.R.n(), vcell)),
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), ca), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, ca), vcell, Cr.Cir.Cells.get(m1, ca)), Cr.Cir.Cells.get(m1, ca),
        Lg.cells.get_set(m1, n, vcell, ca), Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, vcell, Cr.Cir.Cells.get(m1, ca)), U32.is_eq(n, ca), False{}, hn_ne_ca))),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, ca), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, ca), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m5, ca)), Cr.Cir.Cells.get(m5, ca),
      Lg.cells.get_set(m5, n, Cr.Cir.Cell.zero(), ca), Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m5, ca)), U32.is_eq(n, ca), False{}, hn_ne_ca)))
  +efoc6 = Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, foc), Cr.Cir.Cells.get(m1, foc), Cr.Cir.Cells.get(m5, foc),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m6, foc), Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), foc), Cr.Cir.Cells.get(m1, foc),
      Equal.cong(Cr.Cir.Cells, Cr.Cir.Cell, z => Cr.Cir.Cells.get(z, foc), m6, Cr.Cir.Cells.set(m1, n, vcell), rt.make_st_cells(s5, Mc.R.n(), vcell)),
      Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(Cr.Cir.Cells.set(m1, n, vcell), foc), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, foc), vcell, Cr.Cir.Cells.get(m1, foc)), Cr.Cir.Cells.get(m1, foc),
        Lg.cells.get_set(m1, n, vcell, foc), Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, vcell, Cr.Cir.Cells.get(m1, foc)), U32.is_eq(n, foc), False{}, hn_ne_foc))),
    Equal.trans(Cr.Cir.Cell, Cr.Cir.Cells.get(m1, foc), Bool.pick(Cr.Cir.Cell, U32.is_eq(n, foc), Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m5, foc)), Cr.Cir.Cells.get(m5, foc),
      Lg.cells.get_set(m5, n, Cr.Cir.Cell.zero(), foc), Equal.cong(Bool, Cr.Cir.Cell, b0 => Bool.pick(Cr.Cir.Cell, b0, Cr.Cir.Cell.zero(), Cr.Cir.Cells.get(m5, foc)), U32.is_eq(n, foc), False{}, hn_ne_foc)))
  +efva6 = Equal.cong(Cr.Cir.Cell, U32, z => U32.shrn(Cr.Cir.Cell.get(0n, z), 13n), Cr.Cir.Cells.get(m6, ca), Cr.Cir.Cells.get(m5, ca), eca6)
  +efvv6 = Equal.cong(Cr.Cir.Cell, U32, z => U32.shrn(Cr.Cir.Cell.get(0n, z), 13n), Cr.Cir.Cells.get(m6, foc), Cr.Cir.Cells.get(m5, foc), efoc6)
  +efvkids = Equal.trans(U32, Hp.V.fv.kids(m6, n),
    U32.max(Mc.Img.down(Hp.Fv(m6, ca), 0), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)), fvm,
    Equal.trans(U32, Hp.V.fv.kids(m6, n),
      U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, ca), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, foc), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
          Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
      U32.max(Mc.Img.down(Hp.Fv(m6, ca), 0), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)),
      Equal.trans(U32, Hp.V.fv.kids(m6, n),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(2n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(3n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
        U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, ca), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, foc), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
        Equal.cong(U32, U32, tg => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(tg), 1)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(2n, m6, n)), U32.from_nat(Hs.Tbl.bind(tg, 2n)))),
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(tg), 2)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(3n, m6, n)), U32.from_nat(Hs.Tbl.bind(tg, 3n)))),
            Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(tg), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(tg, 4n)))))),
          Hp.Tg(m6, n), 10, etg6),
        Equal.trans(U32,
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(2n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(3n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, ca), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(3n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
          U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, ca), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, foc), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
          Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, z), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(3n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
            Hp.Fd(2n, m6, n), ca, ef2),
          Equal.cong(U32, U32, z => U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 1)), 0, Mc.Img.down(Hp.Fv(m6, ca), U32.from_nat(Hs.Tbl.bind(10, 2n)))),
            U32.max(Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 2)), 0, Mc.Img.down(Hp.Fv(m6, z), U32.from_nat(Hs.Tbl.bind(10, 3n)))),
              Bool.pick(U32, U32.is_zero(U32.and(Hs.Tbl.mask(10), 4)), 0, Mc.Img.down(Hp.Fv(m6, Hp.Fd(4n, m6, n)), U32.from_nat(Hs.Tbl.bind(10, 4n)))))),
            Hp.Fd(3n, m6, n), foc, ef3))),
      {==}),
    Equal.trans(U32, U32.max(Mc.Img.down(Hp.Fv(m6, ca), 0), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)),
      U32.max(Hp.Fv(m6, ca), Hp.Fv(m6, foc)), fvm,
      Equal.trans(U32, U32.max(Mc.Img.down(Hp.Fv(m6, ca), 0), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)),
        U32.max(Hp.Fv(m6, ca), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)), U32.max(Hp.Fv(m6, ca), Hp.Fv(m6, foc)),
        Equal.cong(U32, U32, z => U32.max(z, U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0)), Mc.Img.down(Hp.Fv(m6, ca), 0), Hp.Fv(m6, ca), rt.u32.img_down_0(Hp.Fv(m6, ca))),
        Equal.cong(U32, U32, z => U32.max(Hp.Fv(m6, ca), z), U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0), Hp.Fv(m6, foc),
          Equal.trans(U32, U32.max(Mc.Img.down(Hp.Fv(m6, foc), 0), 0), Mc.Img.down(Hp.Fv(m6, foc), 0), Hp.Fv(m6, foc),
            rt.u32.max_zero_r(Mc.Img.down(Hp.Fv(m6, foc), 0)), rt.u32.img_down_0(Hp.Fv(m6, foc))))),
      Equal.trans(U32, U32.max(Hp.Fv(m6, ca), Hp.Fv(m6, foc)), U32.max(fva, Hp.Fv(m6, foc)), fvm,
        Equal.cong(U32, U32, z => U32.max(z, Hp.Fv(m6, foc)), Hp.Fv(m6, ca), fva, efva6),
        Equal.cong(U32, U32, z => U32.max(fva, z), Hp.Fv(m6, foc), fvv, efvv6))))
  +hfvok6 = Equal.trans(Bool, Hp.V.fv.ok(m6, n), U32.is_eq(fvm, fvm), True{},
    Equal.trans(Bool, Hp.V.fv.ok(m6, n), U32.is_eq(Hp.Fv(m6, n), Hp.V.fv.kids(m6, n)), U32.is_eq(fvm, fvm),
      Equal.cong(U32, Bool, tg => Bool.pick(Bool, U32.is_zero(tg), U32.is_zero(Hp.Fv(m6, n)) || U32.is_eq(Hp.Fv(m6, n), Hp.V.fv.var(Hp.Fd(2n, m6, n))), U32.is_eq(Hp.Fv(m6, n), Hp.V.fv.kids(m6, n))),
        Hp.Tg(m6, n), 10, etg6),
      Equal.trans(Bool, U32.is_eq(Hp.Fv(m6, n), Hp.V.fv.kids(m6, n)), U32.is_eq(fvm, Hp.V.fv.kids(m6, n)), U32.is_eq(fvm, fvm),
        Equal.cong(U32, Bool, z => U32.is_eq(z, Hp.V.fv.kids(m6, n)), Hp.Fv(m6, n), fvm, efv6),
        Equal.cong(U32, Bool, z => U32.is_eq(fvm, z), Hp.V.fv.kids(m6, n), fvm, efvkids))),
    rt.u32.eq_of_nat(fvm, fvm, {==}))
  +hvals = rt.tupa.vals_ok(Hp.Cx.ds(x), q, k, a, b, v, fs, ok)
  +hbeq_d = rt.v_beq_refl(dbool)
  +hchk6 = {(
    %Equal.sym(Bool, Hp.Fl(m6, n, Mc.F.build()), False{}, ebd6) :
      {Bool.not(_) && Hp.V.beq(Hp.Fl(m6, n, Mc.F.data()), dbool) && (Bool.not(Hp.Fl(m6, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{})) &&
       Hp.V.q.ok(Hp.Qn(m6, n), Bk.Term.Tup{q, a, v}) && Hp.V.leaf.ok(x, U32.is_zero(Hp.Fv(m6, n)), Hp.Fd(2n, m6, n), 0n, Bk.Term.Tup{q, a, v}) &&
       Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m6, n, Mc.F.data()), dbool, eda6) :
      {True{} && Hp.V.beq(_, dbool) && (Bool.not(Hp.Fl(m6, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{})) &&
       Hp.V.q.ok(Hp.Qn(m6, n), Bk.Term.Tup{q, a, v}) && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.beq(dbool, dbool), True{}, hbeq_d) :
      {_ && (Bool.not(Hp.Fl(m6, n, Mc.F.value())) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{})) &&
       Hp.V.q.ok(Hp.Qn(m6, n), Bk.Term.Tup{q, a, v}) && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m6, n, Mc.F.value()), True{}, evl6) :
      {(Bool.not(_) || El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{})) && Hp.V.q.ok(Hp.Qn(m6, n), Bk.Term.Tup{q, a, v}) && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, El.Eval.vals(Hp.Cx.ds(x), Bk.Term.Tup{q, a, v}, False{}), True{}, hvals) :
      {_ && Hp.V.q.ok(Hp.Qn(m6, n), Bk.Term.Tup{q, a, v}) && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(U32, Hp.Qn(m6, n), qv, eqn6) :
      {U32.is_eq(_, qv) && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, U32.is_eq(qv, qv), True{}, rt.u32.eq_of_nat(qv, qv, {==})) :
      {_ && True{} && Hp.V.fv.ok(m6, n) && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, Hp.V.fv.ok(m6, n), True{}, hfvok6) :
      {_ && Hp.V.st.ok(m6, n) == True{} : Bool}
    %Equal.sym(Bool, Hp.Fl(m6, n, Mc.F.static()), False{}, est6) :
      {(Bool.not(_) || (Hp.V.all.static(Hp.Ptrs(m6, n), m6) && (Bool.not(U32.is_zero(Hp.Tg(m6, n))) || Bool.not(U32.is_zero(Hp.Fv(m6, n)))))) == True{} : Bool}
    {==}) : {Hp.V.chk(x, m6, n, 0n, Bk.Term.Tup{q, a, v}) == True{} : Bool}}
  +hn_nz = K.bool.case(U32.is_zero(Lg.St.reg(s5, Mc.R.free())), {U32.is_zero(n) == False{} : Bool},
    hz => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s5, Mc.R.free())), True{}, hz) : {U32.is_zero(Bool.pick(U32, _, Lg.St.next(s5), Lg.St.reg(s5, Mc.R.free()))) == False{} : Bool}
      rt.u32.ne_zero(Hp.Cx.im(x), Hp.Cx.fi(x), Lg.St.next(s5), rt.fix.im_lt_fi(x, s5, hfix5), rt.fix.fi_le_nx(x, s5, hfix5))),
    hnz => (
      %Equal.sym(Bool, U32.is_zero(Lg.St.reg(s5, Mc.R.free())), False{}, hnz) : {U32.is_zero(Bool.pick(U32, _, Lg.St.next(s5), Lg.St.reg(s5, Mc.R.free()))) == False{} : Bool}
      hnz))
  +emk6 = Equal.trans(U32, Hp.V.mask(m6, n), Hs.Tbl.mask(Hp.Tg(m6, n)), 3,
    rt.v_mask_not_build(m6, n, ebd6), Equal.cong(U32, U32, z => Hs.Tbl.mask(z), Hp.Tg(m6, n), 10, etg6))
  +eptrs6 = Equal.trans(List<&2, U32>, Hp.Ptrs(m6, n), [Hp.Fd(2n, m6, n), Hp.Fd(3n, m6, n)], [ca, foc],
    Equal.cong(U32, List<&2, U32>, mk => Hp.V.opt(U32.and(mk, 1), Hp.Fd(2n, m6, n), Hp.V.opt(U32.and(mk, 2), Hp.Fd(3n, m6, n), Hp.V.opt(U32.and(mk, 4), Hp.Fd(4n, m6, n), []))),
      Hp.V.mask(m6, n), 3, emk6),
    Equal.trans(List<&2, U32>, [Hp.Fd(2n, m6, n), Hp.Fd(3n, m6, n)], [ca, Hp.Fd(3n, m6, n)], [ca, foc],
      Equal.cong(U32, List<&2, U32>, z => [z, Hp.Fd(3n, m6, n)], Hp.Fd(2n, m6, n), ca, ef2),
      Equal.cong(U32, List<&2, U32>, z => [ca, z], Hp.Fd(3n, m6, n), foc, ef3)))
  +hptrs_eq = Equal.trans(Bool, R.Cells.is_eq([ca, foc], Hp.Ptrs(m6, n)), R.Cells.is_eq([ca, foc], [ca, foc]), True{},
    Equal.cong(List<&2, U32>, Bool, z => R.Cells.is_eq([ca, foc], z), Hp.Ptrs(m6, n), [ca, foc], eptrs6),
    K.bool.and_i(U32.is_eq(ca, ca), U32.is_eq(foc, foc) && True{}, rt.u32.eq_of_nat(ca, ca, {==}),
      K.bool.and_i(U32.is_eq(foc, foc), True{}, rt.u32.eq_of_nat(foc, foc, {==}), {==})))
  +hheld6 = rt.ex_elim(Nat,
    g => ({U32.to_nat(Lg.St.next(s6)) == 1n+g : Nat} &
      ({Hp.V.tm(g, x, m6, ca, 0n) == Some{a} : Maybe<&2, Bk.Term>} &
       ({Hp.V.rc(g, m6, ca, 0n) == True{} : Bool} &
        ({Hp.V.tm(g, x, m6, foc, 0n) == Some{v} : Maybe<&2, Bk.Term>} &
         {Hp.V.rc(g, m6, foc, 0n) == True{} : Bool})))),
    {Hp.V.held.at(x, s6, n, 0n, Bk.Term.Tup{q, a, v}) == True{} : Bool},
    rt.tupa.kids_in_s6(x, s5, L5, vcell, ca, a, foc, v, hroom5, eta, hrca, hain_a, etv, hrcv, hain_v),
    g => p => rt.tupa.node_ok_held(x, s6, n, q, a, v, ca, foc, g, etg6, eqn6, ef2, ef3, emk6, hn_nz, hchk6, p))
  +hnode_ok = K.bool.and_i(Hp.V.held.at(x, s6, n, 0n, Bk.Term.Tup{q, a, v}), R.Cells.is_eq([ca, foc], Hp.Ptrs(m6, n)), hheld6, hptrs_eq)
  Tuple{K.bool.and_i(True{} && Hp.V.counted(mset, n), R.Node.ok(x, s6, n, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}),
    K.bool.and_i(True{}, Hp.V.counted(mset, n), {==}, hcnt), hnode_ok), hst_h}

def rt.tupa.after_make_k(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s5: Cr.Cir.State, +s6: Cr.Cir.State, +L5: List<&2, U32>, +hdr: U32,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +enx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hl5: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  +es6: {s6 == R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}) : Cr.Cir.State},
  +hnx_m: {U32.is_le(Lg.St.next(R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc})), 214748364) == True{} : Bool},
  +hroom5: {Hp.Room(x, s5, L5) == True{} : Bool},
  +hfix5: {Hp.Fix(x, s5) == True{} : Bool},
  +hrn6m: {Lg.Reg(R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}), Mc.R.n()) == Some{R.Alloc.cell(s5)} : Maybe<&2, U32>},
  +hrmod6m: {Lg.Reg(R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}), Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  pnode: {U32.is_eq(Cr.Cir.Cell.get(1n, Cr.Cir.Cell{hdr, 1, ca, foc}), 1) &&
    Hp.V.counted(Cr.Cir.Cells.set(Lg.St.cells(s5), R.Alloc.cell(s5), Cr.Cir.Cell{hdr, 1, ca, foc}), R.Alloc.cell(s5)) &&
    R.Node.ok(x, R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}), R.Alloc.cell(s5), [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}) == True{} : Bool} &
    {U32.is_ne(U32.and(hdr, Mc.F.static()), 0) == False{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s6,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  match pnode:
    case Tuple{+hc_node, hns}:
      +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
      +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +vcell = {Cr.Cir.Cell{hdr, 1, ca, foc} : Cr.Cir.Cell}
      +s6m = R.Make.st(s5, Mc.R.n(), vcell)
      +n = R.Alloc.cell(s5)
      +hH6m = R.h.node(x, s5, L5, [], fs, [], Mc.R.n(), vcell, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], Bk.Term.Tup{q, a, v}, hH5, {==}, hnx_m, hc_node)
      +hfix6m = rt.h.fix(x, s6m, Con{n, L5}, [Hp.Rt{n, 0n, Bk.Term.Tup{q, a, v}}], fs, [], hH6m)
      +lt_foc6m = rt.reg_lt(x, s6m, Mc.R.focus(), hfix6m, {==})
      +s7 = Lg.St.set(s6m, Mc.R.focus(), n)
      +hH7 = Hp.h.set(x, s6m, Con{n, L5}, [Hp.Rt{n, 0n, Bk.Term.Tup{q, a, v}}], fs, [], Mc.R.focus(), n, hH6m, {==})
      +efoc7 = rt.reg_val(s7, Mc.R.focus(), n, rt.reg.set_eq(s6m, Mc.R.focus(), n, lt_foc6m))
      +hmod7 = Equal.cong(Maybe<&2, U32>, Bool, z => I.Mb.is(z, 1), Lg.Reg(s7, Mc.R.mode()), Some{1},
        Equal.trans(Maybe<&2, U32>, Lg.Reg(s7, Mc.R.mode()), Lg.Reg(s6m, Mc.R.mode()), Some{1},
          rt.reg.set_ne(s6m, Mc.R.focus(), n, Mc.R.mode(), lt_foc6m, {==}), hrmod6m))
      +hH_live = Equal.trans(Bool, Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{Lg.St.reg(s7, Mc.R.focus()), 0n, Bk.Term.Tup{q, a, v}}], fs, []),
        Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{n, 0n, Bk.Term.Tup{q, a, v}}], fs, []), True{},
        Equal.cong(U32, Bool, z => Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{z, 0n, Bk.Term.Tup{q, a, v}}], fs, []), Lg.St.reg(s7, Mc.R.focus()), n, efoc7),
        Hp.h.live(x, s7, Con{n, L5}, [Hp.Rt{n, 0n, Bk.Term.Tup{q, a, v}}], fs, [], hH7))
      +ef_7 = Equal.trans(U32, Lg.St.first(s7), Lg.St.first(s6m), Lg.St.first(st),
        rt.first.set(s6m, Mc.R.focus(), n), Equal.trans(U32, Lg.St.first(s6m), Lg.St.first(s5), Lg.St.first(st), rt.make_st_first(s5, Mc.R.n(), vcell), ef_5))
      +hstat7 = Equal.trans(Bool, Nat.is_le(Me.Stat(s7), Me.Stat(st)), Nat.is_le(Me.Stat(s6m), Me.Stat(st)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(z, Me.Stat(st)), Me.Stat(s7), Me.Stat(s6m), rt.stat.set(s6m, Mc.R.focus(), n)),
        rt.nat.le_trans(Me.Stat(s6m), Me.Stat(s5), Me.Stat(st), rt.make_st_stat_le(x, s5, Mc.R.n(), vcell, hfix5, hns), hstat5))
      +hhw6m_5 = rt.make_st_hw(x, s5, L5, Mc.R.n(), vcell, hroom5)
      +hhw7 = {(%Equal.sym(U32, Lg.St.next(s7), Lg.St.next(s6m), Lg.next.set(s6m, Mc.R.focus(), n)) :
        {Nat.is_le(U32.to_nat(_), Nat.max(U32.to_nat(Lg.St.next(st)), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L5)))) == True{} : Bool};
        (%enx5 : {Nat.is_le(U32.to_nat(Lg.St.next(s6m)), Nat.max(U32.to_nat(_), Nat.add(U32.to_nat(Hp.Cx.fi(x)), 1n+List.length(&2, U32, L5)))) == True{} : Bool}; hhw6m_5)) :
        {R.Hw(st, s7, Hp.Cx.fi(x), 1n+List.length(&2, U32, L5)) == True{} : Bool}}
      +hk1 = N.le_trans(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
        N.toLe(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), hl5), rt.need_ge_1(x, st, s0, iv))
      +hnext = K.bool.and_i(R.MInv(x, s7, A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}), Mv.Next.mem(x, st, s0, s7),
        K.bool.and_i(R.MInv.mode(s7, True{}), Hp.H(x, s7, Hp.V.Live(s7), [Hp.Rt{Lg.St.reg(s7, Mc.R.focus()), 0n, Bk.Term.Tup{q, a, v}}], fs, []), hmod7, hH_live),
        rt.hw_to_next_mem(x, st, s7, s0, 1n+List.length(&2, U32, L5), ef1, ef_7, hhw7, hk1, hstat7))
      %Equal.sym(Cr.Cir.State, s6, s6m, es6) :
        Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), _, bud,
          Mv.Next(x, st, s0, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}), Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}))
      rt.tot_set1(Mc.R.focus(), Mc.M.g(Mc.R.n()), s6m, bud,
        Mv.Next(x, st, s0, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}), Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
        n, hrn6m, lt_foc6m, hnext)

def rt.tupa.after_make(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s5: Cr.Cir.State, +s6: Cr.Cir.State, +L5: List<&2, U32>, +hdr: U32,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +enx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hl5: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrmod5: {Lg.Reg(s5, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool},
  +ehdr: {hdr == Mc.Img.header(10, Mc.Img.quan(q), U32.or(256, Bool.pick(U32, El.Term.is_data(Bk.Term.Tup{q, a, v}), 512, 0)),
    U32.max(Hp.Fv(Lg.St.cells(s5), ca), Hp.Fv(Lg.St.cells(s5), foc))) : U32},
  pmake: {s6 == R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}) : Cr.Cir.State} & {U32.is_le(Lg.St.next(s6), 214748364) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s6,
    Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  match pmake:
    case Tuple{+es6, hnx6_max}:
      +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
      +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
      +bud = Me.Budget(x, st, s0)
      +vcell = {Cr.Cir.Cell{hdr, 1, ca, foc} : Cr.Cir.Cell}
      +s6m = R.Make.st(s5, Mc.R.n(), vcell)
      +n = R.Alloc.cell(s5)
      +hnx_m = {(%es6 : {U32.is_le(Lg.St.next(_), 214748364) == True{} : Bool}; hnx6_max) : {U32.is_le(Lg.St.next(s6m), 214748364) == True{} : Bool}}
      +hroom5 = rt.h.room(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
      +hfix5 = K.bool.and_r(Hp.Part(x, s5, L5), Hp.Fix(x, s5), hroom5)
      +hn5 = rt.fix.nregs(x, s5, hfix5)
      +hr_mk = K.bool.and_i(Nat.is_lt(Mc.R.n(), Lg.St.nregs(s5)) && Nat.is_lt(Mc.R.free(), Lg.St.nregs(s5)), Bool.not(Nat.is_eq(Mc.R.n(), Mc.R.free())),
        K.bool.and_i(Nat.is_lt(Mc.R.n(), Lg.St.nregs(s5)), Nat.is_lt(Mc.R.free(), Lg.St.nregs(s5)),
          rt.reg_lt(x, s5, Mc.R.n(), hfix5, {==}), rt.reg_lt(x, s5, Mc.R.free(), hfix5, {==})), {==})
      +hrn6m = R.make.regs(s5, Mc.R.n(), vcell, Mc.R.n(), hr_mk)
      +hrmod6m = Equal.trans(Maybe<&2, U32>, Lg.Reg(s6m, Mc.R.mode()), Lg.Reg(s5, Mc.R.mode()), Some{1},
        R.make.regs(s5, Mc.R.n(), vcell, Mc.R.mode(), hr_mk), hrmod5)
      rt.tupa.after_make_k(x, st, v, q, k, a, b, fs, ca, foc, s5, s6, L5, hdr, iv, ef1, ef_5, enx5, hl5, hH5, hstat5, es6, hnx_m, hroom5, hfix5, hrn6m, hrmod6m,
        rt.tupa.node_ok(x, s5, L5, q, k, a, b, v, fs, ca, foc, hdr, hH5, ok, ehdr))

def rt.tupa.after_pop(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +ca: U32, +foc: U32, +s5: Cr.Cir.State, +L5: List<&2, U32>,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}) == True{} : Bool},
  +ef1: {Hp.Cx.fi(x) == Lg.St.first(st) : U32},
  +ef_5: {Lg.St.first(s5) == Lg.St.first(st) : U32},
  +enx5: {Lg.St.next(s5) == Lg.St.next(st) : U32},
  +hl5: {Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, Hp.V.Live(st))) == True{} : Bool},
  +hH5: {Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) == True{} : Bool},
  +hrx5: {Lg.Reg(s5, Mc.R.x()) == Some{ca} : Maybe<&2, U32>},
  +hrfoc5: {Lg.Reg(s5, Mc.R.focus()) == Some{foc} : Maybe<&2, U32>},
  +hrq5: {Lg.Reg(s5, Mc.R.q()) == Some{Mc.Img.quan(q)} : Maybe<&2, U32>},
  +hrmod5: {Lg.Reg(s5, Mc.R.mode()) == Some{1} : Maybe<&2, U32>},
  +hstat5: {Nat.is_le(Me.Stat(s5), Me.Stat(st)) == True{} : Bool}) ->
  Lg.Tot(Mc.M.do([
    Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
      Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.c(0)),
    Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    s5, Me.Budget(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}),
    Mv.Next(x, st, A.AS{True{}, v, Con{A.AF{A.FK.tupa{}, q, k, a, b}, fs}}, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}})):
  +fr = {A.AF{A.FK.tupa{}, q, k, a, b} : A.AF}
  +s0 = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +bud = Me.Budget(x, st, s0)
  +qv = Mc.Img.quan(q)
  +m5 = Lg.St.cells(s5)
  +ha = Hp.Fd(0n, m5, ca)
  +hv = Hp.Fd(0n, m5, foc)
  +hroom5 = rt.h.room(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hrts5 = rt.h.rts(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +ha_rt = K.bool.and_l((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca) && Hp.V.held.at(x, s5, ca, 0n, a), Hp.Rts([Hp.Rt{foc, 0n, v}], x, s5), hrts5)
  +hrts5b = K.bool.and_r((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca) && Hp.V.held.at(x, s5, ca, 0n, a), Hp.Rts([Hp.Rt{foc, 0n, v}], x, s5), hrts5)
  +hv_rt = K.bool.and_l((Hp.V.own(x, s5, foc) || Hp.V.img(x, m5, foc)) && Lg.St.is_cell(s5, foc) && Hp.V.held.at(x, s5, foc, 0n, v), True{}, hrts5b)
  +hheld_a = K.bool.and_r((Hp.V.own(x, s5, ca) || Hp.V.img(x, m5, ca)) && Lg.St.is_cell(s5, ca), Hp.V.held.at(x, s5, ca, 0n, a), ha_rt)
  +hheld_v = K.bool.and_r((Hp.V.own(x, s5, foc) || Hp.V.img(x, m5, foc)) && Lg.St.is_cell(s5, foc), Hp.V.held.at(x, s5, foc, 0n, v), hv_rt)
  +eta = rt.v_is_some(Hp.V.at(x, s5, ca, 0n), a, K.bool.and_l(Hp.V.is(Hp.V.at(x, s5, ca, 0n), a), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, ca, 0n), hheld_a))
  +etv = rt.v_is_some(Hp.V.at(x, s5, foc, 0n), v, K.bool.and_l(Hp.V.is(Hp.V.at(x, s5, foc, 0n), v), Hp.V.rc(U32.to_nat(Lg.St.next(s5)), m5, foc, 0n), hheld_v))
  +hain_a = rt.first_rt_cells_in(x, s5, L5, ca, 0n, a, [Hp.Rt{foc, 0n, v}], fs, [], hH5)
  +hH5s = Hp.h.rts_swap(x, s5, L5, [], Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}, [], fs, [], hH5)
  +hain_v = rt.first_rt_cells_in(x, s5, L5, foc, 0n, v, [Hp.Rt{ca, 0n, a}], fs, [], hH5s)
  +hca_in = rt.v_cells_head_in(U32.to_nat(Lg.St.next(s5)), x, s5, L5, ca, 0n, a, eta, hain_a)
  +hfoc_in = rt.v_cells_head_in(U32.to_nat(Lg.St.next(s5)), x, s5, L5, foc, 0n, v, etv, hain_v)
  +eda = rt.chk.data(x, m5, ca, 0n, a, Hp.view.chk(U32.to_nat(Lg.St.next(s5)), x, m5, ca, 0n, a, eta))
  +edv = rt.chk.data(x, m5, foc, 0n, v, Hp.view.chk(U32.to_nat(Lg.St.next(s5)), x, m5, foc, 0n, v, etv))
  +ws = {[Mc.R.n(), Mc.R.free()] : List<&2, Nat>}
  +ev_f0x = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Some{ca}, hrx5) :
      {R.Ev.field(0n, _, x, s5, L5) == Some{ha} : Maybe<&2, U32>}
    %Equal.sym(Bool, Hp.V.in(x, s5, L5, ca), True{}, hca_in) : {Bool.pick(Maybe<&2, U32>, _, Some{ha}, None{}) == Some{ha} : Maybe<&2, U32>}
    {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s5, L5, ws) == Some{ha} : Maybe<&2, U32>}}
  +ev_f0f = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Some{foc}, hrfoc5) :
      {R.Ev.field(0n, _, x, s5, L5) == Some{hv} : Maybe<&2, U32>}
    %Equal.sym(Bool, Hp.V.in(x, s5, L5, foc), True{}, hfoc_in) : {Bool.pick(Maybe<&2, U32>, _, Some{hv}, None{}) == Some{hv} : Maybe<&2, U32>}
    {==}) : {R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws) == Some{hv} : Maybe<&2, U32>}}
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
  +ehdr = Equal.trans(U32, hdr,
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
  +h_expr = {Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))) : Cr.Cir.Expr}
  +he_h = {(
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Some{qv}, hrq5) :
      {Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{},
        Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Some{10}, Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, _, Some{6})), Some{256}),
        Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.and{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws),
          Cr.Cir.eval.op(Wa.Wasm.Op.or{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s5, L5, ws), Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Some{0}, Cr.Cir.eval.op(Wa.Wasm.Op.eq{}, _, Some{0})))), Some{512})),
        Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, R.Ev(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), x, s5, L5, ws), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.x())), x, s5, L5, ws), Some{ha}, ev_f0x) :
      {Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{},
        Some{U32.or(U32.or(10, U32.shln(qv, 6n)), 256)},
        Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.and{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws),
          Cr.Cir.eval.op(Wa.Wasm.Op.or{}, _, Some{U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0)))})), Some{512})),
        Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{},
          Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13}),
            Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Some{0}, Cr.Cir.eval.op(Wa.Wasm.Op.gt_u{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws), Some{13})))),
          Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws), Some{13}),
            Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Cr.Cir.eval.op(Wa.Wasm.Op.gt_u{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws), Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    %Equal.sym(Maybe<&2, U32>, R.Ev(Mc.M.f(0n, Mc.M.g(Mc.R.focus())), x, s5, L5, ws), Some{hv}, ev_f0f) :
      {Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{},
        Some{U32.or(U32.or(10, U32.shln(qv, 6n)), 256)},
        Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.and{}, _, Some{U32.or(ha, U32.sub(0, Bool.to_u32(U32.is_eq(qv, 0))))}), Some{512})),
        Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{},
          Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Some{fva}, Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Some{0}, Cr.Cir.eval.op(Wa.Wasm.Op.gt_u{}, Some{fva}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13})))),
          Cr.Cir.eval.op(Wa.Wasm.Op.and{}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13}), Cr.Cir.eval.op(Wa.Wasm.Op.sub{}, Cr.Cir.eval.op(Wa.Wasm.Op.gt_u{}, Some{fva}, Cr.Cir.eval.op(Wa.Wasm.Op.shr_u{}, _, Some{13})), Some{1}))), Some{13})) == Some{hdr} : Maybe<&2, U32>}
    {==}) : {R.Ev(h_expr, x, s5, L5, ws) == Some{hdr} : Maybe<&2, U32>}}
  +hevs = {(
    %Equal.sym(Maybe<&2, U32>, R.Ev(h_expr, x, s5, L5, ws), Some{hdr}, he_h) :
      {R.Evs.con(_, R.Evs.con(Lg.Reg(s5, Mc.R.x()), R.Evs.con(Lg.Reg(s5, Mc.R.focus()), Some{[0]}))) == Some{[hdr, ca, foc, 0]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Some{ca}, hrx5) :
      {R.Evs.con(Some{hdr}, R.Evs.con(_, R.Evs.con(Lg.Reg(s5, Mc.R.focus()), Some{[0]}))) == Some{[hdr, ca, foc, 0]} : Maybe<&2, List<&2, U32>>}
    %Equal.sym(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Some{foc}, hrfoc5) :
      {R.Evs.con(Some{hdr}, R.Evs.con(Some{ca}, R.Evs.con(_, Some{[0]}))) == Some{[hdr, ca, foc, 0]} : Maybe<&2, List<&2, U32>>}
    {==}) : {R.Evs([h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.c(0)], x, s5, L5, ws) == Some{[hdr, ca, foc, 0]} : Maybe<&2, List<&2, U32>>}}
  +hk1 = N.le_trans(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), Me.Need(Hp.Cx.ds(x), st, s0),
    N.toLe(1n+List.length(&2, U32, L5), 1n+List.length(&2, U32, Hp.V.Live(st)), hl5), rt.need_ge_1(x, st, s0, iv))
  +hbud_mk = rt.bytes_le_budget(x, st, s0, 1n+List.length(&2, U32, L5), hk1)
  tmk = R.make.spec(x, s5, L5, Mc.R.n(), h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.c(0), hdr, ca, foc, 0, hroom5, {==}, hevs)
  -Qm = {s6 => {s6 == R.Make.st(s5, Mc.R.n(), Cr.Cir.Cell{hdr, 1, ca, foc}) : Cr.Cir.State} & {U32.is_le(Lg.St.next(s6), 214748364) == True{} : Bool} : Cr.Cir.State -> Type}
  rt.tot_bind(Mc.M.make(Mc.R.n(), h_expr, Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.c(0)),
    Mc.M.do([Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    s5, I.Cells.bytes(Hp.Cx.fi(x), 1n+List.length(&2, U32, L5)), bud, Qm,
    Mv.Next(x, st, s0, A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}), Mv.Halt(A.AO.next{A.AS{True{}, Bk.Term.Tup{q, a, v}, fs}}),
    hbud_mk, tmk,
    s6 => pmake => rt.tupa.after_make(x, st, v, q, k, a, b, fs, ca, foc, s5, s6, L5, hdr, iv, ok, ef1, ef_5, enx5, hl5, hH5, hrmod5, hstat5, ehdr, pmake))

def Mv.mv.ret.tupa(x, st, v, q, k, a, b, fs, iv, ok):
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
  +ef1 = rt.fix.fi(x, st, hfix)
  +hn = rt.fix.nregs(x, st, hfix)
  +ht = rt.st3.reg_tag(st, 37, qv, hn)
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
    rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.sp(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.sp(), hn, {==}, {==}, {==}))
  +esp4 = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s4, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()), hrsp4)
  +eca4 = Equal.trans(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(2n, m, Lg.St.reg(s4, Mc.R.sp())), ca,
    Equal.cong(Cr.Cir.Cells, U32, z => Hp.Fd(2n, z, Lg.St.reg(s4, Mc.R.sp())), Lg.St.cells(s4), m, em4),
    Equal.cong(U32, U32, z => Hp.Fd(2n, m, z), Lg.St.reg(s4, Mc.R.sp()), sp, esp4))
  +hrfoc4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()), Some{foc},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.focus()), Lg.Reg(s3, Mc.R.focus()), Lg.Reg(st, Mc.R.focus()),
      rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.focus(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.focus(), hn, {==}, {==}, {==})),
    Lg.reg.some(st, Mc.R.focus(), rt.reg_lt(x, st, Mc.R.focus(), hfix, {==})))
  +hrx4 = rt.reg.set_eq(s3, Mc.R.x(), ca, lt_x3)
  +hrq4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.q()), Lg.Reg(s3, Mc.R.q()), Some{qv}, rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.q(), lt_x3, {==}), hq3)
  +hrmod4 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()), Some{1},
    Equal.trans(Maybe<&2, U32>, Lg.Reg(s4, Mc.R.mode()), Lg.Reg(s3, Mc.R.mode()), Lg.Reg(st, Mc.R.mode()),
      rt.reg.set_ne(s3, Mc.R.x(), ca, Mc.R.mode(), lt_x3, {==}), rt.st3.reg(st, 37, qv, Mc.R.mode(), hn, {==}, {==}, {==})), hmod0)
  +hnx4 = Equal.trans(U32, Lg.St.next(s4), Lg.St.next(s3), Lg.St.next(st), Lg.next.set(s3, Mc.R.x(), ca), rt.st3.next(st, 37, qv))
  +hfi4 = Equal.trans(U32, Lg.St.first(s4), Lg.St.first(s3), Lg.St.first(st), rt.first.set(s3, Mc.R.x(), ca), rt.st3.first(st, 37, qv))
  +hstat4 = Equal.trans(Nat, Me.Stat(s4), Me.Stat(s3), Me.Stat(st), rt.stat.set(s3, Mc.R.x(), ca), rt.st3.stat(st, 37, qv))
  pp = R.pop.spec(x, s4, L, [Hp.Rt{foc, 0n, v}], fr, fs, [], hH4)
  -Qp = {s5 => &L5:List<&2, U32> -> {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
    R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool} : Cr.Cir.State -> Type}
  +mk_stmt = {Mc.M.make(Mc.R.n(), Mc.M.or(Mc.M.or(Mc.M.header(Mc.T.tup(), Mc.M.g(Mc.R.q()), Mc.M.c(Mc.F.value())), Mc.M.data.of(Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.g(Mc.R.q()))),
    Mc.M.shl(Mc.M.max(Mc.M.fv(Mc.M.g(Mc.R.x())), Mc.M.fv(Mc.M.g(Mc.R.focus()))), Mc.M.c(13))), Mc.M.g(Mc.R.x()), Mc.M.g(Mc.R.focus()), Mc.M.c(0)) : Cr.Cir.Stmt}
  tpop = rt.tot_bind(Mc.M.pop(), Mc.M.do([mk_stmt, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    s4, 0n, bud, Qp, Mv.Next(x, st, s0, o), Mv.Halt(o), rt.nat.le_0(bud), pp,
    s5 => q0 => rt.ex_elim(List<&2, U32>,
      L5 => {Hp.H(x, s5, L5, R.Push.rts(fr, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), Hp.Fd(3n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), [Hp.Rt{foc, 0n, v}]), fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool},
      Lg.Tot(Mc.M.do([mk_stmt, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]), s5, bud, Mv.Next(x, st, s0, o), Mv.Halt(o)),
      q0, L5 => p0 => (
      +p = {p0 : {Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)) && Nat.is_le(R.Stat(s5), R.Stat(s4)) == True{} : Bool}}
      +p4 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p)
      +p3 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)
      +p2 = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()), R.Shrunk(L5, L), p3)
      +hsh5 = K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) &&
        R.Kept(s4, s5, L5, Mc.M.pop.scr()), R.Shrunk(L5, L), p3)
      +hl5 = K.bool.and_r(R.Live.sub(L5, L), Nat.is_le(List.length(&2, U32, L5), List.length(&2, U32, L)), hsh5)
      +hH5a = K.bool.and_l(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        R.Kept(s4, s5, L5, Mc.M.pop.scr()), p2)
      +hH5 = Equal.trans(Bool, Hp.H(x, s5, L5, [Hp.Rt{ca, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
        Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), True{},
        Equal.cong(U32, Bool, z => Hp.H(x, s5, L5, [Hp.Rt{z, 0n, a}, Hp.Rt{foc, 0n, v}], fs, []), ca, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())),
          Equal.sym(U32, Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), ca, eca4)), hH5a)
      +hsame5 = K.bool.and_r(Hp.Agree(L5, Lg.St.cells(s4), Lg.St.cells(s5)), R.Same(s4, s5, Mc.M.pop.scr()),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []),
          R.Kept(s4, s5, L5, Mc.M.pop.scr()), p2))
      +hrx5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.x()), Lg.Reg(s4, Mc.R.x()), Some{ca}, rt.same.reg(s4, s5, Mc.M.pop.scr(), Mc.R.x(), hsame5, {==}), hrx4)
      +hrfoc5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.focus()), Lg.Reg(s4, Mc.R.focus()), Some{foc}, rt.same.reg(s4, s5, Mc.M.pop.scr(), Mc.R.focus(), hsame5, {==}), hrfoc4)
      +hrq5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.q()), Lg.Reg(s4, Mc.R.q()), Some{qv}, rt.same.reg(s4, s5, Mc.M.pop.scr(), Mc.R.q(), hsame5, {==}), hrq4)
      +hrmod5 = Equal.trans(Maybe<&2, U32>, Lg.Reg(s5, Mc.R.mode()), Lg.Reg(s4, Mc.R.mode()), Some{1}, rt.same.reg(s4, s5, Mc.M.pop.scr(), Mc.R.mode(), hsame5, {==}), hrmod4)
      +enx5 = Equal.trans(U32, Lg.St.next(s5), Lg.St.next(s4), Lg.St.next(st),
        SB.U32.eq(Lg.St.next(s5), Lg.St.next(s4), K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L), U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), p4)), hnx4)
      +ef_5 = Equal.trans(U32, Lg.St.first(s5), Lg.St.first(s4), Lg.St.first(st), rt.same.first(s4, s5, Mc.M.pop.scr(), hsame5), hfi4)
      +hstat5 = Equal.trans(Bool, Nat.is_le(Me.Stat(s5), Me.Stat(st)), Nat.is_le(Me.Stat(s5), Me.Stat(s4)), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(s5), z), Me.Stat(st), Me.Stat(s4), Equal.sym(Nat, Me.Stat(s4), Me.Stat(st), hstat4)),
        K.bool.and_r(Hp.H(x, s5, L5, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s4), Lg.St.reg(s4, Mc.R.sp())), 0n, a}, Hp.Rt{foc, 0n, v}], fs, []) && R.Kept(s4, s5, L5, Mc.M.pop.scr()) && R.Shrunk(L5, L) && U32.is_eq(Lg.St.next(s5), Lg.St.next(s4)), Nat.is_le(R.Stat(s5), R.Stat(s4)), p))
      rt.tupa.after_pop(x, st, v, q, k, a, b, fs, ca, foc, s5, L5, iv, ok, ef1, ef_5, enx5, hl5, hH5, hrx5, hrfoc5, hrq5, hrmod5, hstat5))))
  ttup = rt.tot_set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h())), Mc.M.do([Mc.M.pop(), mk_stmt, Mc.M.set(Mc.R.focus(), Mc.M.g(Mc.R.n()))]),
    s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ca, he_x, lt_x3, tpop)
  rt.enter(x, st, v, A.FK.tupa{}, q, k, a, b, fs, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), iv,
    rt.branch.tupa(s3, bud, Mv.Next(x, st, s0, o), Mv.Halt(o), ht, ttup))




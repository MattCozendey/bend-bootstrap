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
import ../routines/dec.bend as RD
import ../routines/copy.bend as RC
import ../routines/walk.bend as RW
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
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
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
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.image.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Lg.St.image(Lg.St.set(st, r, v)) == Lg.St.image(st) : U32}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.stat.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Me.Stat(Lg.St.set(st, r, v)) == Me.Stat(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.mem.set(st: Cr.Cir.State, +r: Nat, +v: U32) -> {Me.Mem.cells(Lg.St.set(st, r, v)) == Me.Mem.cells(st) : Nat}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

def rt.is_cell.set(st: Cr.Cir.State, +r: Nat, +v: U32, +c: U32) ->
  {Lg.St.is_cell(Lg.St.set(st, r, v), c) == Lg.St.is_cell(st, c) : Bool}:
  match st:
    case Cr.Cir.State{_, _, _, _, _, _, _, _, _, _}:
      {==}

# Expression evaluation helpers
# -----------------------------

def rt.eval.field(+k: Nat, +c: Cr.Cir.Expr, st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.f(k, c), st) == Some{Hp.Fd(k, Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  match st:
    case Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}:
      %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(c, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}), Some{i}, hc) :
        {Cr.Cir.eval.field(k, _, Cr.Cir.State{regs, cells, next, first, image, pages, limit, input, out, outn}) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      %Equal.sym(Bool, Cr.Cir.is_cell(i, image, first, next), True{}, hi) :
        {Cr.Cir.eval.field.if(_, k, cells, i) == Some{Hp.Fd(k, cells, i)} : Maybe<&2, U32>}
      {==}

def rt.eval.op(+o: Wa.Wasm.Op, +a: Cr.Cir.Expr, +b: Cr.Cir.Expr, +st: Cr.Cir.State, +x: U32, +y: U32,
  +ha: {Cr.Cir.eval(a, st) == Some{x} : Maybe<&2, U32>},
  +hb: {Cr.Cir.eval(b, st) == Some{y} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Cr.Cir.Expr.op{o, a, b}, st) == Some{Wa.Wasm.op(o, x, y)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(a, st), Some{x}, ha) : {Cr.Cir.eval.op(o, _, Cr.Cir.eval(b, st)) == Some{Wa.Wasm.op(o, x, y)} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Cr.Cir.eval(b, st), Some{y}, hb) : {Cr.Cir.eval.op(o, Some{x}, _) == Some{Wa.Wasm.op(o, x, y)} : Maybe<&2, U32>}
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
  rt.eval.op(Wa.Wasm.Op.and{}, Mc.M.f(0n, c), Mc.M.c(63), st, Hp.Fd(0n, Lg.St.cells(st), i), 63,
    rt.eval.field(0n, c, st, i, hc, hi), {==})

def rt.eval.q(+c: Cr.Cir.Expr, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.q(c), st) == Some{Hp.Qn(Lg.St.cells(st), i)} : Maybe<&2, U32>}:
  +hsh = rt.eval.op(Wa.Wasm.Op.shr_u{}, Mc.M.f(0n, c), Mc.M.c(6), st, Hp.Fd(0n, Lg.St.cells(st), i), 6,
    rt.eval.field(0n, c, st, i, hc, hi), {==})
  rt.eval.op(Wa.Wasm.Op.and{}, Mc.M.shr(Mc.M.f(0n, c), Mc.M.c(6)), Mc.M.c(3), st, U32.shrn(Hp.Fd(0n, Lg.St.cells(st), i), 6n), 3,
    hsh, {==})

def rt.eval.flag(+c: Cr.Cir.Expr, +fl: U32, +st: Cr.Cir.State, +i: U32,
  +hc: {Cr.Cir.eval(c, st) == Some{i} : Maybe<&2, U32>},
  +hi: {Lg.St.is_cell(st, i) == True{} : Bool}) ->
  {Cr.Cir.eval(Mc.M.flag(c, fl), st) == Some{Bool.to_u32(Hp.Fl(Lg.St.cells(st), i, fl))} : Maybe<&2, U32>}:
  +ha = rt.eval.op(Wa.Wasm.Op.and{}, Mc.M.f(0n, c), Mc.M.c(fl), st, Hp.Fd(0n, Lg.St.cells(st), i), fl,
    rt.eval.field(0n, c, st, i, hc, hi), {==})
  rt.eval.op(Wa.Wasm.Op.ne{}, Mc.M.and(Mc.M.f(0n, c), Mc.M.c(fl)), Mc.M.c(0), st, U32.and(Hp.Fd(0n, Lg.St.cells(st), i), fl), 0,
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
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)) && Hp.V.no_out(Lg.St.out(st)),
    U32.is_zero(Lg.St.reg(st, Mc.R.free())) || Cr.Cir.is_cell(Lg.St.reg(st, Mc.R.free()), Lg.St.image(st), Lg.St.first(st), Lg.St.next(st)), hf)
  +f8 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()) && U32.is_zero(Lg.St.outn(st)), Hp.V.no_out(Lg.St.out(st)), f9)
  +f7 = K.bool.and_l(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364) &&
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), U32.is_zero(Lg.St.outn(st)), f8)
  +hn = K.bool.and_r(Hp.ImgOK(x, Lg.St.cells(st)) && U32.is_eq(Hp.Cx.im(x), Lg.St.image(st)) && U32.is_eq(Hp.Cx.fi(x), Lg.St.first(st)) &&
    U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) && U32.is_le(Hp.Cx.fi(x), Lg.St.next(st)) && U32.is_le(Lg.St.next(st), 214748364),
    Nat.is_eq(Lg.St.nregs(st), Mc.Mach.regs()), f7)
  K.nat.is_eq_ok(Lg.St.nregs(st), Mc.Mach.regs(), hn)

def rt.fix.im_lt_fi(+x: Hp.Cx, +st: Cr.Cir.State, +hf: {Hp.Fix(x, st) == True{} : Bool}) ->
  {U32.is_lt(Hp.Cx.im(x), Hp.Cx.fi(x)) == True{} : Bool}:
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

# M.ret entry for non-empty frame stack
# -------------------------------------

# the dispatch tree of M.ret after setting h, tag and q
def rt.dispatch() -> Cr.Cir.Stmt:
  Mc.M.if(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))),
    Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
      Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
      Mc.M.do([
        Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())),
        Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
        Mc.M.pop(),
        Mc.M.redex()])),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())), Mc.M.do([
    Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
    Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())),
    Mc.M.pop(),
    Mc.M.redex()]),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
  Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())),
    Mc.M.ret.min())))))))

def rt.st1(+st: Cr.Cir.State) -> Cr.Cir.State:
  Lg.St.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))

def rt.st2(+st: Cr.Cir.State, +tg: U32) -> Cr.Cir.State:
  Lg.St.set(rt.st1(st), Mc.R.tag(), tg)

def rt.st3(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> Cr.Cir.State:
  Lg.St.set(rt.st2(st, tg), Mc.R.q(), qv)

def rt.st3.cells(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.cells(rt.st3(st, tg, qv)) == Lg.St.cells(st) : Cr.Cir.Cells}:
  Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st3(st, tg, qv)), Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(st),
    Lg.cells.set(rt.st2(st, tg), Mc.R.q(), qv),
    Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st2(st, tg)), Lg.St.cells(rt.st1(st)), Lg.St.cells(st),
      Lg.cells.set(rt.st1(st), Mc.R.tag(), tg), Lg.cells.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def rt.st3.next(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.next(rt.st3(st, tg, qv)) == Lg.St.next(st) : U32}:
  Equal.trans(U32, Lg.St.next(rt.st3(st, tg, qv)), Lg.St.next(rt.st2(st, tg)), Lg.St.next(st),
    Lg.next.set(rt.st2(st, tg), Mc.R.q(), qv),
    Equal.trans(U32, Lg.St.next(rt.st2(st, tg)), Lg.St.next(rt.st1(st)), Lg.St.next(st),
      Lg.next.set(rt.st1(st), Mc.R.tag(), tg), Lg.next.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def rt.st3.first(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.first(rt.st3(st, tg, qv)) == Lg.St.first(st) : U32}:
  Equal.trans(U32, Lg.St.first(rt.st3(st, tg, qv)), Lg.St.first(rt.st2(st, tg)), Lg.St.first(st),
    rt.first.set(rt.st2(st, tg), Mc.R.q(), qv),
    Equal.trans(U32, Lg.St.first(rt.st2(st, tg)), Lg.St.first(rt.st1(st)), Lg.St.first(st),
      rt.first.set(rt.st1(st), Mc.R.tag(), tg), rt.first.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def rt.st3.stat(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Me.Stat(rt.st3(st, tg, qv)) == Me.Stat(st) : Nat}:
  Equal.trans(Nat, Me.Stat(rt.st3(st, tg, qv)), Me.Stat(rt.st2(st, tg)), Me.Stat(st),
    rt.stat.set(rt.st2(st, tg), Mc.R.q(), qv),
    Equal.trans(Nat, Me.Stat(rt.st2(st, tg)), Me.Stat(rt.st1(st)), Me.Stat(st),
      rt.stat.set(rt.st1(st), Mc.R.tag(), tg), rt.stat.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def rt.st3.nregs(+st: Cr.Cir.State, +tg: U32, +qv: U32) -> {Lg.St.nregs(rt.st3(st, tg, qv)) == Lg.St.nregs(st) : Nat}:
  Equal.trans(Nat, Lg.St.nregs(rt.st3(st, tg, qv)), Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(st),
    Lg.nregs.set(rt.st2(st, tg), Mc.R.q(), qv),
    Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st),
      Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()))))

def rt.st3.is_cell(+st: Cr.Cir.State, +tg: U32, +qv: U32, +c: U32) ->
  {Lg.St.is_cell(rt.st3(st, tg, qv), c) == Lg.St.is_cell(st, c) : Bool}:
  Equal.trans(Bool, Lg.St.is_cell(rt.st3(st, tg, qv), c), Lg.St.is_cell(rt.st2(st, tg), c), Lg.St.is_cell(st, c),
    rt.is_cell.set(rt.st2(st, tg), Mc.R.q(), qv, c),
    Equal.trans(Bool, Lg.St.is_cell(rt.st2(st, tg), c), Lg.St.is_cell(rt.st1(st), c), Lg.St.is_cell(st, c),
      rt.is_cell.set(rt.st1(st), Mc.R.tag(), tg, c), rt.is_cell.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), c)))

def rt.st3.reg(+st: Cr.Cir.State, +tg: U32, +qv: U32, +r: Nat, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat},
  +hr1: {Nat.is_eq(Mc.R.h(), r) == False{} : Bool},
  +hr2: {Nat.is_eq(Mc.R.tag(), r) == False{} : Bool},
  +hr3: {Nat.is_eq(Mc.R.q(), r) == False{} : Bool}) -> {Lg.Reg(rt.st3(st, tg, qv), r) == Lg.Reg(st, r) : Maybe<&2, U32>}:
  +lt_h = Equal.trans(Bool, Nat.is_lt(Mc.R.h(), Lg.St.nregs(st)), Nat.is_lt(Mc.R.h(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.h(), z), Lg.St.nregs(st), Mc.Mach.regs(), hn), {==})
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  +e3 = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), r),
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
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), r), Lg.Reg(rt.st2(st, tg), r), Lg.Reg(st, r), e3,
    Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), r), Lg.Reg(rt.st1(st), r), Lg.Reg(st, r), e2, e1))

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
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), Mc.R.h()), Lg.Reg(rt.st2(st, tg), Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
    Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.h(), lt_q),
    Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, tg), Mc.R.h()), Lg.Reg(rt.st1(st), Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())},
      Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, Mc.R.h(), lt_tag), Lg.reg.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), Mc.R.h(), lt_h)))

def rt.st3.reg_tag(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.tag()) == Some{tg} : Maybe<&2, U32>}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st3(st, tg, qv), Mc.R.tag()), Lg.Reg(rt.st2(st, tg), Mc.R.tag()), Some{tg},
    Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.tag(), lt_q), Lg.reg.set(rt.st1(st), Mc.R.tag(), tg, Mc.R.tag(), lt_tag))

def rt.st3.reg_q(+st: Cr.Cir.State, +tg: U32, +qv: U32, +hn: {Lg.St.nregs(st) == Mc.Mach.regs() : Nat}) ->
  {Lg.Reg(rt.st3(st, tg, qv), Mc.R.q()) == Some{qv} : Maybe<&2, U32>}:
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), Lg.St.reg(st, Mc.R.sp())), hn)
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, tg)), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), Lg.nregs.set(rt.st1(st), Mc.R.tag(), tg), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, tg))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, tg)), Mc.Mach.regs(), hn2), {==})
  Lg.reg.set(rt.st2(st, tg), Mc.R.q(), qv, Mc.R.q(), lt_q)

def rt.st3.h(+x: Hp.Cx, +st: Cr.Cir.State, +L: List<&2, U32>, +rs: List<&2, Hp.Rt>, +fs: List<&2, A.AF>,
  +chs: List<&2, Hp.Ch>, +tg: U32, +qv: U32, +h: {Hp.H(x, st, L, rs, fs, chs) == True{} : Bool}) ->
  {Hp.H(x, rt.st3(st, tg, qv), L, rs, fs, chs) == True{} : Bool}:
  +h1 = Hp.h.set(x, st, L, rs, fs, chs, Mc.R.h(), Lg.St.reg(st, Mc.R.sp()), h, {==})
  +h2 = Hp.h.set(x, rt.st1(st), L, rs, fs, chs, Mc.R.tag(), tg, h1, {==})
  Hp.h.set(x, rt.st2(st, tg), L, rs, fs, chs, Mc.R.q(), qv, h2, {==})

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

# Enter M.ret on a non-empty frame stack: skip sp==0, set h, tag, q, continue with rt.dispatch()
def rt.enter(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  cont: Lg.Tot(rt.dispatch(), rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud, Q, H)) ->
  Lg.Tot(Mc.M.ret(), st, bud, Q, H):
  +L = Hp.V.Live(st)
  +fr = {A.AF{kind, q, k, a, b} : A.AF}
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
    rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, sp, 0, hsp_reg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(sp), False{}, hsp_nz))
  +lt_h = rt.reg_lt(x, st, Mc.R.h(), hfix, {==})
  +hn1 = Equal.trans(Nat, Lg.St.nregs(rt.st1(st)), Lg.St.nregs(st), Mc.Mach.regs(), Lg.nregs.set(st, Mc.R.h(), sp), hn)
  +lt_tag = Equal.trans(Bool, Nat.is_lt(Mc.R.tag(), Lg.St.nregs(rt.st1(st))), Nat.is_lt(Mc.R.tag(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.tag(), z), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(), hn1), {==})
  +hn2 = Equal.trans(Nat, Lg.St.nregs(rt.st2(st, A.FK.tag(kind))), Lg.St.nregs(rt.st1(st)), Mc.Mach.regs(),
    Lg.nregs.set(rt.st1(st), Mc.R.tag(), A.FK.tag(kind)), hn1)
  +lt_q = Equal.trans(Bool, Nat.is_lt(Mc.R.q(), Lg.St.nregs(rt.st2(st, A.FK.tag(kind)))), Nat.is_lt(Mc.R.q(), Mc.Mach.regs()), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Mc.R.q(), z), Lg.St.nregs(rt.st2(st, A.FK.tag(kind))), Mc.Mach.regs(), hn2), {==})
  +hh1_reg = Lg.reg.set(st, Mc.R.h(), sp, Mc.R.h(), lt_h)
  +hc1 = Equal.trans(Bool, Lg.St.is_cell(rt.st1(st), sp), Lg.St.is_cell(st, sp), True{}, rt.is_cell.set(st, Mc.R.h(), sp, sp), hcell)
  +he_tag = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.tag(Mc.M.g(Mc.R.h())), rt.st1(st)),
    Some{Hp.Tg(Lg.St.cells(rt.st1(st)), sp)}, Some{A.FK.tag(kind)},
    rt.eval.tag(Mc.M.g(Mc.R.h()), rt.st1(st), sp, hh1_reg, hc1),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Tg(Lg.St.cells(rt.st1(st)), sp)}, Some{Hp.Tg(Lg.St.cells(st), sp)}, Some{A.FK.tag(kind)},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Tg(z, sp)}, Lg.St.cells(rt.st1(st)), Lg.St.cells(st), Lg.cells.set(st, Mc.R.h(), sp)),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Tg(Lg.St.cells(st), sp), A.FK.tag(kind), etg)))
  +hh2_reg = Equal.trans(Maybe<&2, U32>, Lg.Reg(rt.st2(st, A.FK.tag(kind)), Mc.R.h()), Lg.Reg(rt.st1(st), Mc.R.h()), Some{sp},
    Lg.reg.set(rt.st1(st), Mc.R.tag(), A.FK.tag(kind), Mc.R.h(), lt_tag), hh1_reg)
  +hc2 = Equal.trans(Bool, Lg.St.is_cell(rt.st2(st, A.FK.tag(kind)), sp), Lg.St.is_cell(rt.st1(st), sp), True{},
    rt.is_cell.set(rt.st1(st), Mc.R.tag(), A.FK.tag(kind), sp), hc1)
  +ec2 = Equal.trans(Cr.Cir.Cells, Lg.St.cells(rt.st2(st, A.FK.tag(kind))), Lg.St.cells(rt.st1(st)), Lg.St.cells(st),
    Lg.cells.set(rt.st1(st), Mc.R.tag(), A.FK.tag(kind)), Lg.cells.set(st, Mc.R.h(), sp))
  +he_q = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.q(Mc.M.g(Mc.R.h())), rt.st2(st, A.FK.tag(kind))),
    Some{Hp.Qn(Lg.St.cells(rt.st2(st, A.FK.tag(kind))), sp)}, Some{Mc.Img.quan(q)},
    rt.eval.q(Mc.M.g(Mc.R.h()), rt.st2(st, A.FK.tag(kind)), sp, hh2_reg, hc2),
    Equal.trans(Maybe<&2, U32>, Some{Hp.Qn(Lg.St.cells(rt.st2(st, A.FK.tag(kind))), sp)}, Some{Hp.Qn(Lg.St.cells(st), sp)}, Some{Mc.Img.quan(q)},
      Equal.cong(Cr.Cir.Cells, Maybe<&2, U32>, z => Some{Hp.Qn(z, sp)}, Lg.St.cells(rt.st2(st, A.FK.tag(kind))), Lg.St.cells(st), ec2),
      Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Hp.Qn(Lg.St.cells(st), sp), Mc.Img.quan(q), eq)))
  w_body = Lg.wp.of_tot(rt.dispatch(), rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), bud, h => y => Q(y), H, cont)
  w3 = Lg.wp.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h())), rt.st2(st, A.FK.tag(kind)), bud,
    h => y => Lg.WP(Cr.Cir.Stmt.seq{rt.dispatch(), Cr.Cir.Stmt.nop{}}, bud, _ => z => Q(z), h, y), H,
    Mc.Img.quan(q), he_q, lt_q, w_body)
  w2 = Lg.wp.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h())), rt.st1(st), bud,
    h => y => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), rt.dispatch()]), bud, _ => z => Q(z), h, y), H,
    A.FK.tag(kind), he_tag, lt_tag, w3)
  w1 = Lg.wp.set(Mc.R.h(), Mc.M.g(Mc.R.sp()), st, bud,
    h => y => Lg.WP(Mc.M.do([Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), rt.dispatch()]), bud, _ => z => Q(z), h, y), H,
    sp, hsp_reg, lt_h, w2)
  Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
    Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
      Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), rt.dispatch()]),
    st, bud, Q, H, 0, he_cond, Lg.tot.of_wp(
      Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
        Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), rt.dispatch()]), st, bud, _ => z => Q(z), H, w1))

# Common swap completion (for mv.ret.swap, mv.ret.tupb, mv.ret.minb)
# ------------------------------------------------------------------

def rt.swap_post(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +fr2: A.AF, +st2: Cr.Cir.State,
  +hp: {Hp.H(x, st2, Hp.V.Live(st), [Hp.Rt{Hp.Fd(2n, Lg.St.cells(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q))), Lg.St.reg(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Mc.R.sp())), 0n, a}], Con{fr2, fs}, []) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q))), Lg.St.reg(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Mc.R.sp()))) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
    R.Same(rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), st2, Mc.M.swap.scr()) &&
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
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, Mc.M.swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)),
    Nat.is_le(R.Stat(st2), R.Stat(s3)), hp)
  +p4 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, Mc.M.swap.scr()), U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)), p5)
  +p3 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), R.Same(s3, st2, Mc.M.swap.scr()), p4)
  +p2 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2),
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), p3)
  +hH2 = K.bool.and_l(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2), p2)
  +hfoc2 = rt.reg_val(st2, Mc.R.focus(), c2, rt.mb_eq(Lg.Reg(st2, Mc.R.focus()), c2,
    K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2), p2)))
  +hmod2 = K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2),
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), p3)
  +hsame = K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
    I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0), R.Same(s3, st2, Mc.M.swap.scr()), p4)
  +hnx = Equal.trans(U32, Lg.St.next(st2), Lg.St.next(s3), Lg.St.next(st),
    SB.U32.eq(Lg.St.next(st2), Lg.St.next(s3), K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, Mc.M.swap.scr()), U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)), p5)),
    rt.st3.next(st, tg, qv))
  +hfi = Equal.trans(U32, Lg.St.first(st2), Lg.St.first(s3), Lg.St.first(st),
    rt.same.first(s3, st2, Mc.M.swap.scr(), hsame), rt.st3.first(st, tg, qv))
  +hstat = Equal.trans(Bool, Nat.is_le(Me.Stat(st2), Me.Stat(st)), Nat.is_le(Me.Stat(st2), Me.Stat(s3)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(Me.Stat(st2), z), Me.Stat(st), Me.Stat(s3), Equal.sym(Nat, Me.Stat(s3), Me.Stat(st), rt.st3.stat(st, tg, qv))),
    K.bool.and_r(Hp.H(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []) && I.Mb.is(Lg.Reg(st2, Mc.R.focus()), c2) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) && R.Same(s3, st2, Mc.M.swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)),
      Nat.is_le(R.Stat(st2), R.Stat(s3)), hp))
  +hH_live = Equal.trans(Bool, Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, a}], Con{fr2, fs}, []),
    Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{z, 0n, a}], Con{fr2, fs}, []), Lg.St.reg(st2, Mc.R.focus()), c2, hfoc2),
    Hp.h.live(x, st2, L, [Hp.Rt{c2, 0n, a}], Con{fr2, fs}, [], hH2))
  K.bool.and_i(R.MInv(x, st2, A.AS{False{}, a, Con{fr2, fs}}), Mv.Next.mem(x, st, s, st2),
    K.bool.and_i(R.MInv.mode(st2, False{}), Hp.H(x, st2, Hp.V.Live(st2), [Hp.Rt{Lg.St.reg(st2, Mc.R.focus()), 0n, a}], Con{fr2, fs}, []), hmod2, hH_live),
    rt.next_mem_eq(x, st, s, st2, hstat, hnx, hfi))

def rt.swap_done(+x: Hp.Cx, +st: Cr.Cir.State, +v: Bk.Term, +kind: A.FK, +q: Bk.Quan, +k: Bool, +a: Bk.Term, +b: Bk.Term,
  +fs: List<&2, A.AF>, +fr2: A.AF, +he_expr: Cr.Cir.Expr,
  +iv: {R.MInv(x, st, A.AS{True{}, v, Con{A.AF{kind, q, k, a, b}, fs}}) == True{} : Bool},
  +hsok: {R.Swap.ok(A.AF{kind, q, k, a, b}, fr2, v) == True{} : Bool},
  +hev: {R.Ev(he_expr, x, rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)), Hp.V.Live(st), Mc.M.swap.scr()) == Some{R.Fr.header(fr2)} : Maybe<&2, U32>}) ->
  Lg.Tot(Mc.M.swap(he_expr), rt.st3(st, A.FK.tag(kind), Mc.Img.quan(q)),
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
    rt.st3.reg(st, tg, qv, Mc.R.focus(), hn, {==}, {==}, {==}))
  +esp = Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Lg.Reg(s3, Mc.R.sp()), Lg.Reg(st, Mc.R.sp()),
    rt.st3.reg(st, tg, qv, Mc.R.sp(), hn, {==}, {==}, {==}))
  +hh3 = Equal.trans(Bool, Hp.H(x, s3, L, [Hp.Rt{Lg.St.reg(s3, Mc.R.focus()), 0n, v}], Con{fr, fs}, []),
    Hp.H(x, s3, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), True{},
    Equal.cong(U32, Bool, z => Hp.H(x, s3, L, [Hp.Rt{z, 0n, v}], Con{fr, fs}, []), Lg.St.reg(s3, Mc.R.focus()), Lg.St.reg(st, Mc.R.focus()), efoc),
    rt.st3.h(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], tg, qv, hh))
  +hrh = Equal.trans(Maybe<&2, U32>, Lg.Reg(s3, Mc.R.h()), Some{Lg.St.reg(st, Mc.R.sp())}, Some{Lg.St.reg(s3, Mc.R.sp())},
    rt.st3.reg_h(st, tg, qv, hn),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Lg.St.reg(st, Mc.R.sp()), Lg.St.reg(s3, Mc.R.sp()), Equal.sym(U32, Lg.St.reg(s3, Mc.R.sp()), Lg.St.reg(st, Mc.R.sp()), esp)))
  sw = R.swap.spec(x, s3, L, [], fs, [], fr, fr2, v, he_expr, hh3, hrh, hsok, hev)
  Lg.tot.wk(Mc.M.swap(he_expr), s3, 0n, Me.Budget(x, st, s),
    st2 => {Hp.H(x, st2, L, [Hp.Rt{Hp.Fd(2n, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp())), 0n, a}], Con{fr2, fs}, []) &&
      I.Mb.is(Lg.Reg(st2, Mc.R.focus()), Hp.Fd(2n, Lg.St.cells(s3), Lg.St.reg(s3, Mc.R.sp()))) && I.Mb.is(Lg.Reg(st2, Mc.R.mode()), 0) &&
      R.Same(s3, st2, Mc.M.swap.scr()) && U32.is_eq(Lg.St.next(st2), Lg.St.next(s3)) && Nat.is_le(R.Stat(st2), R.Stat(s3)) == True{} : Bool},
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

def Mv.mv.out(x, st, v, iv):
  +L = Hp.V.Live(st)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], []), iv)
  +hfix = rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], [], hh)
  +hfrs = rt.h.frs(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], [], [], hh)
  +hsp0 = K.bool.and_l(U32.is_zero(Lg.St.reg(st, Mc.R.sp())), Hp.V.nodup([]), hfrs)
  +hsp_reg = Lg.reg.some(st, Mc.R.sp(), rt.reg_lt(x, st, Mc.R.sp(), hfix, {==}))
  +he_cond = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), st),
    Some{Bool.to_u32(U32.is_zero(Lg.St.reg(st, Mc.R.sp())))}, Some{1},
    rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.sp()), Mc.M.c(0), st, Lg.St.reg(st, Mc.R.sp()), 0, hsp_reg, {==}),
    Equal.cong(Bool, Maybe<&2, U32>, z => Some{Bool.to_u32(z)}, U32.is_zero(Lg.St.reg(st, Mc.R.sp())), True{}, hsp0))
  +s = {A.AS{True{}, v, []} : A.AS}
  +o = A.AM.out(Pg.Program.unbytes(v))
  +hb = rt.nat.le_max_r(Nat.add(I.Cells.bytes(Hp.Cx.fi(x), Me.Need(Hp.Cx.ds(x), st, s)), Pg.Term.size(v)),
    R.Out.budget(st, v))
  tout = Lg.tot.wk(Mc.M.out(), st, R.Out.budget(st, v), Me.Budget(x, st, s),
    st2 => Empty, Mv.Next(x, st, s, o), k => st2 => {R.Out.end(v, k, st2) == True{} : Bool}, Mv.Halt(o),
    hb, st2 => e => Empty.absurd(Mv.Next(x, st, s, o, st2), e),
    k => st2 => ho => rt.out.halt(Pg.Program.unbytes(v), k, st2, ho),
    R.out.spec(x, st, v, iv))
  Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.sp()), Mc.M.c(0)), Mc.M.out(),
    Mc.M.do([Mc.M.set(Mc.R.h(), Mc.M.g(Mc.R.sp())), Mc.M.set(Mc.R.tag(), Mc.M.tag(Mc.M.g(Mc.R.h()))),
      Mc.M.set(Mc.R.q(), Mc.M.q(Mc.M.g(Mc.R.h()))), rt.dispatch()]),
    st, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), 1, he_cond, tout)

def rt.swap.app_cond_v(kind: A.FK, +hk: {Mv.Kind.is_app(kind) == True{} : Bool}) ->
  {U32.or(Bool.to_u32(U32.is_eq(A.FK.tag(kind), 32)), Bool.to_u32(U32.is_eq(A.FK.tag(kind), 33))) == 1 : U32}:
  match kind:
    case A.FK.arg{}:
      {==}
    case A.FK.val{}:
      {==}
    case A.FK.fun{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(34, 32)), Bool.to_u32(U32.is_eq(34, 33))) == 1 : U32}, hk)
    case A.FK.let{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(35, 32)), Bool.to_u32(U32.is_eq(35, 33))) == 1 : U32}, hk)
    case A.FK.tupb{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(36, 32)), Bool.to_u32(U32.is_eq(36, 33))) == 1 : U32}, hk)
    case A.FK.tupa{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(37, 32)), Bool.to_u32(U32.is_eq(37, 33))) == 1 : U32}, hk)
    case A.FK.rwt{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(38, 32)), Bool.to_u32(U32.is_eq(38, 33))) == 1 : U32}, hk)
    case A.FK.minb{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(39, 32)), Bool.to_u32(U32.is_eq(39, 33))) == 1 : U32}, hk)
    case A.FK.mina{}:
      K.bool.ff({U32.or(Bool.to_u32(U32.is_eq(40, 32)), Bool.to_u32(U32.is_eq(40, 33))) == 1 : U32}, hk)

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

def Mv.mv.ret.swap(x, st, v, kind, q, k, a, b, fs, iv, hk, hs):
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
  +hc1_v = rt.swap.app_cond_v(kind, hk)
  +hsk = rt.swap.kind_ok(kind, hk)
  +hlive = K.bool.and_l(El.Quan.live(q), Bool.not(k), hs)
  +hkn = K.bool.not_t(k, K.bool.and_r(El.Quan.live(q), Bool.not(k), hs))
  +htag = rt.st3.reg_tag(st, tg, qv, hn)
  +hq = rt.st3.reg_q(st, tg, qv, hn)
  +hrh = rt.st3.reg_h(st, tg, qv, hn)
  +he_or = Equal.trans(Maybe<&2, U32>,
    Cr.Cir.eval(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))), s3),
    Some{U32.or(Bool.to_u32(U32.is_eq(tg, 32)), Bool.to_u32(U32.is_eq(tg, 33)))}, Some{1},
    rt.eval.op(Wa.Wasm.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(33)), s3,
      Bool.to_u32(U32.is_eq(tg, 32)), Bool.to_u32(U32.is_eq(tg, 33)),
      rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(32), s3, tg, 32, htag, {==}),
      rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(33), s3, tg, 33, htag, {==})),
    Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32.or(Bool.to_u32(U32.is_eq(tg, 32)), Bool.to_u32(U32.is_eq(tg, 33))), 1, hc1_v))
  +he_qne = Equal.trans(Maybe<&2, U32>, Cr.Cir.eval(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), s3),
    Some{Bool.to_u32(U32.is_ne(qv, 0))}, Some{1},
    rt.eval.op(Wa.Wasm.Op.ne{}, Mc.M.g(Mc.R.q()), Mc.M.c(0), s3, qv, 0, hq, {==}),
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
  +he_and = rt.eval.op(Wa.Wasm.Op.and{}, Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known())),
    s3, 1, 1, he_qne, he_notfl)
  +hsok = K.bool.and_i(R.Swap.kind(kind) && True{}, C.Term.is_eq(v, v),
    K.bool.and_i(R.Swap.kind(kind), True{}, hsk, {==}), C.term.is_eq_refl(v))
  +hev = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
    z => Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Some{34}, Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, z, Some{6})), Some{0}),
    Lg.Reg(s3, Mc.R.q()), Some{qv}, hq)
  tsw = rt.swap_done(x, st, v, kind, q, k, a, b, fs, fr2, Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0)), iv, hsok, hev)
  tinner = Lg.tot.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
    Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()]),
    s3, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), 1, he_and, tsw)
  rt.enter(x, st, v, kind, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv,
    Lg.tot.if(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_arg())), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_val()))),
      Mc.M.if(Mc.M.and(Mc.M.ne(Mc.M.g(Mc.R.q()), Mc.M.c(0)), Mc.M.not(Mc.M.flag(Mc.M.g(Mc.R.h()), Mc.F.known()))),
        Mc.M.swap(Mc.M.header(Mc.K.app_fun(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
        Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.g(Mc.R.focus())), Mc.M.set(Mc.R.y(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.pop(), Mc.M.redex()])),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.app_fun())), Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))),
        Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.let_in())), Mc.M.ret.let(),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_b())), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.tup_a())), Mc.M.ret.tup(),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.rwt())), Mc.M.ret.rwt(),
      Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(Mc.K.min_b())), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))))),
      s3, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), 1, he_or, tinner))

# Skip tag branches in rt.dispatch() for a known concrete tag tg in {35, 36, 37, 38, 39, 40}
def rt.eval_tag_eq(+st: Cr.Cir.State, +tg: U32, +c: U32, +ht: {Lg.Reg(st, Mc.R.tag()) == Some{tg} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(c)), st) == Some{Bool.to_u32(U32.is_eq(tg, c))} : Maybe<&2, U32>}:
  rt.eval.op(Wa.Wasm.Op.eq{}, Mc.M.g(Mc.R.tag()), Mc.M.c(c), st, tg, c, ht, {==})

def rt.eval_tag_or(+st: Cr.Cir.State, +tg: U32, +ht: {Lg.Reg(st, Mc.R.tag()) == Some{tg} : Maybe<&2, U32>}) ->
  {Cr.Cir.eval(Mc.M.or(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(33))), st) ==
    Some{U32.or(Bool.to_u32(U32.is_eq(tg, 32)), Bool.to_u32(U32.is_eq(tg, 33)))} : Maybe<&2, U32>}:
  rt.eval.op(Wa.Wasm.Op.or{}, Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(32)), Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(33)), st,
    Bool.to_u32(U32.is_eq(tg, 32)), Bool.to_u32(U32.is_eq(tg, 33)),
    rt.eval_tag_eq(st, tg, 32, ht), rt.eval_tag_eq(st, tg, 33, ht))

def rt.branch.tupb(+st: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ht: {Lg.Reg(st, Mc.R.tag()) == Some{36} : Maybe<&2, U32>},
  t: Lg.Tot(Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))), st, bud, Q, H)) ->
  Lg.Tot(rt.dispatch(), st, bud, Q, H):
  t4 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))),
    st, bud, Q, H, 1, rt.eval_tag_eq(st, 36, 36, ht), t)
  t3 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 36, 35, ht), t4)
  t2 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(34)),
    Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 36, 34, ht), t3)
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
    st, bud, Q, H, 0, rt.eval_tag_or(st, 36, ht), t2)

def Mv.mv.ret.tupb(x, st, v, q, k, a, b, fs, iv):
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.tupb{}, q, k, a, b} : A.AF}
  +fr2 = {A.AF{A.FK.tupa{}, q, False{}, v, v} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{False{}, a, Con{fr2, fs}}} : A.AO}
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 36, qv)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hn = rt.fix.nregs(x, st, rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +ht = rt.st3.reg_tag(st, 36, qv, hn)
  +hq = rt.st3.reg_q(st, 36, qv, hn)
  +hev = Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>,
    z => Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Cr.Cir.eval.op(Wa.Wasm.Op.or{}, Some{37}, Cr.Cir.eval.op(Wa.Wasm.Op.shl{}, z, Some{6})), Some{0}),
    Lg.Reg(s3, Mc.R.q()), Some{qv}, hq)
  tsw = rt.swap_done(x, st, v, A.FK.tupb{}, q, k, a, b, fs, fr2, Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0)), iv,
    C.term.is_eq_refl(v), hev)
  rt.enter(x, st, v, A.FK.tupb{}, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv,
    rt.branch.tupb(s3, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), ht, tsw))

def rt.branch.minb(+st: Cr.Cir.State, +bud: Nat, -Q: Cr.Cir.State -> Type, -H: U32 -> Cr.Cir.State -> Type,
  +ht: {Lg.Reg(st, Mc.R.tag()) == Some{39} : Maybe<&2, U32>},
  t: Lg.Tot(Mc.M.swap(Mc.M.c(Mc.K.min_a())), st, bud, Q, H)) ->
  Lg.Tot(rt.dispatch(), st, bud, Q, H):
  t7 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min(),
    st, bud, Q, H, 1, rt.eval_tag_eq(st, 39, 39, ht), t)
  t6 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 39, 38, ht), t7)
  t5 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 39, 37, ht), t6)
  t4 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 39, 36, ht), t5)
  t3 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min())))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 39, 35, ht), t4)
  t2 = Lg.tot.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(34)),
    Mc.M.do([Mc.M.set(Mc.R.x(), Mc.M.f(2n, Mc.M.g(Mc.R.h()))), Mc.M.set(Mc.R.y(), Mc.M.g(Mc.R.focus())), Mc.M.pop(), Mc.M.redex()]),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(35)), Mc.M.ret.let(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(36)), Mc.M.swap(Mc.M.header(Mc.K.tup_a(), Mc.M.g(Mc.R.q()), Mc.M.c(0))),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(37)), Mc.M.ret.tup(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(38)), Mc.M.ret.rwt(),
    Mc.M.if(Mc.M.eq(Mc.M.g(Mc.R.tag()), Mc.M.c(39)), Mc.M.swap(Mc.M.c(Mc.K.min_a())), Mc.M.ret.min()))))),
    st, bud, Q, H, 0, rt.eval_tag_eq(st, 39, 34, ht), t3)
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
    st, bud, Q, H, 0, rt.eval_tag_or(st, 39, ht), t2)

def Mv.mv.ret.minb(x, st, v, q, k, a, b, fs, iv):
  +L = Hp.V.Live(st)
  +fr = {A.AF{A.FK.minb{}, q, k, a, b} : A.AF}
  +fr2 = {A.AF{A.FK.mina{}, Bk.Quan.Q0{}, False{}, v, v} : A.AF}
  +s = {A.AS{True{}, v, Con{fr, fs}} : A.AS}
  +o = {A.AO.next{A.AS{False{}, a, Con{fr2, fs}}} : A.AO}
  +qv = Mc.Img.quan(q)
  +s3 = rt.st3(st, 39, qv)
  +hh = K.bool.and_r(R.MInv.mode(st, True{}), Hp.H(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, []), iv)
  +hn = rt.fix.nregs(x, st, rt.h.fix(x, st, L, [Hp.Rt{Lg.St.reg(st, Mc.R.focus()), 0n, v}], Con{fr, fs}, [], hh))
  +ht = rt.st3.reg_tag(st, 39, qv, hn)
  tsw = rt.swap_done(x, st, v, A.FK.minb{}, q, k, a, b, fs, fr2, Mc.M.c(Mc.K.min_a()), iv, C.term.is_eq_refl(v), {==})
  rt.enter(x, st, v, A.FK.minb{}, q, k, a, b, fs, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), iv,
    rt.branch.minb(s3, Me.Budget(x, st, s), Mv.Next(x, st, s, o), Mv.Halt(o), ht, tsw))

def Mv.mv.ret.let(x, st, v, q, k, f, b, fs, iv):
  ?TODO

def Mv.mv.ret.tupa(x, st, v, q, k, a, b, fs, iv, ok):
  ?TODO

def Mv.mv.ret.rwt(x, st, v, q, k, P, f, fs, iv):
  ?TODO

def Mv.mv.ret.mina(x, st, v, q, k, a, b, fs, iv):
  ?TODO

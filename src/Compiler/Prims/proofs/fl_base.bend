# Prims: the primitives that floats use
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/f32.bend as F32
import ../../../Wasm/shared/shared/num/float.bend as Fl
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./nat.bend as Nt
import ./word.bend as Wd
import ./u32.bend as U
import ./sum.bend as Su
import ./divide.bend as Dv
import ./byte.bend as By
import ./count.bend as Cn
import ./fl_enc.bend as En
import ./fl_if.bend as If

def u32_is_lt(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_is_lt{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.bool(U32.is_lt(a, b))>:
  U.is_lt(ds, n, G.i2(ds, n, Pm.Prim.u32_is_lt{}, Pm.Prim.cmp_is_lt{}, Pm.Prim.u32_cmp{}, g, {==}), a, b)

def u32_is_ge(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_is_ge{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.bool(U32.is_ge(a, b))>:
  U.is_ge(ds, n, G.i2(ds, n, Pm.Prim.u32_is_ge{}, Pm.Prim.cmp_is_ge{}, Pm.Prim.u32_cmp{}, g, {==}), a, b)

def u32_is_ne(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_is_ne{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.bool(U32.is_ne(a, b))>:
  U.is_ne(ds, n, G.i3(ds, n, Pm.Prim.u32_is_ne{}, Pm.Prim.bool_not{}, Pm.Prim.cmp_is_eq{}, Pm.Prim.u32_cmp{}, g, {==}), a, b)

def u32_and(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_and{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(U32.and(a, b))>:
  U.and(ds, n, G.i1(ds, n, Pm.Prim.u32_and{}, Pm.Prim.word_and{}, g, {==}), a, b)

def u32_sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_sub{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(U32.sub(a, b))>:
  U.sub(ds, n, G.i1(ds, n, Pm.Prim.u32_sub{}, Pm.Prim.word_sub{}, g, {==}), a, b)

def u32_add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_add{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(U32.add(a, b))>:
  U.add(ds, n, G.i1(ds, n, Pm.Prim.u32_add{}, Pm.Prim.word_add{}, g, {==}), a, b)

def u32_max(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_max{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(U32.max(a, b))>:
  U.max(ds, n, G.i2(ds, n, Pm.Prim.u32_max{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, g, {==}), a, b)

def u32_min(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_min{}, n>, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(U32.min(a, b))>:
  U.min(ds, n, G.i2(ds, n, Pm.Prim.u32_min{}, Pm.Prim.bool_pick{}, Pm.Prim.u32_is_lt{}, g, {==}), a, b)

def u32_shln(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_shln{}, n>, +a: U32, +b: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.nat(b)}], Sp.T.u32(U32.shln(a, b))>:
  U.shln(ds, n, G.i1(ds, n, Pm.Prim.u32_shln{}, Pm.Prim.u32_shl{}, g, {==}), a, b)

def u32_shr(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_shr{}, n>, +a: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}], Sp.T.u32(U32.shr(a))>:
  U.shr(ds, n, G.i1(ds, n, Pm.Prim.u32_shr{}, Pm.Prim.word_shr{}, g, {==}), a)

def u32_to_nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_to_nat{}, n>, +a: U32) -> E.Cl<ds, n, [W.A.l{Sp.T.u32(a)}], Sp.T.nat(U32.to_nat(a))>:
  U.to_nat(ds, n, G.i1(ds, n, Pm.Prim.u32_to_nat{}, Pm.Prim.word_to_nat{}, g, {==}), a)

def u32_from_nat(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_from_nat{}, n>, +a: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}], Sp.T.u32(U32.from_nat(a))>:
  U.from_nat(ds, n, G.i2(ds, n, Pm.Prim.u32_from_nat{}, Pm.Prim.u32_lit0{}, Pm.Prim.u32_inc{}, g, {==}), a)

def u32_lit0(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_lit0{}, n>) -> E.Cl<ds, n, [], Sp.T.u32(0)>:
  U.lit0(ds, n, G.i0(ds, n, Pm.Prim.u32_lit0{}, g, {==}))

def u32_lit1(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.u32_lit1{}, n>) -> E.Cl<ds, n, [], Sp.T.u32(1)>:
  Cn.lit1(ds, n, G.i0(ds, n, Pm.Prim.u32_lit1{}, g, {==}))

def bool_to_u32(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_to_u32{}, n>, +a: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}], Sp.T.u32(Bool.to_u32(a))>:
  Cn.to_u32(ds, n, g, a)

def word_zero(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_zero{}, n>, +m: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}], Sp.T.word(m, Word.zero(m))>:
  Wd.zero(ds, n, G.i0(ds, n, Pm.Prim.word_zero{}, g, {==}), m)

def word_not(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_not{}, n>, +m: Nat, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(m, Word.not(m, a))>:
  Wd.not(ds, n, G.i1(ds, n, Pm.Prim.word_not{}, Pm.Prim.bool_not{}, g, {==}), m, a)

def word_inc(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_inc{}, n>, +m: Nat, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(m, Word.inc(m, a))>:
  Wd.inc(ds, n, G.i0(ds, n, Pm.Prim.word_inc{}, g, {==}), m, a)

def word_shl(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_shl{}, n>, +m: Nat, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(m, Word.shl(m, a))>:
  Wd.shl(ds, n, G.i1(ds, n, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, g, {==}), m, a)

def word_shr_pad(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_shr_pad{}, n>, +m: Nat, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(1n+m, Word.shr.pad(m, a))>:
  Wd.shr_pad(ds, n, G.i0(ds, n, Pm.Prim.word_shr_pad{}, g, {==}), m, a)

def word_shl_put(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_shl_put{}, n>, +m: Nat, +c: Bool, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(m, a)}], Sp.T.word(m, Word.shl.put(m, c, a))>:
  Wd.shl_put(ds, n, G.i0(ds, n, Pm.Prim.word_shl_put{}, g, {==}), m, c, a)

def word_cmp(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_cmp{}, n>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}], Sp.T.cmp(Word.cmp(m, a, b))>:
  Wd.cmp(ds, n, G.i1(ds, n, Pm.Prim.word_cmp{}, Pm.Prim.word_cmp_fin{}, g, {==}), m, a, b)

def word_add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_add{}, n>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}], Sp.T.word(m, Word.add(m, a, b))>:
  Su.add(ds, n, G.i1(ds, n, Pm.Prim.word_add{}, Pm.Prim.word_adc{}, g, {==}), m, a, b)

def word_sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_sub{}, n>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}], Sp.T.word(m, Word.sub(m, a, b))>:
  Su.sub(ds, n, G.i1(ds, n, Pm.Prim.word_sub{}, Pm.Prim.word_adc{}, g, {==}), m, a, b)

def word_mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_mul{}, n>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}], Sp.T.word(m, Word.mul(m, a, b))>:
  Su.mul(ds, n, G.i2(ds, n, Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}, g, {==}), m, a, b)

def word_shl_out(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_shl_out{}, n>, +m: Nat, +c: Bool, +a: Word(m)) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(m, a)}], En.T.sign(m, Word.shl.out(m, c, a))>:
  Dv.shl_out(ds, n, G.i1(ds, n, Pm.Prim.word_shl_out{}, Pm.Prim.word_shl_out_con{}, g, {==}), m, c, a)

def nat_add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.nat_add{}, n>, +a: Nat, +b: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}, W.A.l{Sp.T.nat(b)}], Sp.T.nat(Nat.add(a, b))>:
  Nt.add(ds, n, G.i0(ds, n, Pm.Prim.nat_add{}, g, {==}), a, b)

def nat_sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.nat_sub{}, n>, +a: Nat, +b: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}, W.A.l{Sp.T.nat(b)}], Sp.T.nat(Nat.sub(a, b))>:
  Nt.sub(ds, n, G.i0(ds, n, Pm.Prim.nat_sub{}, g, {==}), a, b)

def nat_double(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.nat_double{}, n>, +a: Nat) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(a)}], Sp.T.nat(Nat.double(a))>:
  Nt.double(ds, n, G.i0(ds, n, Pm.Prim.nat_double{}, g, {==}), a)

def cmp_is_eq(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.cmp_is_eq{}, n>, +c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_eq(c))>:
  B.is_eq(ds, n, G.i0(ds, n, Pm.Prim.cmp_is_eq{}, g, {==}), c)

def cmp_is_ge(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.cmp_is_ge{}, n>, +c: Cmp) -> E.Cl<ds, n, [W.A.l{Sp.T.cmp(c)}], Sp.T.bool(Cmp.is_ge(c))>:
  B.is_ge(ds, n, G.i0(ds, n, Pm.Prim.cmp_is_ge{}, g, {==}), c)

def bool_and(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_and{}, n>, +a: Bool, +b: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}], Sp.T.bool(Bool.and(a, b))>:
  B.and(ds, n, G.i0(ds, n, Pm.Prim.bool_and{}, g, {==}), a, b)

def bool_or(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_or{}, n>, +a: Bool, +b: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}], Sp.T.bool(Bool.or(a, b))>:
  B.or(ds, n, G.i0(ds, n, Pm.Prim.bool_or{}, g, {==}), a, b)

def bool_xor(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_xor{}, n>, +a: Bool, +b: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}, W.A.l{Sp.T.bool(b)}], Sp.T.bool(Bool.xor(a, b))>:
  B.xor(ds, n, G.i1(ds, n, Pm.Prim.bool_xor{}, Pm.Prim.bool_not{}, g, {==}), a, b)

def bool_not(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_not{}, n>, +a: Bool) -> E.Cl<ds, n, [W.A.l{Sp.T.bool(a)}], Sp.T.bool(Bool.not(a))>:
  B.not(ds, n, G.i0(ds, n, Pm.Prim.bool_not{}, g, {==}), a)

def word_low(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.word_low{}, n>, +l: Nat, +m: Nat, +w: Word(Nat.add(l, m))) -> E.Cl<ds, n, [W.A.l{Sp.T.nat(l)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(Nat.add(l, m), w)}], Sp.T.word(l, Sd.Word.low(l, m, w))>:
  By.low(ds, n, G.i0(ds, n, Pm.Prim.word_low{}, g, {==}), l, m, w)

def pick_u32(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_pick{}, n>, +t: Bk.Term, c: Bool, +a: U32, +b: U32) -> E.Cl<ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(Bool.pick(U32, c, a, b))>:
  match g c:
    case G.Good.mk{+ns, +hb, hg} False{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(False{})}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(b), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{Sp.T.u32(b)}, hb, {==}, P.u32(b), {==})
    case G.Good.mk{+ns, +hb, hg} True{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(True{})}, W.A.l{Sp.T.u32(a)}, W.A.l{Sp.T.u32(b)}], Sp.T.u32(a), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{Sp.T.u32(a)}, hb, {==}, P.u32(a), {==})

def pick_word(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_pick{}, n>, +t: Bk.Term, +w: Nat, c: Bool, +a: Word(w), +b: Word(w)) -> E.Cl<ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(c)}, W.A.l{Sp.T.word(w, a)}, W.A.l{Sp.T.word(w, b)}], Sp.T.word(w, Bool.pick(Word(w), c, a, b))>:
  match g c:
    case G.Good.mk{+ns, +hb, hg} False{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(False{})}, W.A.l{Sp.T.word(w, a)}, W.A.l{Sp.T.word(w, b)}], Sp.T.word(w, b), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{Sp.T.word(w, b)}, hb, {==}, P.word(w, b), {==})
    case G.Good.mk{+ns, +hb, hg} True{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(True{})}, W.A.l{Sp.T.word(w, a)}, W.A.l{Sp.T.word(w, b)}], Sp.T.word(w, a), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{Sp.T.word(w, a)}, hb, {==}, P.word(w, a), {==})

def pick_real(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_pick{}, n>, +t: Bk.Term, +w: Nat, c: Bool, +a: Fl.Float.Real<w>, +b: Fl.Float.Real<w>) -> E.Cl<ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(c)}, W.A.l{En.T.real(w, a)}, W.A.l{En.T.real(w, b)}], En.T.real(w, Bool.pick(Fl.Float.Real<w>, c, a, b))>:
  match g c:
    case G.Good.mk{+ns, +hb, hg} False{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(False{})}, W.A.l{En.T.real(w, a)}, W.A.l{En.T.real(w, b)}], En.T.real(w, b), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{En.T.real(w, b)}, hb, {==}, En.real(w, b), {==})
    case G.Good.mk{+ns, +hb, hg} True{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(True{})}, W.A.l{En.T.real(w, a)}, W.A.l{En.T.real(w, b)}], En.T.real(w, a), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{En.T.real(w, a)}, hb, {==}, En.real(w, a), {==})

def pick_class(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, g: G.Good<ds, Pm.Prim.bool_pick{}, n>, +t: Bk.Term, +w: Nat, c: Bool, +a: Fl.Float.Class<w>, +b: Fl.Float.Class<w>) -> E.Cl<ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(c)}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(w, Bool.pick(Fl.Float.Class<w>, c, a, b))>:
  match g c:
    case G.Good.mk{+ns, +hb, hg} False{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(False{})}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(w, b), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{En.T.class(w, b)}, hb, {==}, En.class(w, b), {==})
    case G.Good.mk{+ns, +hb, hg} True{}:
      E.cl(ds, n, [W.A.d{t}, W.A.l{Sp.T.bool(True{})}, W.A.l{En.T.class(w, a)}, W.A.l{En.T.class(w, b)}], En.T.class(w, a), G.tm(Pm.Prim.bool_pick{}, Con{n, ns}), E.X.v{En.T.class(w, a)}, hb, {==}, En.class(w, a), {==})

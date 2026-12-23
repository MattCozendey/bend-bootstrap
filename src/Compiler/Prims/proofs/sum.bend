# Prims: sums and products of Word
# ================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./ctx.bend as C
import ./walk.bend as W
import ./expr.bend as E
import ./good.bend as G
import ./plain.bend as P
import ./bool.bend as B
import ./word.bend as Wd

# Word.adc
# --------
#
# The def Word.adc.group is Word.adc or Word.adc.con, as its fifth argument says.

def adc.tag() -> Bk.Term:
  Pg.Program.ctor(Pm.Name.adc(), [])

def con.tag() -> Bk.Term:
  Pg.Program.ctor(Pm.Name.adc_con(), [adc.tag()])

def adc.as(+m: Nat, a: Word(m), b: Word(m), f: Bool, c: Bool) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}, W.A.l{Sp.T.bool(f)}, W.A.l{adc.tag()}, W.A.l{Sp.T.bool(c)}]

def con.as(+m: Nat, a: Word(m), b: Word(m), f: Bool, s: Bool, k: Bool) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(m, b)}, W.A.l{Sp.T.bool(f)}, W.A.l{con.tag()}, W.A.l{B.two(s, k)}]

def six(k: List<&2, Word(8n)>, a: E.X, b: E.X, c: E.X, d: E.X, e: E.X, f: E.X, r: Bk.Term) -> E.X:
  E.X.f{k, E.X.arg{Bk.Quan.Q1{}, a, E.X.arg{Bk.Quan.Q1{}, b, E.X.arg{Bk.Quan.Q1{}, c, E.X.arg{Bk.Quan.Q1{}, d, E.X.arg{Bk.Quan.Q1{}, e, E.X.arg{Bk.Quan.Q1{}, f, E.X.nil{}}}}}}}, r}

# the type of the words of m bits
def word.type(m: Nat) -> Bk.Term:
  Bk.Term.App{Bk.Quan.Q1{}, Bk.Term.Ref{Pm.Name.word()}, Sp.T.nat(m)}

def two.plain(s: Bool, k: Bool) -> {C.plain(B.two(s, k)) == True{} : Bool}:
  match s k:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def I(-ds: List<&2, Bk.Def>, -n: List<&2, Word(8n)>) -> Data:
  G.I2<ds, n, Pm.Prim.word_adc{}, Pm.Prim.bool_full_add{}, Pm.Prim.bool_not{}>

def con(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: I(ds, n), +m: Nat, +a: Word(m), +b: Word(m), +f: Bool, +s: Bool, +k: Bool, ih: E.Cl<ds, n, adc.as(m, a, b, f, k), Sp.T.word(m, Word.adc(m, a, b, f, k))>) ->
  E.Cl<ds, n, con.as(m, a, b, f, s, k), Sp.T.word(1n+m, WCon{s, Word.adc(m, a, b, f, k)})>:
  match i:
    case G.I2.mk{+j, +l, hb, _, _}:
      E.cl(ds, n, con.as(m, a, b, f, s, k), Sp.T.word(1n+m, WCon{s, Word.adc(m, a, b, f, k)}), G.tm(Pm.Prim.word_adc{}, [n, j, l]),
        Wd.wcon(Wd.bit(s), E.X.ann{six(n, Wd.n1(m), Wd.w(m, a), Wd.w(m, b), Wd.bit(f), E.X.v{adc.tag()}, Wd.bit(k), Sp.T.word(m, Word.adc(m, a, b, f, k))), word.type(m)}), hb, {==},
        (P.bool(s), ((({==}, P.nat(m)), (({==}, P.word(m, a)), (({==}, P.word(m, b)), (({==}, P.bool(f)), (({==}, {==}), (({==}, P.bool(k)), Unit{})))))), ih)), {==})

def adc(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: I(ds, n), m: Nat, a: Word(m), b: Word(m), +f: Bool, +c: Bool) -> E.Cl<ds, n, adc.as(m, a, b, f, c), Sp.T.word(m, Word.adc(m, a, b, f, c))>:
  match i m a b f:
    case G.I2.mk{+j, +l, +hb, _, _} 0n WNil{} WNil{} +f0:
      E.cl(ds, n, adc.as(0n, WNil{}, WNil{}, f0, c), Sp.T.word(0n, WNil{}), G.tm(Pm.Prim.word_adc{}, [n, j, l]), Wd.w(0n, WNil{}), hb, {==}, {==}, {==})
    case G.I2.mk{+j, +l, +hb, +gf, _} 1n++p WCon{False{}, +s} WCon{+y, +t} False{}:
      +u = B.sum(False{}, y, c)
      +k = B.carry(False{}, y, c)
      +fa = {E.X.f{j, E.X.arg{Bk.Quan.Q1{}, Wd.bit(False{}), E.X.arg{Bk.Quan.Q2{}, Wd.bit(y), E.X.arg{Bk.Quan.Q2{}, Wd.bit(c), E.X.nil{}}}}, B.two(u, k)} : E.X}
      +r = {Sp.T.word(1n+p, WCon{u, Word.adc(p, s, t, False{}, k)}) : Bk.Term}
      E.cl(ds, n, adc.as(1n+p, WCon{False{}, s}, WCon{y, t}, False{}, c), r, G.tm(Pm.Prim.word_adc{}, [n, j, l]),
        E.X.ann{six(n, Wd.n1(p), Wd.w(p, s), Wd.w(p, t), Wd.bit(False{}), E.X.v{con.tag()}, fa, r), word.type(1n+p)}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.word(p, s)), (({==}, P.word(p, t)), (({==}, {==}), (({==}, {==}), (({==},
            ((({==}, {==}), (({==}, P.bool(y)), (({==}, P.bool(c)), Unit{}))),
              B.full_add(ds, j, G.i4(ds, j, Pm.Prim.bool_full_add{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_and{}, Pm.Prim.bool_not{}, Pm.Prim.bool_or{}, gf, {==}), False{}, y, c))), Unit{})))))),
          con(ds, n, i, p, s, t, False{}, u, k, adc(ds, n, i, p, s, t, False{}, k))), {==})
    case G.I2.mk{+j, +l, +hb, +gf, +gn} 1n++p WCon{False{}, +s} WCon{+y, +t} True{}:
      +u = B.sum(False{}, Bool.not(y), c)
      +k = B.carry(False{}, Bool.not(y), c)
      +fa = {E.X.f{j, E.X.arg{Bk.Quan.Q1{}, Wd.bit(False{}), E.X.arg{Bk.Quan.Q2{}, E.f1(l, Wd.bit(y), Sp.T.bool(Bool.not(y))), E.X.arg{Bk.Quan.Q2{}, Wd.bit(c), E.X.nil{}}}}, B.two(u, k)} : E.X}
      +r = {Sp.T.word(1n+p, WCon{u, Word.adc(p, s, t, True{}, k)}) : Bk.Term}
      E.cl(ds, n, adc.as(1n+p, WCon{False{}, s}, WCon{y, t}, True{}, c), r, G.tm(Pm.Prim.word_adc{}, [n, j, l]),
        E.X.ann{six(n, Wd.n1(p), Wd.w(p, s), Wd.w(p, t), Wd.bit(True{}), E.X.v{con.tag()}, fa, r), word.type(1n+p)}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.word(p, s)), (({==}, P.word(p, t)), (({==}, {==}), (({==}, {==}), (({==},
            ((({==}, {==}), (({==}, E.ok1(ds, l, Wd.bit(y), Sp.T.bool(Bool.not(y)), P.bool(y), B.not(ds, l, G.i0(ds, l, Pm.Prim.bool_not{}, gn, {==}), y))), (({==}, P.bool(c)), Unit{}))),
              B.full_add(ds, j, G.i4(ds, j, Pm.Prim.bool_full_add{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_and{}, Pm.Prim.bool_not{}, Pm.Prim.bool_or{}, gf, {==}), False{}, Bool.not(y), c))), Unit{})))))),
          con(ds, n, i, p, s, t, True{}, u, k, adc(ds, n, i, p, s, t, True{}, k))), {==})
    case G.I2.mk{+j, +l, +hb, +gf, _} 1n++p WCon{True{}, +s} WCon{+y, +t} False{}:
      +u = B.sum(True{}, y, c)
      +k = B.carry(True{}, y, c)
      +fa = {E.X.f{j, E.X.arg{Bk.Quan.Q1{}, Wd.bit(True{}), E.X.arg{Bk.Quan.Q2{}, Wd.bit(y), E.X.arg{Bk.Quan.Q2{}, Wd.bit(c), E.X.nil{}}}}, B.two(u, k)} : E.X}
      +r = {Sp.T.word(1n+p, WCon{u, Word.adc(p, s, t, False{}, k)}) : Bk.Term}
      E.cl(ds, n, adc.as(1n+p, WCon{True{}, s}, WCon{y, t}, False{}, c), r, G.tm(Pm.Prim.word_adc{}, [n, j, l]),
        E.X.ann{six(n, Wd.n1(p), Wd.w(p, s), Wd.w(p, t), Wd.bit(False{}), E.X.v{con.tag()}, fa, r), word.type(1n+p)}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.word(p, s)), (({==}, P.word(p, t)), (({==}, {==}), (({==}, {==}), (({==},
            ((({==}, {==}), (({==}, P.bool(y)), (({==}, P.bool(c)), Unit{}))),
              B.full_add(ds, j, G.i4(ds, j, Pm.Prim.bool_full_add{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_and{}, Pm.Prim.bool_not{}, Pm.Prim.bool_or{}, gf, {==}), True{}, y, c))), Unit{})))))),
          con(ds, n, i, p, s, t, False{}, u, k, adc(ds, n, i, p, s, t, False{}, k))), {==})
    case G.I2.mk{+j, +l, +hb, +gf, +gn} 1n++p WCon{True{}, +s} WCon{+y, +t} True{}:
      +u = B.sum(True{}, Bool.not(y), c)
      +k = B.carry(True{}, Bool.not(y), c)
      +fa = {E.X.f{j, E.X.arg{Bk.Quan.Q1{}, Wd.bit(True{}), E.X.arg{Bk.Quan.Q2{}, E.f1(l, Wd.bit(y), Sp.T.bool(Bool.not(y))), E.X.arg{Bk.Quan.Q2{}, Wd.bit(c), E.X.nil{}}}}, B.two(u, k)} : E.X}
      +r = {Sp.T.word(1n+p, WCon{u, Word.adc(p, s, t, True{}, k)}) : Bk.Term}
      E.cl(ds, n, adc.as(1n+p, WCon{True{}, s}, WCon{y, t}, True{}, c), r, G.tm(Pm.Prim.word_adc{}, [n, j, l]),
        E.X.ann{six(n, Wd.n1(p), Wd.w(p, s), Wd.w(p, t), Wd.bit(True{}), E.X.v{con.tag()}, fa, r), word.type(1n+p)}, hb, {==},
        ((({==}, P.nat(p)), (({==}, P.word(p, s)), (({==}, P.word(p, t)), (({==}, {==}), (({==}, {==}), (({==},
            ((({==}, {==}), (({==}, E.ok1(ds, l, Wd.bit(y), Sp.T.bool(Bool.not(y)), P.bool(y), B.not(ds, l, G.i0(ds, l, Pm.Prim.bool_not{}, gn, {==}), y))), (({==}, P.bool(c)), Unit{}))),
              B.full_add(ds, j, G.i4(ds, j, Pm.Prim.bool_full_add{}, Pm.Prim.bool_xor{}, Pm.Prim.bool_and{}, Pm.Prim.bool_not{}, Pm.Prim.bool_or{}, gf, {==}), True{}, Bool.not(y), c))), Unit{})))))),
          con(ds, n, i, p, s, t, True{}, u, k, adc(ds, n, i, p, s, t, True{}, k))), {==})

def add(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.word_add{}, Pm.Prim.word_adc{}>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, Wd.w2(m, a, b), Sp.T.word(m, Word.add(m, a, b))>:
  match i:
    case G.I1.mk{+j, hb, g}:
      E.cl(ds, n, Wd.w2(m, a, b), Sp.T.word(m, Word.add(m, a, b)), G.tm(Pm.Prim.word_add{}, [n, j]),
        E.X.ann{six(j, Wd.n1(m), Wd.w(m, a), Wd.w(m, b), Wd.bit(False{}), E.X.v{adc.tag()}, Wd.bit(False{}), Sp.T.word(m, Word.add(m, a, b))), word.type(m)}, hb, {==},
        ((({==}, P.nat(m)), (({==}, P.word(m, a)), (({==}, P.word(m, b)), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))),
          adc(ds, j, G.i2(ds, j, Pm.Prim.word_adc{}, Pm.Prim.bool_full_add{}, Pm.Prim.bool_not{}, g, {==}), m, a, b, False{}, False{})), {==})

def sub(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I1<ds, n, Pm.Prim.word_sub{}, Pm.Prim.word_adc{}>, +m: Nat, +a: Word(m), +b: Word(m)) -> E.Cl<ds, n, Wd.w2(m, a, b), Sp.T.word(m, Word.sub(m, a, b))>:
  match i:
    case G.I1.mk{+j, hb, g}:
      E.cl(ds, n, Wd.w2(m, a, b), Sp.T.word(m, Word.sub(m, a, b)), G.tm(Pm.Prim.word_sub{}, [n, j]),
        E.X.ann{six(j, Wd.n1(m), Wd.w(m, a), Wd.w(m, b), Wd.bit(True{}), E.X.v{adc.tag()}, Wd.bit(True{}), Sp.T.word(m, Word.sub(m, a, b))), word.type(m)}, hb, {==},
        ((({==}, P.nat(m)), (({==}, P.word(m, a)), (({==}, P.word(m, b)), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))),
          adc(ds, j, G.i2(ds, j, Pm.Prim.word_adc{}, Pm.Prim.bool_full_add{}, Pm.Prim.bool_not{}, g, {==}), m, a, b, True{}, True{})), {==})

# Word.mul
# --------

def go.as(+w: Nat, +m: Nat, a: Word(m), b: Word(w), c: Word(w)) -> List<&2, W.A>:
  [W.A.l{Sp.T.nat(w)}, W.A.l{Sp.T.nat(m)}, W.A.l{Sp.T.word(m, a)}, W.A.l{Sp.T.word(w, b)}, W.A.l{Sp.T.word(w, c)}]

def five(k: List<&2, Word(8n)>, a: E.X, b: E.X, c: E.X, d: E.X, e: E.X, r: Bk.Term) -> E.X:
  E.X.f{k, E.X.arg{Bk.Quan.Q2{}, a, E.X.arg{Bk.Quan.Q1{}, b, E.X.arg{Bk.Quan.Q1{}, c, E.X.arg{Bk.Quan.Q2{}, d, E.X.arg{Bk.Quan.Q1{}, e, E.X.nil{}}}}}}, r}

def mul_go(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, +i: G.I2<ds, n, Pm.Prim.word_mul_go{}, Pm.Prim.word_shl{}, Pm.Prim.word_add{}>, +w: Nat, m: Nat, a: Word(m), +b: Word(w), +c: Word(w)) ->
  E.Cl<ds, n, go.as(w, m, a, b, c), Sp.T.word(w, Word.mul.go(w, m, a, b, c))>:
  match i m a:
    case G.I2.mk{+j, +l, +hb, _, _} 0n WNil{}:
      E.cl(ds, n, go.as(w, 0n, WNil{}, b, c), Sp.T.word(w, c), G.tm(Pm.Prim.word_mul_go{}, [n, j, l]), Wd.w(w, c), hb, {==}, P.word(w, c), {==})
    case G.I2.mk{+j, +l, +hb, +gs, _} 1n++p WCon{False{}, +s}:
      +b2 = Word.shl(w, b)
      +sh = E.f2(j, Wd.n1(w), Wd.w(w, b), Sp.T.word(w, b2))
      +r = {Sp.T.word(w, Word.mul.go(w, p, s, b2, c)) : Bk.Term}
      E.cl(ds, n, go.as(w, 1n+p, WCon{False{}, s}, b, c), r, G.tm(Pm.Prim.word_mul_go{}, [n, j, l]), five(n, Wd.n1(w), Wd.n1(p), Wd.w(p, s), sh, Wd.w(w, c), r), hb, {==},
        ((({==}, P.nat(w)), (({==}, P.nat(p)), (({==}, P.word(p, s)),
            (({==}, E.ok2(ds, j, Wd.n1(w), Wd.w(w, b), Sp.T.word(w, b2), P.nat(w), P.word(w, b), Wd.shl(ds, j, G.i1(ds, j, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, gs, {==}), w, b))),
              (({==}, P.word(w, c)), Unit{}))))),
          mul_go(ds, n, i, w, p, s, b2, c)), {==})
    case G.I2.mk{+j, +l, +hb, +gs, +ga} 1n++p WCon{True{}, +s}:
      +b2 = Word.shl(w, b)
      +c2 = Word.add(w, c, b)
      +sh = E.f2(j, Wd.n1(w), Wd.w(w, b), Sp.T.word(w, b2))
      +ad = E.f3(l, Wd.n1(w), Wd.w(w, c), Wd.w(w, b), Sp.T.word(w, c2))
      +r = {Sp.T.word(w, Word.mul.go(w, p, s, b2, c2)) : Bk.Term}
      E.cl(ds, n, go.as(w, 1n+p, WCon{True{}, s}, b, c), r, G.tm(Pm.Prim.word_mul_go{}, [n, j, l]), five(n, Wd.n1(w), Wd.n1(p), Wd.w(p, s), sh, ad, r), hb, {==},
        ((({==}, P.nat(w)), (({==}, P.nat(p)), (({==}, P.word(p, s)),
            (({==}, E.ok2(ds, j, Wd.n1(w), Wd.w(w, b), Sp.T.word(w, b2), P.nat(w), P.word(w, b), Wd.shl(ds, j, G.i1(ds, j, Pm.Prim.word_shl{}, Pm.Prim.word_shl_put{}, gs, {==}), w, b))),
              (({==}, E.ok3(ds, l, Wd.n1(w), Wd.w(w, c), Wd.w(w, b), Sp.T.word(w, c2), P.nat(w), P.word(w, c), P.word(w, b), add(ds, l, G.i1(ds, l, Pm.Prim.word_add{}, Pm.Prim.word_adc{}, ga, {==}), w, c, b))), Unit{}))))),
          mul_go(ds, n, i, w, p, s, b2, c2)), {==})

def mul(+ds: List<&2, Bk.Def>, +n: List<&2, Word(8n)>, i: G.I2<ds, n, Pm.Prim.word_mul{}, Pm.Prim.word_mul_go{}, Pm.Prim.word_zero{}>, +w: Nat, +a: Word(w), +b: Word(w)) -> E.Cl<ds, n, Wd.w2(w, a, b), Sp.T.word(w, Word.mul(w, a, b))>:
  match i:
    case G.I2.mk{+j, +l, hb, gg, gz}:
      +z = E.f1(l, Wd.n1(w), Sp.T.word(w, Word.zero(w)))
      E.cl(ds, n, Wd.w2(w, a, b), Sp.T.word(w, Word.mul(w, a, b)), G.tm(Pm.Prim.word_mul{}, [n, j, l]), five(j, Wd.n1(w), Wd.n1(w), Wd.w(w, a), Wd.w(w, b), z, Sp.T.word(w, Word.mul(w, a, b))), hb, {==},
        ((({==}, P.nat(w)), (({==}, P.nat(w)), (({==}, P.word(w, a)), (({==}, P.word(w, b)),
            (({==}, E.ok1(ds, l, Wd.n1(w), Sp.T.word(w, Word.zero(w)), P.nat(w), Wd.zero(ds, l, G.i0(ds, l, Pm.Prim.word_zero{}, gz, {==}), w))), Unit{}))))),
          mul_go(ds, j, G.i2(ds, j, Pm.Prim.word_mul_go{}, Pm.Prim.word_shl{}, Pm.Prim.word_add{}, gg, {==}), w, w, a, b, Word.zero(w))), {==})

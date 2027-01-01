# The first lane writes its own words alone in a turn
# ===================================================
#
# LEMMA touched: each word of control that a turn of the first lane writes is its own (Puts of ./lanes_turn_puts.bend), from how the lane stands before the turn (Begins) to any end of the turn. The turn of ../../Machine/impl.bend, which goes over
# a mark, ends there too and touches only what it may (../../Machine/proofs/may_loose.bend); or the lane is at a mark, where nothing is asked of that one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/first_zones.bend as Fz
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/idle_loops.bend as Ip
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_control.bend as Kc
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touches_seq.bend as Sq
import ../../Machine/proofs/turn_gives.bend as Gi
import ../../Machine/proofs/turn_must.bend as Mr
import ../../Machine/proofs/turn_ops.bend as To
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/turn_state.bend as St
import ../../Machine/proofs/turn_zones.bend as Tz
import ../../Machine/proofs/width.bend as Wd
import ./lanes_turn_puts.bend as P
import ./lanes_turn_reads.bend as Tr2

import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/word.bend as W
import ../../Machine/proofs/idle_symbols.bend as Is
import ../../Machine/proofs/asks_turn.bend as As
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lens.bend as Ln
import ../../Machine/proofs/run.bend as R
import ./lanes_over_run.bend as Ov
import ./lanes_turn_touched.bend as O

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

# The number of an operation, and its mark
# ----------------------------------------

def Byte(+c: U32) -> Data:
  Sigma<&2, &2, Bool, m => {c == Bool.pick(U32, m, U32.add(U32.and(c, 127), 128), U32.and(c, 127)) : U32}>

def B25() -> Nat:
  25n

def Whole(+y: Word(7n), +t: Word(B25())) -> U32:
  U32{W.cat(7n, B25(), y, t)}

def Up() -> Word(B25()):
  WCon{True{}, Word.zero(24n)}

def up(+y: Word(7n)) -> {Whole(y, Up()) == U32.add(Whole(y, Word.zero(B25())), 128) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, W.cat(7n, B25(), y, Up()), Word.add(Nu.n32(), W.cat(7n, B25(), y, Word.zero(B25())), W.cat(7n, B25(), Word.zero(7n), Up())),
    Equal.sym(Word(Nu.n32()), Word.add(Nu.n32(), W.cat(7n, B25(), y, Word.zero(B25())), W.cat(7n, B25(), Word.zero(7n), Up())), W.cat(7n, B25(), y, Up()), Bi.add.low(7n, B25(), y, Word.zero(B25()), Up())))

def byte.of(+y: Word(7n), +t: Word(B25()), +e: {U32.and(Whole(y, t), 127) == Whole(y, Word.zero(B25())) : U32}, m: Bool, q: {t == Bool.pick(Word(B25()), m, Up(), Word.zero(B25())) : Word(B25())}) -> Byte(Whole(y, t)):
  match m q:
    case True{} q:
      (True{}, (%Equal.sym(U32, U32.and(Whole(y, t), 127), Whole(y, Word.zero(B25())), e) : {Whole(y, t) == U32.add(_, 128) : U32}; %Equal.sym(Word(B25()), t, Up(), q) : {Whole(y, _) == U32.add(Whole(y, Word.zero(B25())), 128) : U32}; up(y)))
    case False{} q:
      (False{}, (%Equal.sym(U32, U32.and(Whole(y, t), 127), Whole(y, Word.zero(B25())), e) : {Whole(y, t) == _ : U32}; %Equal.sym(Word(B25()), t, Word.zero(B25()), q) : {Whole(y, _) == Whole(y, Word.zero(B25())) : U32}; {==}))

def low(+y: Word(7n), +t: Word(B25())) -> {Word.and(Nu.n32(), W.cat(7n, B25(), y, t), W.cat(7n, B25(), W.ones(7n), Word.zero(B25()))) == W.cat(7n, B25(), y, Word.zero(B25())) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(7n, B25(), y, t), W.cat(7n, B25(), W.ones(7n), Word.zero(B25()))), W.cat(7n, B25(), Word.and(7n, y, W.ones(7n)), Word.and(B25(), t, Word.zero(B25()))), W.and.cat(7n, B25(), y, W.ones(7n), t, Word.zero(B25()))) : {_ == W.cat(7n, B25(), y, Word.zero(B25())) : Word(Nu.n32())}
  %Equal.sym(Word(7n), Word.and(7n, y, W.ones(7n)), y, W.and.ones(7n, y)) : {W.cat(7n, B25(), _, Word.and(B25(), t, Word.zero(B25()))) == W.cat(7n, B25(), y, Word.zero(B25())) : Word(Nu.n32())}
  %Equal.sym(Word(B25()), Word.and(B25(), t, Word.zero(B25())), Word.zero(B25()), W.and.zero(B25(), t)) : {W.cat(7n, B25(), y, _) == W.cat(7n, B25(), y, Word.zero(B25())) : Word(Nu.n32())}
  {==}

def last(b: Bool) -> {WCon{b, Word.zero(24n)} == Bool.pick(Word(B25()), b, WCon{True{}, Word.zero(24n)}, Word.zero(B25())) : Word(B25())}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def high(+x: Word(8n), +t: Word(24n)) -> {U32.and(U32{W.cat(8n, 24n, x, t)}, 255) == U32{W.cat(8n, 24n, x, Word.zero(24n))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), W.cat(8n, 24n, x, t), W.cat(8n, 24n, W.ones(8n), Word.zero(24n))), W.cat(8n, 24n, x, Word.zero(24n)),
    (%Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(8n, 24n, x, t), W.cat(8n, 24n, W.ones(8n), Word.zero(24n))), W.cat(8n, 24n, Word.and(8n, x, W.ones(8n)), Word.and(24n, t, Word.zero(24n))), W.and.cat(8n, 24n, x, W.ones(8n), t, Word.zero(24n))) : {_ == W.cat(8n, 24n, x, Word.zero(24n)) : Word(Nu.n32())};
      %Equal.sym(Word(8n), Word.and(8n, x, W.ones(8n)), x, W.and.ones(8n, x)) : {W.cat(8n, 24n, _, Word.and(24n, t, Word.zero(24n))) == W.cat(8n, 24n, x, Word.zero(24n)) : Word(Nu.n32())};
      %Equal.sym(Word(24n), Word.and(24n, t, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, t)) : {W.cat(8n, 24n, x, _) == W.cat(8n, 24n, x, Word.zero(24n)) : Word(Nu.n32())};
      {==}))

def byte(k: U32) -> Byte(U32.and(k, 255)):
  match k:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +t}}}}}}}}}:
      +y = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WNil{}}}}}}}} : Word(7n)}
      +x = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      %Equal.sym(U32, U32.and(U32{W.cat(8n, 24n, x, t)}, 255), U32{W.cat(8n, 24n, x, Word.zero(24n))}, high(x, t)) : Byte(_)
      byte.of(y, WCon{b7, Word.zero(24n)}, Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.and(Nu.n32(), W.cat(7n, B25(), y, WCon{b7, Word.zero(24n)}), W.cat(7n, B25(), W.ones(7n), Word.zero(B25()))), W.cat(7n, B25(), y, Word.zero(B25())), low(y, WCon{b7, Word.zero(24n)})), b7, last(b7))

# The head of a turn changes no buffer
# ------------------------------------

def Still(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Still(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, a, b, d}:
      Still(a) && (Still(b) && Still(d))
    case Sh.Code.switch{_, a, d}:
      Still(a) && Still(d)
    case Sh.Code.case{a, d}:
      Still(a) && Still(d)

def Bs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, m}:
      m

def fork(b: Bool, +v: Mm.Buffers, +x: End(), +y: End(), +s: Me.St, h: {Bool.pick(End(), b, x, y) == Some{s} : End()}, f: {x == Some{s} : End()} -> {v == Bs(s) : Mm.Buffers}, g: {y == Some{s} : End()} -> {v == Bs(s) : Mm.Buffers}) -> {v == Bs(s) : Mm.Buffers}:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def still(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +ok: Yes(Still(c)), +run: {Me.Code.run(c, 0, k, i, vs, v) == Some{s} : End()}) -> {v == Bs(s) : Mm.Buffers}:
  match c:
    case Sh.Code.end{}:
      Equal.cong(Me.St, Mm.Buffers, x => Bs(x), Me.St{vs, v}, s, K.some.inj(Me.St, Me.St{vs, v}, s, run))
    case Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, {v == Bs(s) : Mm.Buffers}, Me.Exp.eval(e, 0, vs, v), y => Me.Code.run(d, 0, k, i, Me.With(U32, vs, x, 0, y), v), s, run, y => p => r => still(d, k, i, Me.With(U32, vs, x, 0, y), v, s, ok, r))
    case Sh.Code.put{+b, +a, +e, +d}:
      K.ff({v == Bs(s) : Mm.Buffers}, ok)
    case Sh.Code.if{+t, +a, +b, +d}:
      +ok2 = K.and.r(Still(a), Still(b) && Still(d), ok)
      X.given(U32, Me.St, {v == Bs(s) : Mm.Buffers}, Me.Exp.eval(t, 0, vs, v), z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), s, run, z => p => r =>
        C.ran({v == Bs(s) : Mm.Buffers}, Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Mm.Buffers, v, u, Bs(s), fork(U32.is_ne(z, 0), v, Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{ws, u}, h, ha => still(a, k, i, vs, v, Me.St{ws, u}, K.and.l(Still(a), Still(b) && Still(d), ok), ha),
            hb => still(b, k, i, vs, v, Me.St{ws, u}, K.and.l(Still(b), Still(d), ok2), hb)), still(d, k, i, ws, u, s, K.and.r(Still(b), Still(d), ok2), r2))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, {v == Bs(s) : Mm.Buffers}, Me.Exp.eval(e, 0, vs, v), z => Me.St.then(Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), s, run, z => p => r =>
        C.ran({v == Bs(s) : Mm.Buffers}, Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Mm.Buffers, v, u, Bs(s), still(cs, z, 0, vs, v, Me.St{ws, u}, K.and.l(Still(cs), Still(d), ok), h), still(d, k, i, ws, u, s, K.and.r(Still(cs), Still(d), ok), r2))))
    case Sh.Code.case{+a, +rest}:
      fork(U32.is_eq(i, k), v, Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(rest, 0, k, U32.inc(i), vs, v), s, run, ha => still(a, k, i, vs, v, s, K.and.l(Still(a), Still(rest), ok), ha),
        hb => still(rest, k, U32.inc(i), vs, v, s, K.and.r(Still(a), Still(rest), ok), hb))

def Size(s: Me.St) -> Nat:
  match s:
    case Me.St{vs, _}:
      List.length(&2, U32, vs)

def Sized(+vs: Vs(), +s: Me.St) -> Data:
  {Size(s) == List.length(&2, U32, vs) : Nat}

def size.fork(b: Bool, +vs: Vs(), +x: End(), +y: End(), +s: Me.St, h: {Bool.pick(End(), b, x, y) == Some{s} : End()}, f: {x == Some{s} : End()} -> Sized(vs, s), g: {y == Some{s} : End()} -> Sized(vs, s)) -> Sized(vs, s):
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

def size(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +run: {Me.Code.run(c, 0, k, i, vs, v) == Some{s} : End()}) -> Sized(vs, s):
  match c:
    case Sh.Code.end{}:
      Equal.sym(Nat, List.length(&2, U32, vs), Size(s), Equal.cong(Me.St, Nat, x => Size(x), Me.St{vs, v}, s, K.some.inj(Me.St, Me.St{vs, v}, s, run)))
    case Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, Sized(vs, s), Me.Exp.eval(e, 0, vs, v), y => Me.Code.run(d, 0, k, i, Me.With(U32, vs, x, 0, y), v), s, run, y => p => r => Equal.trans(Nat, Size(s), List.length(&2, U32, Me.With(U32, vs, x, 0, y)), List.length(&2, U32, vs), size(d, k, i, Me.With(U32, vs, x, 0, y), v, s, r), Ln.with(vs, x, 0, y)))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, Sized(vs, s), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, Sized(vs, s), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Sized(vs, s), Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), s, r2, cs => h => r3 => size(d, k, i, vs, cs, s, r3))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Sized(vs, s), Me.Exp.eval(t, 0, vs, v), z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), s, run, z => p => r =>
        C.ran(Sized(vs, s), Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Nat, Size(s), List.length(&2, U32, ws), List.length(&2, U32, vs), size(d, k, i, ws, u, s, r2), size.fork(U32.is_ne(z, 0), vs, Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{ws, u}, h, ha => size(a, k, i, vs, v, Me.St{ws, u}, ha),
            hb => size(b, k, i, vs, v, Me.St{ws, u}, hb)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Sized(vs, s), Me.Exp.eval(e, 0, vs, v), z => Me.St.then(Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds)), s, run, z => p => r =>
        C.ran(Sized(vs, s), Me.Code.run(cs, 0, z, 0, vs, v), ws => ds => Me.Code.run(d, 0, k, i, ws, ds), s, r, ws => u => h => r2 =>
          Equal.trans(Nat, Size(s), List.length(&2, U32, ws), List.length(&2, U32, vs), size(d, k, i, ws, u, s, r2), size(cs, z, 0, vs, v, Me.St{ws, u}, h))))
    case Sh.Code.case{+a, +rest}:
      size.fork(U32.is_eq(i, k), vs, Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(rest, 0, k, U32.inc(i), vs, v), s, run, ha => size(a, k, i, vs, v, s, ha), hb => size(rest, k, U32.inc(i), vs, v, s, hb))

# The lane behind the head
# ------------------------

# how the lane stands before the turn
def Begins(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +vs: Vs()) -> Data:
  K.P2(St.Has(vs, G.On(), 1), K.P2(St.Has(vs, G.Base(), 0), K.P2(St.Has(vs, G.Me(), 0), K.P2(St.Has(vs, G.Bank(), Fk.Bit(b)), K.P2(St.Has(vs, G.Rel(), Is.Rel(two)), K.P2(St.Has(vs, Ma.Two(), Gr.U(two)), K.P2(St.Has(vs, G.Fail(), 0), K.P2(St.Has(vs, G.Goes(), 0), K.P2(St.Has(vs, G.Again(), 0), K.P2(St.Has(vs, Ma.Run(), 1), K.P2(St.Has(vs, G.Stage(), 0), K.P2(St.Ents(vs), K.P2(St.Has(vs, Ma.Fp(), fp), K.P2(St.Has(vs, Ma.Alt(), alt), Unit))))))))))))))

def kept(+i: U32, +x: U32, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +ok: Yes(Ts.Code.keeps(Ks.Turn.head(), i)), +h: St.Has(vs, i, x)) -> St.Has(xs, i, x):
  Equal.trans(Mu(), Me.At(U32, xs, i, 0), Me.At(U32, vs, i, 0), Some{x}, Ts.stays(Ks.Turn.head(), 0, 0, i, vs, v, Me.St{xs, u}, ok, hd), h)

def Fact.at(+m: Mu(), +f: Kn.Fact) -> Data:
  Sigma<&2, &2, U32, +x => K.P2({m == Some{x} : Mu()}, Kn.Is(f, x, Nil{}))>

def ent(+vs: Vs(), +xs: Vs(), +f: Kn.Fact, +q: {Me.At(U32, xs, G.Ent(), 0) == Me.At(U32, vs, G.Ent(), 0) : Mu()}, h: Ip.At(vs, Nil{}, G.Ent(), f)) -> Ip.At(xs, Nil{}, G.Ent(), f):
  %Equal.sym(Mu(), Me.At(U32, xs, G.Ent(), 0), Me.At(U32, vs, G.Ent(), 0), q) : Fact.at(_, f)
  h

def ents(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, h: St.Ents(vs)) -> St.Ents(xs):
  match h:
    case Inl{+a}:
      +q = {Ts.stays(Ks.Turn.head(), 0, 0, G.Ent(), vs, v, Me.St{xs, u}, {==}, hd) : {Me.At(U32, xs, G.Ent(), 0) == Me.At(U32, vs, G.Ent(), 0) : Mu()}}
      Inl{ent(vs, xs, St.Few(), q, a)}
    case Inr{Tuple{+a, Tuple{+p, +j}}}:
      +q = {Ts.stays(Ks.Turn.head(), 0, 0, G.Ent(), vs, v, Me.St{xs, u}, {==}, hd) : {Me.At(U32, xs, G.Ent(), 0) == Me.At(U32, vs, G.Ent(), 0) : Mu()}}
      Inr{(ent(vs, xs, Tz.Most(), q, a), (kept(G.Phase(), 0, vs, v, xs, u, hd, {==}, p), kept(G.Join(), 0, vs, v, xs, u, hd, {==}, j)))}

# the code c without its first n assignments runs to s
def From(+c: Sh.Code, +v: Mm.Buffers, +s: Me.St) -> Data:
  Sigma<&2, &2, Vs(), us => K.P2(Ln.Enough(us), {Me.Code.run(c, 0, 0, 0, us, v) == Some{s} : End()})>

def enough(+vs: Vs(), +i: U32, +x: U32, +h: Ln.Enough(vs)) -> Ln.Enough(Me.With(U32, vs, i, 0, x)):
  %Equal.sym(Nat, List.length(&2, U32, Me.With(U32, vs, i, 0, x)), List.length(&2, U32, vs), Ln.with(vs, i, 0, x)) : Yes(Nat.is_le(U32.to_nat(G.Vars()), _))
  h

def past(n: Nat, c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +full: Ln.Enough(vs), +run: {Me.Code.run(c, 0, 0, 0, vs, v) == Some{s} : End()}) -> From(As.Past(n, c), v, s):
  match n c:
    case 0n +c0:
      (vs, (full, run))
    case 1n++p Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, From(As.Past(p, d), v, s), Me.Exp.eval(e, 0, vs, v), y => Me.Code.run(d, 0, 0, 0, Me.With(U32, vs, x, 0, y), v), s, run, y => q => z => past(p, d, Me.With(U32, vs, x, 0, y), v, s, enough(vs, x, y, full), z))
    case 1n++p Sh.Code.end{}:
      (vs, (full, run))
    case 1n++p Sh.Code.put{+b, +a, +e, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.if{+t, +a, +b, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.switch{+e, +cs, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.case{+a, +rest}:
      (vs, (full, run))

def set.same(+us: Vs(), +i: U32, +x: U32, +e: Ln.Enough(us), +g: L.Yes(L.Ok(i))) -> St.Has(Me.With(U32, us, i, 0, x), i, x):
  L.with.same(us, i, 0, x, L.there(us, i, Ln.room(us, e), g))

def many.of(+xs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, h: From(As.Past(7n, Ks.Turn.head()), v, Me.St{xs, u})) -> St.Has(xs, Ma.Many.var(), 0):
  match h:
    case Tuple{+us, Tuple{+e, +run}}:
      Equal.trans(Mu(), Me.At(U32, xs, Ma.Many.var(), 0), Me.At(U32, Me.With(U32, us, Ma.Many.var(), 0, 0), Ma.Many.var(), 0), Some{0}, Ts.stays(As.Rest(), 0, 0, Ma.Many.var(), Me.With(U32, us, Ma.Many.var(), 0, 0), v, Me.St{xs, u}, {==}, run), set.same(us, Ma.Many.var(), 0, e, {==}))

def to.of(+xs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +fp: U32, +hf: St.Has(xs, Ma.Fp(), fp), h: From(As.Past(6n, Ks.Turn.head()), v, Me.St{xs, u})) -> St.Has(xs, Ma.To(), fp):
  match h:
    case Tuple{+us, Tuple{+e, +run}}:
      X.given(U32, Me.St, St.Has(xs, Ma.To(), fp), Me.At(U32, us, Ma.Fp(), 0), y => Me.Code.run(As.Past(7n, Ks.Turn.head()), 0, 0, 0, Me.With(U32, us, Ma.To(), 0, y), v), Me.St{xs, u}, run, +y => +p => +r =>
        Equal.trans(Mu(), Me.At(U32, xs, Ma.To(), 0), Me.At(U32, Me.With(U32, us, Ma.To(), 0, y), Ma.To(), 0), Some{fp}, Ts.stays(As.Past(7n, Ks.Turn.head()), 0, 0, Ma.To(), Me.With(U32, us, Ma.To(), 0, y), v, Me.St{xs, u}, {==}, r),
          Equal.trans(Mu(), Me.At(U32, Me.With(U32, us, Ma.To(), 0, y), Ma.To(), 0), Some{y}, Some{fp}, set.same(us, Ma.To(), y, e, {==}),
            Equal.trans(Mu(), Some{y}, Me.At(U32, us, Ma.Fp(), 0), Some{fp}, Equal.sym(Mu(), Me.At(U32, us, Ma.Fp(), 0), Some{y}, p),
              Equal.trans(Mu(), Me.At(U32, us, Ma.Fp(), 0), Me.At(U32, xs, Ma.Fp(), 0), Some{fp}, Equal.sym(Mu(), Me.At(U32, xs, Ma.Fp(), 0), Me.At(U32, us, Ma.Fp(), 0), Ts.stays(As.Past(6n, Ks.Turn.head()), 0, 0, Ma.Fp(), us, v, Me.St{xs, u}, {==}, run)), hf)))))

def After(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +c: U32, +xs: Vs()) -> Data:
  Sigma<&2, &2, U32, pd => Sigma<&2, &2, U32, pe => St.Stands(b, two, fp, alt, pd, pe, c, xs)>>

def stands(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +pd: U32, +pe: U32, +c: U32, h: Begins(b, two, fp, alt, vs), +to: St.Has(xs, Ma.To(), fp), +hpd: St.Has(xs, Ma.PD(), pd), +hpe: St.Has(xs, Ma.PE(), pe), +hm: St.Has(xs, Ma.Many.var(), 0), +hc: St.Has(xs, Ma.Code(), c)) -> St.Stands(b, two, fp, alt, pd, pe, c, xs):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, _}}}}}}}}}}}}}}:
      (kept(G.On(), 1, vs, v, xs, u, hd, {==}, h0), (kept(G.Base(), 0, vs, v, xs, u, hd, {==}, h1), (kept(G.Me(), 0, vs, v, xs, u, hd, {==}, h2), (kept(G.Bank(), Fk.Bit(b), vs, v, xs, u, hd, {==}, h3), (kept(G.Rel(), Is.Rel(two), vs, v, xs, u, hd, {==}, h4), (kept(Ma.Two(), Gr.U(two), vs, v, xs, u, hd, {==}, h5), (kept(G.Fail(), 0, vs, v, xs, u, hd, {==}, h6), (kept(G.Goes(), 0, vs, v, xs, u, hd, {==}, h7), (kept(G.Again(), 0, vs, v, xs, u, hd, {==}, h8), (kept(Ma.Run(), 1, vs, v, xs, u, hd, {==}, h9), (kept(G.Stage(), 0, vs, v, xs, u, hd, {==}, h10), (ents(vs, v, xs, u, hd, h11), (kept(Ma.Fp(), fp, vs, v, xs, u, hd, {==}, h12), (kept(Ma.Alt(), alt, vs, v, xs, u, hd, {==}, h13), (to, (hpd, (hpe, (hm, (hc, Unit{})))))))))))))))))))

def has.fp(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +vs: Vs(), h: Begins(b, two, fp, alt, vs)) -> St.Has(vs, Ma.Fp(), fp):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}}:
      a

def long(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +e: Ln.Enough(vs)) -> Ln.Enough(xs):
  %Equal.sym(Nat, List.length(&2, U32, xs), List.length(&2, U32, vs), size(Ks.Turn.head(), 0, 0, vs, v, Me.St{xs, u}, hd)) : Yes(Nat.is_le(U32.to_nat(G.Vars()), _))
  e

def after.of(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +c: U32, +h: Begins(b, two, fp, alt, vs), +to: St.Has(xs, Ma.To(), fp), +hm: St.Has(xs, Ma.Many.var(), 0), +hc: St.Has(xs, Ma.Code(), c), d: Ip.At(xs, Nil{}, Ma.PD(), Kn.Fact.none{}), e: Ip.At(xs, Nil{}, Ma.PE(), Kn.Fact.none{})) -> After(b, two, fp, alt, c, xs):
  match d e:
    case Tuple{+pd, Tuple{+hpd, _}} Tuple{+pe, Tuple{+hpe, _}}:
      (pd, (pe, stands(b, two, fp, alt, vs, v, xs, u, hd, pd, pe, c, h, to, hpd, hpe, hm, hc)))

# LEMMA
def after(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +pc: U32, +kw: U32, +f: La.Fits(vs), +e: Ln.Enough(vs), +h: Begins(b, two, fp, alt, vs), +hp: La.V(vs, Ma.Pc(), pc), +hk: {Me.Read(v, 3, pc) == Some{kw} : Mu()}) -> After(b, two, fp, alt, U32.and(kw, 255), xs):
  after.of(b, two, fp, alt, vs, v, xs, u, hd, U32.and(kw, 255), h, to.of(xs, v, u, fp, kept(Ma.Fp(), fp, vs, v, xs, u, hd, {==}, has.fp(b, two, fp, alt, vs, h)), past(6n, Ks.Turn.head(), vs, v, Me.St{xs, u}, e, hd)), many.of(xs, v, u, past(7n, Ks.Turn.head(), vs, v, Me.St{xs, u}, e, hd)),
    Ov.head.code(vs, v, pc, kw, xs, u, f, hp, hk, hd), Ip.free(xs, Nil{}, Ma.PD(), Ln.room(xs, long(vs, v, xs, u, hd, e)), {==}), Ip.free(xs, Nil{}, Ma.PE(), Ln.room(xs, long(vs, v, xs, u, hd, e)), {==}))

# Each operation
# --------------

# what the plain turn does: it ends as it may, or the lane is at a mark
def Plain(+c: Sh.Code, +n: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +t: Me.St) -> Data:
  Either<&2, &2, {n == 61 : U32}, Mr.Next(c, Gr.U(two), vs, v, t)>

def not.go(+n: U32, -G: Data, e: {n == 61 : U32}, h: Yes(To.Is.plain(To.Found(Ma.Ops.all(), 0, n)))) -> G:
  K.ff(G, (%e : Yes(To.Is.plain(To.Found(Ma.Ops.all(), 0, _))); h))

def has.goes(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs(), h: St.Stands(b, two, fp, alt, pd, pe, c, xs)) -> K.P2(St.Has(xs, G.Goes(), 0), St.Has(xs, G.Again(), 0)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, Tuple{+c, _}}}}}}}}}:
      (a, c)

def plain.with(+n: U32, +two: Nat, +b: Bool, +k: Nat, +xs: Vs(), +u: Mm.Buffers, +t: Me.St, +f: Tr2.Fits(two), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Mu()}, +h: Yes(To.Is.plain(To.Found(Ma.Ops.all(), 0, n))), m: Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t), g: K.P2(St.Has(xs, G.Goes(), 0), St.Has(xs, G.Again(), 0))) -> P.Puts(Sq.Of(Gt.Group.sw(), 0, 0, xs, u), two, b, k):
  match m g:
    case Tuple{_, +y} Tuple{+g1, +g2}:
      %Equal.sym(T.Touches(), Sq.Of(Gt.Group.sw(), 0, 0, xs, u), Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), To.plain(xs, u, n, e, h, g1, g2)) : P.Puts(_, two, b, k)
      P.loose(Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), two, b, k, f, y)

def plain(+n: U32, +two: Nat, +b: Bool, +k: Nat, +xs: Vs(), +u: Mm.Buffers, +t: Me.St, +f: Tr2.Fits(two), +e: {Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Mu()}, +h: Yes(To.Is.plain(To.Found(Ma.Ops.all(), 0, n))), m: Plain(Ks.Turn.sw(), n, two, xs, u, t), +g: K.P2(St.Has(xs, G.Goes(), 0), St.Has(xs, G.Again(), 0))) -> P.Puts(Sq.Of(Gt.Group.sw(), 0, 0, xs, u), two, b, k):
  match m:
    case Inl{q}:
      not.go(n, P.Puts(Sq.Of(Gt.Group.sw(), 0, 0, xs, u), two, b, k), q, h)
    case Inr{q}:
      plain.with(n, two, b, k, xs, u, t, f, e, h, q, g)

def SpG(+o: Ma.Op, +n: U32, +c: U32, +m: Bool, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St) -> Data:
  K.P2(St.Stands(b, two, fp, alt, pd, pe, c, xs), K.P2({Me.Exp.eval(To.Which(), 0, xs, u) == Some{n} : Mu()}, K.P2({U32.is_eq(c, 194) == False{} : Bool}, Plain(Ks.Turn.sw(), n, two, xs, u, t))))

def special.of(+o: Ma.Op, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +z: Yes(To.Special(o)), +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: SpG(o, Ma.Op.number(o), Tz.Code.of(m, o), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Tuple{+st, Tuple{+e, Tuple{+um, +q}}}:
      O.special(o, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, z, st, e, run, um, q)

def special(+o: Ma.Op, +n: U32, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +z: Yes(To.Special(o)), +q: {Ma.Op.number(o) == n : U32}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: SpG(o, n, Bool.pick(U32, m, U32.add(n, 128), n), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  special.of(o, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, z, run, (%Equal.sym(U32, Ma.Op.number(o), n, q) : SpG(o, _, Bool.pick(U32, m, U32.add(_, 128), _), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t); h))

def each.plain(+n: U32, +o: Ma.Op, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +q: Yes(To.Is.plain(To.Found(Ma.Ops.all(), 0, n))), h: SpG(o, n, Bool.pick(U32, m, U32.add(n, 128), n), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match h:
    case Tuple{+st, Tuple{+e, Tuple{_, +p}}}:
      plain(n, two, b, k, xs, u, t, P.small(two, k, fp, alt, nu), e, q, p, has.goes(b, two, fp, alt, pd, pe, Bool.pick(U32, m, U32.add(n, 128), n), xs, st))

def each.op(z: Bool, +o: Ma.Op, +n: U32, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +ez: {To.Special(o) == z : Bool}, +q: {To.Found(Ma.Ops.all(), 0, n) == Some{o} : To.Mo()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: SpG(o, n, Bool.pick(U32, m, U32.add(n, 128), n), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match z:
    case True{}:
      special(o, n, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, ez, To.number(n, o, q), run, h)
    case False{}:
      each.plain(n, o, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, (%Equal.sym(To.Mo(), To.Found(Ma.Ops.all(), 0, n), Some{o}, q) : Yes(To.Is.plain(_)); (%Equal.sym(Bool, To.Special(o), False{}, ez) : Yes(Bool.not(_)); {==})), h)

def each(mo: To.Mo(), +n: U32, +b: Bool, +k: Nat, +m: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +q: {To.Found(Ma.Ops.all(), 0, n) == mo : To.Mo()}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: SpG(Ma.Op.go{}, n, Bool.pick(U32, m, U32.add(n, 128), n), m, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match mo:
    case None{}:
      each.plain(n, Ma.Op.go{}, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, (%Equal.sym(To.Mo(), To.Found(Ma.Ops.all(), 0, n), None{}, q) : Yes(To.Is.plain(_)); {==}), h)
    case Some{+o}:
      each.op(To.Special(o), o, n, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, {==}, q, run, h)

# The turn
# --------

def behind.code(+c: U32, +b: Bool, +k: Nat, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +t: Me.St, +st: St.Stands(b, two, fp, alt, pd, pe, c, xs), +hc: St.Has(xs, Ma.Code(), c), +um: {U32.is_eq(c, 194) == False{} : Bool}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Plain(Ks.Turn.sw(), U32.and(c, 127), two, xs, u, t), y: Byte(c)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match y:
    case Tuple{+m, +e}:
      +n = U32.and(c, 127)
      each(To.Found(Ma.Ops.all(), 0, n), n, b, k, m, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, {==}, run, ((%e : St.Stands(b, two, fp, alt, pd, pe, _, xs); st), (Ov.code.is(xs, u, c, hc), ((%e : {U32.is_eq(_, 194) == False{} : Bool}; um), h))))

def has.code(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +pd: U32, +pe: U32, +c: U32, +xs: Vs(), h: St.Stands(b, two, fp, alt, pd, pe, c, xs)) -> St.Has(xs, Ma.Code(), c):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}}}}}}}}}}:
      a

def behind(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +k: Nat, +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +t: Me.St, +kw: U32, +nu: P.Numbers(two, k, fp, alt), +r: L.Room(xs), +g: {Me.Read(u, 3, 4) == Some{Gr.U(two)} : Mu()}, +um: {U32.is_eq(U32.and(kw, 255), 194) == False{} : Bool}, +run: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, +h: Plain(Ks.Turn.sw(), U32.and(U32.and(kw, 255), 127), two, xs, u, t), a: After(b, two, fp, alt, U32.and(kw, 255), xs)) -> P.Puts(Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k):
  match a:
    case Tuple{+pd, Tuple{+pe, +st}}:
      behind.code(U32.and(kw, 255), b, k, two, fp, alt, pd, pe, xs, u, s, nu, r, g, t, st, has.code(b, two, fp, alt, pd, pe, U32.and(kw, 255), xs, st), um, run, h, byte(kw))

def head.puts(+vs: Vs(), +v: Mm.Buffers, +two: Nat, +b: Bool, +k: Nat) -> P.Puts(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), two, b, k):
  P.none(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), two, b, k, Kc.code(Ks.Turn.head(), Nil{}, Nil{}, Nil{}, Kn.Side{Nil{}, Nil{}, Nil{}}, Nil{}, 0, 0, 0, vs, v, Nil{}, {==}, Unit{}, Unit{}, Unit{}, (Unit{}, (Unit{}, Unit{}))))

def next.sw(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +t: Me.St, h: Mr.Next(Ma.Turn(), Gr.U(two), vs, v, t)) -> Mr.Next(Ks.Turn.sw(), Gr.U(two), xs, u, t):
  match h:
    case Tuple{+r, +y}:
      (Equal.trans(End(), Me.Code.run(Ks.Turn.sw(), 0, 0, 0, xs, u), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Some{t}, Equal.sym(End(), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Me.Code.run(Ks.Turn.sw(), 0, 0, 0, xs, u), Gt.after(Ks.Turn.sw(), vs, v, xs, u, hd)), r),
        Mr.may.r(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), Gr.U(two), (%Sq.ran(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, xs, u, {==}, hd) : Mr.May(Gr.U(two), _); y)))

def plain.sw(+n: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +t: Me.St, h: Plain(Ma.Turn(), n, two, vs, v, t)) -> Plain(Ks.Turn.sw(), n, two, xs, u, t):
  match h:
    case Inl{q}:
      Inl{q}
    case Inr{q}:
      Inr{next.sw(two, vs, v, xs, u, hd, t, q)}

# what is known of the lane and of the buffers before the turn
def Before(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +t: Me.St) -> Data:
  K.P2(P.Numbers(two, k, fp, alt), K.P2(Begins(b, two, fp, alt, vs), K.P2(K.P2(La.Fits(vs), Ln.Enough(vs)), K.P2({Me.Read(v, 3, 4) == Some{Gr.U(two)} : Mu()},
    Sigma<&2, &2, U32, pc => Sigma<&2, &2, U32, kw => K.P2(St.Has(vs, Ma.Pc(), pc), K.P2({Me.Read(v, 3, pc) == Some{kw} : Mu()}, K.P2({U32.is_eq(U32.and(kw, 255), 194) == False{} : Bool}, Plain(Ma.Turn(), U32.and(U32.and(kw, 255), 127), two, vs, v, t))))>>))))

def by.head(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +hd: {Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v) == Some{Me.St{xs, u}} : End()}, +s: Me.St, +t: Me.St, +q: {v == u : Mm.Buffers}, +r: {Me.Code.run(Tz.Rest(), 0, 0, 0, xs, u) == Some{s} : End()}, h: Before(b, two, fp, alt, k, vs, v, t)) -> P.Puts(Sq.Of(G.Group.turn(), 0, 0, vs, v), two, b, k):
  match h:
    case Tuple{+nu, Tuple{+bg, Tuple{Tuple{+f, +e}, Tuple{+g, Tuple{+pc, Tuple{+kw, Tuple{+hp, Tuple{+hk, Tuple{+um, +p}}}}}}}}}:
      %Equal.sym(T.Touches(), Sq.Of(Ks.Seq(Ks.Turn.head(), Tz.Rest()), 0, 0, vs, v), T.Both(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), Sq.Of(Tz.Rest(), 0, 0, xs, u)), Sq.ran(Ks.Turn.head(), Tz.Rest(), 0, 0, vs, v, xs, u, {==}, hd)) : P.Puts(_, two, b, k)
      P.puts.both(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), Sq.Of(Tz.Rest(), 0, 0, xs, u), two, b, k, head.puts(vs, v, two, b, k),
        behind(b, two, fp, alt, k, xs, u, s, t, kw, nu, Ln.room(xs, long(vs, v, xs, u, hd, e)), (%q : {Me.Read(_, 3, 4) == Some{Gr.U(two)} : Mu()}; g), um, r, plain.sw(U32.and(U32.and(kw, 255), 127), two, vs, v, xs, u, hd, t, p), after(b, two, fp, alt, vs, v, xs, u, hd, pc, kw, f, e, bg, hp, hk)))

# LEMMA
def touched(+b: Bool, +two: Nat, +fp: U32, +alt: U32, +k: Nat, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +t: Me.St, +run: {Me.Code.run(G.Group.turn(), 0, 0, 0, vs, v) == Some{s} : End()}, +h: Before(b, two, fp, alt, k, vs, v, t)) -> P.Puts(Sq.Of(G.Group.turn(), 0, 0, vs, v), two, b, k):
  C.ran(P.Puts(Sq.Of(G.Group.turn(), 0, 0, vs, v), two, b, k), Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, v), ws => w => Me.Code.run(Tz.Rest(), 0, 0, 0, ws, w), s,
    Equal.trans(End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{s}, Equal.sym(End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), La.turn.is(vs, v)), run),
    +xs => +u => +hd => +r => by.head(b, two, fp, alt, k, vs, v, xs, u, hd, s, t, still(Ks.Turn.head(), 0, 0, vs, v, Me.St{xs, u}, {==}, hd), r, h))

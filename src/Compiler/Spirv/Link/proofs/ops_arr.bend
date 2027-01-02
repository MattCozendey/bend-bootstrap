import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/eight.bend as E
import ../../../../Shared/proofs/limits.bend as Lm
import ../../../../Shared/proofs/u32.bend as U321
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as R
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./ops_base.bend as Ob
import ./ops_count.bend as Oc
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../../Shared/proofs/bits.bend as Zbits
import ./ops_prim.bend as Sops_pr
import ./turn.bend as Sturn
import ./tests.bend as Stests
import ./terms.bend as Te

# Pure word-level soundness for address/byte and flat array Nt.Op operations
# ==========================================================================
# Covers: plus, minus, at, span, words, left, right, from, count, arr

# Shared Whole extractors
# -----------------------

# 64-bit carry/borrow and 3-bit shift helpers
# -------------------------------------------

def lt.add.carry(+a: U32, +b: U32) -> {U32.is_lt(U32.add(a, b), a) == H.carry(a, b) : Bool}:
  %U32.add_comm(b, a) : {U32.is_lt(_, a) == H.carry(a, b) : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.add(b, a), a), Bool.not(U32.is_ge(U32.add(b, a), a)), H.lt.ge(U32.cmp(U32.add(b, a), a))) : {_ == H.carry(a, b) : Bool}
  %Equal.sym(Bool, U32.is_ge(U32.add(b, a), a), Bool.not(H.carry(b, a)), U.over(b, a)) : {Bool.not(_) == H.carry(a, b) : Bool}
  %W.out.comm(32n, H.bits(b), H.bits(a), False{}) : {Bool.not(Bool.not(H.carry(b, a))) == _ : Bool}
  U.not.not(H.carry(b, a))

def plus.bit(a: U32, b: U32, c: Bool) -> {H.plus(a, b, c) == U32.add(U32.add(a, b), Me.Bit(c)) : U32}:
  match a b c:
    case U32{+wa} U32{+wb} False{}:
      Equal.sym(U32, U32.add(U32.add(a, b), 0), U32.add(a, b), H.u32.add.zero(U32.add(a, b)))
    case U32{+wa} U32{+wb} True{}:
      %Equal.sym(U32, U32.add(U32.add(a, b), 1), U32.inc(U32.add(a, b)), U321.add.one(U32.add(a, b))) : {U32{Word.adc(32n, wa, wb, False{}, c)} == _ : U32}
      %N.adc.inc(32n, wa, wb) : {U32{Word.adc(32n, wa, wb, False{}, c)} == U32{_} : U32}
      {==}

def minus.sub(+a: U32, +b: U32, g: Bool) -> {H.minus(a, b, g) == U32.sub(U32.sub(a, b), Me.Bit(Bool.not(g))) : U32}:
  match g:
    case True{}:
      %Equal.sym(U32, U32.sub(U32.sub(a, b), 0), U32.sub(a, b), H.u32.sub.zero(U32.sub(a, b))) : {H.minus(a, b, g) == _ : U32}
      H.minus.t(a, b)
    case False{}:
      +e = H.minus(a, b, g)
      %{\{U32: +wa => \{U32: +wb => (+we = Word.adc(32n, wa, wb, True{}, False{}); (%N.sub.add(32n, wa, wb, False{}) : {U32.add(U32.add(U32{we}, U32{wb}), 1) == U32{_} : U32}; %Equal.sym(Word(32n), Word.adc(32n, we, wb, False{}, True{}), Word.inc(32n, Word.adc(32n, we, wb, False{}, False{})), N.adc.inc(32n, we, wb)) : {U32.add(U32.add(U32{we}, U32{wb}), 1) == U32{_} : U32}; U321.add.one(U32.add(U32{we}, U32{wb})))); \{}}; \{}} : @a2: U32 -> @b2: U32 -> {U32.add(U32.add(H.minus(a2, b2, False{}), b2), 1) == a2 : U32}}(a, b) : {e == U32.sub(U32.sub(_, b), 1) : U32}
      Gr.eq([], [e, b], Gr.G.v{0n}, Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.k{1}}, Gr.G.v{1n}}, Gr.G.k{1}}, {==})
# 1. Op.plus
# ----------

# 2. Op.minus
# -----------


def place.spec(m: Nat, +a: Nat) ->
  Sigma<&2, &2, Nat, a1 => Sigma<&2, &2, Nat, i =>
    K.P2({Nt.Place.of(m, a) == Nt.Place{a1, i} : Nt.Place},
         K.P2({Nat.add(Q.times2(3n, a), m) == Nat.add(Q.times2(3n, a1), i) : Nat}, K.Yes(Nat.is_lt(i, 8n))))>>:
  match m:
    case 8n++p:
      -t2 = Nat.add(Q.times2(3n, a), 8n+p)
      -t1 = Nat.add(Nat.add(Q.times2(3n, a), 8n), p)
      {\{Tuple: +a12 => \{Tuple: +i2 => \{Tuple: ep => \{Tuple: esum => hlt => (+e1 : {t2 == Nat.add(8n+Q.times2(3n, a), p) : Nat} = Equal.trans(Nat, Nat.add(Q.times2(3n, a), Nat.add(8n, p)), t1, Nat.add(Nat.add(8n, Q.times2(3n, a)), p), Equal.sym(Nat, t1, Nat.add(Q.times2(3n, a), Nat.add(8n, p)), K.add.assoc(Q.times2(3n, a), 8n, p)), (%K.add.comm(Q.times2(3n, a), 8n) : {t1 == Nat.add(_, p) : Nat}; {==})); (a12, (i2, (ep, (Equal.trans(Nat, t2, Nat.add(Q.times2(3n, 1n+a), p), Nat.add(Q.times2(3n, a12), i2), e1, esum), hlt))))); \{}}; \{}}; \{}}; \{}} : @sp2: Sigma<&2, &2, Nat, a13 => Sigma<&2, &2, Nat, i3 => K.P2({Nt.Place.of(p, 1n+a) == Nt.Place{a13, i3} : Nt.Place}, K.P2({Nat.add(Q.times2(3n, 1n+a), p) == Nat.add(Q.times2(3n, a13), i3) : Nat}, K.Yes(Nat.is_lt(i3, 8n))))>> -> Sigma<&2, &2, Nat, a13 => Sigma<&2, &2, Nat, i3 => K.P2({Nt.Place.of(8n+p, a) == Nt.Place{a13, i3} : Nt.Place}, K.P2({t2 == Nat.add(Q.times2(3n, a13), i3) : Nat}, K.Yes(Nat.is_lt(i3, 8n))))>>}(place.spec(p, 1n+a))
    case 0n:
      (a, (0n, ({==}, ({==}, {==}))))
    case 1n:
      (a, (1n, ({==}, ({==}, {==}))))
    case 2n:
      (a, (2n, ({==}, ({==}, {==}))))
    case 3n:
      (a, (3n, ({==}, ({==}, {==}))))
    case 4n:
      (a, (4n, ({==}, ({==}, {==}))))
    case 5n:
      (a, (5n, ({==}, ({==}, {==}))))
    case 6n:
      (a, (6n, ({==}, ({==}, {==}))))
    case 7n:
      (a, (7n, ({==}, ({==}, {==}))))

def from.times2_3(+a: Nat) -> {N.from(64n, Q.times2(3n, a)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}} : Word(64n)}:
  %W.con.eq(63n, False{}, N.from(63n, Nat.double(Nat.double(a))), WCon{False{}, WCon{False{}, N.from(61n, a)}},
      (%W.con.eq(62n, False{}, N.from(62n, Nat.double(a)), WCon{False{}, N.from(61n, a)}, Q.from.double(a, 61n)) : {N.from(63n, Nat.double(Nat.double(a))) == _ : Word(63n)}; Q.from.double(Nat.double(a), 62n))) : {N.from(64n, Te.double.of2(a)) == _ : Word(64n)}
  Q.from.double(Nat.double(Nat.double(a)), 63n)

def mask3.ones(+b0: Bool, +b1: Bool, +b2: Bool, +t: Word(61n)) ->
  {Word.and(64n, WCon{b0, WCon{b1, WCon{b2, t}}}, H.W64(4294967295, 4294967288)) == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(64n)}:
  -t2 = Bool.and(b2, False{})
  -t1 = Word.and(61n, t, W.ones(61n))
  %Equal.sym(Bool, Bool.and(b0, False{}), False{}, K.and.f(b0)) :
    {WCon{_, WCon{Bool.and(b1, False{}), WCon{t2, t1}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(64n)}
  %Equal.sym(Bool, Bool.and(b1, False{}), False{}, K.and.f(b1)) :
    {WCon{False{}, WCon{_, WCon{t2, t1}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(64n)}
  %Equal.sym(Bool, t2, False{}, K.and.f(b2)) :
    {WCon{False{}, WCon{False{}, WCon{_, t1}}} == WCon{False{}, WCon{False{}, WCon{False{}, t}}} : Word(64n)}
  W.con.eq(63n, False{}, WCon{False{}, WCon{False{}, t1}}, WCon{False{}, WCon{False{}, t}},
    W.con.eq(62n, False{}, WCon{False{}, t1}, WCon{False{}, t},
      W.con.eq(61n, False{}, t1, t, W.and.ones(61n, t))))

def mask3.add(i: Nat, +a: Nat, hlt: K.Yes(Nat.is_lt(i, 8n))) ->
  {Word.and(64n, N.from(64n, Nat.add(Q.times2(3n, a), i)), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}:
  match i:
    case 0n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, a), 0n), Q.times2(3n, a), K.add.zero(Q.times2(3n, a))) :
        {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, _, H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(False{}, False{}, False{}, N.from(61n, a))
    case 1n:
      %K.add.comm(1n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, _), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(True{}, False{}, False{}, N.from(61n, a))
    case 2n:
      %K.add.comm(2n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, _)), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(False{}, True{}, False{}, N.from(61n, a))
    case 3n:
      %K.add.comm(3n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, _))), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(True{}, True{}, False{}, N.from(61n, a))
    case 4n:
      %K.add.comm(4n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, _)))), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(False{}, False{}, True{}, N.from(61n, a))
    case 5n:
      %K.add.comm(5n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, _))))), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(True{}, False{}, True{}, N.from(61n, a))
    case 6n:
      %K.add.comm(6n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, _)))))), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(False{}, True{}, True{}, N.from(61n, a))
    case 7n:
      %K.add.comm(7n, Q.times2(3n, a)) : {Word.and(64n, N.from(64n, _), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}
      %Equal.sym(Word(64n), N.from(64n, Q.times2(3n, a)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(61n, a)}}}, from.times2_3(a)) :
        {Word.and(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, Word.inc(64n, _))))))), H.W64(4294967295, 4294967288)) == _ : Word(64n)}
      mask3.ones(True{}, True{}, True{}, N.from(61n, a))
    case 8n++p:
      Ob.lt.zero(p, {Word.and(64n, N.from(64n, Nat.add(Q.times2(3n, a), 8n+p)), H.W64(4294967295, 4294967288)) == N.from(64n, Q.times2(3n, a)) : Word(64n)}, hlt)

# 64-bit shift right by 3 bits (shared by Op.span and Op.words)
# -------------------------------------------------------------

def right3.cat(l3: Word(3n), l29: Word(29n)) ->
  {O.Right(U32{W.cat(3n, 29n, l3, l29)}, 3n) == U32{W.cat(29n, 3n, l29, Word.zero(3n))} : U32}:
  match l3 l29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def left29.cat(h3: Word(3n), h29: Word(29n)) ->
  {O.Left(U32{W.cat(3n, 29n, h3, h29)}, 29n) == U32{W.cat(29n, 3n, Word.zero(29n), h3)} : U32}:
  match h3 h29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr3.w64.cat(h3: Word(3n), h29: Word(29n), l3: Word(3n), l29: Word(29n)) ->
  {Sd.Word.shr_by(64n, 3n, H.W64(U32{W.cat(3n, 29n, h3, h29)}, U32{W.cat(3n, 29n, l3, l29)})) ==
   H.W64(U32{W.cat(29n, 3n, h29, Word.zero(3n))}, U32{W.cat(29n, 3n, l29, h3)}) : Word(64n)}:
  match h3 h29 l3 l29:
    case WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      WCon{_, WCon{_, WCon{_, WNil{}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr3.w64.of(+h3: Word(3n), +h29: Word(29n), +l3: Word(3n), +l29: Word(29n)) ->
  {Sd.Word.shr_by(64n, 3n, H.W64(U32{W.cat(3n, 29n, h3, h29)}, U32{W.cat(3n, 29n, l3, l29)})) ==
   H.W64(O.Right(U32{W.cat(3n, 29n, h3, h29)}, 3n), U32.or(O.Right(U32{W.cat(3n, 29n, l3, l29)}, 3n), O.Left(U32{W.cat(3n, 29n, h3, h29)}, 29n))) : Word(64n)}:
  -t8 = W.cat(3n, 29n, l3, l29)
  -t7 = Word.or(3n, Word.zero(3n), h3)
  -t6 = W.cat(3n, 29n, h3, h29)
  -t5 = W.cat(29n, 3n, h29, Word.zero(3n))
  -t4 = W.cat(29n, 3n, l29, h3)
  -t3 = W.cat(29n, 3n, Word.zero(29n), h3)
  -t2 = W.cat(29n, 3n, l29, Word.zero(3n))
  -t1 = Sd.Word.shr_by(64n, 3n, H.W64(U32{t6}, U32{t8}))
  %Equal.sym(U32, O.Right(U32{t6}, 3n), U32{t5}, right3.cat(h3, h29)) :
    {t1 == H.W64(_, U32.or(O.Right(U32{t8}, 3n), O.Left(U32{t6}, 29n))) : Word(64n)}
  %Equal.sym(U32, O.Right(U32{t8}, 3n), U32{t2}, right3.cat(l3, l29)) :
    {t1 == H.W64(U32{t5}, U32.or(_, O.Left(U32{t6}, 29n))) : Word(64n)}
  %Equal.sym(U32, O.Left(U32{t6}, 29n), U32{t3}, left29.cat(h3, h29)) :
    {t1 == H.W64(U32{t5}, U32.or(U32{t2}, _)) : Word(64n)}
  +eor : {U32.or(U32{t2}, U32{t3}) == U32{t4} : U32} =
    Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, t2, t3), t4,
      (%Equal.sym(Word(32n), Word.or(32n, t2, t3),
        W.cat(29n, 3n, Word.or(29n, l29, Word.zero(29n)), t7),
        W.or.cat(29n, 3n, l29, Word.zero(29n), Word.zero(3n), h3)) : {_ == t4 : Word(32n)};
       %Equal.sym(Word(29n), Word.or(29n, l29, Word.zero(29n)), l29, W.or.zero(29n, l29)) : {W.cat(29n, 3n, _, t7) == t4 : Word(32n)};
       %Equal.sym(Word(3n), t7, h3, W.zero.or(3n, h3)) : {W.cat(29n, 3n, l29, _) == t4 : Word(32n)};
       {==}))
  %Equal.sym(U32, U32.or(U32{t2}, U32{t3}), U32{t4}, eor) :
    {t1 == H.W64(U32{t5}, _) : Word(64n)}
  shr3.w64.cat(h3, h29, l3, l29)

def shr3.w64(h: U32, l: U32) ->
  {Sd.Word.shr_by(64n, 3n, H.W64(h, l)) == H.W64(O.Right(h, 3n), U32.or(O.Right(l, 3n), O.Left(h, 29n))) : Word(64n)}:
  match h l:
    case U32{+wh} U32{+wl}:
      -t1 = W.cat(3n, 29n, Sd.Word.low(3n, 29n, wh), Sd.Word.high(3n, 29n, wh))
      %W.cat.eta(3n, 29n, wh) : {Sd.Word.shr_by(64n, 3n, H.W64(U32{_}, l)) == H.W64(O.Right(U32{_}, 3n), U32.or(O.Right(l, 3n), O.Left(U32{_}, 29n))) : Word(64n)}
      %W.cat.eta(3n, 29n, wl) : {Sd.Word.shr_by(64n, 3n, H.W64(U32{t1}, U32{_})) == H.W64(O.Right(U32{t1}, 3n), U32.or(O.Right(U32{_}, 3n), O.Left(U32{t1}, 29n))) : Word(64n)}
      shr3.w64.of(Sd.Word.low(3n, 29n, wh), Sd.Word.high(3n, 29n, wh), Sd.Word.low(3n, 29n, wl), Sd.Word.high(3n, 29n, wl))

# 5. Op.words
# -----------

def byte.words.le(a: Nat) -> K.Yes(Nat.is_le(Nt.Byte.words(a), a)):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n++p:
      K.le.trans(Nt.Byte.words(p), p, 7n+p, byte.words.le(p),
        K.le.trans(p, 1n+p, 7n+p, K.le.succ(p, p, K.le.refl(p)),
          K.le.trans(1n+p, 2n+p, 7n+p, K.succ.refl(p),
            K.le.trans(2n+p, 3n+p, 7n+p, K.le.succ(2n+p, 2n+p, K.le.refl(2n+p)),
              K.le.trans(3n+p, 4n+p, 7n+p, K.le.succ(3n+p, 3n+p, K.le.refl(3n+p)),
                K.le.trans(4n+p, 5n+p, 7n+p, K.le.succ(4n+p, 4n+p, K.le.refl(4n+p)),
                  K.le.trans(5n+p, 6n+p, 7n+p, K.le.succ(5n+p, 5n+p, K.le.refl(5n+p)), K.le.succ(6n+p, 6n+p, K.le.refl(6n+p)))))))))

# Flat array bit-packing helpers
# ------------------------------

def arr.fits.raw(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> K.Yes(Nt.Flat.fits(s, k)):
  ((ef, _), _) = r
  +t1: Nt.Wd = Nt.Wd.arr{a, s, k, u}
  +h0 = K.p2.fst(K.Yes(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k)), {t1 == t1 : Nt.Wd},
    Ob.fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k), t1, t1, ef))
  K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), h0)

def arr.fits.n(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> K.Yes(N.fits(32n, Nt.Flat.code(s, k))):
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  Lm.fits(Nt.Flat.code(s, k), K.and.r(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf))

def arr.fits.lt(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> K.Yes(U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216)):
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = K.and.l(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  K.and.r(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)

def arr.fits.k(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> K.Yes(Nat.is_le(k, 23n)):
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = K.and.l(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  +h2 = K.and.l(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)
  K.and.l(Nat.is_le(k, 23n), Nt.Flat.is_at(k, s), h2)

def arr.fits.at(+n: Re.Nums, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +lo: U32, +hi: U32,
  r: Re.Is(n, Nt.Wd.arr{a, s, k, u}, lo, hi)) -> K.Yes(Nt.Flat.is_at(k, s)):
  +hf = arr.fits.raw(n, a, s, k, u, lo, hi, r)
  +h1 = K.and.l(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s) && U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), hf)
  +h2 = K.and.l(Nat.is_le(k, 23n) && Nt.Flat.is_at(k, s), U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216), h1)
  K.and.r(Nat.is_le(k, 23n), Nt.Flat.is_at(k, s), h2)

def cmp.lt.bit24.tail(c: Cmp, b0: Bool, +lo: Word(24n), +t: Word(7n),
  ec: {Word.cmp(7n, t, Word.zero(7n)) == c : Cmp},
  h: K.Yes(Cmp.is_lt(W.seq(Word.cmp.fin(b0, True{}, c), Te.cmp.of2(lo))))) ->
  {WCon{b0, t} == Word.zero(8n) : Word(8n)}:
  match c b0:
    case LT{} _:
      +hge = U321.ge.zero(7n, t)
      K.ff({WCon{b0, t} == Word.zero(8n) : Word(8n)}, (%ec : K.Yes(Cmp.is_ge(_)); hge))
    case GT{} _:
      K.ff({WCon{b0, t} == Word.zero(8n) : Word(8n)}, h)
    case EQ{} False{}:
      W.con.eq(7n, b0, t, Word.zero(7n), W.eq.word(7n, t, Word.zero(7n), ec))
    case EQ{} True{}:
      +hge : K.No(Cmp.is_lt(Te.cmp.of2(lo))) =
        (%Equal.sym(Bool, Cmp.is_lt(Te.cmp.of2(lo)), Bool.not(Cmp.is_ge(Te.cmp.of2(lo))), H.lt.ge(Te.cmp.of2(lo))) : K.No(_);
         %Equal.sym(Bool, Cmp.is_ge(Te.cmp.of2(lo)), b0, U321.ge.zero(24n, lo)) : K.No(Bool.not(_));
         {==})
      K.ft({WCon{b0, t} == Word.zero(8n) : Word(8n)},
        (%h : {_ == False{} : Bool}; hge))

def u32.lt24.cat(x: U32, h: K.Yes(U32.is_lt(x, 16777216))) ->
  {x == U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, H.bits(x)), Word.zero(8n))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(24n, 8n, w)
      +hi = Sd.Word.high(24n, 8n, w)
      +ehi : {hi == Word.zero(8n) : Word(8n)} =
        {\{WCon: b0 => +t => h2 => cmp.lt.bit24.tail(Word.cmp(7n, t, Word.zero(7n)), b0, lo, t, {==}, h2); \{}} : @hi2: Word(8n) -> @h2: K.Yes(Cmp.is_lt(W.seq(Word.cmp(8n, hi2, WCon{True{}, Word.zero(7n)}), Te.cmp.of2(lo)))) -> {hi2 == Word.zero(8n) : Word(8n)}}(hi, (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : K.Yes(Cmp.is_lt(_)); %Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, W.cat.eta(24n, 8n, w)) : K.Yes(Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})))); h))
      %ehi : {U32{w} == U32{W.cat(24n, 8n, lo, _)} : U32}
      %Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, W.cat.eta(24n, 8n, w)) : {U32{w} == U32{_} : U32}
      {==}

def u32.lt24.fits(+n: Nat, +h32: K.Yes(N.fits(32n, n)), +hlt: K.Yes(U32.is_lt(U.U(n), 16777216))) ->
  K.Yes(N.fits(24n, n)):
  +t1 = N.from(24n, n)
  +e1 = u32.lt24.cat(U.U(n), hlt)
  +e2 : {N.from(32n, n) == W.cat(24n, 8n, t1, Word.zero(8n)) : Word(32n)} =
    (%N.low(n, 24n, 8n) : {N.from(32n, n) == W.cat(24n, 8n, _, Word.zero(8n)) : Word(32n)};
     %Equal.cong(U32, Word(32n), u => H.bits(u), U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) :
       {_ == W.cat(24n, 8n, Sd.Word.low(24n, 8n, _), Word.zero(8n)) : Word(32n)};
     (%e1 : {H.bits(U.U(n)) == H.bits(_) : Word(32n)}; {==}))
  N.eq.fits(24n, n,
    (%N.to.pad(24n, 8n, t1) : {_ == n : Nat};
     %Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, t1), W.cat(24n, 8n, t1, Word.zero(8n)), W.pad.cat(24n, 8n, t1)) : {N.to(32n, _) == n : Nat};
     %e2 : {N.to(32n, _) == n : Nat};
     N.fits.eq(32n, n, h32)))

def or.bit24.cat(+w24: Word(24n)) ->
  {Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat.of3(w24)) ==
   W.cat(24n, 8n, w24, WCon{True{}, Word.zero(7n)}) : Word(32n)}:
  -t2 = W.cat(24n, 8n, w24, WCon{True{}, Word.zero(7n)})
  -t1 = Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))
  %Equal.sym(Word(32n), Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat.of3(w24)),
    W.cat(24n, 8n, Word.or(24n, Word.zero(24n), w24), t1),
    W.or.cat(24n, 8n, Word.zero(24n), w24, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {_ == t2 : Word(32n)}
  %Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), w24), w24, W.zero.or(24n, w24)) :
    {W.cat(24n, 8n, _, t1) == t2 : Word(32n)}
  {==}

def or.bit24.fits25(+x: U32, +hlt: K.Yes(U32.is_lt(x, 16777216))) ->
  K.Yes(N.fits(25n, U32.to_nat(U32.or(16777216, x)))):
  +w24 = Sd.Word.low(24n, 8n, H.bits(x))
  +t2 = W.cat(24n, 1n, w24, WCon{True{}, WNil{}})
  -t1 = Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat.of3(w24))
  +e : {U32.or(16777216, x) == U32{Ob.Pad25(t2)} : U32} =
    (%Equal.sym(U32, x, U32{W.cat.of3(w24)}, u32.lt24.cat(x, hlt)) : {U32.or(16777216, _) == U32{Ob.Pad25(t2)} : U32};
     (%Stests.cat24.to.pad25(w24) : {U32{t1} == U32{_} : U32}; %or.bit24.cat(w24) : {U32{t1} == U32{_} : U32}; {==}))
  +w25 = t2
  %Equal.sym(U32, U32.or(16777216, x), U32{Ob.Pad25(w25)}, e) : K.Yes(N.fits(25n, U32.to_nat(_)))
  %W.pad.cat(25n, 7n, w25) : K.Yes(N.fits(25n, N.to(32n, _)))
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(25n, 7n, w25)), N.to(25n, w25), N.to.pad(25n, 7n, w25)) : K.Yes(N.fits(25n, _))
  Dou.fits.to(25n, w25)

def flags.u.fits7(u: Bool) -> K.Yes(N.fits(7n, U32.to_nat(Bool.pick(U32, u, 80, 16)))):
  match u:
    case True{}:
      {==}
    case False{}:
      {==}

def arr.code.eq(+s: Nat, +k: Nat, +u: Bool, +hlt: K.Yes(U32.is_lt(U.U(Nt.Flat.code(s, k)), 16777216))) ->
  {U32.and(O.Right(Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)), 7n), 16777215) == U.U(Nt.Flat.code(s, k)) : U32}:
  -t2 = W.cat(24n, 8n, W.ones(24n), Word.zero(8n))
  +c = U.U(Nt.Flat.code(s, k))
  %Equal.sym(U32, O.Right(Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16)), 7n), U32.or(16777216, c),
    Ob.high.shr7(U32.or(16777216, c), Bool.pick(U32, u, 80, 16), or.bit24.fits25(c, hlt), flags.u.fits7(u))) :
    {U32.and(_, 16777215) == c : U32}
  (+w24 = Sd.Word.low(24n, 8n, H.bits(c)); -t1 = Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat.of3(w24)); %Equal.sym(U32, c, U32{W.cat.of3(w24)}, u32.lt24.cat(c, hlt)) : {U32.and(U32.or(16777216, _), 16777215) == _ : U32}; Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, t1, t2), W.cat.of3(w24), (%Equal.sym(Word(32n), t1, W.cat(24n, 8n, w24, WCon{True{}, Word.zero(7n)}), or.bit24.cat(w24)) : {Word.and(32n, _, t2) == W.cat.of3(w24) : Word(32n)}; W.mask.low(24n, 8n, w24, WCon{True{}, Word.zero(7n)}))))

# LowBit and AndDec on Nt.Flat.code(s, k)
# ---------------------------------------

def AndDec(+w: Nat, +x: Word(w)) -> Word(w):
  Word.and(w, x, Oc.Dec(w, x))

def half.eq(n: Nat) -> {Nt.Nat.half(n) == Q.half(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      %half.eq(m) : {1n+Nt.Nat.half(m) == 1n+_ : Nat}
      {==}

def flat.code.succ(+s: Nat, +p: Nat, heven: {Nat.double(Nt.Nat.half(s)) == s : Nat}) ->
  {Nt.Flat.code(s, 1n+p) == Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)) : Nat}:
  -t2 = Nat.double(Nt.Flat.size(p))
  -t1 = Nat.double(Nt.Nat.half(s))
  %Equal.sym(Nat, Nat.double(Nat.add(Nt.Flat.size(p), t1)), Nat.add(t2, Nat.double(t1)),
    Dou.double.add(Nt.Flat.size(p), t1)) : {Nat.add(t2, Nat.double(s)) == _ : Nat}
  Equal.cong(Nat, Nat, m => Nat.add(t2, Nat.double(m)), s, t1, Equal.sym(Nat, t1, s, heven))

def flat.lowbit(k: Nat, w: Nat, +s: Nat, +hkw: K.Yes(Nat.is_lt(k, w)), +hat: K.Yes(Nt.Flat.is_at(k, s))) ->
  {Oc.LowBit(w, N.from(w, Nt.Flat.code(s, k))) == N.from(w, Nt.Flat.size(k)) : Word(w)}:
  match k w:
    case 0n 0n:
      K.ff({Oc.LowBit(0n, N.from(0n, Nt.Flat.code(s, 0n))) == N.from(0n, Nt.Flat.size(0n)) : Word(0n)}, hkw)
    case 0n 1n++q:
      +t = N.from(q, s)
      %Equal.sym(Word(1n+q), N.from(1n+q, 1n+Nat.double(s)), WCon{True{}, t}, Q.from.bit(True{}, s, q)) :
        {Oc.LowBit(1n+q, _) == WCon{True{}, Word.zero(q)} : Word(1n+q)}
      %Equal.sym(Word(q), Word.adc(q, Word.zero(q), t, True{}, False{}), Word.not(q, t), Oc.neg.not(q, t)) :
        {WCon{True{}, Word.and(q, t, _)} == WCon{True{}, Word.zero(q)} : Word(1n+q)}
      W.con.eq(q, True{}, Word.and(q, t, Word.not(q, t)), Word.zero(q), Oc.and.not(q, t))
    case 1n++p 0n:
      K.ff({Oc.LowBit(0n, N.from(0n, Nt.Flat.code(s, 1n+p))) == N.from(0n, Nt.Flat.size(1n+p)) : Word(0n)}, hkw)
    case 1n++p 1n++q:
      -t2 = N.from(1n+q, Nat.double(Nt.Flat.size(p)))
      -t1 = N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))
      +he = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, K.and.l(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat))
      +hp = K.and.r(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat)
      %Equal.sym(Nat, Nt.Flat.code(s, 1n+p), Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)), flat.code.succ(s, p, he)) :
        {Oc.LowBit(1n+q, N.from(1n+q, _)) == t2 : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nt.Flat.code(Nt.Nat.half(s), p))), WCon{False{}, t1},
        Q.from.double(Nt.Flat.code(Nt.Nat.half(s), p), q)) :
        {Oc.LowBit(1n+q, _) == t2 : Word(1n+q)}
      %Equal.sym(Word(1n+q), t2, WCon{False{}, N.from(q, Nt.Flat.size(p))}, Q.from.double(Nt.Flat.size(p), q)) :
        {WCon{False{}, Oc.LowBit(q, t1)} == _ : Word(1n+q)}
      W.con.eq(q, False{}, Oc.LowBit(q, t1), N.from(q, Nt.Flat.size(p)), flat.lowbit(p, q, Nt.Nat.half(s), hkw, hp))

def flat.anddec(k: Nat, w: Nat, +s: Nat, +hkw: K.Yes(Nat.is_lt(k, w)), +hat: K.Yes(Nt.Flat.is_at(k, s))) ->
  {AndDec(w, N.from(w, Nt.Flat.code(s, k))) == N.from(w, Nat.double(s)) : Word(w)}:
  match k w:
    case 0n 0n:
      K.ff({AndDec(0n, N.from(0n, Nt.Flat.code(s, 0n))) == N.from(0n, Nat.double(s)) : Word(0n)}, hkw)
    case 0n 1n++q:
      +t = N.from(q, s)
      -t1 = Word.adc(q, t, Word.zero(q), True{}, True{})
      %Equal.sym(Word(1n+q), N.from(1n+q, 1n+Nat.double(s)), WCon{True{}, t}, Q.from.bit(True{}, s, q)) :
        {AndDec(1n+q, _) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(s)), WCon{False{}, t}, Q.from.double(s, q)) :
        {WCon{False{}, Word.and(q, t, t1)} == _ : Word(1n+q)}
      %Equal.sym(Word(q), t1, t, W.sbc.zero(q, t)) :
        {WCon{False{}, Word.and(q, t, _)} == WCon{False{}, t} : Word(1n+q)}
      W.con.eq(q, False{}, Word.and(q, t, t), t, Lo.and.same(q, t))
    case 1n++p 0n:
      K.ff({AndDec(0n, N.from(0n, Nt.Flat.code(s, 1n+p))) == N.from(0n, Nat.double(s)) : Word(0n)}, hkw)
    case 1n++p 1n++q:
      -t2 = N.from(q, Nt.Flat.code(Nt.Nat.half(s), p))
      +he = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, K.and.l(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat))
      +hp = K.and.r(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(p, Nt.Nat.half(s)), hat)
      %Equal.sym(Nat, Nt.Flat.code(s, 1n+p), Nat.double(Nt.Flat.code(Nt.Nat.half(s), p)), flat.code.succ(s, p, he)) :
        {AndDec(1n+q, N.from(1n+q, _)) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nt.Flat.code(Nt.Nat.half(s), p))), WCon{False{}, t2},
        Q.from.double(Nt.Flat.code(Nt.Nat.half(s), p), q)) :
        {AndDec(1n+q, _) == N.from(1n+q, Nat.double(s)) : Word(1n+q)}
      %he : {WCon{False{}, AndDec(q, t2)} == N.from(1n+q, Nat.double(_)) : Word(1n+q)}
      %Equal.sym(Word(1n+q), N.from(1n+q, Nat.double(Nat.double(Nt.Nat.half(s)))), WCon{False{}, N.from(q, Nat.double(Nt.Nat.half(s)))},
        Q.from.double(Nat.double(Nt.Nat.half(s)), q)) :
        {WCon{False{}, AndDec(q, t2)} == _ : Word(1n+q)}
      W.con.eq(q, False{}, AndDec(q, t2), N.from(q, Nat.double(Nt.Nat.half(s))), flat.anddec(p, q, Nt.Nat.half(s), hkw, hp))

def u32.lowbit.flat(+s: Nat, +k: Nat, +hk: K.Yes(Nat.is_le(k, 23n)), +hat: K.Yes(Nt.Flat.is_at(k, s))) ->
  {U32.and(U.U(Nt.Flat.code(s, k)), U32.sub(0, U.U(Nt.Flat.code(s, k)))) == U.U(Nt.Flat.size(k)) : U32}:
  -t1 = N.from(32n, Nt.Flat.code(s, k))
  %Equal.sym(U32, U.U(Nt.Flat.code(s, k)), U32{t1}, N.u32.from(Nt.Flat.code(s, k))) :
    {U32.and(_, U32.sub(0, _)) == U.U(Nt.Flat.size(k)) : U32}
  %Equal.sym(U32, U.U(Nt.Flat.size(k)), U32{N.from(32n, Nt.Flat.size(k))}, N.u32.from(Nt.Flat.size(k))) :
    {U32{Oc.LowBit(32n, t1)} == _ : U32}
  %flat.lowbit(k, 32n, s, K.le.lt(k, 32n, K.le.trans(1n+k, 24n, 32n, hk, {==})), hat) : {U32{Oc.LowBit(32n, t1)} == U32{_} : U32}
  {==}

# Helpers for Op.left and Op.right high-half arithmetic
# -----------------------------------------------------

def left6.double(+n: Nat) -> {O.Left(U.U(Nat.double(n)), 6n) == O.Left(U.U(n), 7n) : U32}:
  +t1 = U.U(Nat.double(n))
  %Equal.sym(U32, O.Left(t1, 6n), U32.shln(t1, 6n), Ob.left.shln(6n, t1)) : {_ == O.Left(U.U(n), 7n) : U32}
  %Equal.sym(U32, O.Left(U.U(n), 7n), U32.shln(U.U(n), 7n), Ob.left.shln(7n, U.U(n))) : {U32.shln(t1, 6n) == _ : U32}
  %Equal.sym(U32, U32.shln(U.U(n), 7n), U.U(Q.times2(7n, n)), Q.u32.shl(7n, n)) : {U32.shln(t1, 6n) == _ : U32}
  Q.u32.shl(6n, Nat.double(n))

def clear.bit6.u(u: Bool, +wk: Word(25n)) ->
  {Word.and(32n, Ob.Cat7(N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))), wk), Ob.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(25n))) ==
   Ob.Cat7(N.from(7n, 16n), wk) : Word(32n)}:
  match u:
    case True{}:
      %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(N.from(7n, 80n), wk), Ob.Cat7(WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{False{}, WNil{}}}}}}}}, W.ones(25n))),
        Ob.Cat7(Word.and(7n, N.from(7n, 80n), WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{False{}, WNil{}}}}}}}}), Word.and(25n, wk, W.ones(25n))),
        W.and.cat(7n, 25n, N.from(7n, 80n), WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{u, WCon{False{}, WNil{}}}}}}}}, wk, W.ones(25n))) :
        {_ == Ob.Cat7(N.from(7n, 16n), wk) : Word(32n)}
      Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(N.from(7n, 16n), v), Word.and(25n, wk, W.ones(25n)), wk, W.and.ones(25n, wk))
    case False{}:
      +t1 = N.from(7n, 16n)
      %Equal.sym(Word(32n), Word.and(32n, Ob.Cat7(t1, wk), Ob.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{u, WNil{}}}}}}}}, W.ones(25n))),
        Ob.Cat7(Word.and(7n, t1, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{u, WNil{}}}}}}}}), Word.and(25n, wk, W.ones(25n))),
        W.and.cat(7n, 25n, t1, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{u, WNil{}}}}}}}}, wk, W.ones(25n))) :
        {_ == Ob.Cat7(t1, wk) : Word(32n)}
      Equal.cong(Word(25n), Word(32n), v => Ob.Cat7(t1, v), Word.and(25n, wk, W.ones(25n)), wk, W.and.ones(25n, wk))

def or24.wk(+n: Nat, +h24: K.Yes(N.fits(24n, n))) ->
  {N.from(25n, U32.to_nat(U32.or(16777216, U.U(n)))) == W.cat(24n, 1n, N.from(24n, n), WCon{True{}, WNil{}}) : Word(25n)}:
  +t3 = N.from(24n, n)
  -t1 = W.cat(24n, 8n, t3, Word.zero(8n))
  -t2 = Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), t1)
  +e1 : {N.from(32n, n) == t1 : Word(32n)} =
    %N.pad(n, 24n, 8n, h24) : {_ == t1 : Word(32n)}
    W.pad.cat(24n, 8n, t3)
  +w25 = W.cat(24n, 1n, t3, WCon{True{}, WNil{}})
  +eor : {U32.or(16777216, U.U(n)) == U32{Ob.Pad25(w25)} : U32} =
    (%Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.or(16777216, _) == U32{Ob.Pad25(w25)} : U32};
     %Equal.sym(Word(32n), N.from(32n, n), t1, e1) :
       {U32.or(16777216, U32{_}) == U32{Ob.Pad25(w25)} : U32};
     (%Stests.cat24.to.pad25(t3) : {U32{t2} == U32{_} : U32}; %or.bit24.cat(t3) : {U32{t2} == U32{_} : U32}; {==}))
  %Equal.sym(U32, U32.or(16777216, U.U(n)), U32{Ob.Pad25(w25)}, eor) : {N.from(25n, U32.to_nat(_)) == w25 : Word(25n)}
  %W.pad.cat(25n, 7n, w25) : {N.from(25n, N.to(32n, _)) == w25 : Word(25n)}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(25n, 7n, w25)), N.to(25n, w25), N.to.pad(25n, 7n, w25)) : {N.from(25n, _) == w25 : Word(25n)}
  Q.inc.to(25n, w25)

def flat.size.fits(k: Nat, w: Nat, h: K.Yes(Nat.is_lt(k, w))) -> K.Yes(N.fits(w, Nt.Flat.size(k))):
  match k w:
    case 0n 0n:
      K.ff(K.Yes(N.fits(0n, 1n)), h)
    case 0n 1n++q:
      N.fits.more(1n, q, 1n, {==})
    case 1n++p 0n:
      K.ff(K.Yes(N.fits(0n, Nat.double(Nt.Flat.size(p)))), h)
    case 1n++p 1n++q:
      Q.fits.double(Nt.Flat.size(p), q, flat.size.fits(p, q, h))

def flat.size.fits24(+k: Nat, h: K.Yes(Nat.is_le(k, 23n))) -> K.Yes(N.fits(24n, Nt.Flat.size(k))):
  flat.size.fits(k, 24n, K.le.lt(k, 24n, h))

def from25.of24(+m: Nat, +h24: K.Yes(N.fits(24n, m))) ->
  {N.from(25n, m) == W.cat(24n, 1n, N.from(24n, m), WCon{False{}, WNil{}}) : Word(25n)}:
  %N.pad(m, 24n, 1n, h24) : {_ == W.cat(24n, 1n, N.from(24n, m), WCon{False{}, WNil{}}) : Word(25n)}
  W.pad.cat(24n, 1n, N.from(24n, m))

def le.ge(a: Nat, b: Nat, h: K.Yes(Nat.is_le(b, a))) -> K.Yes(Cmp.is_ge(Nat.cmp(a, b))):
  match a b:
    case _ 0n:
      {==}
    case 0n 1n++_:
      K.ff(K.Yes(False{}), h)
    case 1n++p 1n++q:
      le.ge(p, q, h)

def out24.noborrow(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(24n, a)), +hb: K.Yes(N.fits(24n, b)), hle: K.Yes(Nat.is_le(b, a))) ->
  K.Yes(W.out(24n, N.from(24n, a), N.from(24n, b), True{}, True{})):
  +t2 = N.from(24n, b)
  +t1 = N.from(24n, a)
  %Equal.sym(Bool, W.out(24n, t1, t2, True{}, True{}), W.over(Word.cmp(24n, t1, t2), True{}),
    W.out.cmp(24n, t1, t2, True{})) : K.Yes(_)
  %Equal.sym(Bool, W.over(Word.cmp(24n, t1, t2), True{}), Cmp.is_ge(Word.cmp(24n, t1, t2)),
    H.over.ge(Word.cmp(24n, t1, t2))) : K.Yes(_)
  %Equal.sym(Cmp, Word.cmp(24n, t1, t2), Nat.cmp(a, b), Q.cmp(24n, a, b, ha, hb)) : K.Yes(Cmp.is_ge(_))
  le.ge(a, b, hle)

def out24.nocarry(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(24n, a)), +hb: K.Yes(N.fits(24n, b)), +hab: K.Yes(N.fits(24n, Nat.add(a, b)))) ->
  K.No(W.out(24n, N.from(24n, a), N.from(24n, b), False{}, False{})):
  +t3 = N.from(24n, b)
  -t2 = W.out(24n, Word.add(24n, N.from(24n, a), t3), t3, True{}, True{})
  +t1 = W.out(24n, N.from(24n, a), t3, False{}, False{})
  +hback : {t2 == Bool.not(t1) : Bool} =
    U.back(24n, N.from(24n, a), t3, False{})
  +hsum : K.Yes(t2) =
    (%Equal.sym(Word(24n), Word.add(24n, N.from(24n, a), t3), N.from(24n, Nat.add(a, b)), N.add(a, b, 24n)) :
       K.Yes(W.out(24n, _, t3, True{}, True{}));
     out24.noborrow(Nat.add(a, b), b, hab, hb, (%K.add.comm(b, a) : K.Yes(Nat.is_le(b, _)); K.le.add(b, a))))
  +hnot : K.Yes(Bool.not(t1)) =
    %hback : {_ == True{} : Bool}
    hsum
  K.not.t(t1, hnot)

def left.code.eq(+s: Nat, +k: Nat) -> {Nat.add(Nt.Flat.code(s, k), Nt.Flat.size(k)) == Nt.Flat.code(s, 1n+k) : Nat}:
  -t2 = Nat.add(Nt.Flat.size(k), Nt.Flat.size(k))
  -t1 = Nat.add(Nat.add(Nt.Flat.size(k), Nat.double(s)), Nt.Flat.size(k))
  %Equal.sym(Nat, Nat.double(Nt.Flat.size(k)), t2, Q.twice(Nt.Flat.size(k))) :
    {t1 == Nat.add(_, Nat.double(s)) : Nat}
  %Equal.sym(Nat, Nat.add(t2, Nat.double(s)), Nat.add(Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), Nat.double(s))),
        K.add.assoc(Nt.Flat.size(k), Nt.Flat.size(k), Nat.double(s))) : {t1 == _ : Nat}
  %K.add.comm(Nat.double(s), Nt.Flat.size(k)) : {t1 == Nat.add(Nt.Flat.size(k), _) : Nat}
  K.add.assoc(Nt.Flat.size(k), Nat.double(s), Nt.Flat.size(k))

def right.code.eq(+s: Nat, +k: Nat) -> {Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)) == Nt.Flat.code(Nat.add(Nt.Flat.size(k), s), k) : Nat}:
  +sz = Nt.Flat.size(k)
  %Equal.sym(Nat, Nat.double(Nat.add(sz, s)), Te.add.of4(sz, s), Dou.double.add(sz, s)) :
    {Nat.add(Te.add.of4(sz, s), sz) == Nat.add(sz, _) : Nat}
  K.add.comm(Te.add.of4(sz, s), sz)

def left7.from25(+m: Nat, +h25: K.Yes(N.fits(25n, m))) ->
  {O.Left(U.U(m), 7n) == U32{Ob.Cat7(Word.zero(7n), N.from(25n, m))} : U32}:
  +h32 = N.fits.more(25n, 7n, m, h25)
  +e : {U32.to_nat(U.U(m)) == m : Nat} = U321.to.from(m, h32)
  %Equal.sym(U32, U.U(m), U32{Ob.Pad25(N.from(25n, m))},
    (%e : {U.U(m) == U32{Ob.Pad25(N.from(25n, _))} : U32};
     Ob.u32.pad25(U.U(m), (%Equal.sym(Nat, U32.to_nat(U.U(m)), m, e) : K.Yes(N.fits(25n, _)); h25)))) :
    {O.Left(_, 7n) == U32{Ob.Cat7(Word.zero(7n), N.from(25n, m))} : U32}
  Ob.left7.pad25(N.from(25n, m))
# 6. Op.left
# ----------

# 7. Op.right
# -----------

# 8. Op.from
# ----------


# 10. Op.arr
# ----------

def map.some(-A: Data, -B: Data, f: A -> B, m: Maybe<&2, A>, +b: B, e: {Maybe.map(&2, A, B, f, m) == Some{b} : Maybe<&2, B>}) ->
  Sigma<&2, &2, A, a => K.P2({m == Some{a} : Maybe<&2, A>}, {f(a) == b : B})>:
  match m:
    case None{}:
      K.none.some(B, Sigma<&2, &2, A, a => K.P2({m == Some{a} : Maybe<&2, A>}, {f(a) == b : B})>, b, e)
    case Some{+a}:
      (a, ({==}, K.some.inj(B, f(a), b, e)))

def flat.log.eq(j: Nat, +m: Nat, +k: Nat, e: {Nt.Flat.log(j, m) == Some{k} : Maybe<&2, Nat>}) -> {m == Nt.Flat.size(k) : Nat}:
  match j:
    case 0n:
      K.none.some(Nat, {m == Nt.Flat.size(k) : Nat}, k, e)
    case 1n++p:
      +t1 = Nt.Flat.log(p, Nt.Nat.half(m))
      {\{True: _ => eone2 => eeven2 => e2 => (%K.some.inj(Nat, 0n, k, e2) : {m == Nt.Flat.size(_) : Nat}; K.eq.nat(m, 1n, eone2)); \{False: \{True: eone2 => eeven2 => e2 => {\{Tuple: +j2 => \{Tuple: ej => ek => (%ek : {m == Nt.Flat.size(_) : Nat}; (%K.eq.nat(Nat.double(Nt.Nat.half(m)), m, eeven2) : {_ == Nat.double(Nt.Flat.size(j2)) : Nat}; %flat.log.eq(p, Nt.Nat.half(m), j2, ej) : {Nat.double(Nt.Nat.half(m)) == Nat.double(_) : Nat}; {==})); \{}}; \{}} : @s2: Sigma<&2, &2, Nat, j3 => K.P2({t1 == Some{j3} : Maybe<&2, Nat>}, {1n+j3 == k : Nat})> -> {m == Nt.Flat.size(k) : Nat}}(map.some(Nat, Nat, x => 1n+x, t1, k, e2)); \{False: eone2 => eeven2 => e2 => K.none.some(Nat, {m == Nt.Flat.size(k) : Nat}, k, e2); \{}}}; \{}}} : @one2: Bool -> @even2: Bool -> @eone2: {Nat.is_eq(m, 1n) == one2 : Bool} -> @eeven2: {Nat.is_eq(Nat.double(Nt.Nat.half(m)), m) == even2 : Bool} -> @e2: {Nt.Flat.log.if(one2, even2, t1) == Some{k} : Maybe<&2, Nat>} -> {m == Nt.Flat.size(k) : Nat}}(Nat.is_eq(m, 1n), Nat.is_eq(Nat.double(Nt.Nat.half(m)), m), {==}, {==}, e)

def o.arr(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Flat.whole(a, m) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  {\{Tuple: +k2 => \{Tuple: elog => +er => (+ef1 : {Nt.Wd.fit(Nt.Wd.arr{a, 0n, k2, True{}}) == Some{Nt.Wd.arr{a, 0n, k2, True{}}} : Maybe<&2, Nt.Wd>} = (%Equal.sym(Nt.Wd, Nt.Wd.arr{a, 0n, k2, True{}}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef); +ris0 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, 0n, k2, True{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(0n, k2))), 80)) = ((ef1, Unit{}), ({==}, {==})); +hlt = arr.fits.lt(Re.Nums{ps, ls}, a, 0n, k2, True{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(0n, k2))), 80), ris0); +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx); +eyl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry); +em : {m == Nt.Flat.code(0n, k2) : Nat} = Equal.trans(Nat, m, Nt.Flat.size(k2), Nt.Flat.code(0n, k2), flat.log.eq(24n, m, k2, elog), Equal.sym(Nat, Nat.add(Nt.Flat.size(k2), 0n), Nt.Flat.size(k2), K.add.zero(Nt.Flat.size(k2)))); +c = U.U(Nt.Flat.code(0n, k2)); +rhi = Wo.High(U32.or(16777216, c), 80); +erh : {U32.add(O.Left(U32.or(U.U(m), 16777216), 7n), 80) == rhi : U32} = (%Equal.sym(Nat, m, Nt.Flat.code(0n, k2), em) : {U32.add(O.Left(U32.or(U.U(_), 16777216), 7n), 80) == rhi : U32}; %Equal.sym(U32, U32.or(c, 16777216), U32.or(16777216, c), {\{U32: +wa => \{U32: +wb => Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, wa, wb), Word.or(32n, wb, wa), Lo.or.comm(32n, wa, wb)); \{}}; \{}} : @a2: U32 -> @b2: U32 -> {U32.or(a2, b2) == U32.or(b2, a2) : U32}}(c, 16777216)) : {U32.add(O.Left(_, 7n), 80) == rhi : U32}; Ob.high.add_flags(U32.or(16777216, c), 80, or.bit24.fits25(c, hlt), {==})); +ris : Re.Is(Re.Nums{ps, ls}, r, Cd.Low8(a), rhi) = (%er : Re.Is(Re.Nums{ps, ls}, _, Cd.Low8(a), rhi); ris0); turn : Ob.OpTurn(Ma.Op.arr{}, xl, xh, yl, yh, Cd.Low8(a), rhi) = (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.arr{}, _, xh, yl, yh, Cd.Low8(a), rhi); %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.arr{}, Cd.Low8(a), xh, _, yh, Cd.Low8(a), rhi); %erh : Ob.OpTurn(Ma.Op.arr{}, Cd.Low8(a), xh, U.U(m), yh, Cd.Low8(a), _); Ob.plain.turn(Ma.Op.arr{}, Cd.Low8(a), xh, U.U(m), yh, Cd.Low8(a), U32.add(O.Left(U32.or(U.U(m), 16777216), 7n), 80), ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, {==})))); (Ob.Src.x{}, (Ob.Src.y{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris)), turn)))))); \{}}; \{}} : @sp2: Sigma<&2, &2, Nat, k3 => K.P2({Nt.Flat.log(24n, m) == Some{k3} : Maybe<&2, Nat>}, {Nt.Wd.arr{a, 0n, k3, True{}} == r : Nt.Wd})> -> Ob.CalcOk(Cd.Op.calc(Nt.Op.arr{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r)}(map.some(Nat, Nt.Wd, k => Nt.Wd.arr{a, 0n, k, True{}}, Nt.Flat.log(24n, m), r, ec))

def o.count(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, xl, xh)) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.count{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Number.wd(Nt.Number.u32{U.U(Nt.Flat.size(k))})):
  +hk = arr.fits.k(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +hat = arr.fits.at(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +hlt = arr.fits.lt(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, xl, xh, irx)
  +c = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16))
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c : U32} = arr.code.eq(s, k, u, hlt)
  +elb : {U32.and(c, U32.sub(0, c)) == U.U(Nt.Flat.size(k)) : U32} = u32.lowbit.flat(s, k, hk, hat)
  +rl = U.U(Nt.Flat.size(k))
  +rh = Wo.High(Wo.Kind.u32(), 16)
  +erl : {U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))) == rl : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c, ec) : {U32.and(_, U32.sub(0, _)) == rl : U32}; elb)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Number.wd(Nt.Number.u32{rl}), rl, rh) =
    (%Equal.sym(Nt.Wd, Nt.Number.wd(Nt.Number.u32{rl}), Nt.Wd.u32{H.bits(rl)}, {\{U32: _ => {==}; \{}} : @u2: U32 -> {Nt.Number.wd(Nt.Number.u32{u2}) == Nt.Wd.u32{H.bits(u2)} : Nt.Wd}}(rl)) : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
     (({==}, Unit{}), (Equal.sym(U32, U32{H.bits(rl)}, rl, H.bits.eta(rl)), {==})))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.count{}, xl, xh, al, ah, rl, rh) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.count{}, xl, _, al, ah, rl, rh);
       %erl : Ob.OpTurn(Ma.Op.count{}, xl, xhi, al, ah, _, rh);
       Ob.plain.turn(Ma.Op.count{}, xl, xhi, al, ah,
         U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), rh,
         ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(xhi, 7n), 16777215), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.any{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 8. Op.from
# ----------

def o.from(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{s}) == Some{Nt.Wd.num{s}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.from{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{s}):
  +hk = arr.fits.k(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +hat = arr.fits.at(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +hlt = arr.fits.lt(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +hfit = arr.fits.n(Re.Nums{ps, ls}, a, s, k, u, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, u}, xl, xh, irx)
  +c = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c), Bool.pick(U32, u, 80, 16))
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c : U32} = arr.code.eq(s, k, u, hlt)
  +e2s : {U32.and(c, U32.sub(c, 1)) == U.U(Nat.double(s)) : U32} = {(+w = N.from(32n, Nt.Flat.code(s, k)); %Equal.sym(U32, U.U(Nt.Flat.code(s, k)), U32{w}, N.u32.from(Nt.Flat.code(s, k))) : {U32.and(_, U32.sub(_, 1)) == U.U(Nat.double(s)) : U32}; %Equal.sym(Word(32n), Word.sub(32n, w, N.from(32n, 1n)), Oc.Dec(32n, w), Zbits.sub.one(31n, w)) : {U32{Word.and(32n, w, _)} == U.U(Nat.double(s)) : U32}; %Equal.sym(U32, U.U(Nat.double(s)), U32{N.from(32n, Nat.double(s))}, N.u32.from(Nat.double(s))) : {U32{AndDec(32n, w)} == _ : U32}; Equal.cong(Word(32n), U32, v => U32{v}, AndDec(32n, w), N.from(32n, Nat.double(s)), flat.anddec(k, 32n, s, K.le.lt(k, 32n, K.le.trans(1n+k, 24n, 32n, hk, {==})), hat))) : {U32.and(U.U(Nt.Flat.code(s, k)), U32.sub(U.U(Nt.Flat.code(s, k)), 1)) == U.U(Nat.double(s)) : U32}}
  +h2s : K.Yes(N.fits(32n, Nat.double(s))) =
    N.fits.le(32n, Nat.double(s), Nt.Flat.code(s, k), (%K.add.comm(Nat.double(s), Nt.Flat.size(k)) : K.Yes(Nat.is_le(Nat.double(s), _)); K.le.add(Nat.double(s), Nt.Flat.size(k))), hfit)
  +erl : {O.Right(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(U32.and(O.Right(xhi, 7n), 16777215), 1)), 1n) == U.U(s) : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c, ec) : {O.Right(U32.and(_, U32.sub(_, 1)), 1n) == U.U(s) : U32};
     %Equal.sym(U32, U32.and(c, U32.sub(c, 1)), U.U(Nat.double(s)), e2s) : {O.Right(_, 1n) == U.U(s) : U32};
     %Equal.sym(U32, O.Right(U.U(Nat.double(s)), 1n), U32.shr(U.U(Nat.double(s))), Ob.right.shrn(1n, U.U(Nat.double(s)))) : {_ == U.U(s) : U32};
     Equal.trans(U32, U32.shr(U.U(Nat.double(s))), U.U(Q.half(Nat.double(s))), U.U(s),
       U321.shr.half(Nat.double(s), h2s), Equal.cong(Nat, U32, m => U.U(m), Q.half(Nat.double(s)), s, Q.bit.half(False{}, s))))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{s}, U.U(s), 0) = ((ef, Unit{}), ({==}, {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.from{}, xl, xh, al, ah, U.U(s), 0) =
    +al => +ah =>
      (%Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.from{}, xl, _, al, ah, U.U(s), 0);
       %erl : Ob.OpTurn(Ma.Op.from{}, xl, xhi, al, ah, _, 0);
       Ob.plain.turn(Ma.Op.from{}, xl, xhi, al, ah,
         O.Right(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(U32.and(O.Right(xhi, 7n), 16777215), 1)), 1n), 0,
         ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(xhi, 7n), 16777215), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.any{}, (U.U(s), (0, (({==}, ({==}, ris)), turn)))))

# 7. Op.right
# -----------

def o.right(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}) == Some{Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.right{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, Nat.add(Nt.Flat.size(k), s), k, False{}}):
  +hk1 = arr.fits.k(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hat1 = arr.fits.at(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hlt1 = arr.fits.lt(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hfit1 = arr.fits.n(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +s2 = Nat.add(Nt.Flat.size(k), s)
  +ris0 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s2, k, False{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16)) =
    ((ef, Unit{}), ({==}, {==}))
  +hk0 = arr.fits.k(Re.Nums{ps, ls}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +hlt0 = arr.fits.lt(Re.Nums{ps, ls}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +hfit0 = arr.fits.n(Re.Nums{ps, ls}, a, s2, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s2, k))), 16), ris0)
  +h24_1 = u32.lt24.fits(Nt.Flat.code(s, 1n+k), hfit1, hlt1)
  +h24_0 = u32.lt24.fits(Nt.Flat.code(s2, k), hfit0, hlt0)
  +hsz24 = flat.size.fits24(k, hk0)
  +hsz25 = N.fits.more(24n, 1n, Nt.Flat.size(k), hsz24)
  +c1 = U.U(Nt.Flat.code(s, 1n+k))
  +c0 = U.U(Nt.Flat.code(s2, k))
  +xhi = Wo.High(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16))
  +rhi = Wo.High(U32.or(16777216, c0), 16)
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c1 : U32} = arr.code.eq(s, 1n+k, u, hlt1)
  +elb : {U32.and(c1, U32.sub(0, c1)) == U.U(Nt.Flat.size(1n+k)) : U32} = u32.lowbit.flat(s, 1n+k, hk1, hat1)
  +wf = N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16)))
  +wk1 = W.cat(24n, 1n, N.from(24n, Nt.Flat.code(s, 1n+k)), WCon{True{}, WNil{}})
  +wk0 = W.cat(24n, 1n, N.from(24n, Nt.Flat.code(s2, k)), WCon{True{}, WNil{}})
  +wdiff = N.from(25n, Nt.Flat.size(k))
  +exhi : {xhi == U32{Ob.Cat7(wf, wk1)} : U32} =
    Equal.trans(U32, xhi, U32{Ob.Cat7(wf, N.from(25n, U32.to_nat(U32.or(16777216, c1))))}, U32{Ob.Cat7(wf, wk1)},
      Ob.high.eq(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16), or.bit24.fits25(c1, hlt1), flags.u.fits7(u)),
      Equal.cong(Word(25n), U32, v => U32{Ob.Cat7(wf, v)}, N.from(25n, U32.to_nat(U32.or(16777216, c1))), wk1, or24.wk(Nt.Flat.code(s, 1n+k), h24_1)))
  +erhi : {rhi == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32} =
    Equal.trans(U32, rhi, U32{Ob.Cat7(N.from(7n, 16n), N.from(25n, U32.to_nat(U32.or(16777216, c0))))}, U32{Ob.Cat7(N.from(7n, 16n), wk0)},
      Ob.high.eq(U32.or(16777216, c0), 16, or.bit24.fits25(c0, hlt0), {==}),
      Equal.cong(Word(25n), U32, v => U32{Ob.Cat7(N.from(7n, 16n), v)}, N.from(25n, U32.to_nat(U32.or(16777216, c0))), wk0, or24.wk(Nt.Flat.code(s2, k), h24_0)))
  +hsum24 : K.Yes(N.fits(24n, Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)))) =
    (%Equal.sym(Nat, Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)), Nt.Flat.code(s2, k), right.code.eq(s, k)) : K.Yes(N.fits(24n, _)); h24_0)
  +eadd25 : {Word.add(25n, wk1, wdiff) == wk0 : Word(25n)} =
    (%Equal.sym(Word(25n), wdiff, W.cat(24n, 1n, N.from(24n, Nt.Flat.size(k)), WCon{False{}, WNil{}}), from25.of24(Nt.Flat.size(k), hsz24)) :
       {Word.add(25n, wk1, _) == wk0 : Word(25n)};
     %Equal.sym(Word(25n), Word.adc(25n, wk1, W.cat(24n, 1n, N.from(24n, Nt.Flat.size(k)), WCon{False{}, WNil{}}), False{}, False{}),
       W.cat(24n, 1n, Word.add(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))),
         Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, W.out(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), False{}, False{}))),
       W.adc.cat(24n, 1n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, False{})) :
       {_ == wk0 : Word(25n)};
     %Equal.sym(Bool, W.out(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), False{}, False{}), False{},
       out24.nocarry(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), h24_1, hsz24, hsum24)) :
       {W.cat(24n, 1n, Word.add(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))), Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, False{}, _)) == wk0 : Word(25n)};
     Equal.cong(Word(24n), Word(25n), v => W.cat(24n, 1n, v, WCon{True{}, WNil{}}),
       Word.add(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))), N.from(24n, Nt.Flat.code(s2, k)),
       Equal.trans(Word(24n), Word.add(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))),
         N.from(24n, Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k))), N.from(24n, Nt.Flat.code(s2, k)),
         N.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), 24n),
         Equal.cong(Nat, Word(24n), m => N.from(24n, m), Nat.add(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k)), Nt.Flat.code(s2, k), right.code.eq(s, k)))))
  +erh : {U32.and(U32.add(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231) == rhi : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c1, ec) : {U32.and(U32.add(xhi, O.Left(U32.and(_, U32.sub(0, _)), 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, U32.and(c1, U32.sub(0, c1)), U.U(Nat.double(Nt.Flat.size(k))), elb) : {U32.and(U32.add(xhi, O.Left(_, 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nat.double(Nt.Flat.size(k))), 6n), O.Left(U.U(Nt.Flat.size(k)), 7n), left6.double(Nt.Flat.size(k))) : {U32.and(U32.add(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nt.Flat.size(k)), 7n), U32{Ob.Cat7(Word.zero(7n), wdiff)}, left7.from25(Nt.Flat.size(k), hsz25)) : {U32.and(U32.add(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, xhi, U32{Ob.Cat7(wf, wk1)}, exhi) : {U32.and(U32.add(_, U32{Ob.Cat7(Word.zero(7n), wdiff)}), 4294967231) == rhi : U32};
     %Equal.sym(U32, rhi, U32{Ob.Cat7(N.from(7n, 16n), wk0)}, erhi) :
       {U32.and(U32{Word.add(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff))}, 4294967231) == _ : U32};
     %Equal.sym(Word(32n), Word.add(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff)), Ob.Cat7(wf, Word.add(25n, wk1, wdiff)), (%Equal.sym(Word(32n), Word.adc(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff), False{}, False{}), Ob.Cat7(Word.adc(7n, wf, Word.zero(7n), False{}, False{}), Word.adc(25n, wk1, wdiff, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))), W.adc.cat(7n, 25n, wf, Word.zero(7n), wk1, wdiff, False{}, False{})) : {_ == Ob.Cat7(wf, Word.add(25n, wk1, wdiff)) : Word(32n)}; %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), False{}, False{}), wf, W.adc.zero(7n, wf)) : {Ob.Cat7(_, Word.adc(25n, wk1, wdiff, False{}, W.out(7n, wf, Word.zero(7n), False{}, False{}))) == Ob.Cat7(wf, Word.add(25n, wk1, wdiff)) : Word(32n)}; %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), False{}, False{}), False{}, W.out.zero(7n, wf)) : {Ob.Cat7(wf, Word.adc(25n, wk1, wdiff, False{}, _)) == Ob.Cat7(wf, Word.add(25n, wk1, wdiff)) : Word(32n)}; {==})) :
       {U32.and(U32{_}, 4294967231) == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32};
     %Equal.sym(Word(25n), Word.add(25n, wk1, wdiff), wk0, eadd25) : {U32.and(U32{Ob.Cat7(wf, _)}, 4294967231) == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32};
     Equal.cong(Word(32n), U32, v => U32{v},
       Word.and(32n, Ob.Cat7(wf, wk0), Ob.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(25n))),
       Ob.Cat7(N.from(7n, 16n), wk0), clear.bit6.u(u, wk0)))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.right{}, xl, xh, al, ah, Cd.Low8(a), rhi) =
    +al => +ah =>
      (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.right{}, _, xh, al, ah, Cd.Low8(a), rhi);
       %Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.right{}, Cd.Low8(a), _, al, ah, Cd.Low8(a), rhi);
       %erh : Ob.OpTurn(Ma.Op.right{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a), _);
       Ob.plain.turn(Ma.Op.right{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a),
         U32.and(U32.add(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231),
         ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(xhi, 7n), 16777215), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.any{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris0)), turn)))))

# 6. Op.left
# ----------

def o.left(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +s: Nat, +k: Nat, +u: Bool,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.left{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.arr{a, s, k, False{}}):
  +hk1 = arr.fits.k(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hat1 = arr.fits.at(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hlt1 = arr.fits.lt(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +hfit1 = arr.fits.n(Re.Nums{ps, ls}, a, s, 1n+k, u, xl, xh, irx)
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, 1n+k, u}, xl, xh, irx)
  +ris0 : Re.Is(Re.Nums{ps, ls}, Nt.Wd.arr{a, s, k, False{}}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16)) =
    ((ef, Unit{}), ({==}, {==}))
  +hk0 = arr.fits.k(Re.Nums{ps, ls}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +hlt0 = arr.fits.lt(Re.Nums{ps, ls}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +hfit0 = arr.fits.n(Re.Nums{ps, ls}, a, s, k, False{}, Cd.Low8(a), Wo.High(U32.or(16777216, U.U(Nt.Flat.code(s, k))), 16), ris0)
  +h24_1 = u32.lt24.fits(Nt.Flat.code(s, 1n+k), hfit1, hlt1)
  +h24_0 = u32.lt24.fits(Nt.Flat.code(s, k), hfit0, hlt0)
  +hsz24 = flat.size.fits24(k, hk0)
  +hsz25 = N.fits.more(24n, 1n, Nt.Flat.size(k), hsz24)
  +c1 = U.U(Nt.Flat.code(s, 1n+k))
  +c0 = U.U(Nt.Flat.code(s, k))
  +xhi = Wo.High(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16))
  +rhi = Wo.High(U32.or(16777216, c0), 16)
  +ec : {U32.and(O.Right(xhi, 7n), 16777215) == c1 : U32} = arr.code.eq(s, 1n+k, u, hlt1)
  +elb : {U32.and(c1, U32.sub(0, c1)) == U.U(Nt.Flat.size(1n+k)) : U32} = u32.lowbit.flat(s, 1n+k, hk1, hat1)
  +wf = N.from(7n, U32.to_nat(Bool.pick(U32, u, 80, 16)))
  +wk1 = W.cat(24n, 1n, N.from(24n, Nt.Flat.code(s, 1n+k)), WCon{True{}, WNil{}})
  +wk0 = W.cat(24n, 1n, N.from(24n, Nt.Flat.code(s, k)), WCon{True{}, WNil{}})
  +wdiff = N.from(25n, Nt.Flat.size(k))
  +exhi : {xhi == U32{Ob.Cat7(wf, wk1)} : U32} =
    Equal.trans(U32, xhi, U32{Ob.Cat7(wf, N.from(25n, U32.to_nat(U32.or(16777216, c1))))}, U32{Ob.Cat7(wf, wk1)},
      Ob.high.eq(U32.or(16777216, c1), Bool.pick(U32, u, 80, 16), or.bit24.fits25(c1, hlt1), flags.u.fits7(u)),
      Equal.cong(Word(25n), U32, v => U32{Ob.Cat7(wf, v)}, N.from(25n, U32.to_nat(U32.or(16777216, c1))), wk1, or24.wk(Nt.Flat.code(s, 1n+k), h24_1)))
  +erhi : {rhi == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32} =
    Equal.trans(U32, rhi, U32{Ob.Cat7(N.from(7n, 16n), N.from(25n, U32.to_nat(U32.or(16777216, c0))))}, U32{Ob.Cat7(N.from(7n, 16n), wk0)},
      Ob.high.eq(U32.or(16777216, c0), 16, or.bit24.fits25(c0, hlt0), {==}),
      Equal.cong(Word(25n), U32, v => U32{Ob.Cat7(N.from(7n, 16n), v)}, N.from(25n, U32.to_nat(U32.or(16777216, c0))), wk0, or24.wk(Nt.Flat.code(s, k), h24_0)))
  +hle : K.Yes(Nat.is_le(Nt.Flat.size(k), Nt.Flat.code(s, 1n+k))) =
    (%left.code.eq(s, k) : K.Yes(Nat.is_le(Nt.Flat.size(k), _));
     %K.add.comm(Nt.Flat.size(k), Nt.Flat.code(s, k)) : K.Yes(Nat.is_le(Nt.Flat.size(k), _));
     K.le.add(Nt.Flat.size(k), Nt.Flat.code(s, k)))
  +esub25 : {Word.sub(25n, wk1, wdiff) == wk0 : Word(25n)} =
    (%Equal.sym(Word(25n), wdiff, W.cat(24n, 1n, N.from(24n, Nt.Flat.size(k)), WCon{False{}, WNil{}}), from25.of24(Nt.Flat.size(k), hsz24)) :
       {Word.sub(25n, wk1, _) == wk0 : Word(25n)};
     %Equal.sym(Word(25n), Word.adc(25n, wk1, W.cat(24n, 1n, N.from(24n, Nt.Flat.size(k)), WCon{False{}, WNil{}}), True{}, True{}),
       W.cat(24n, 1n, Word.sub(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))),
         Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, W.out(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), True{}, True{}))),
       W.adc.cat(24n, 1n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, True{})) :
       {_ == wk0 : Word(25n)};
     %Equal.sym(Bool, W.out(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k)), True{}, True{}), True{},
       out24.noborrow(Nt.Flat.code(s, 1n+k), Nt.Flat.size(k), h24_1, hsz24, hle)) :
       {W.cat(24n, 1n, Word.sub(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))), Word.adc(1n, WCon{True{}, WNil{}}, WCon{False{}, WNil{}}, True{}, _)) == wk0 : Word(25n)};
     Equal.cong(Word(24n), Word(25n), v => W.cat(24n, 1n, v, WCon{True{}, WNil{}}),
       Word.sub(24n, N.from(24n, Nt.Flat.code(s, 1n+k)), N.from(24n, Nt.Flat.size(k))), N.from(24n, Nt.Flat.code(s, k)),
       (%left.code.eq(s, k) : {Word.sub(24n, N.from(24n, _), N.from(24n, Nt.Flat.size(k))) == N.from(24n, Nt.Flat.code(s, k)) : Word(24n)};
        N.sub(Nt.Flat.code(s, k), Nt.Flat.size(k), 24n))))
  +erh : {U32.and(U32.sub(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231) == rhi : U32} =
    (%Equal.sym(U32, U32.and(O.Right(xhi, 7n), 16777215), c1, ec) : {U32.and(U32.sub(xhi, O.Left(U32.and(_, U32.sub(0, _)), 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, U32.and(c1, U32.sub(0, c1)), U.U(Nat.double(Nt.Flat.size(k))), elb) : {U32.and(U32.sub(xhi, O.Left(_, 6n)), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nat.double(Nt.Flat.size(k))), 6n), O.Left(U.U(Nt.Flat.size(k)), 7n), left6.double(Nt.Flat.size(k))) : {U32.and(U32.sub(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, O.Left(U.U(Nt.Flat.size(k)), 7n), U32{Ob.Cat7(Word.zero(7n), wdiff)}, left7.from25(Nt.Flat.size(k), hsz25)) : {U32.and(U32.sub(xhi, _), 4294967231) == rhi : U32};
     %Equal.sym(U32, xhi, U32{Ob.Cat7(wf, wk1)}, exhi) : {U32.and(U32.sub(_, U32{Ob.Cat7(Word.zero(7n), wdiff)}), 4294967231) == rhi : U32};
     %Equal.sym(U32, rhi, U32{Ob.Cat7(N.from(7n, 16n), wk0)}, erhi) :
       {U32.and(U32{Word.sub(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff))}, 4294967231) == _ : U32};
     %Equal.sym(Word(32n), Word.sub(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff)), Ob.Cat7(wf, Word.sub(25n, wk1, wdiff)), (%Equal.sym(Word(32n), Word.adc(32n, Ob.Cat7(wf, wk1), Ob.Cat7(Word.zero(7n), wdiff), True{}, True{}), Ob.Cat7(Word.adc(7n, wf, Word.zero(7n), True{}, True{}), Word.adc(25n, wk1, wdiff, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))), W.adc.cat(7n, 25n, wf, Word.zero(7n), wk1, wdiff, True{}, True{})) : {_ == Ob.Cat7(wf, Word.sub(25n, wk1, wdiff)) : Word(32n)}; %Equal.sym(Word(7n), Word.adc(7n, wf, Word.zero(7n), True{}, True{}), wf, W.sbc.zero(7n, wf)) : {Ob.Cat7(_, Word.adc(25n, wk1, wdiff, True{}, W.out(7n, wf, Word.zero(7n), True{}, True{}))) == Ob.Cat7(wf, Word.sub(25n, wk1, wdiff)) : Word(32n)}; %Equal.sym(Bool, W.out(7n, wf, Word.zero(7n), True{}, True{}), True{}, W.bout.zero(7n, wf)) : {Ob.Cat7(wf, Word.adc(25n, wk1, wdiff, True{}, _)) == Ob.Cat7(wf, Word.sub(25n, wk1, wdiff)) : Word(32n)}; {==})) :
       {U32.and(U32{_}, 4294967231) == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32};
     %Equal.sym(Word(25n), Word.sub(25n, wk1, wdiff), wk0, esub25) : {U32.and(U32{Ob.Cat7(wf, _)}, 4294967231) == U32{Ob.Cat7(N.from(7n, 16n), wk0)} : U32};
     Equal.cong(Word(32n), U32, v => U32{v},
       Word.and(32n, Ob.Cat7(wf, wk0), Ob.Cat7(WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}, W.ones(25n))),
       Ob.Cat7(N.from(7n, 16n), wk0), clear.bit6.u(u, wk0)))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.left{}, xl, xh, al, ah, Cd.Low8(a), rhi) =
    +al => +ah =>
      (%Equal.sym(U32, xl, Cd.Low8(a), exl) : Ob.OpTurn(Ma.Op.left{}, _, xh, al, ah, Cd.Low8(a), rhi);
       %Equal.sym(U32, xh, xhi, exh) : Ob.OpTurn(Ma.Op.left{}, Cd.Low8(a), _, al, ah, Cd.Low8(a), rhi);
       %erh : Ob.OpTurn(Ma.Op.left{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a), _);
       Ob.plain.turn(Ma.Op.left{}, Cd.Low8(a), xhi, al, ah, Cd.Low8(a),
         U32.and(U32.sub(xhi, O.Left(U32.and(U32.and(O.Right(xhi, 7n), 16777215), U32.sub(0, U32.and(O.Right(xhi, 7n), 16777215))), 6n)), 4294967231),
         ({==}, {==}), +mb => R.left(Cd.Low8(a), xhi, al, ah, mb)))
  (Ob.Src.x{}, (Ob.Src.any{}, (Cd.Low8(a), (rhi, (({==}, ({==}, ris0)), turn)))))

def o.words(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh),
  +ef: {Nt.Wd.fit(Nt.Wd.num{Nt.Byte.words(a)}) == Some{Nt.Wd.num{Nt.Byte.words(a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.words{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.num{Nt.Byte.words(a)}):
  +ha = Ob.num.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hw = N.fits.le(32n, Nt.Byte.words(a), a, byte.words.le(a), ha)
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{a}, xl, xh, irx)
  +bh = Me.Bit(U32.is_lt(U32.add(U.U(a), 7), 7))
  +bl = U32.add(U.U(a), 7)
  +ebh : {bh == H.plus(0, 0, H.carry(U.U(a), 7)) : U32} =
    (%Equal.sym(Bool, U32.is_lt(U32.add(U.U(a), 7), 7), H.carry(U.U(a), 7), (%Equal.sym(Bool, U32.is_lt(U32.add(U.U(a), 7), 7), Bool.not(U32.is_ge(U32.add(U.U(a), 7), 7)), H.lt.ge(U32.cmp(U32.add(U.U(a), 7), 7))) : {_ == H.carry(U.U(a), 7) : Bool}; %Equal.sym(Bool, U32.is_ge(U32.add(U.U(a), 7), 7), Bool.not(H.carry(U.U(a), 7)), U.over(U.U(a), 7)) : {Bool.not(_) == H.carry(U.U(a), 7) : Bool}; U.not.not(H.carry(U.U(a), 7)))) : {Me.Bit(_) == H.plus(0, 0, H.carry(U.U(a), 7)) : U32};
     Equal.sym(U32, H.plus(0, 0, H.carry(U.U(a), 7)), Me.Bit(H.carry(U.U(a), 7)), By.bool(H.carry(U.U(a), 7), c => {H.plus(0, 0, c) == Me.Bit(c) : U32}, {==}, {==})))
  +e64 : {H.W64(bh, bl) == N.from(64n, Nat.add(a, 7n)) : Word(64n)} =
    (%Equal.sym(U32, bh, H.plus(0, 0, H.carry(U.U(a), 7)), ebh) : {H.W64(_, bl) == N.from(64n, Nat.add(a, 7n)) : Word(64n)};
     U.sum64(a, 7n, ha, {==}))
  +eshr : {H.W64(O.Right(bh, 3n), U32.or(O.Right(bl, 3n), O.Left(bh, 29n))) == H.W64(0, U.U(Nt.Byte.words(a))) : Word(64n)} =
    (%shr3.w64(bh, bl) : {_ == H.W64(0, U.U(Nt.Byte.words(a))) : Word(64n)};
     %Equal.sym(Word(64n), H.W64(bh, bl), N.from(64n, Nat.add(a, 7n)), e64) : {Sd.Word.shr_by(64n, 3n, _) == H.W64(0, U.U(Nt.Byte.words(a))) : Word(64n)};
     %Equal.sym(Word(64n), H.W64(0, U.U(Nt.Byte.words(a))), N.from(64n, Nt.Byte.words(a)), Q.wide(Nt.Byte.words(a), hw)) :
       {Sd.Word.shr_by(64n, 3n, N.from(64n, Nat.add(a, 7n))) == _ : Word(64n)};
     Equal.trans(Word(64n), Sd.Word.shr_by(64n, 3n, N.from(64n, Nat.add(a, 7n))), N.from(64n, Q.halved(3n, Nat.add(a, 7n))), N.from(64n, Nt.Byte.words(a)),
       Q.shr(3n, Nat.add(a, 7n), 63n, U.fits.sum64(a, 7n, ha, {==})),
       Equal.cong(Nat, Word(64n), k => N.from(64n, k), Q.halved(3n, Nat.add(a, 7n)), Nt.Byte.words(a), Sturn.halved3.add7(a))))
  +elo = K.p2.snd({O.Right(bh, 3n) == 0 : U32}, {U32.or(O.Right(bl, 3n), O.Left(bh, 29n)) == U.U(Nt.Byte.words(a)) : U32},
    H.inj(O.Right(bh, 3n), U32.or(O.Right(bl, 3n), O.Left(bh, 29n)), 0, U.U(Nt.Byte.words(a)), eshr))
  +rl = U.U(Nt.Byte.words(a))
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{Nt.Byte.words(a)}, rl, 0) = ((ef, Unit{}), ({==}, {==}))
  turn : @+al: U32 -> @+ah: U32 -> Ob.OpTurn(Ma.Op.words{}, xl, xh, al, ah, rl, 0) =
    +al => +ah =>
      (%Equal.sym(U32, xl, U.U(a), exl) : Ob.OpTurn(Ma.Op.words{}, _, xh, al, ah, rl, 0);
       %elo : Ob.OpTurn(Ma.Op.words{}, U.U(a), xh, al, ah, _, 0);
       Ob.plain.turn(Ma.Op.words{}, U.U(a), xh, al, ah, U32.or(O.Right(bl, 3n), O.Left(bh, 29n)), 0,
         ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(U.U(a), 7), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.any{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.span(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +b: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{b}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.span{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hb = Ob.adr.fits.of(Re.Nums{ps, ls}, b, yl, yh, iry)
  +hle = K.p2.fst(K.Yes(Nat.is_le(b, a)), {Nt.Wd.num{Nat.sub(a, b)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}, r, ec))
  +er = K.p2.snd(K.Yes(Nat.is_le(b, a)), {Nt.Wd.num{Nat.sub(a, b)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(b, a), Nt.Wd.num{Nat.sub(a, b)}, r, ec))
  +hd = N.fits.le(32n, Nat.sub(a, b), a, A1.sub.le(a, b), ha)
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{b}, yl, yh, iry)
  +eyh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.adr{b}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), 29n)
  +bl = U32.shln(U.U(b), 3n)
  +bh = U32.shrn(U.U(b), 29n)
  +dh = U32.sub(U32.sub(ah, bh), Me.Bit(U32.is_lt(al, bl)))
  +dl = U32.sub(al, bl)
  +edh : {dh == H.minus(ah, bh, U32.is_ge(al, bl)) : U32} =
    (%Equal.sym(Bool, U32.is_lt(al, bl), Bool.not(U32.is_ge(al, bl)), H.lt.ge(U32.cmp(al, bl))) : {U32.sub(U32.sub(ah, bh), Me.Bit(_)) == H.minus(ah, bh, U32.is_ge(al, bl)) : U32};
     Equal.sym(U32, H.minus(ah, bh, U32.is_ge(al, bl)), U32.sub(U32.sub(ah, bh), Me.Bit(Bool.not(U32.is_ge(al, bl)))), minus.sub(ah, bh, U32.is_ge(al, bl))))
  +ediff : {H.W64(dh, dl) == N.from(64n, Q.times2(3n, Nat.sub(a, b))) : Word(64n)} =
    (%Equal.sym(U32, dh, H.minus(ah, bh, U32.is_ge(al, bl)), edh) : {H.W64(_, dl) == N.from(64n, Q.times2(3n, Nat.sub(a, b))) : Word(64n)};
     Equal.trans(Word(64n), H.W64(H.minus(ah, bh, U32.is_ge(al, bl)), dl), Word.sub(64n, H.W64(ah, al), H.W64(bh, bl)), N.from(64n, Q.times2(3n, Nat.sub(a, b))),
       Equal.sym(Word(64n), Word.sub(64n, H.W64(ah, al), H.W64(bh, bl)), H.W64(H.minus(ah, bh, U32.is_ge(al, bl)), dl), H.sub(ah, al, bh, bl)),
       (%Equal.sym(Word(64n), H.W64(ah, al), N.from(64n, Q.times2(3n, a)), E.word(a, ha)) : {Word.sub(64n, _, H.W64(bh, bl)) == N.from(64n, Q.times2(3n, Nat.sub(a, b))) : Word(64n)};
        %Equal.sym(Word(64n), H.W64(bh, bl), N.from(64n, Q.times2(3n, b)), E.word(b, hb)) : {Word.sub(64n, N.from(64n, Q.times2(3n, a)), _) == N.from(64n, Q.times2(3n, Nat.sub(a, b))) : Word(64n)};
        %Equal.sym(Nat, Q.times2(3n, Nat.sub(a, b)), Nat.sub(Q.times2(3n, a), Q.times2(3n, b)), Equal.sym(Nat, Nat.sub(Q.times2(3n, a), Q.times2(3n, b)), Q.times2(3n, Nat.sub(a, b)), Dou.times2.sub(3n, a, b))) :
          {Word.sub(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, b))) == N.from(64n, _) : Word(64n)};
        N.sub.le(Q.times2(3n, a), Q.times2(3n, b), 64n, Dou.times2.le(3n, b, a, hle)))))
  +hf64 = Dou.fits.times2(3n, 61n, Nat.sub(a, b), N.fits.more(32n, 29n, Nat.sub(a, b), hd))
  +eshr : {H.W64(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, 29n))) == H.W64(0, U.U(Nat.sub(a, b))) : Word(64n)} =
    (%shr3.w64(dh, dl) : {_ == H.W64(0, U.U(Nat.sub(a, b))) : Word(64n)};
     %Equal.sym(Word(64n), H.W64(dh, dl), N.from(64n, Q.times2(3n, Nat.sub(a, b))), ediff) : {Sd.Word.shr_by(64n, 3n, _) == H.W64(0, U.U(Nat.sub(a, b))) : Word(64n)};
     %Equal.sym(Word(64n), H.W64(0, U.U(Nat.sub(a, b))), N.from(64n, Nat.sub(a, b)), Q.wide(Nat.sub(a, b), hd)) :
       {Sd.Word.shr_by(64n, 3n, N.from(64n, Q.times2(3n, Nat.sub(a, b)))) == _ : Word(64n)};
     Equal.trans(Word(64n), Sd.Word.shr_by(64n, 3n, N.from(64n, Q.times2(3n, Nat.sub(a, b)))), N.from(64n, Q.halved(3n, Q.times2(3n, Nat.sub(a, b)))), N.from(64n, Nat.sub(a, b)),
       Q.shr(3n, Q.times2(3n, Nat.sub(a, b)), 63n, hf64),
       Equal.cong(Nat, Word(64n), k => N.from(64n, k), Q.halved(3n, Q.times2(3n, Nat.sub(a, b))), Nat.sub(a, b), (%Equal.sym(Nat, Q.half(Nat.double(Nat.double(Nat.double(Nat.sub(a, b))))), Nat.double(Nat.double(Nat.sub(a, b))), Q.bit.half(False{}, Nat.double(Nat.double(Nat.sub(a, b))))) : {Q.half(Q.half(_)) == Nat.sub(a, b) : Nat}; %Equal.sym(Nat, Q.half(Nat.double(Nat.double(Nat.sub(a, b)))), Nat.double(Nat.sub(a, b)), Q.bit.half(False{}, Nat.double(Nat.sub(a, b)))) : {Q.half(_) == Nat.sub(a, b) : Nat}; Q.bit.half(False{}, Nat.sub(a, b))))))
  +ehi = K.p2.fst({O.Right(dh, 3n) == 0 : U32}, {U32.or(O.Right(dl, 3n), O.Left(dh, 29n)) == U.U(Nat.sub(a, b)) : U32},
    H.inj(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, 29n)), 0, U.U(Nat.sub(a, b)), eshr))
  +elo = K.p2.snd({O.Right(dh, 3n) == 0 : U32}, {U32.or(O.Right(dl, 3n), O.Left(dh, 29n)) == U.U(Nat.sub(a, b)) : U32},
    H.inj(O.Right(dh, 3n), U32.or(O.Right(dl, 3n), O.Left(dh, 29n)), 0, U.U(Nat.sub(a, b)), eshr))
  +rl = U.U(Nat.sub(a, b))
  +ris : Re.Is(Re.Nums{ps, ls}, r, rl, 0) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, rl, 0);
     (((%Equal.sym(Nt.Wd, Nt.Wd.num{Nat.sub(a, b)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.span{}, xl, xh, yl, yh, rl, 0) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.span{}, _, xh, yl, yh, rl, 0);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.span{}, al, _, yl, yh, rl, 0);
     %Equal.sym(U32, yl, bl, eyl) : Ob.OpTurn(Ma.Op.span{}, al, ah, _, yh, rl, 0);
     %Equal.sym(U32, yh, bh, eyh) : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, _, rl, 0);
     %elo : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, bh, _, 0);
     %ehi : Ob.OpTurn(Ma.Op.span{}, al, ah, bl, bh, U32.or(O.Right(dl, 3n), O.Left(dh, 29n)), _);
     Ob.plain.turn(Ma.Op.span{}, al, ah, bl, bh, U32.or(O.Right(dl, 3n), O.Left(dh, 29n)), O.Right(dh, 3n),
       ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.sub(U32.sub(ah, bh), Me.Bit(U32.is_lt(al, bl))), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (0, (({==}, ({==}, ris)), turn)))))

def o.at(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +er0: {Nt.Place.adr(Nt.Place.of(m, a)) == r : Nt.Wd},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  {\{Tuple: +a1 => \{Tuple: +i => \{Tuple: ep => \{Tuple: esum => hlt => (+er : {Nt.Wd.adr{a1} == r : Nt.Wd} = Equal.trans(Nt.Wd, Nt.Wd.adr{a1}, Nt.Place.adr(Nt.Place.of(m, a)), r, Equal.cong(Nt.Place, Nt.Wd, p => Nt.Place.adr(p), Nt.Place{a1, i}, Nt.Place.of(m, a), Equal.sym(Nt.Place, Nt.Place.of(m, a), Nt.Place{a1, i}, ep)), er0); +ef1 : {Nt.Wd.fit(Nt.Wd.adr{a1}) == Some{Nt.Wd.adr{a1}} : Maybe<&2, Nt.Wd>} = (%Equal.sym(Nt.Wd, Nt.Wd.adr{a1}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef); +ha = Ob.adr.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx); +hm = Ob.num.fits.of(Re.Nums{ps, ls}, m, yl, yh, iry); +ha1 = Lm.fits(a1, K.p2.fst(K.Yes(Nt.Nat.fits(a1)), {Nt.Wd.adr{a1} == Nt.Wd.adr{a1} : Nt.Wd}, Ob.fit.ok(Nt.Nat.fits(a1), Nt.Wd.adr{a1}, Nt.Wd.adr{a1}, ef1))); +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx); +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx); +eyl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry); +al = U32.shln(U.U(a), 3n); +ah = U32.shrn(U.U(a), 29n); +rl = U32.shln(U.U(a1), 3n); +rh = U32.shrn(U.U(a1), 29n); +eadd : {H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))) == N.from(64n, Nat.add(Q.times2(3n, a1), i)) : Word(64n)} = Equal.trans(Word(64n), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), Word.add(64n, H.W64(ah, al), H.W64(0, U.U(m))), N.from(64n, Nat.add(Q.times2(3n, a1), i)), Equal.sym(Word(64n), Word.add(64n, H.W64(ah, al), H.W64(0, U.U(m))), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), H.add(ah, al, 0, U.U(m))), (%Equal.sym(Word(64n), H.W64(ah, al), N.from(64n, Q.times2(3n, a)), E.word(a, ha)) : {Word.add(64n, _, H.W64(0, U.U(m))) == N.from(64n, Nat.add(Q.times2(3n, a1), i)) : Word(64n)}; %Equal.sym(Word(64n), H.W64(0, U.U(m)), N.from(64n, m), Q.wide(m, hm)) : {Word.add(64n, N.from(64n, Q.times2(3n, a)), _) == N.from(64n, Nat.add(Q.times2(3n, a1), i)) : Word(64n)}; %esum : {Word.add(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, m)) == N.from(64n, _) : Word(64n)}; N.add(Q.times2(3n, a), m, 64n))); +emask : {H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288)) == H.W64(rh, rl) : Word(64n)} = (%H.u32.and.ones(H.plus(ah, 0, H.carry(al, U.U(m)))) : {H.W64(_, U32.and(U32.add(al, U.U(m)), 4294967288)) == H.W64(rh, rl) : Word(64n)}; %H.and(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m)), 4294967295, 4294967288) : {_ == H.W64(rh, rl) : Word(64n)}; %Equal.sym(Word(64n), H.W64(H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(al, U.U(m))), N.from(64n, Nat.add(Q.times2(3n, a1), i)), eadd) : {Word.and(64n, _, H.W64(4294967295, 4294967288)) == H.W64(rh, rl) : Word(64n)}; %Equal.sym(Word(64n), H.W64(rh, rl), N.from(64n, Q.times2(3n, a1)), E.word(a1, ha1)) : {Word.and(64n, N.from(64n, Nat.add(Q.times2(3n, a1), i)), H.W64(4294967295, 4294967288)) == _ : Word(64n)}; mask3.add(i, a1, hlt)); +ehi = K.p2.fst({H.plus(ah, 0, H.carry(al, U.U(m))) == rh : U32}, {U32.and(U32.add(al, U.U(m)), 4294967288) == rl : U32}, H.inj(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288), rh, rl, emask)); +elo = K.p2.snd({H.plus(ah, 0, H.carry(al, U.U(m))) == rh : U32}, {U32.and(U32.add(al, U.U(m)), 4294967288) == rl : U32}, H.inj(H.plus(ah, 0, H.carry(al, U.U(m))), U32.and(U32.add(al, U.U(m)), 4294967288), rh, rl, emask)); +ehi2 : {U32.add(ah, Me.Bit(U32.is_lt(U32.add(al, U.U(m)), al))) == rh : U32} = (%Equal.sym(Bool, U32.is_lt(U32.add(al, U.U(m)), al), H.carry(al, U.U(m)), lt.add.carry(al, U.U(m))) : {U32.add(ah, Me.Bit(_)) == rh : U32}; %H.u32.add.zero(ah) : {U32.add(_, Me.Bit(H.carry(al, U.U(m)))) == rh : U32}; Equal.trans(U32, U32.add(U32.add(ah, 0), Me.Bit(H.carry(al, U.U(m)))), H.plus(ah, 0, H.carry(al, U.U(m))), rh, Equal.sym(U32, H.plus(ah, 0, H.carry(al, U.U(m))), U32.add(U32.add(ah, 0), Me.Bit(H.carry(al, U.U(m)))), plus.bit(ah, 0, H.carry(al, U.U(m)))), ehi)); +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) = (%er : Re.Is(Re.Nums{ps, ls}, _, rl, rh); ((ef1, Unit{}), ({==}, {==}))); turn : Ob.OpTurn(Ma.Op.at{}, xl, xh, yl, yh, rl, rh) = (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.at{}, _, xh, yl, yh, rl, rh); %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.at{}, al, _, yl, yh, rl, rh); %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.at{}, al, ah, _, yh, rl, rh); %elo : Ob.OpTurn(Ma.Op.at{}, al, ah, U.U(m), yh, _, rh); %ehi2 : Ob.OpTurn(Ma.Op.at{}, al, ah, U.U(m), yh, U32.and(U32.add(al, U.U(m)), 4294967288), _); Ob.plain.turn(Ma.Op.at{}, al, ah, U.U(m), yh, U32.and(U32.add(al, U.U(m)), 4294967288), U32.add(ah, Me.Bit(U32.is_lt(U32.add(al, U.U(m)), al))), ({==}, {==}), +mb => R.at(al, ah, U.U(m), yh, mb))); (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))); \{}}; \{}}; \{}}; \{}} : @sp2: Sigma<&2, &2, Nat, a12 => Sigma<&2, &2, Nat, i2 => K.P2({Nt.Place.of(m, a) == Nt.Place{a12, i2} : Nt.Place}, K.P2({Nat.add(Q.times2(3n, a), m) == Nat.add(Q.times2(3n, a12), i2) : Nat}, K.Yes(Nat.is_lt(i2, 8n))))>> -> Ob.CalcOk(Cd.Op.calc(Nt.Op.at{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r)}(place.spec(m, a))

# 2. Op.minus
# -----------

def o.minus(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat, +r: Nt.Wd,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ec: {Nt.Op.fit(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}) == Some{r} : Maybe<&2, Nt.Wd>},
  +ef: {Nt.Wd.fit(r) == Some{r} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.minus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, r):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hm = Ob.num.fits.of(Re.Nums{ps, ls}, m, yl, yh, iry)
  +hle = K.p2.fst(K.Yes(Nat.is_le(m, a)), {Nt.Wd.adr{Nat.sub(a, m)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}, r, ec))
  +er = K.p2.snd(K.Yes(Nat.is_le(m, a)), {Nt.Wd.adr{Nat.sub(a, m)} == r : Nt.Wd}, Ob.fit.ok(Nat.is_le(m, a), Nt.Wd.adr{Nat.sub(a, m)}, r, ec))
  +hd = N.fits.le(32n, Nat.sub(a, m), a, A1.sub.le(a, m), ha)
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), 29n)
  +ml = U32.shln(U.U(m), 3n)
  +mh = U32.shrn(U.U(m), 29n)
  +rl = U32.shln(U.U(Nat.sub(a, m)), 3n)
  +rh = U32.shrn(U.U(Nat.sub(a, m)), 29n)
  +e64 : {H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)) == H.W64(rh, rl) : Word(64n)} =
    Equal.trans(Word(64n), H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)), Word.sub(64n, H.W64(ah, al), H.W64(mh, ml)), H.W64(rh, rl),
      Equal.sym(Word(64n), Word.sub(64n, H.W64(ah, al), H.W64(mh, ml)), H.W64(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml)), H.sub(ah, al, mh, ml)),
      (%Equal.sym(Word(64n), H.W64(ah, al), N.from(64n, Q.times2(3n, a)), E.word(a, ha)) : {Word.sub(64n, _, H.W64(mh, ml)) == H.W64(rh, rl) : Word(64n)};
       %Equal.sym(Word(64n), H.W64(mh, ml), N.from(64n, Q.times2(3n, m)), E.word(m, hm)) : {Word.sub(64n, N.from(64n, Q.times2(3n, a)), _) == H.W64(rh, rl) : Word(64n)};
       %Equal.sym(Word(64n), H.W64(rh, rl), N.from(64n, Q.times2(3n, Nat.sub(a, m))), E.word(Nat.sub(a, m), hd)) : {Word.sub(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, m))) == _ : Word(64n)};
       %Equal.sym(Nat, Q.times2(3n, Nat.sub(a, m)), Nat.sub(Q.times2(3n, a), Q.times2(3n, m)), Equal.sym(Nat, Nat.sub(Q.times2(3n, a), Q.times2(3n, m)), Q.times2(3n, Nat.sub(a, m)), Dou.times2.sub(3n, a, m))) :
         {Word.sub(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, m))) == N.from(64n, _) : Word(64n)};
       N.sub.le(Q.times2(3n, a), Q.times2(3n, m), 64n, Dou.times2.le(3n, m, a, hle))))
  +ehi = K.p2.fst({H.minus(ah, mh, U32.is_ge(al, ml)) == rh : U32}, {U32.sub(al, ml) == rl : U32}, H.inj(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml), rh, rl, e64))
  +elo = K.p2.snd({H.minus(ah, mh, U32.is_ge(al, ml)) == rh : U32}, {U32.sub(al, ml) == rl : U32}, H.inj(H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(al, ml), rh, rl, e64))
  +ehi2 : {U32.sub(U32.sub(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(al, U32.sub(al, O.Left(U.U(m), 3n))))) == rh : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.sub(U32.sub(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(al, U32.sub(al, _)))) == rh : U32};
     %Equal.sym(U32, O.Right(U.U(m), 29n), mh, Ob.right.shrn(29n, U.U(m))) : {U32.sub(U32.sub(ah, _), Me.Bit(U32.is_lt(al, U32.sub(al, ml)))) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(al, U32.sub(al, ml)), U32.is_lt(al, ml), (+d = U32.sub(al, ml); +ea = {\{U32: +wa => \{U32: +wb => Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, Word.sub(32n, wa, wb), wb, False{}, False{}), wa, N.sub.add(32n, wa, wb, True{})); \{}}; \{}} : @a2: U32 -> @b2: U32 -> {U32.add(U32.sub(a2, b2), b2) == a2 : U32}}(al, ml); +h1 : {U32.is_ge(al, ml) == Bool.not(H.carry(d, ml)) : Bool} = (%ea : {U32.is_ge(_, ml) == Bool.not(H.carry(d, ml)) : Bool}; U.over(d, ml)); +h2 : {U32.is_ge(al, d) == Bool.not(H.carry(ml, d)) : Bool} = (%Equal.trans(U32, U32.add(ml, d), U32.add(d, ml), al, U32.add_comm(ml, d), ea) : {U32.is_ge(_, d) == Bool.not(H.carry(ml, d)) : Bool}; U.over(ml, d)); +hge : {U32.is_ge(al, d) == U32.is_ge(al, ml) : Bool} = Equal.trans(Bool, U32.is_ge(al, d), Bool.not(H.carry(ml, d)), U32.is_ge(al, ml), h2, Equal.trans(Bool, Bool.not(H.carry(ml, d)), Bool.not(H.carry(d, ml)), U32.is_ge(al, ml), Equal.cong(Bool, Bool, x => Bool.not(x), H.carry(ml, d), H.carry(d, ml), W.out.comm(32n, H.bits(ml), H.bits(d), False{})), Equal.sym(Bool, U32.is_ge(al, ml), Bool.not(H.carry(d, ml)), h1))); %Equal.sym(Bool, U32.is_lt(al, d), Bool.not(U32.is_ge(al, d)), H.lt.ge(U32.cmp(al, d))) : {_ == U32.is_lt(al, ml) : Bool}; %Equal.sym(Bool, U32.is_lt(al, ml), Bool.not(U32.is_ge(al, ml)), H.lt.ge(U32.cmp(al, ml))) : {Bool.not(U32.is_ge(al, d)) == _ : Bool}; Equal.cong(Bool, Bool, x => Bool.not(x), U32.is_ge(al, d), U32.is_ge(al, ml), hge))) : {U32.sub(U32.sub(ah, mh), Me.Bit(_)) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(al, ml), Bool.not(U32.is_ge(al, ml)), H.lt.ge(U32.cmp(al, ml))) : {U32.sub(U32.sub(ah, mh), Me.Bit(_)) == rh : U32};
     Equal.trans(U32, U32.sub(U32.sub(ah, mh), Me.Bit(Bool.not(U32.is_ge(al, ml)))), H.minus(ah, mh, U32.is_ge(al, ml)), rh,
       Equal.sym(U32, H.minus(ah, mh, U32.is_ge(al, ml)), U32.sub(U32.sub(ah, mh), Me.Bit(Bool.not(U32.is_ge(al, ml)))), minus.sub(ah, mh, U32.is_ge(al, ml))), ehi))
  +elo2 : {U32.sub(al, O.Left(U.U(m), 3n)) == rl : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.sub(al, _) == rl : U32}; elo)
  +ris : Re.Is(Re.Nums{ps, ls}, r, rl, rh) =
    (%er : Re.Is(Re.Nums{ps, ls}, _, rl, rh);
     (((%Equal.sym(Nt.Wd, Nt.Wd.adr{Nat.sub(a, m)}, r, er) : {Nt.Wd.fit(_) == Some{_} : Maybe<&2, Nt.Wd>}; ef), Unit{}), ({==}, {==})))
  turn : Ob.OpTurn(Ma.Op.minus{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.minus{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.minus{}, al, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.minus{}, al, ah, _, yh, rl, rh);
     %elo2 : Ob.OpTurn(Ma.Op.minus{}, al, ah, U.U(m), yh, _, rh);
     %ehi2 : Ob.OpTurn(Ma.Op.minus{}, al, ah, U.U(m), yh, U32.sub(al, O.Left(U.U(m), 3n)), _);
     Ob.plain.turn(Ma.Op.minus{}, al, ah, U.U(m), yh, U32.sub(al, O.Left(U.U(m), 3n)),
       U32.sub(U32.sub(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(al, U32.sub(al, O.Left(U.U(m), 3n))))),
       ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.sub(al, O.Left(U.U(m), 3n)), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

# 1. Op.plus
# ----------

def o.plus(+ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +rx: Cd.Ref, +ry: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +a: Nat, +m: Nat,
  +irx: Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh),
  +iry: Re.Is(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh),
  +ef: {Nt.Wd.fit(Nt.Wd.adr{Nat.add(m, a)}) == Some{Nt.Wd.adr{Nat.add(m, a)}} : Maybe<&2, Nt.Wd>}) ->
  Ob.CalcOk(Cd.Op.calc(Nt.Op.plus{}, rx, ry), Re.Nums{ps, ls}, rx, ry, xl, xh, yl, yh, Nt.Wd.adr{Nat.add(m, a)}):
  +ha = Ob.adr.fits.of(Re.Nums{ps, ls}, a, xl, xh, irx)
  +hm = Ob.num.fits.of(Re.Nums{ps, ls}, m, yl, yh, iry)
  +hma = Lm.fits(Nat.add(m, a), K.p2.fst(K.Yes(Nt.Nat.fits(Nat.add(m, a))), {Nt.Wd.adr{Nat.add(m, a)} == Nt.Wd.adr{Nat.add(m, a)} : Nt.Wd},
    Ob.fit.ok(Nt.Nat.fits(Nat.add(m, a)), Nt.Wd.adr{Nat.add(m, a)}, Nt.Wd.adr{Nat.add(m, a)}, ef)))
  +exl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +exh = Sops_pr.whole.hi(Re.Nums{ps, ls}, Nt.Wd.adr{a}, xl, xh, irx)
  +eyl = Sops_pr.whole.lo(Re.Nums{ps, ls}, Nt.Wd.num{m}, yl, yh, iry)
  +al = U32.shln(U.U(a), 3n)
  +ah = U32.shrn(U.U(a), 29n)
  +ml = U32.shln(U.U(m), 3n)
  +mh = U32.shrn(U.U(m), 29n)
  +rl = U32.shln(U.U(Nat.add(m, a)), 3n)
  +rh = U32.shrn(U.U(Nat.add(m, a)), 29n)
  +e64 : {H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)) == H.W64(rh, rl) : Word(64n)} =
    Equal.trans(Word(64n), H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)), Word.add(64n, H.W64(ah, al), H.W64(mh, ml)), H.W64(rh, rl),
      Equal.sym(Word(64n), Word.add(64n, H.W64(ah, al), H.W64(mh, ml)), H.W64(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml)), H.add(ah, al, mh, ml)),
      (%Equal.sym(Word(64n), H.W64(ah, al), N.from(64n, Q.times2(3n, a)), E.word(a, ha)) : {Word.add(64n, _, H.W64(mh, ml)) == H.W64(rh, rl) : Word(64n)};
       %Equal.sym(Word(64n), H.W64(mh, ml), N.from(64n, Q.times2(3n, m)), E.word(m, hm)) : {Word.add(64n, N.from(64n, Q.times2(3n, a)), _) == H.W64(rh, rl) : Word(64n)};
       %Equal.sym(Word(64n), H.W64(rh, rl), N.from(64n, Q.times2(3n, Nat.add(m, a))), E.word(Nat.add(m, a), hma)) : {Word.add(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, m))) == _ : Word(64n)};
       %K.add.comm(a, m) : {Word.add(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, m))) == N.from(64n, Q.times2(3n, _)) : Word(64n)};
       %Equal.sym(Nat, Q.times2(3n, Nat.add(a, m)), Nat.add(Q.times2(3n, a), Q.times2(3n, m)), Dou.times2.sum(3n, a, m)) :
         {Word.add(64n, N.from(64n, Q.times2(3n, a)), N.from(64n, Q.times2(3n, m))) == N.from(64n, _) : Word(64n)};
       N.add(Q.times2(3n, a), Q.times2(3n, m), 64n)))
  +ehi = K.p2.fst({H.plus(ah, mh, H.carry(al, ml)) == rh : U32}, {U32.add(al, ml) == rl : U32}, H.inj(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml), rh, rl, e64))
  +elo = K.p2.snd({H.plus(ah, mh, H.carry(al, ml)) == rh : U32}, {U32.add(al, ml) == rl : U32}, H.inj(H.plus(ah, mh, H.carry(al, ml)), U32.add(al, ml), rh, rl, e64))
  +ehi2 : {U32.add(U32.add(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(U32.add(al, O.Left(U.U(m), 3n)), al))) == rh : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.add(U32.add(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(U32.add(al, _), al))) == rh : U32};
     %Equal.sym(U32, O.Right(U.U(m), 29n), mh, Ob.right.shrn(29n, U.U(m))) : {U32.add(U32.add(ah, _), Me.Bit(U32.is_lt(U32.add(al, ml), al))) == rh : U32};
     %Equal.sym(Bool, U32.is_lt(U32.add(al, ml), al), H.carry(al, ml), lt.add.carry(al, ml)) : {U32.add(U32.add(ah, mh), Me.Bit(_)) == rh : U32};
     Equal.trans(U32, U32.add(U32.add(ah, mh), Me.Bit(H.carry(al, ml))), H.plus(ah, mh, H.carry(al, ml)), rh,
       Equal.sym(U32, H.plus(ah, mh, H.carry(al, ml)), U32.add(U32.add(ah, mh), Me.Bit(H.carry(al, ml))), plus.bit(ah, mh, H.carry(al, ml))), ehi))
  +elo2 : {U32.add(al, O.Left(U.U(m), 3n)) == rl : U32} =
    (%Equal.sym(U32, O.Left(U.U(m), 3n), ml, Ob.left.shln(3n, U.U(m))) : {U32.add(al, _) == rl : U32}; elo)
  +ris : Re.Is(Re.Nums{ps, ls}, Nt.Wd.adr{Nat.add(m, a)}, rl, rh) = ((ef, Unit{}), ({==}, {==}))
  turn : Ob.OpTurn(Ma.Op.plus{}, xl, xh, yl, yh, rl, rh) =
    (%Equal.sym(U32, xl, al, exl) : Ob.OpTurn(Ma.Op.plus{}, _, xh, yl, yh, rl, rh);
     %Equal.sym(U32, xh, ah, exh) : Ob.OpTurn(Ma.Op.plus{}, al, _, yl, yh, rl, rh);
     %Equal.sym(U32, yl, U.U(m), eyl) : Ob.OpTurn(Ma.Op.plus{}, al, ah, _, yh, rl, rh);
     %elo2 : Ob.OpTurn(Ma.Op.plus{}, al, ah, U.U(m), yh, _, rh);
     %ehi2 : Ob.OpTurn(Ma.Op.plus{}, al, ah, U.U(m), yh, U32.add(al, O.Left(U.U(m), 3n)), _);
     Ob.plain.turn(Ma.Op.plus{}, al, ah, U.U(m), yh, U32.add(al, O.Left(U.U(m), 3n)),
       U32.add(U32.add(ah, O.Right(U.U(m), 29n)), Me.Bit(U32.is_lt(U32.add(al, O.Left(U.U(m), 3n)), al))),
       ({==}, {==}), +mb => +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(al, O.Left(U.U(m), 3n)), (w, {==}))))
  (Ob.Src.x{}, (Ob.Src.y{}, (rl, (rh, (({==}, ({==}, ris)), turn)))))

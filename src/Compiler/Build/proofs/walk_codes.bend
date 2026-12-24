# Build: the codes of a module (size and append properties)
# =========================================================
#
# Each function body is [u32 code_size, u32 arity, code_bytes...]. A body that Object made
# has the exact byte count of its parts (Sized), so Body.bytes has length Body.room(b) = 8 + m
# and appends cleanly before any trailing bytes r.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/decode.bend as Dc
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as Kt
import ../../shared/wasm/word.bend as Wo
import ../../shared/wasm/num.bend as Nw
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/divide.bend as Dv
import ../../shared/wasm/parts.bend as Pt
import ../../shared/wasm/func.bend as F
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/out.bend as Ot
import ../../Link/proofs/object.bend as Oj
import ../spec.bend as Sp
import ./kit.bend as K

def Bs() -> Data:
  List<&2, Word(8n)>

# Sizes
# -----

def Parts.size(ps: List<&2, Ob.Part>) -> Nat:
  Ot.Parts.size(ps)

# b says how many bytes its parts have
def Sized(b: Ob.Body) -> Data:
  match b:
    case Ob.Body{_, m, ps}:
      {m == Parts.size(ps) : Nat}

def All.sized(ss: List<&2, Nu.Slot>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{s, rest}:
      K.P2(Sized(Nu.Slot.body(s)), All.sized(rest))

def swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  Equal.trans(Nat, Nat.add(b, Nat.add(a, c)), Nat.add(a, Nat.add(b, c)), Nat.add(Nat.add(a, b), c), Kt.add.swap(a, b, c), Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), Kt.add.assoc(a, b, c)))

# the bytes of a part, before r, are so many: z
def part.len(+z: Nat, +rest: List<&2, Ob.Part>, +t: Ob.Rows, +s: Bs(), +r: Bs(), e: {F.len(s) == Nat.add(z, F.len(r)) : Nat}, h: {F.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Parts.size(rest), F.len(s)) : Nat}) -> {F.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Nat.add(z, Parts.size(rest)), F.len(r)) : Nat}:
  %swap(z, Parts.size(rest), F.len(r)) : {F.len(Ob.Parts.bytes(rest, t, s)) == _ : Nat}
  %e : {F.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Parts.size(rest), _) : Nat}
  h

# the size does not depend on the numbers in t
def parts.len(ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) -> {F.len(Ob.Parts.bytes(ps, t, r)) == Nat.add(Parts.size(ps), F.len(r)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      part.len(1n, rest, t, By.Put(b, r), r, {==}, parts.len(rest, t, By.Put(b, r)))
    case Con{Ob.Part.four{+w}, +rest}:
      part.len(4n, rest, t, Ob.Four(w, r), r, {==}, parts.len(rest, t, Ob.Four(w, r)))
    case Con{Ob.Part.fn{+s, +p, +u}, +rest}:
      +m = Ob.Four(Ob.Rows.fn(s, p, u, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.kind{+p}, +rest}:
      +m = Ob.Four(Ob.Rows.kind(p, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.ctor{+p, +flags, +lo}, +rest}:
      +m = Ob.Four(lo, Ob.Four(Em.Hi(Ob.Rows.kind(p, t), flags), r))
      part.len(8n, rest, t, m, r, {==}, parts.len(rest, t, m))

# One function
# ------------

def body.app(b: Ob.Body, +t: Ob.Rows, +r: Bs(), -h: Sized(b)) -> {Ob.Body.bytes(b, t, r) == Pt.app(Ob.Body.bytes(b, t, Nil{}), r) : Bs()}:
  match b:
    case Ob.Body{+y, +m, +ps}:
      Equal.cong(Bs(), Bs(), x => Ob.Four(U32.from_nat(m), Ob.Four(Ob.Nat.hi32(m), Ob.Four(Ob.Body.arity(y), Ob.Four(0, x)))), Ob.Parts.bytes(ps, t, r), Pt.app(Ob.Parts.bytes(ps, t, Nil{}), r), Oj.parts.app(ps, t, Nil{}, r))

# how many bytes they are
def body.room(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b)) -> {F.len(Ob.Body.bytes(b, t, r)) == Nat.add(Ob.Body.room(b), F.len(r)) : Nat}:
  match b:
    case Ob.Body{+y, +m, +ps}:
      +s = Ob.Parts.bytes(ps, t, r)
      %Equal.sym(Nat, F.len(s), Nat.add(Parts.size(ps), F.len(r)), parts.len(ps, t, r)) : {16n+_ == Nat.add(16n+m, F.len(r)) : Nat}
      %h : {16n+Nat.add(_, F.len(r)) == Nat.add(16n+m, F.len(r)) : Nat}
      Equal.sym(Nat, Nat.add(16n+m, F.len(r)), 16n+Nat.add(m, F.len(r)), Kt.add.assoc(16n, m, F.len(r)))

# All functions
# -------------

# the codes of the functions ss, without their sizes
def Codes(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> List<&2, Bs()>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Con{Sp.Body.code(Nu.Slot.body(s), Nu.Slot.rows(s, rt, ps, l)), Codes(rest, rt, ps, l)}

def code.app(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +r: Bs(), h: All.sized(ss)) -> {Nu.Slots.code(ss, rt, ps, l, r) == Pt.app(Nu.Slots.code(ss, rt, ps, l, Nil{}), r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (+a, b) = h
      +y = Nu.Slot.body(s)
      +t = Nu.Slot.rows(s, rt, ps, l)
      +c = Nu.Slots.code(rest, rt, ps, l, Nil{})
      %Equal.sym(Bs(), Nu.Slots.code(rest, rt, ps, l, r), Pt.app(c, r), code.app(rest, rt, ps, l, r, b)) : {Ob.Body.bytes(y, t, _) == Pt.app(Ob.Body.bytes(y, t, c), r) : Bs()}
      %Equal.sym(Bs(), Ob.Body.bytes(y, t, Pt.app(c, r)), Pt.app(Ob.Body.bytes(y, t, Nil{}), Pt.app(c, r)), body.app(y, t, Pt.app(c, r), a)) : {_ == Pt.app(Ob.Body.bytes(y, t, c), r) : Bs()}
      %Equal.sym(Bs(), Ob.Body.bytes(y, t, c), Pt.app(Ob.Body.bytes(y, t, Nil{}), c), body.app(y, t, c, a)) : {Pt.app(Ob.Body.bytes(y, t, Nil{}), Pt.app(c, r)) == Pt.app(_, r) : Bs()}
      Equal.sym(Bs(), Pt.app(Pt.app(Ob.Body.bytes(y, t, Nil{}), c), r), Pt.app(Ob.Body.bytes(y, t, Nil{}), Pt.app(c, r)), Kt.app.assoc(Word(8n), Ob.Body.bytes(y, t, Nil{}), c, r))

# Slots.size says how many bytes they are
def code.len(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, h: All.sized(ss)) -> {Nu.Slots.size(ss) == F.len(Nu.Slots.code(ss, rt, ps, l, Nil{})) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, b) = h
      +y = Nu.Slot.body(s)
      +t = Nu.Slot.rows(s, rt, ps, l)
      +c = Nu.Slots.code(rest, rt, ps, l, Nil{})
      %Equal.sym(Nat, F.len(Ob.Body.bytes(y, t, c)), Nat.add(Ob.Body.room(y), F.len(c)), body.room(y, t, c, a)) : {Nat.add(Ob.Body.room(y), Nu.Slots.size(rest)) == _ : Nat}
      %code.len(rest, rt, ps, l, b) : {Nat.add(Ob.Body.room(y), Nu.Slots.size(rest)) == Nat.add(Ob.Body.room(y), _) : Nat}
      {==}

# ELF64 decoding
# --------------

def read.u32.of(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n), +r: Bs()) -> {Sp.Read.u32(Ob.Four(U32{Wo.cat(8n, 24n, a, Wo.cat(8n, 16n, b, Wo.cat(8n, 8n, c, d)))}, r)) == Some{Dc.Wasm.Decoded{U32{Wo.cat(8n, 24n, a, Wo.cat(8n, 16n, b, Wo.cat(8n, 8n, c, d)))}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match a b c d:
    case WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}} WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}}:
      {==}

def read.u32(w: U32, +r: Bs()) -> {Sp.Read.u32(Ob.Four(w, r)) == Some{Dc.Wasm.Decoded{w, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}:
  match w:
    case U32{+x}:
      +a = Sd.Word.low(8n, 24n, x)
      +x1 = Sd.Word.high(8n, 24n, x)
      +b = Sd.Word.low(8n, 16n, x1)
      +x2 = Sd.Word.high(8n, 16n, x1)
      +c = Sd.Word.low(8n, 8n, x2)
      +d = Sd.Word.high(8n, 8n, x2)
      %Wo.cat.eta(8n, 24n, x) : {Sp.Read.u32(Ob.Four(U32{_}, r)) == Some{Dc.Wasm.Decoded{U32{_}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Wo.cat.eta(8n, 16n, x1) : {Sp.Read.u32(Ob.Four(U32{Wo.cat(8n, 24n, a, _)}, r)) == Some{Dc.Wasm.Decoded{U32{Wo.cat(8n, 24n, a, _)}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      %Wo.cat.eta(8n, 8n, x2) : {Sp.Read.u32(Ob.Four(U32{Wo.cat(8n, 24n, a, Wo.cat(8n, 16n, b, _))}, r)) == Some{Dc.Wasm.Decoded{U32{Wo.cat(8n, 24n, a, Wo.cat(8n, 16n, b, _))}, r}} : Maybe<&2, Dc.Wasm.Decoded<U32>>}
      read.u32.of(a, b, c, d, r)

def read.take(xs: Bs(), +r: Bs()) -> {Sp.Read.take(F.len(xs), Pt.app(xs, r)) == Some{Dc.Wasm.Decoded{xs, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Maybe<&2, Dc.Wasm.Decoded<Bs()>>, m => Dc.Wasm.decode.map(Bs(), Bs(), ys => Con{b, ys}, m),
        Sp.Read.take(F.len(rest), Pt.app(rest, r)), Some{Dc.Wasm.Decoded{rest, r}}, read.take(rest, r))

# Division by powers of two
# -------------------------

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 2n+k, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

def mul.double(q: Nat, +b: Nat) -> {Nat.mul(q, Nat.double(b)) == Nat.add(Nat.mul(q, b), Nat.mul(q, b)) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++p:
      +x = Nat.mul(p, b)
      %Equal.sym(Nat, Nat.mul(p, Nat.double(b)), Nat.add(x, x), mul.double(p, b)) : {Nat.add(Nat.double(b), _) == Nat.add(Nat.add(b, x), Nat.add(b, x)) : Nat}
      %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Q.twice(b)) : {Nat.add(_, Nat.add(x, x)) == Nat.add(Nat.add(b, x), Nat.add(b, x)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(b, b), Nat.add(x, x)), Nat.add(b, Nat.add(b, Nat.add(x, x))), Kt.add.assoc(b, b, Nat.add(x, x))) : {_ == Nat.add(Nat.add(b, x), Nat.add(b, x)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(b, x), Nat.add(b, x)), Nat.add(b, Nat.add(x, Nat.add(b, x))), Kt.add.assoc(b, x, Nat.add(b, x))) : {Nat.add(b, Nat.add(b, Nat.add(x, x))) == _ : Nat}
      Equal.cong(Nat, Nat, k => Nat.add(b, k), Nat.add(b, Nat.add(x, x)), Nat.add(x, Nat.add(b, x)), Kt.add.swap(x, b, x))

def double.le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n +q:
      Kt.le.of_zero(Nat.double(q))
    case 1n++p 0n:
      K.ff({Nat.is_le(2n+Nat.double(p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      double.le(p, q, h)

def bit.le(c: Bool, +r: Nat, +bp: Nat, h: {Nat.is_le(r, bp) == True{} : Bool}) -> {Nat.is_le(Q.bit(c, r), 1n+Nat.double(bp)) == True{} : Bool}:
  match c:
    case False{}:
      Kt.le.succ(Nat.double(r), Nat.double(bp), double.le(r, bp, h))
    case True{}:
      double.le(r, bp, h)

def div.bit.of(+c: Bool, +x: Nat, +bp: Nat, i: Dv.Is(x, Nat.div(x, 1n+bp), bp, Nat.mod(x, 1n+bp))) -> {Nat.div(Q.bit(c, x), 2n+Nat.double(bp)) == Nat.div(x, 1n+bp) : Nat}:
  (e, l) = i
  +q = Nat.div(x, 1n+bp)
  +r = Nat.mod(x, 1n+bp)
  +eq = Equal.trans(Nat, Q.bit(c, x), Nat.add(Nat.add(Nat.mul(q, 1n+bp), Nat.mul(q, 1n+bp)), Q.bit(c, r)), Nat.add(Nat.mul(q, 2n+Nat.double(bp)), Q.bit(c, r)),
    Dv.more(c, x, Nat.mul(q, 1n+bp), r, e),
    Equal.cong(Nat, Nat, k => Nat.add(k, Q.bit(c, r)), Nat.add(Nat.mul(q, 1n+bp), Nat.mul(q, 1n+bp)), Nat.mul(q, 2n+Nat.double(bp)),
      Equal.sym(Nat, Nat.mul(q, 2n+Nat.double(bp)), Nat.add(Nat.mul(q, 1n+bp), Nat.mul(q, 1n+bp)), mul.double(q, 1n+bp))))
  K.p2.fst({Nat.div(Q.bit(c, x), 2n+Nat.double(bp)) == q : Nat}, {Nat.mod(Q.bit(c, x), 2n+Nat.double(bp)) == Q.bit(c, r) : Nat},
    Dv.divmod.of(Q.bit(c, x), q, 1n+Nat.double(bp), Q.bit(c, r), (eq, bit.le(c, r, bp, l))))

def div.bit(+c: Bool, +x: Nat, +bp: Nat) -> {Nat.div(Q.bit(c, x), 2n+Nat.double(bp)) == Nat.div(x, 1n+bp) : Nat}:
  div.bit.of(c, x, bp, Dv.divmod.is(x, bp))

def mul.one(x: Nat) -> {Nat.mul(x, 1n) == x : Nat}:
  match x:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, k => 1n+k, Nat.mul(p, 1n), p, mul.one(p))

def div.one(+x: Nat) -> {Nat.div(x, 1n) == x : Nat}:
  +eq = Equal.trans(Nat, x, Nat.mul(x, 1n), Nat.add(Nat.mul(x, 1n), 0n),
    Equal.sym(Nat, Nat.mul(x, 1n), x, mul.one(x)),
    Equal.sym(Nat, Nat.add(Nat.mul(x, 1n), 0n), Nat.mul(x, 1n), Kt.add.zero(Nat.mul(x, 1n))))
  K.p2.fst({Nat.div(x, 1n) == x : Nat}, {Nat.mod(x, 1n) == 0n : Nat}, Dv.divmod.of(x, x, 0n, 0n, (eq, {==})))

def twice.out(k: Nat, +n: Nat) -> {Nat.double(Lk.Nat.twice(k, n)) == Lk.Nat.twice(1n+k, n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      twice.out(p, Nat.double(n))

def pow2.pos.step(+kp: Nat, h: Sigma<&2, &2, Nat, p => {Lk.Nat.twice(kp, 1n) == 1n+p : Nat}>) -> Sigma<&2, &2, Nat, p => {Lk.Nat.twice(1n+kp, 1n) == 1n+p : Nat}>:
  (+p, e) = h
  (1n+Nat.double(p), Equal.trans(Nat, Lk.Nat.twice(1n+kp, 1n), Nat.double(Lk.Nat.twice(kp, 1n)), 2n+Nat.double(p),
    Equal.sym(Nat, Nat.double(Lk.Nat.twice(kp, 1n)), Lk.Nat.twice(1n+kp, 1n), twice.out(kp, 1n)),
    Equal.cong(Nat, Nat, m => Nat.double(m), Lk.Nat.twice(kp, 1n), 1n+p, e)))

def pow2.pos(k: Nat) -> Sigma<&2, &2, Nat, p => {Lk.Nat.twice(k, 1n) == 1n+p : Nat}>:
  match k:
    case 0n:
      (0n, {==})
    case 1n++kp:
      pow2.pos.step(kp, pow2.pos(kp))

def div.pow2.step(+kp: Nat, +x: Nat, h: Sigma<&2, &2, Nat, p => {Lk.Nat.twice(kp, 1n) == 1n+p : Nat}>, ih: {Nat.div(Q.half(x), Lk.Nat.twice(kp, 1n)) == Q.halved(kp, Q.half(x)) : Nat}) -> {Nat.div(x, Lk.Nat.twice(1n+kp, 1n)) == Q.halved(1n+kp, x) : Nat}:
  (+p, +e) = h
  %twice.out(kp, 1n) : {Nat.div(x, _) == Q.halved(kp, Q.half(x)) : Nat}
  %Equal.sym(Nat, Lk.Nat.twice(kp, 1n), 1n+p, e) : {Nat.div(x, Nat.double(_)) == Q.halved(kp, Q.half(x)) : Nat}
  %Q.halves(x) : {Nat.div(_, 2n+Nat.double(p)) == Q.halved(kp, Q.half(x)) : Nat}
  %Equal.sym(Nat, Nat.div(Q.bit(Q.odd(x), Q.half(x)), 2n+Nat.double(p)), Nat.div(Q.half(x), 1n+p), div.bit(Q.odd(x), Q.half(x), p)) : {_ == Q.halved(kp, Q.half(x)) : Nat}
  %e : {Nat.div(Q.half(x), _) == Q.halved(kp, Q.half(x)) : Nat}
  ih

def div.pow2(k: Nat, +x: Nat) -> {Nat.div(x, Lk.Nat.twice(k, 1n)) == Q.halved(k, x) : Nat}:
  match k:
    case 0n:
      div.one(x)
    case 1n++kp:
      div.pow2.step(kp, x, pow2.pos(kp), div.pow2(kp, Q.half(x)))

def halved.half(b: Nat, +x: Nat) -> {Q.halved(b, Q.half(x)) == Q.half(Q.halved(b, x)) : Nat}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      halved.half(p, Q.half(x))

def halved.add(a: Nat, +b: Nat, +x: Nat) -> {Q.halved(a, Q.halved(b, x)) == Q.halved(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %halved.half(b, x) : {Q.halved(p, _) == Q.halved(Nat.add(p, b), Q.half(x)) : Nat}
      halved.add(p, b, Q.half(x))

def hi32.eq(+m: Nat) -> {Ob.Nat.hi32(m) == U32.from_nat(Q.halved(32n, m)) : U32}:
  %Equal.sym(Nat, Nat.div(m, 256n), Q.halved(8n, m), div.pow2(8n, m)) : {U32.from_nat(Nat.div(Nat.div(Nat.div(_, 256n), 256n), 256n)) == U32.from_nat(Q.halved(32n, m)) : U32}
  %Equal.sym(Nat, Nat.div(Q.halved(8n, m), 256n), Q.halved(8n, Q.halved(8n, m)), div.pow2(8n, Q.halved(8n, m))) : {U32.from_nat(Nat.div(Nat.div(_, 256n), 256n)) == U32.from_nat(Q.halved(32n, m)) : U32}
  %Equal.sym(Nat, Q.halved(8n, Q.halved(8n, m)), Q.halved(16n, m), halved.add(8n, 8n, m)) : {U32.from_nat(Nat.div(Nat.div(_, 256n), 256n)) == U32.from_nat(Q.halved(32n, m)) : U32}
  %Equal.sym(Nat, Nat.div(Q.halved(16n, m), 256n), Q.halved(8n, Q.halved(16n, m)), div.pow2(8n, Q.halved(16n, m))) : {U32.from_nat(Nat.div(_, 256n)) == U32.from_nat(Q.halved(32n, m)) : U32}
  %Equal.sym(Nat, Q.halved(8n, Q.halved(16n, m)), Q.halved(24n, m), halved.add(8n, 16n, m)) : {U32.from_nat(Nat.div(_, 256n)) == U32.from_nat(Q.halved(32n, m)) : U32}
  %Equal.sym(Nat, Nat.div(Q.halved(24n, m), 256n), Q.halved(8n, Q.halved(24n, m)), div.pow2(8n, Q.halved(24n, m))) : {U32.from_nat(_) == U32.from_nat(Q.halved(32n, m)) : U32}
  Equal.cong(Nat, U32, k => U32.from_nat(k), Q.halved(8n, Q.halved(24n, m)), Q.halved(32n, m), halved.add(8n, 24n, m))

# 64-bit size roundtrip
# ---------------------

def fits.unhalf(k: Nat, +w: Nat, +x: Nat, h: {Nw.fits(w, Q.halved(k, x)) == True{} : Bool}) -> {Nw.fits(Nat.add(k, w), x) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++kp:
      +g = {fits.unhalf(kp, w, Q.half(x), h) : {Nw.fits(Nat.add(kp, w), Q.half(x)) == True{} : Bool}}
      %Q.halves(x) : {Nw.fits(1n+Nat.add(kp, w), _) == True{} : Bool}
      Q.fits.bit(Q.odd(x), Q.half(x), Nat.add(kp, w), g)

def fits.halved(k: Nat, +w: Nat, +x: Nat, h: {Nw.fits(Nat.add(k, w), x) == True{} : Bool}) -> {Nw.fits(w, Q.halved(k, x)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++kp:
      fits.halved(kp, w, Q.half(x), Q.fits.half(x, Nat.add(kp, w), h))

def fits.div128(+x: Nat, h: {Nw.fits(32n, Nat.div(x, 128n)) == True{} : Bool}) -> {Nw.fits(64n, x) == True{} : Bool}:
  +g = {(%div.pow2(7n, x) : {Nw.fits(32n, _) == True{} : Bool}; h) : {Nw.fits(32n, Q.halved(7n, x)) == True{} : Bool}}
  Nw.fits.more(39n, 25n, x, fits.unhalf(7n, 32n, x, g))

def to.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) -> {Nw.to(Nat.add(n, m), Wo.cat(n, m, a, b)) == Nat.add(Nw.to(n, a), Lk.Nat.twice(n, Nw.to(m, b))) : Nat}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, Nw.to(Nat.add(p, m), Wo.cat(p, m, t, b)), Nat.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b))), to.cat(p, m, t, b)) : {Nat.double(_) == Nat.add(Nat.double(Nw.to(p, t)), Lk.Nat.twice(1n+p, Nw.to(m, b))) : Nat}
      %twice.out(p, Nw.to(m, b)) : {Nat.double(Nat.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b)))) == Nat.add(Nat.double(Nw.to(p, t)), _) : Nat}
      double.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b)))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, Nw.to(Nat.add(p, m), Wo.cat(p, m, t, b)), Nat.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b))), to.cat(p, m, t, b)) : {1n+Nat.double(_) == 1n+Nat.add(Nat.double(Nw.to(p, t)), Lk.Nat.twice(1n+p, Nw.to(m, b))) : Nat}
      %twice.out(p, Nw.to(m, b)) : {1n+Nat.double(Nat.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b)))) == 1n+Nat.add(Nat.double(Nw.to(p, t)), _) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.double(Nat.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b)))), Nat.add(Nat.double(Nw.to(p, t)), Nat.double(Lk.Nat.twice(p, Nw.to(m, b)))), double.add(Nw.to(p, t), Lk.Nat.twice(p, Nw.to(m, b))))

def high.from(k: Nat, +w: Nat, +x: Nat) -> {Sd.Word.high(k, w, Nw.from(Nat.add(k, w), x)) == Nw.from(w, Q.halved(k, x)) : Word(w)}:
  match k:
    case 0n:
      {==}
    case 1n++kp:
      %Equal.sym(Word(1n+Nat.add(kp, w)), Nw.from(1n+Nat.add(kp, w), x), WCon{Q.odd(x), Nw.from(Nat.add(kp, w), Q.half(x))}, Q.from.half(x, Nat.add(kp, w))) : {Sd.Word.high(1n+kp, w, _) == Nw.from(w, Q.halved(kp, Q.half(x))) : Word(w)}
      high.from(kp, w, Q.half(x))

def u64.roundtrip(+m: Nat, +h: {Nw.fits(64n, m) == True{} : Bool}) -> {Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(Ob.Nat.hi32(m)))) == m : Nat}:
  %Equal.sym(U32, Ob.Nat.hi32(m), U32.from_nat(Q.halved(32n, m)), hi32.eq(m)) : {Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(_))) == m : Nat}
  %Equal.sym(U32, U32.from_nat(m), U32{Nw.from(32n, m)}, Nw.u32.from(m)) : {Nat.add(U32.to_nat(_), Lk.Nat.twice(32n, U32.to_nat(U32.from_nat(Q.halved(32n, m))))) == m : Nat}
  %Equal.sym(U32, U32.from_nat(Q.halved(32n, m)), U32{Nw.from(32n, Q.halved(32n, m))}, Nw.u32.from(Q.halved(32n, m))) : {Nat.add(Nw.to(32n, Nw.from(32n, m)), Lk.Nat.twice(32n, U32.to_nat(_))) == m : Nat}
  %Nw.low(m, 32n, 32n) : {Nat.add(Nw.to(32n, _), Lk.Nat.twice(32n, Nw.to(32n, Nw.from(32n, Q.halved(32n, m))))) == m : Nat}
  %high.from(32n, 32n, m) : {Nat.add(Nw.to(32n, Sd.Word.low(32n, 32n, Nw.from(64n, m))), Lk.Nat.twice(32n, Nw.to(32n, _))) == m : Nat}
  %to.cat(32n, 32n, Sd.Word.low(32n, 32n, Nw.from(64n, m)), Sd.Word.high(32n, 32n, Nw.from(64n, m))) : {_ == m : Nat}
  %Equal.sym(Word(64n), Wo.cat(32n, 32n, Sd.Word.low(32n, 32n, Nw.from(64n, m)), Sd.Word.high(32n, 32n, Nw.from(64n, m))), Nw.from(64n, m), Wo.cat.eta(32n, 32n, Nw.from(64n, m))) : {Nw.to(64n, _) == m : Nat}
  Nw.fits.eq(64n, m, h)

# Reading function bodies
# -----------------------

def read.body(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b), +f: {Nw.fits(64n, Ob.Body.room(b)) == True{} : Bool}) ->
  {Sp.Read.body(Ob.Body.bytes(b, t, r)) == Some{Dc.Wasm.Decoded{Sp.Body.code(b, t), r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}:
  match b:
    case Ob.Body{+y, +m, +ps}:
      +c = Ob.Parts.bytes(ps, t, Nil{})
      +r3 = Ob.Parts.bytes(ps, t, r)
      +r2 = Ob.Four(0, r3)
      +r1 = Ob.Four(Ob.Body.arity(y), r2)
      +r0 = Ob.Four(Ob.Nat.hi32(m), r1)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Sp.Read.u32(Ob.Four(U32.from_nat(m), r0)), Some{Dc.Wasm.Decoded{U32.from_nat(m), r0}}, read.u32(U32.from_nat(m), r0)) :
        {Dc.Wasm.decode.bind(U32, Bs(), _, lo => s1 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s1), hi => s2 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s2), _ => s3 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s3), _ => s4 => Sp.Read.take(Nat.add(U32.to_nat(lo), Lk.Nat.twice(32n, U32.to_nat(hi))), s4))))) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Sp.Read.u32(r0), Some{Dc.Wasm.Decoded{Ob.Nat.hi32(m), r1}}, read.u32(Ob.Nat.hi32(m), r1)) :
        {Dc.Wasm.decode.bind(U32, Bs(), _, hi => s2 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s2), _ => s3 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s3), _ => s4 => Sp.Read.take(Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(hi))), s4)))) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Sp.Read.u32(r1), Some{Dc.Wasm.Decoded{Ob.Body.arity(y), r2}}, read.u32(Ob.Body.arity(y), r2)) :
        {Dc.Wasm.decode.bind(U32, Bs(), _, _ => s3 => Dc.Wasm.decode.bind(U32, Bs(), Sp.Read.u32(s3), _ => s4 => Sp.Read.take(Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(Ob.Nat.hi32(m)))), s4))) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<U32>>, Sp.Read.u32(r2), Some{Dc.Wasm.Decoded{0, r3}}, read.u32(0, r3)) :
        {Dc.Wasm.decode.bind(U32, Bs(), _, _ => s4 => Sp.Read.take(Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(Ob.Nat.hi32(m)))), s4)) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      %Equal.sym(Nat, Nat.add(U32.to_nat(U32.from_nat(m)), Lk.Nat.twice(32n, U32.to_nat(Ob.Nat.hi32(m)))), m, u64.roundtrip(m, Nw.fits.part(16n, 64n, m, f))) :
        {Sp.Read.take(_, r3) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      %Equal.sym(Bs(), r3, Pt.app(c, r), Oj.parts.app(ps, t, Nil{}, r)) : {Sp.Read.take(m, _) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      +clen = Equal.trans(Nat, F.len(c), Nat.add(Parts.size(ps), 0n), m, parts.len(ps, t, Nil{}), Equal.trans(Nat, Nat.add(Parts.size(ps), 0n), Parts.size(ps), m, Kt.add.zero(Parts.size(ps)), Equal.sym(Nat, m, Parts.size(ps), h)))
      %clen : {Sp.Read.take(_, Pt.app(c, r)) == Some{Dc.Wasm.Decoded{c, r}} : Maybe<&2, Dc.Wasm.Decoded<Bs()>>}
      read.take(c, r)

def read.bodies(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +r: Bs(), h: All.sized(ss), +f: {Nw.fits(64n, Nu.Slots.size(ss)) == True{} : Bool}) ->
  {Sp.Read.bodies(List.length(&2, Nu.Slot, ss), Nu.Slots.code(ss, rt, ps, l, r)) == Some{Dc.Wasm.Decoded{Codes(ss, rt, ps, l), r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, b) = h
      +y = Nu.Slot.body(s)
      +t = Nu.Slot.rows(s, rt, ps, l)
      +tail = Nu.Slots.code(rest, rt, ps, l, r)
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Sp.Read.body(Ob.Body.bytes(y, t, tail)), Some{Dc.Wasm.Decoded{Sp.Body.code(y, t), tail}},
        read.body(y, t, tail, a, Nw.fits.add(64n, Ob.Body.room(y), Nu.Slots.size(rest), f))) :
        {Dc.Wasm.decode.bind(Bs(), List<&2, Bs()>, _, c => s0 => Dc.Wasm.decode.map(List<&2, Bs()>, List<&2, Bs()>, cs => Con{c, cs}, Sp.Read.bodies(List.length(&2, Nu.Slot, rest), s0))) == Some{Dc.Wasm.Decoded{Con{Sp.Body.code(y, t), Codes(rest, rt, ps, l)}, r}} : Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>}
      Equal.cong(Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>, Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>, m => Dc.Wasm.decode.map(List<&2, Bs()>, List<&2, Bs()>, cs => Con{Sp.Body.code(y, t), cs}, m),
        Sp.Read.bodies(List.length(&2, Nu.Slot, rest), tail), Some{Dc.Wasm.Decoded{Codes(rest, rt, ps, l), r}},
        read.bodies(rest, rt, ps, l, r, b, Nw.fits.part(Ob.Body.room(y), 64n, Nu.Slots.size(rest), f)))

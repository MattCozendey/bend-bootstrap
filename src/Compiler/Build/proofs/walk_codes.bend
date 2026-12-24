# Build: the codes of a module (size and append properties)
# =========================================================
#
# Each function body is [u32 code_size, u32 arity, code_bytes...]. A body that Object made
# has the exact byte count of its parts (Sized), so Body.bytes has length Body.room(b) = 8 + m
# and appends cleanly before any trailing bytes r.

import Base
import ../../shared/bytes.bend as By
import ../../shared/wasm/kit.bend as Kt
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
      Equal.cong(Bs(), Bs(), x => Ob.Four(U32.from_nat(m), Ob.Four(Ob.Body.arity(y), x)), Ob.Parts.bytes(ps, t, r), Pt.app(Ob.Parts.bytes(ps, t, Nil{}), r), Oj.parts.app(ps, t, Nil{}, r))

# how many bytes they are
def body.room(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b)) -> {F.len(Ob.Body.bytes(b, t, r)) == Nat.add(Ob.Body.room(b), F.len(r)) : Nat}:
  match b:
    case Ob.Body{+y, +m, +ps}:
      +s = Ob.Parts.bytes(ps, t, r)
      %Equal.sym(Nat, F.len(s), Nat.add(Parts.size(ps), F.len(r)), parts.len(ps, t, r)) : {8n+_ == Nat.add(8n+m, F.len(r)) : Nat}
      %h : {8n+Nat.add(_, F.len(r)) == Nat.add(8n+m, F.len(r)) : Nat}
      Equal.sym(Nat, Nat.add(8n+m, F.len(r)), 8n+Nat.add(m, F.len(r)), Kt.add.assoc(8n, m, F.len(r)))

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

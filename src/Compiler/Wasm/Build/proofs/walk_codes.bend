# Build: the codes of a module, read back
# =======================================
#
# The functions of a program are in the section of the codes one after the other, each with
# its size (Nu.Slots.code). A body that Object made has the size of its bytes (Sized), so
# the decoder cuts the section into the bytes of each function.

import Base
import ../../../../Wasm/shared/decode.bend as Dc
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as Kt
import ../../../../Shared/proofs/num.bend as Nw
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/parts.bend as Pt
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../Module/proof.bend as Mp
import ../../Link/impl.bend as Lk
import ../../Link/numbers.bend as Nu
import ../../Link/proofs/object.bend as Oj
import ../spec.bend as Sp
import ./walk_homes.bend as H
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/arith.bend as A

def Bs() -> Data:
  List<&2, Word(8n)>

# Sizes
# -----

def Parts.size(ps: List<&2, Ob.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{p, rest}:
      Nat.add(Ob.Part.size(p), Parts.size(rest))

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
      Kt.P2(Sized(Nu.Slot.body(s)), All.sized(rest))

# the bytes of a part, before r, are so many: z
def part.len(+z: Nat, +rest: List<&2, Ob.Part>, +t: Ob.Rows, +s: Bs(), +r: Bs(), e: {Sd.Name.len(s) == Nat.add(z, Sd.Name.len(r)) : Nat}, h: {Sd.Name.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Parts.size(rest), Sd.Name.len(s)) : Nat}) -> {Sd.Name.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Nat.add(z, Parts.size(rest)), Sd.Name.len(r)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(z, Parts.size(rest)), Sd.Name.len(r)), Nat.add(Parts.size(rest), Nat.add(z, Sd.Name.len(r))), A.add.turn(z, Parts.size(rest), Sd.Name.len(r))) : {Sd.Name.len(Ob.Parts.bytes(rest, t, s)) == _ : Nat}
  %e : {Sd.Name.len(Ob.Parts.bytes(rest, t, s)) == Nat.add(Parts.size(rest), _) : Nat}
  h

# the size does not depend on the numbers in t
def parts.len(ps: List<&2, Ob.Part>, +t: Ob.Rows, +r: Bs()) -> {Sd.Name.len(Ob.Parts.bytes(ps, t, r)) == Nat.add(Parts.size(ps), Sd.Name.len(r)) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Ob.Part.byte{+b}, +rest}:
      part.len(1n, rest, t, By.Put(b, r), r, {==}, parts.len(rest, t, By.Put(b, r)))
    case Con{Ob.Part.two{+y}, +rest}:
      part.len(2n, rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), r)), r, {==}, parts.len(rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), r))))
    case Con{Ob.Part.three{+y}, +rest}:
      +t1 = By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, 16n), r)))
      part.len(3n, rest, t, t1, r, {==}, parts.len(rest, t, t1))
    case Con{Ob.Part.half{+y0, +y1, +y2, +y3}, +rest}:
      +t2 = Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r))))
      part.len(16n, rest, t, t2, r, {==}, parts.len(rest, t, t2))
    case Con{Ob.Part.pair{+y0, +y1}, +rest}:
      part.len(8n, rest, t, Ob.Four(y1, Ob.Four(y0, r)), r, {==}, parts.len(rest, t, Ob.Four(y1, Ob.Four(y0, r))))
    case Con{Ob.Part.four{+w}, +rest}:
      part.len(4n, rest, t, Ob.Four(w, r), r, {==}, parts.len(rest, t, Ob.Four(w, r)))
    case Con{Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}, +rest}:
      +t3 = Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))))))
      part.len(32n, rest, t, t3, r, {==}, parts.len(rest, t, t3))
    case Con{Ob.Part.fn{+s, +p, +u}, +rest}:
      +m = Ob.Leb4(Ob.Rows.fn(s, p, u, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.kind{+p}, +rest}:
      +m = Ob.Leb4(Ob.Rows.kind(p, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.fn_low{+s, +p, +u}, +rest}:
      +m = Ob.Low4(Ob.Rows.fn(s, p, u, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.kind_low{+p}, +rest}:
      +m = Ob.Low4(Ob.Rows.kind(p, t), r)
      part.len(4n, rest, t, m, r, {==}, parts.len(rest, t, m))
    case Con{Ob.Part.ctor{+p, +flags, +lo}, +rest}:
      +m = Ob.Ctor.bytes(Em.Hi(Ob.Rows.kind(p, t), flags), lo, r)
      part.len(10n, rest, t, m, r, {==}, parts.len(rest, t, m))

# One function
# ------------

# the bytes of b are its code after the size, before any r
def body.sized(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b)) -> {Ob.Body.bytes(b, t, r) == F.Sized(Sp.Body.code(b, t), r) : Bs()}:
  match b:
    case Ob.Body{_, +m, +ps}:
      +c = Ob.Parts.bytes(ps, t, Nil{})
      +e = {Equal.trans(Nat, m, Parts.size(ps), Sd.Name.len(c), h, Equal.sym(Nat, Sd.Name.len(c), Parts.size(ps), (%Kt.add.zero(Parts.size(ps)) : {Sd.Name.len(c) == _ : Nat}; parts.len(ps, t, Nil{})))) : {m == Sd.Name.len(c) : Nat}}
      %e : {Ob.Body.bytes(b, t, r) == L.Uleb(U32.from_nat(_), Pt.app(c, r)) : Bs()}
      Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(m), x), Ob.Parts.bytes(ps, t, r), Pt.app(c, r), Oj.parts.app(ps, t, Nil{}, r))

def body.app(+b: Ob.Body, +t: Ob.Rows, +r: Bs(), +h: Sized(b)) -> {Ob.Body.bytes(b, t, r) == Pt.app(Ob.Body.bytes(b, t, Nil{}), r) : Bs()}:
  +c = Sp.Body.code(b, t)
  %Equal.sym(Bs(), Ob.Body.bytes(b, t, r), F.Sized(c, r), body.sized(b, t, r, h)) : {_ == Pt.app(Ob.Body.bytes(b, t, Nil{}), r) : Bs()}
  %Equal.sym(Bs(), Ob.Body.bytes(b, t, Nil{}), F.Sized(c, Nil{}), body.sized(b, t, Nil{}, h)) : {F.Sized(c, r) == Pt.app(_, r) : Bs()}
  %Pt.uleb(U32.from_nat(Sd.Name.len(c)), Pt.app(c, Nil{}), r) : {F.Sized(c, r) == _ : Bs()}
  %Equal.sym(Bs(), Pt.app(c, Nil{}), c, Kt.app.nil(Word(8n), c)) : {F.Sized(c, r) == L.Uleb(U32.from_nat(Sd.Name.len(c)), Pt.app(_, r)) : Bs()}
  {==}

# how many bytes they are
def body.room(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b)) -> {Sd.Name.len(Ob.Body.bytes(b, t, r)) == Nat.add(Ob.Body.room(b), Sd.Name.len(r)) : Nat}:
  match b:
    case Ob.Body{_, +m, +ps}:
      -t1 = Nat.add(Nat.add(Ob.Uleb.size(m), m), Sd.Name.len(r))
      +s = Ob.Parts.bytes(ps, t, r)
      %Mp.uleb.len(m, s) : {_ == t1 : Nat}
      %Equal.sym(Nat, Sd.Name.len(s), Nat.add(Parts.size(ps), Sd.Name.len(r)), parts.len(ps, t, r)) : {Nat.add(Ob.Uleb.size(m), _) == t1 : Nat}
      %h : {Nat.add(Ob.Uleb.size(m), Nat.add(_, Sd.Name.len(r))) == t1 : Nat}
      Equal.sym(Nat, t1, Nat.add(Ob.Uleb.size(m), Nat.add(m, Sd.Name.len(r))), Kt.add.assoc(Ob.Uleb.size(m), m, Sd.Name.len(r)))

# All functions
# -------------

# the codes of the functions ss, without their sizes
def Codes(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked) -> List<&2, Bs()>:
  match ss:
    case Nil{}:
      ss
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
      +t1 = Ob.Body.bytes(y, t, Nil{})
      +c = Nu.Slots.code(rest, rt, ps, l, Nil{})
      -t3 = Ob.Body.bytes(y, t, c)
      -t2 = Pt.app(t1, Pt.app(c, r))
      %Equal.sym(Bs(), Nu.Slots.code(rest, rt, ps, l, r), Pt.app(c, r), code.app(rest, rt, ps, l, r, b)) : {Ob.Body.bytes(y, t, _) == Pt.app(t3, r) : Bs()}
      %Equal.sym(Bs(), Ob.Body.bytes(y, t, Pt.app(c, r)), t2, body.app(y, t, Pt.app(c, r), a)) : {_ == Pt.app(t3, r) : Bs()}
      %Equal.sym(Bs(), t3, Pt.app(t1, c), body.app(y, t, c, a)) : {t2 == Pt.app(_, r) : Bs()}
      Equal.sym(Bs(), Pt.app(Pt.app(t1, c), r), t2, Kt.app.assoc(Word(8n), t1, c, r))

# Slots.size says how many bytes they are
def code.len(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, h: All.sized(ss)) -> {Nu.Slots.size(ss) == Sd.Name.len(Nu.Slots.code(ss, rt, ps, l, Nil{})) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, b) = h
      +y = Nu.Slot.body(s)
      -t1 = Nat.add(Ob.Body.room(y), Nu.Slots.size(rest))
      +t = Nu.Slot.rows(s, rt, ps, l)
      +c = Nu.Slots.code(rest, rt, ps, l, Nil{})
      %Equal.sym(Nat, Sd.Name.len(Ob.Body.bytes(y, t, c)), Nat.add(Ob.Body.room(y), Sd.Name.len(c)), body.room(y, t, c, a)) : {t1 == _ : Nat}
      %code.len(rest, rt, ps, l, b) : {t1 == Nat.add(Ob.Body.room(y), _) : Nat}
      {==}

# each function has a byte or more
def code.count(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, h: All.sized(ss)) -> Kt.Yes(Nat.is_le(List.length(&2, Nu.Slot, ss), Sd.Name.len(Nu.Slots.code(ss, rt, ps, l, Nil{})))):
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, b) = h
      +t1 = Nu.Slot.rows(s, rt, ps, l)
      +c = Sp.Body.code(Nu.Slot.body(s), t1)
      +m = Nu.Slots.code(rest, rt, ps, l, Nil{})
      %Equal.sym(Bs(), Ob.Body.bytes(Nu.Slot.body(s), t1, m), F.Sized(c, m), body.sized(Nu.Slot.body(s), t1, m, a)) : Kt.Yes(Nat.is_le(1n+List.length(&2, Nu.Slot, rest), Sd.Name.len(_)))
      It.more.le(List.length(&2, Nu.Slot, rest), F.Sized(c, m), Pt.app(c, m), It.more.uleb(U32.from_nat(Sd.Name.len(c)), Pt.app(c, m)),
        Kt.le.trans(List.length(&2, Nu.Slot, rest), Sd.Name.len(m), Sd.Name.len(Pt.app(c, m)), code.count(rest, rt, ps, l, b), F.app.le.r(c, m)))

# Reading
# -------

def Item() -> Data:
  Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>

def items(+f: Nat, n: Nat, bs: Bs()) -> Item():
  Dc.Wasm.decode.items(~Bs(), ~(g => b => Dc.Wasm.decode.bytes(b)), f, n, bs)

# lim: how many bytes the section has at most
def codes.read(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +f: Nat, +lim: Nat, h: All.sized(ss), +e: Kt.Yes(Nw.fits(32n, lim)), +g: Kt.Yes(Nat.is_le(Sd.Name.len(Nu.Slots.code(ss, rt, ps, l, Nil{})), lim))) ->
  {items(f, List.length(&2, Nu.Slot, ss), Nu.Slots.code(ss, rt, ps, l, Nil{})) == L.Got(List<&2, Bs()>, Codes(ss, rt, ps, l), Nil{}) : Item()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (+a, b) = h
      -t2 = List.length(&2, Nu.Slot, rest)
      +y = Nu.Slot.body(s)
      +t = Nu.Slot.rows(s, rt, ps, l)
      +c = Sp.Body.code(y, t)
      -t1 = L.Got(List<&2, Bs()>, Con{c, Codes(rest, rt, ps, l)}, Nil{})
      +m = Nu.Slots.code(rest, rt, ps, l, Nil{})
      +q = {body.sized(y, t, m, a) : {Ob.Body.bytes(y, t, m) == F.Sized(c, m) : Bs()}}
      +g2 = {(%q : Kt.Yes(Nat.is_le(Sd.Name.len(_), lim)); g) : Kt.Yes(Nat.is_le(Sd.Name.len(F.Sized(c, m)), lim))}
      %Equal.sym(Bs(), Ob.Body.bytes(y, t, m), F.Sized(c, m), q) : {items(f, 1n+t2, _) == t1 : Item()}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Dc.Wasm.decode.bytes(F.Sized(c, m)), L.Got(Bs(), c, m), It.bytes(c, m, Nw.fits.le(32n, Sd.Name.len(c), lim, Kt.le.trans(Sd.Name.len(c), Sd.Name.len(F.Sized(c, m)), lim, F.sized.le(c, m), g2), e))) :
        {Dc.Wasm.decode.bind(Bs(), List<&2, Bs()>, _, x => r => Dc.Wasm.decode.cons(Bs(), x, items(f, t2, r))) == t1 : Item()}
      %codes.read(rest, rt, ps, l, f, lim, b, e, Kt.le.trans(Sd.Name.len(m), Sd.Name.len(F.Sized(c, m)), lim, F.sized.le.r(c, m), g2)) : {Dc.Wasm.decode.cons(Bs(), c, items(f, t2, m)) == Dc.Wasm.decode.cons(Bs(), c, _) : Item()}
      {==}

# FACT: the content of the section of the codes, read back
def codes.section(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: All.sized(ss), +n: Kt.Yes(Nw.fits(32n, List.length(&2, Nu.Slot, ss))), +e: Kt.Yes(Nw.fits(32n, Sd.Name.len(Nu.Slots.code(ss, rt, ps, l, Nil{}))))) ->
  {Sp.Codes.section(L.Uleb(U32.from_nat(List.length(&2, Nu.Slot, ss)), Nu.Slots.code(ss, rt, ps, l, Nil{}))) == Some{Codes(ss, rt, ps, l)} : Maybe<&2, List<&2, Bs()>>}:
  +c = Nu.Slots.code(ss, rt, ps, l, Nil{})
  It.listed(Bs(), k => r => items(0n, k, r), List.length(&2, Nu.Slot, ss), c, Codes(ss, rt, ps, l), n, code.count(ss, rt, ps, l, h), codes.read(ss, rt, ps, l, 0n, Sd.Name.len(c), h, e, Kt.le.refl(Sd.Name.len(c))))

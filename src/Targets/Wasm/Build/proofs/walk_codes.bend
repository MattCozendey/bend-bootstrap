# Build: the codes of a module, read back
# =======================================
#
# The functions of a program are in the section of the codes one after the other, each with
# its size (Nu.Slots.code). A body that Object made has the size of its bytes (Sized), so
# the decoder cuts the section into the bytes of each function.

import Base
import ../../Model/shared/decode.bend as Dc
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
import ../../../../Compiler/Build/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nms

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
    case Con{Ob.Part.two{+y}, +rest}:
      part.len(2n, rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), r)), r, {==}, parts.len(rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), r))))
    case Con{Ob.Part.three{+y}, +rest}:
      part.len(3n, rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, Nms.n16()), r))), r, {==}, parts.len(rest, t, By.Put(y, By.Put(U32.shrn(y, 8n), By.Put(U32.shrn(y, Nms.n16()), r)))))
    case Con{Ob.Part.half{+y0, +y1, +y2, +y3}, +rest}:
      part.len(Nms.n16(), rest, t, Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r)))), r, {==}, parts.len(rest, t, Ob.Four(y3, Ob.Four(y2, Ob.Four(y1, Ob.Four(y0, r))))))
    case Con{Ob.Part.pair{+y0, +y1}, +rest}:
      part.len(8n, rest, t, Ob.Four(y1, Ob.Four(y0, r)), r, {==}, parts.len(rest, t, Ob.Four(y1, Ob.Four(y0, r))))
    case Con{Ob.Part.four{+w}, +rest}:
      part.len(4n, rest, t, Ob.Four(w, r), r, {==}, parts.len(rest, t, Ob.Four(w, r)))
    case Con{Ob.Part.eight{+a, +b, +c, +d, +e, +f, +g, +h}, +rest}:
      part.len(Nms.n32(), rest, t, Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r)))))))), r, {==}, parts.len(rest, t, Ob.Four(h, Ob.Four(g, Ob.Four(f, Ob.Four(e, Ob.Four(d, Ob.Four(c, Ob.Four(b, Ob.Four(a, r))))))))))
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
    case Ob.Body{+y, +m, +ps}:
      +c = Ob.Parts.bytes(ps, t, Nil{})
      +e = {Equal.trans(Nat, m, Parts.size(ps), F.len(c), h, Equal.sym(Nat, F.len(c), Parts.size(ps), Equal.trans(Nat, F.len(c), Nat.add(Parts.size(ps), 0n), Parts.size(ps), parts.len(ps, t, Nil{}), Kt.add.zero(Parts.size(ps))))) : {m == F.len(c) : Nat}}
      %e : {Ob.Body.bytes(Ob.Body{y, m, ps}, t, r) == L.Uleb(U32.from_nat(_), Pt.app(c, r)) : Bs()}
      Equal.cong(Bs(), Bs(), x => L.Uleb(U32.from_nat(m), x), Ob.Parts.bytes(ps, t, r), Pt.app(c, r), Oj.parts.app(ps, t, Nil{}, r))

def body.app(+b: Ob.Body, +t: Ob.Rows, +r: Bs(), +h: Sized(b)) -> {Ob.Body.bytes(b, t, r) == Pt.app(Ob.Body.bytes(b, t, Nil{}), r) : Bs()}:
  +c = Sp.Body.code(b, t)
  %Equal.sym(Bs(), Ob.Body.bytes(b, t, r), F.Sized(c, r), body.sized(b, t, r, h)) : {_ == Pt.app(Ob.Body.bytes(b, t, Nil{}), r) : Bs()}
  %Equal.sym(Bs(), Ob.Body.bytes(b, t, Nil{}), F.Sized(c, Nil{}), body.sized(b, t, Nil{}, h)) : {F.Sized(c, r) == Pt.app(_, r) : Bs()}
  %Pt.uleb(U32.from_nat(F.len(c)), Pt.app(c, Nil{}), r) : {F.Sized(c, r) == _ : Bs()}
  %Equal.sym(Bs(), Pt.app(c, Nil{}), c, Kt.app.nil(Word(8n), c)) : {F.Sized(c, r) == L.Uleb(U32.from_nat(F.len(c)), Pt.app(_, r)) : Bs()}
  {==}

# how many bytes they are
def body.room(b: Ob.Body, +t: Ob.Rows, +r: Bs(), h: Sized(b)) -> {F.len(Ob.Body.bytes(b, t, r)) == Nat.add(Ob.Body.room(b), F.len(r)) : Nat}:
  match b:
    case Ob.Body{+y, +m, +ps}:
      +s = Ob.Parts.bytes(ps, t, r)
      %Mp.uleb.len(m, s) : {_ == Nat.add(Nat.add(Ob.Uleb.size(m), m), F.len(r)) : Nat}
      %Equal.sym(Nat, F.len(s), Nat.add(Parts.size(ps), F.len(r)), parts.len(ps, t, r)) : {Nat.add(Ob.Uleb.size(m), _) == Nat.add(Nat.add(Ob.Uleb.size(m), m), F.len(r)) : Nat}
      %h : {Nat.add(Ob.Uleb.size(m), Nat.add(_, F.len(r))) == Nat.add(Nat.add(Ob.Uleb.size(m), m), F.len(r)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(Ob.Uleb.size(m), m), F.len(r)), Nat.add(Ob.Uleb.size(m), Nat.add(m, F.len(r))), Kt.add.assoc(Ob.Uleb.size(m), m, F.len(r)))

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

# each function has a byte or more
def code.count(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, h: All.sized(ss)) -> {Nat.is_le(List.length(&2, Nu.Slot, ss), F.len(Nu.Slots.code(ss, rt, ps, l, Nil{}))) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (a, b) = h
      +c = Sp.Body.code(Nu.Slot.body(s), Nu.Slot.rows(s, rt, ps, l))
      +m = Nu.Slots.code(rest, rt, ps, l, Nil{})
      %Equal.sym(Bs(), Ob.Body.bytes(Nu.Slot.body(s), Nu.Slot.rows(s, rt, ps, l), m), F.Sized(c, m), body.sized(Nu.Slot.body(s), Nu.Slot.rows(s, rt, ps, l), m, a)) : {Nat.is_le(1n+List.length(&2, Nu.Slot, rest), F.len(_)) == True{} : Bool}
      It.more.le(List.length(&2, Nu.Slot, rest), F.Sized(c, m), Pt.app(c, m), It.more.uleb(U32.from_nat(F.len(c)), Pt.app(c, m)),
        Kt.le.trans(List.length(&2, Nu.Slot, rest), F.len(m), F.len(Pt.app(c, m)), code.count(rest, rt, ps, l, b), F.app.le.r(c, m)))

# Reading
# -------

def Item() -> Data:
  Maybe<&2, Dc.Wasm.Decoded<List<&2, Bs()>>>

def items(+f: Nat, n: Nat, bs: Bs()) -> Item():
  Dc.Wasm.decode.items(~Bs(), ~(g => b => Dc.Wasm.decode.bytes(b)), f, n, bs)

# lim: how many bytes the section has at most
def codes.read(ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +f: Nat, +lim: Nat, h: All.sized(ss), +e: {Nw.fits(Nms.n32(), lim) == True{} : Bool}, +g: {Nat.is_le(F.len(Nu.Slots.code(ss, rt, ps, l, Nil{})), lim) == True{} : Bool}) ->
  {items(f, List.length(&2, Nu.Slot, ss), Nu.Slots.code(ss, rt, ps, l, Nil{})) == L.Got(List<&2, Bs()>, Codes(ss, rt, ps, l), Nil{}) : Item()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (+a, b) = h
      +y = Nu.Slot.body(s)
      +t = Nu.Slot.rows(s, rt, ps, l)
      +c = Sp.Body.code(y, t)
      +m = Nu.Slots.code(rest, rt, ps, l, Nil{})
      +q = {body.sized(y, t, m, a) : {Ob.Body.bytes(y, t, m) == F.Sized(c, m) : Bs()}}
      +g2 = {(%q : {Nat.is_le(F.len(_), lim) == True{} : Bool}; g) : {Nat.is_le(F.len(F.Sized(c, m)), lim) == True{} : Bool}}
      %Equal.sym(Bs(), Ob.Body.bytes(y, t, m), F.Sized(c, m), q) : {items(f, 1n+List.length(&2, Nu.Slot, rest), _) == L.Got(List<&2, Bs()>, Con{c, Codes(rest, rt, ps, l)}, Nil{}) : Item()}
      %Equal.sym(Maybe<&2, Dc.Wasm.Decoded<Bs()>>, Dc.Wasm.decode.bytes(F.Sized(c, m)), L.Got(Bs(), c, m), It.bytes(c, m, Nw.fits.le(Nms.n32(), F.len(c), lim, Kt.le.trans(F.len(c), F.len(F.Sized(c, m)), lim, F.sized.le(c, m), g2), e))) :
        {Dc.Wasm.decode.bind(Bs(), List<&2, Bs()>, _, x => r => Dc.Wasm.decode.cons(Bs(), x, items(f, List.length(&2, Nu.Slot, rest), r))) == L.Got(List<&2, Bs()>, Con{c, Codes(rest, rt, ps, l)}, Nil{}) : Item()}
      Equal.cong(Item(), Item(), x => Dc.Wasm.decode.cons(Bs(), c, x), items(f, List.length(&2, Nu.Slot, rest), m), L.Got(List<&2, Bs()>, Codes(rest, rt, ps, l), Nil{}),
        codes.read(rest, rt, ps, l, f, lim, b, e, Kt.le.trans(F.len(m), F.len(F.Sized(c, m)), lim, F.sized.le.r(c, m), g2)))

# FACT: the content of the section of the codes, read back
def codes.section(+ss: List<&2, Nu.Slot>, +rt: Ob.Obj, +ps: List<&2, Nu.Part>, +l: Lk.Linked, +h: All.sized(ss), +n: {Nw.fits(Nms.n32(), List.length(&2, Nu.Slot, ss)) == True{} : Bool}, +e: {Nw.fits(Nms.n32(), F.len(Nu.Slots.code(ss, rt, ps, l, Nil{}))) == True{} : Bool}) ->
  {Sp.Codes.section(L.Uleb(U32.from_nat(List.length(&2, Nu.Slot, ss)), Nu.Slots.code(ss, rt, ps, l, Nil{}))) == Some{Codes(ss, rt, ps, l)} : Maybe<&2, List<&2, Bs()>>}:
  +c = Nu.Slots.code(ss, rt, ps, l, Nil{})
  It.listed(Bs(), k => r => items(0n, k, r), List.length(&2, Nu.Slot, ss), c, Codes(ss, rt, ps, l), n, code.count(ss, rt, ps, l, h), codes.read(ss, rt, ps, l, 0n, F.len(c), h, e, Kt.le.refl(F.len(c))))

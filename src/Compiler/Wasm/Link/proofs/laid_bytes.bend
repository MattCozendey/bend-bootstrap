# Link: the slots of a linked program have the bytes of its functions
# ===================================================================
#
# Is: a function of the linker is a slot of a module: its type, its size and its code are
# those that Emit gives. types, code, size: so the lists are the same. type.le: no type is
# above the largest one.

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Module/proof.bend as Mp
import ../../shared/bytes.bend as By
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/leb.bend as L
import ../../shared/proofs/parts.bend as P
import ../../shared/proofs/func.bend as F
import ../../shared/proofs/items.bend as It
import ../../../Names/impl.bend as Nm
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./nums.bend as Nu
import ./low.bend as Lo
import ./object.bend as Oj
import ./slots.bend as Sl
import ./valid.bend as Va
import ./num_known.bend as Kn
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./laid.bend as La
import ../../../../Shared/proofs/split.bend as Sz

def Bs() -> Data:
  List<&2, Word(8n)>

# One slot
# --------

# the slot s of the linker is the slot t of a module, for the numbers of rt, ps and l
def Is(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  Sigma<&2, &2, Ob.Tables, tb => K.P2({Nb.Slot.rows(s, rt, ps, l) == Nu.Rows(Nu.Nums{rt, ps, l}, tb) : Ob.Rows}, Oj.One(Nb.Slot.body(s), Sl.Slot.body(t), Nu.Nums{rt, ps, l}, tb))>

def No.tabs() -> Ob.Tables:
  Ob.Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

# All slots
# ---------

def All(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(Is(s, La.Slot.of(s, hs), rt, ps, l), All(rest, hs, rt, ps, l))

# FACT: when each function of ss is one of the homes
def all(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +eh: {Nu.Homes(rt, ps) == Fd.Objs(hs) : List<&2, Nb.Part>}, k: Kn.Slots.known(ss, Nu.Homes(rt, ps))) -> All(ss, hs, rt, ps, l):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Nb.Slot.empty{}, +rest}:
      ((No.tabs(), ({\{Lk.Linked: _ => \{Lk.Homes: _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @l2: Lk.Linked -> {Lk.Rows.none() == Nu.Rows(Nu.Nums{rt, ps, l2}, No.tabs()) : Ob.Rows}}(l), Oj.filler(Nu.Nums{rt, ps, l}, No.tabs()))), all(rest, hs, rt, ps, l, eh, k))
    case Con{Nb.Slot.fn{+h, +u, +b}, +rest}:
      (k1, k2) = k
      ({\{Tuple: +o => \{Tuple: +ef => eb => {\{Tuple: +ts => \{Tuple: +et => +eo => (+n = {Nu.Nums{rt, ps, l} : Nu.Nums}; {\{Tuple: +t => \{Tuple: +e => one => (%Equal.sym(Maybe<&2, Hm.Ss()>, Fd.Find(hs, h), Some{ts}, et) : Is(Nb.Slot.fn{h, u, b}, La.Pick(_, u), rt, ps, l); %Equal.sym(Maybe<&2, Sl.Slot>, List.get(&2, Sl.Slot, ts, u), Some{t}, e) : Is(Nb.Slot.fn{h, u, b}, Maybe.default(&2, Sl.Slot, _, Sl.Slot.empty{}), rt, ps, l); (Oj.Obj.tabs(Hm.Obj(ts)), ((%Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(Nu.Homes(rt, ps), h), Some{Hm.Obj(ts)}, (%Equal.sym(Ob.Obj, Hm.Obj(ts), o, eo) : {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{_} : Maybe<&2, Ob.Obj>}; ef)) : {Lk.Linked.rows(Maybe.default(&2, Ob.Obj, _, rt), l) == Nu.Rows(Nu.Nums{rt, ps, l}, Oj.Obj.tabs(Hm.Obj(ts))) : Ob.Rows}; {\{Lk.Linked: _ => +ms => +ls => _ => _ => Equal.cong(Ob.Tables, Ob.Rows, t2 => Lk.Tables.rows(t2, ms, ls), Lk.Obj.tables(Hm.Obj(ts)), Oj.Obj.tabs(Hm.Obj(ts)), Hm.tabs.of(Hm.Obj(ts))); \{}} : @l22: Lk.Linked -> {Lk.Linked.rows(Hm.Obj(ts), l22) == Nu.Rows(Nu.Nums{rt, ps, l22}, Oj.Obj.tabs(Hm.Obj(ts))) : Ob.Rows}}(l)), one))); \{}}; \{}} : @q2: Hm.Is(ts, u, b, Nu.Nums{rt, ps, l}, Oj.Obj.tabs(Hm.Obj(ts))) -> Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l)}(Hm.at(Lk.Obj.bodies(Hm.Obj(ts)), ts, u, b, n, Oj.Obj.tabs(Hm.Obj(ts)), Hm.whole(ts, n), (%Equal.sym(Ob.Obj, Hm.Obj(ts), o, eo) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; eb)))); \{}}; \{}} : @q3: Fd.Is(hs, h, o) -> Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l)}(Fd.find(hs, h, o, (%eh : {Nb.Parts.find(_, h) == Some{o} : Maybe<&2, Ob.Obj>}; ef))); \{}}; \{}} : @k3: Sigma<&2, &2, Ob.Obj, o2 => K.P2({Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{o2} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o2), u) == Some{b} : Maybe<&2, Ob.Body>})> -> Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l)}(k1), all(rest, hs, rt, ps, l, eh, k2))

def is.type(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, i: Is(s, t, rt, ps, l)) -> {Nb.Body.type(Nb.Slot.body(s)) == F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})) : U32}:
  (_, r) = i
  (_, one) = r
  (e, _) = one
  Equal.trans(U32, Nb.Body.type(Nb.Slot.body(s)), Oj.Body.t(Nb.Slot.body(s)), F.Fn.type(Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})), {\{Ob.Body: _ => _ => _ => {==}; \{}} : @b2: Ob.Body -> {Nb.Body.type(b2) == Oj.Body.t(b2) : U32}}(Nb.Slot.body(s)), e)

# FACT: the types of the functions
def types(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, a: All(ss, hs, rt, ps, l)) ->
  {Nb.Slots.types(ss) == It.Nums.bytes(F.Fns.types(Sl.Slots.fns(La.Slots.of(ss, hs), Nu.Nums{rt, ps, l})), Nil{}) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (i, more) = a
      +t = F.Fn.type(Lo.Low.fn(Sl.Slot.body(La.Slot.of(s, hs)), Nu.Nums{rt, ps, l}))
      +z = It.Nums.bytes(F.Fns.types(Sl.Slots.fns(La.Slots.of(rest, hs), Nu.Nums{rt, ps, l})), Nil{})
      %Equal.sym(U32, Nb.Body.type(Nb.Slot.body(s)), t, is.type(s, La.Slot.of(s, hs), rt, ps, l, i)) : {By.Uleb(_, Nb.Slots.types(rest)) == L.Uleb(t, z) : Bs()}
      Equal.cong(Bs(), Bs(), x => L.Uleb(t, x), Nb.Slots.types(rest), z, types(rest, hs, rt, ps, l, more))

def is.code(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +r: Bs(), i: Is(s, t, rt, ps, l)) ->
  {Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), r) == F.Fns.bytes([Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})], r) : Bs()}:
  (+tb, q) = i
  (e, one) = q
  %Equal.sym(Ob.Rows, Nb.Slot.rows(s, rt, ps, l), Nu.Rows(Nu.Nums{rt, ps, l}, tb), e) : {Ob.Body.bytes(Nb.Slot.body(s), _, r) == F.Fns.bytes([Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})], r) : Bs()}
  Oj.body.bytes(Nb.Slot.body(s), Sl.Slot.body(t), Nu.Nums{rt, ps, l}, tb, r, one)

# FACT: their codes, before r
def code(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +r: Bs(), a: All(ss, hs, rt, ps, l)) ->
  {Nb.Slots.code(ss, rt, ps, l, r) == F.Fns.bytes(Sl.Slots.fns(La.Slots.of(ss, hs), Nu.Nums{rt, ps, l}), r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (i, more) = a
      +t = La.Slot.of(s, hs)
      +f = Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})
      +z = F.Fns.bytes(Sl.Slots.fns(La.Slots.of(rest, hs), Nu.Nums{rt, ps, l}), r)
      Equal.trans(Bs(), Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), Nb.Slots.code(rest, rt, ps, l, r)), F.Fns.bytes([f], Nb.Slots.code(rest, rt, ps, l, r)), F.Fns.bytes([f], z), is.code(s, t, rt, ps, l, Nb.Slots.code(rest, rt, ps, l, r), i),
        Equal.cong(Bs(), Bs(), x => F.Fns.bytes([f], x), Nb.Slots.code(rest, rt, ps, l, r), z, code(rest, hs, rt, ps, l, r, more)))

# FACT: the size of the codes
def size(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, a: All(ss, hs, rt, ps, l)) ->
  {Nb.Slots.size(ss) == F.len(F.Fns.bytes(Sl.Slots.fns(La.Slots.of(ss, hs), Nu.Nums{rt, ps, l}), Nil{})) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (i, more) = a
      +t = La.Slot.of(s, hs)
      +f = Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})
      +z = F.Fns.bytes(Sl.Slots.fns(La.Slots.of(rest, hs), Nu.Nums{rt, ps, l}), Nil{})
      +m = F.len(F.Fns.bytes([f], Nil{}))
      %Equal.sym(Nat, Ob.Body.room(Nb.Slot.body(s)), m, {\{Tuple: +tb => \{Tuple: _ => one => Oj.body.room(Nb.Slot.body(s), Sl.Slot.body(t), Nu.Nums{rt, ps, l}, tb, one); \{}}; \{}} : @i2: Is(s, t, rt, ps, l) -> {Ob.Body.room(Nb.Slot.body(s)) == F.len(F.Fns.bytes([Lo.Low.fn(Sl.Slot.body(t), Nu.Nums{rt, ps, l})], Nil{})) : Nat}}(i)) : {Nat.add(_, Nb.Slots.size(rest)) == F.len(F.Fns.bytes([f], z)) : Nat}
      %Equal.sym(Nat, Nb.Slots.size(rest), F.len(z), size(rest, hs, rt, ps, l, more)) : {Nat.add(m, _) == F.len(F.Fns.bytes([f], z)) : Nat}
      Equal.sym(Nat, F.len(F.Fns.bytes([f], z)), Nat.add(m, F.len(z)), Equal.trans(Nat, F.len(F.Fns.bytes([f], z)), F.len(P.app(F.Fns.bytes([f], Nil{}), z)), Nat.add(F.len(F.Fns.bytes([f], Nil{})), F.len(z)), Equal.cong(Bs(), Nat, x => F.len(x), F.Fns.bytes([f], z), P.app(F.Fns.bytes([f], Nil{}), z), Mp.fns.app([f], z)), F.len.app(F.Fns.bytes([f], Nil{}), z)))

# The largest type
# ----------------

def U(x: U32) -> Nat:
  U32.to_nat(x)

def nat.lt(a: U32, b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U(a), U(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, x, y), Nat.cmp(U(a), U(b)), Q.cmp.to(32n, x, y))

def max.l(+a: U32, +b: U32) -> {Nat.is_le(U(a), U(U32.max(a, b))) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Sz.bool(U32.is_lt(a, b), b2 => @e: {Nat.is_lt(U(a), U(b)) == b2 : Bool} -> {Nat.is_le(U(a), U(Bool.pick(U32, b2, b, a))) == True{} : Bool}, e => K.lt.weak(U(a), U(b), e), e => K.le.refl(U(a)))(Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U(a), U(b)), nat.lt(a, b)))

def max.r(+a: U32, +b: U32) -> {Nat.is_le(U(b), U(U32.max(a, b))) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Sz.bool(U32.is_lt(a, b), b2 => @e: {Nat.is_lt(U(a), U(b)) == b2 : Bool} -> {Nat.is_le(U(b), U(Bool.pick(U32, b2, b, a))) == True{} : Bool}, e => K.le.refl(U(b)), e => K.lt.not(U(a), U(b), e))(Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U(a), U(b)), nat.lt(a, b)))

def top.more(ss: La.Ns(), +r: U32) -> {Nat.is_le(U(r), U(Nb.Slots.top(ss, r))) == True{} : Bool}:
  match ss:
    case Nil{}:
      K.le.refl(U(r))
    case Con{+s, +rest}:
      +m = U32.max(Nb.Body.type(Nb.Slot.body(s)), r)
      K.le.trans(U(r), U(m), U(Nb.Slots.top(rest, m)), max.r(Nb.Body.type(Nb.Slot.body(s)), r), top.more(rest, m))

# FACT: the type of the slot t is no larger than the largest one
def type.le(ss: La.Ns(), i: Nat, +r: U32, +t: Sl.Slot, +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, a: All(ss, hs, rt, ps, l), e: {Sl.At(La.Slots.of(ss, hs), i) == Some{t} : Maybe<&2, Sl.Slot>}) ->
  {Nat.is_le(U(Va.Body.t(Sl.Slot.body(t))), U(Nb.Slots.top(ss, r))) == True{} : Bool}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {Nat.is_le(U(Va.Body.t(Sl.Slot.body(t))), U(r)) == True{} : Bool}, t, e)
    case Con{+s, +rest} 0n:
      (h, _) = a
      +y = Nb.Body.type(Nb.Slot.body(s))
      +m = U32.max(y, r)
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      %Va.low.type(Sl.Slot.body(t), n) : {Nat.is_le(U(_), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      %K.some.inj(Sl.Slot, La.Slot.of(s, hs), t, e) : {Nat.is_le(U(F.Fn.type(Lo.Low.fn(Sl.Slot.body(_), n))), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      %is.type(s, La.Slot.of(s, hs), rt, ps, l, h) : {Nat.is_le(U(_), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      K.le.trans(U(y), U(m), U(Nb.Slots.top(rest, m)), max.l(y, r), top.more(rest, m))
    case Con{+s, +rest} 1n+j:
      (_, more) = a
      type.le(rest, j, U32.max(Nb.Body.type(Nb.Slot.body(s)), r), t, hs, rt, ps, l, more, e)

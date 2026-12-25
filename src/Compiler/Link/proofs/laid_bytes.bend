# Link: the slots of a linked program have the x86-64 bytes of its functions
# ==========================================================================
#
# Is: a function of the linker is a slot of a module: its x86-64 type_out, room, and piece
# bytes match Xe.Slot.piece. code, size: so the lists are the same. ps.ok & type.le: when
# Nb.Slots.top < 32768, every slot satisfies Ob.Depth.ps < 2^31 and Va.Body.t <= top.

import Base
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ../../Names/impl.bend as Nm
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./nums.bend as Nu
import ./object.bend as Oj
import ./x86_emit.bend as Xe
import ./slots.bend as Sl
import ./valid.bend as Va
import ./num_known.bend as Kn
import ./homes.bend as Hm
import ./homes_find.bend as Fd
import ./laid.bend as La

def Bs() -> Data:
  List<&2, Word(8n)>

# x86-64 pieces for slots
# -----------------------

def Slot.t_out(s: Sl.Slot) -> U32:
  match s:
    case Sl.Slot.empty{}:
      0
    case Sl.Slot.fun{d}:
      Xe.Body.t_out(Em.Fun.put(d))
    case Sl.Slot.alloc{}:
      Xe.Body.t_out(Sl.Slot.body(Sl.Slot.alloc{}))
    case Sl.Slot.run{}:
      Xe.Body.t_out(Sl.Slot.body(Sl.Slot.run{}))
    case Sl.Slot.save{}:
      Xe.Body.t_out(Sl.Slot.body(Sl.Slot.save{}))
    case Sl.Slot.load{}:
      Xe.Body.t_out(Sl.Slot.body(Sl.Slot.load{}))

def Slot.piece(s: Sl.Slot, +n: Nu.Nums, r: Bs()) -> Bs():
  match s:
    case Sl.Slot.empty{}:
      Xe.Filler.piece(r)
    case Sl.Slot.fun{d}:
      Xe.Piece.bytes(Em.Fun.put(d), n, r)
    case Sl.Slot.alloc{}:
      Xe.Piece.bytes(Sl.Slot.body(Sl.Slot.alloc{}), n, r)
    case Sl.Slot.run{}:
      Xe.Piece.bytes(Sl.Slot.body(Sl.Slot.run{}), n, r)
    case Sl.Slot.save{}:
      Xe.Piece.bytes(Sl.Slot.body(Sl.Slot.save{}), n, r)
    case Sl.Slot.load{}:
      Xe.Piece.bytes(Sl.Slot.body(Sl.Slot.load{}), n, r)

def Slots.bytes(ss: List<&2, Sl.Slot>, +n: Nu.Nums, r: Bs()) -> Bs():
  match ss:
    case Nil{}:
      r
    case Con{s, rest}:
      Slot.piece(s, n, Slots.bytes(rest, n, r))

def slot.piece.app(s: Sl.Slot, +n: Nu.Nums, +r: Bs()) -> {Slot.piece(s, n, r) == K.app(Word(8n), Slot.piece(s, n, Nil{}), r) : Bs()}:
  match s:
    case Sl.Slot.empty{}:
      Xe.filler.piece.app(r)
    case Sl.Slot.fun{+d}:
      Xe.piece.bytes.app(Em.Fun.put(d), n, r)
    case Sl.Slot.alloc{}:
      Xe.piece.bytes.app(Sl.Slot.body(Sl.Slot.alloc{}), n, r)
    case Sl.Slot.run{}:
      Xe.piece.bytes.app(Sl.Slot.body(Sl.Slot.run{}), n, r)
    case Sl.Slot.save{}:
      Xe.piece.bytes.app(Sl.Slot.body(Sl.Slot.save{}), n, r)
    case Sl.Slot.load{}:
      Xe.piece.bytes.app(Sl.Slot.body(Sl.Slot.load{}), n, r)

def slots.bytes.app(ss: List<&2, Sl.Slot>, +n: Nu.Nums, +r: Bs()) ->
  {Slots.bytes(ss, n, r) == K.app(Word(8n), Slots.bytes(ss, n, Nil{}), r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      +p0 = Slot.piece(s, n, Nil{})
      +r0 = Slots.bytes(rest, n, Nil{})
      +r1 = Slots.bytes(rest, n, r)
      Equal.trans(Bs(), Slot.piece(s, n, r1), K.app(Word(8n), p0, r1), K.app(Word(8n), Slot.piece(s, n, r0), r),
        slot.piece.app(s, n, r1),
        Equal.trans(Bs(), K.app(Word(8n), p0, r1), K.app(Word(8n), p0, K.app(Word(8n), r0, r)), K.app(Word(8n), Slot.piece(s, n, r0), r),
          Equal.cong(Bs(), Bs(), x => K.app(Word(8n), p0, x), r1, K.app(Word(8n), r0, r), slots.bytes.app(rest, n, r)),
          Equal.trans(Bs(), K.app(Word(8n), p0, K.app(Word(8n), r0, r)), K.app(Word(8n), K.app(Word(8n), p0, r0), r), K.app(Word(8n), Slot.piece(s, n, r0), r),
            Equal.sym(Bs(), K.app(Word(8n), K.app(Word(8n), p0, r0), r), K.app(Word(8n), p0, K.app(Word(8n), r0, r)), K.app.assoc(Word(8n), p0, r0, r)),
            Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), K.app(Word(8n), p0, r0), Slot.piece(s, n, r0),
              Equal.sym(Bs(), Slot.piece(s, n, r0), K.app(Word(8n), p0, r0), slot.piece.app(s, n, r0))))))

# One slot
# --------

def body.bytes.app(b: Ob.Body, +t: Ob.Rows, +r: Bs()) -> {Ob.Body.bytes(b, t, r) == K.app(Word(8n), Ob.Body.bytes(b, t, Nil{}), r) : Bs()}:
  match b:
    case Ob.Body{+ty, +sz, +ps}:
      Equal.cong(Bs(), Bs(), x => Ob.Four(U32.from_nat(sz), Ob.Four(Ob.Nat.hi32(sz), Ob.Four(ty, Ob.Four(0, x)))),
        Ob.Parts.bytes(ps, t, r), K.app(Word(8n), Ob.Parts.bytes(ps, t, Nil{}), r), Xe.parts.bytes.app(ps, t, Nil{}, r))

def One(+b: Ob.Body, +t: Sl.Slot, +n: Nu.Nums, +tb: Ob.Tables) -> Data:
  K.P2({Nb.Body.type(b) == Slot.t_out(t) : U32},
    K.P2({Ob.Body.bytes(b, Nu.Rows(n, tb), Nil{}) == Slot.piece(t, n, Nil{}) : Bs()},
      {Ob.Body.room(b) == List.length(&2, Word(8n), Slot.piece(t, n, Nil{})) : Nat}))

def type.same(b: Ob.Body) -> {Nb.Body.type(b) == Oj.Body.t(b) : U32}:
  match b:
    case Ob.Body{_, _, _}:
      {==}

def one.of_non_empty(+b: Ob.Body, t: Sl.Slot, +n: Nu.Nums, +tb: Ob.Tables, hne: {Hm.Slot.non_empty(t) == True{} : Bool}, +h: Xe.One(b, Sl.Slot.body(t), n, tb)) ->
  One(b, t, n, tb):
  match t:
    case Sl.Slot.empty{}:
      K.ff(One(b, Sl.Slot.empty{}, n, tb), hne)
    case Sl.Slot.fun{+d}:
      +em = Em.Fun.put(d)
      +et = K.p2.fst({Oj.Body.t(b) == Xe.Body.t_out(em) : U32},
        K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, tb), Nil{}) == Xe.Body.bytes(em, n, Nil{}) : Bs()},
          {Oj.Body.size(b) == List.length(&2, Word(8n), Xe.Body.bytes(em, n, Nil{})) : Nat}), h)
      (Equal.trans(U32, Nb.Body.type(b), Oj.Body.t(b), Xe.Body.t_out(em), type.same(b), et),
        (Xe.one.bytes(b, em, n, tb, Nil{}, h), Xe.one.room(b, em, n, tb, h)))
    case Sl.Slot.alloc{}:
      +em = Sl.Slot.body(Sl.Slot.alloc{})
      +et = K.p2.fst({Oj.Body.t(b) == Xe.Body.t_out(em) : U32},
        K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, tb), Nil{}) == Xe.Body.bytes(em, n, Nil{}) : Bs()},
          {Oj.Body.size(b) == List.length(&2, Word(8n), Xe.Body.bytes(em, n, Nil{})) : Nat}), h)
      (Equal.trans(U32, Nb.Body.type(b), Oj.Body.t(b), Xe.Body.t_out(em), type.same(b), et),
        (Xe.one.bytes(b, em, n, tb, Nil{}, h), Xe.one.room(b, em, n, tb, h)))
    case Sl.Slot.run{}:
      +em = Sl.Slot.body(Sl.Slot.run{})
      +et = K.p2.fst({Oj.Body.t(b) == Xe.Body.t_out(em) : U32},
        K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, tb), Nil{}) == Xe.Body.bytes(em, n, Nil{}) : Bs()},
          {Oj.Body.size(b) == List.length(&2, Word(8n), Xe.Body.bytes(em, n, Nil{})) : Nat}), h)
      (Equal.trans(U32, Nb.Body.type(b), Oj.Body.t(b), Xe.Body.t_out(em), type.same(b), et),
        (Xe.one.bytes(b, em, n, tb, Nil{}, h), Xe.one.room(b, em, n, tb, h)))
    case Sl.Slot.save{}:
      +em = Sl.Slot.body(Sl.Slot.save{})
      +et = K.p2.fst({Oj.Body.t(b) == Xe.Body.t_out(em) : U32},
        K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, tb), Nil{}) == Xe.Body.bytes(em, n, Nil{}) : Bs()},
          {Oj.Body.size(b) == List.length(&2, Word(8n), Xe.Body.bytes(em, n, Nil{})) : Nat}), h)
      (Equal.trans(U32, Nb.Body.type(b), Oj.Body.t(b), Xe.Body.t_out(em), type.same(b), et),
        (Xe.one.bytes(b, em, n, tb, Nil{}, h), Xe.one.room(b, em, n, tb, h)))
    case Sl.Slot.load{}:
      +em = Sl.Slot.body(Sl.Slot.load{})
      +et = K.p2.fst({Oj.Body.t(b) == Xe.Body.t_out(em) : U32},
        K.P2({Ob.Parts.bytes(Oj.Body.ps(b), Nu.Rows(n, tb), Nil{}) == Xe.Body.bytes(em, n, Nil{}) : Bs()},
          {Oj.Body.size(b) == List.length(&2, Word(8n), Xe.Body.bytes(em, n, Nil{})) : Nat}), h)
      (Equal.trans(U32, Nb.Body.type(b), Oj.Body.t(b), Xe.Body.t_out(em), type.same(b), et),
        (Xe.one.bytes(b, em, n, tb, Nil{}, h), Xe.one.room(b, em, n, tb, h)))

# the slot s of the linker is the slot t of a module, for the numbers of rt, ps and l
def Is(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  Sigma<&2, &2, Ob.Tables, tb => K.P2({Nb.Slot.rows(s, rt, ps, l) == Nu.Rows(Nu.Nums{rt, ps, l}, tb) : Ob.Rows}, One(Nb.Slot.body(s), t, Nu.Nums{rt, ps, l}, tb))>

def rows.of(l: Lk.Linked, -rt: Ob.Obj, -ps: List<&2, Nb.Part>, +o: Ob.Obj) -> {Lk.Linked.rows(o, l) == Nu.Rows(Nu.Nums{rt, ps, l}, Oj.Obj.tabs(o)) : Ob.Rows}:
  match l:
    case Lk.Linked{_, +ms, +ls, _, _}:
      Equal.cong(Ob.Tables, Ob.Rows, t => Lk.Tables.rows(t, ms, ls), Lk.Obj.tables(o), Oj.Obj.tabs(o), Hm.tabs.of(o))

def No.tabs() -> Ob.Tables:
  Ob.Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

def rows.none(l: Lk.Linked, -rt: Ob.Obj, -ps: List<&2, Nb.Part>) -> {Lk.Rows.none() == Nu.Rows(Nu.Nums{rt, ps, l}, No.tabs()) : Ob.Rows}:
  match l:
    case Lk.Linked{_, Lk.Homes{_, _, _}, _, _, _}:
      {==}

def is.empty(+rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Is(Nb.Slot.empty{}, Sl.Slot.empty{}, rt, ps, l):
  (No.tabs(), (rows.none(l, rt, ps), ({==}, (Xe.filler.bytes(Nu.Rows(Nu.Nums{rt, ps, l}, No.tabs()), Nil{}), Xe.filler.room()))))

# the function u of the home h, which has the functions ts and the object o
def is.slot(+h: Nt.Home, +u: Nat, +b: Ob.Body, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +hs: La.Hs(), +ts: Hm.Ss(),
  +eo: {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{Hm.Obj(ts)} : Maybe<&2, Ob.Obj>},
  +et: {Fd.Find(hs, h) == Some{ts} : Maybe<&2, Hm.Ss()>},
  hne: {Hm.Non_empty(ts) == True{} : Bool},
  q: Hm.Is(ts, u, b, Nu.Nums{rt, ps, l}, Oj.Obj.tabs(Hm.Obj(ts)))) -> Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l):
  (+t, r) = q
  (+e, one) = r
  %Equal.sym(Maybe<&2, Hm.Ss()>, Fd.Find(hs, h), Some{ts}, et) : Is(Nb.Slot.fn{h, u, b}, La.Pick(_, u), rt, ps, l)
  %Equal.sym(Maybe<&2, Sl.Slot>, List.get(&2, Sl.Slot, ts, u), Some{t}, e) : Is(Nb.Slot.fn{h, u, b}, Maybe.default(&2, Sl.Slot, _, Sl.Slot.empty{}), rt, ps, l)
  (Oj.Obj.tabs(Hm.Obj(ts)),
    ((%Equal.sym(Maybe<&2, Ob.Obj>, Nb.Parts.find(Nu.Homes(rt, ps), h), Some{Hm.Obj(ts)}, eo) : {Lk.Linked.rows(Maybe.default(&2, Ob.Obj, _, rt), l) == Nu.Rows(Nu.Nums{rt, ps, l}, Oj.Obj.tabs(Hm.Obj(ts))) : Ob.Rows}; rows.of(l, rt, ps, Hm.Obj(ts))),
     one.of_non_empty(b, t, Nu.Nums{rt, ps, l}, Oj.Obj.tabs(Hm.Obj(ts)), Hm.non_empty.at(ts, u, t, hne, e), one)))

def is.home(+h: Nt.Home, +u: Nat, +b: Ob.Body, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +hs: La.Hs(), +o: Ob.Obj,
  +ef: {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>},
  eb: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>},
  hne: {Fd.Non_empty(hs) == True{} : Bool},
  q: Fd.Is(hs, h, o)) -> Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l):
  (+ts, r) = q
  (+et, +eo) = r
  +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
  is.slot(h, u, b, rt, ps, l, hs, ts, (%Equal.sym(Ob.Obj, Hm.Obj(ts), o, eo) : {Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{_} : Maybe<&2, Ob.Obj>}; ef), et,
    Fd.non_empty.find(hs, h, ts, hne, et),
    Hm.at(Lk.Obj.bodies(Hm.Obj(ts)), ts, u, b, n, Oj.Obj.tabs(Hm.Obj(ts)), Hm.whole(ts, n), (%Equal.sym(Ob.Obj, Hm.Obj(ts), o, eo) : {List.get(&2, Ob.Body, Lk.Obj.bodies(_), u) == Some{b} : Maybe<&2, Ob.Body>}; eb)))

def is.fn(+h: Nt.Home, +u: Nat, +b: Ob.Body, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +hs: La.Hs(),
  +eh: {Nu.Homes(rt, ps) == Fd.Objs(hs) : List<&2, Nb.Part>},
  hne: {Fd.Non_empty(hs) == True{} : Bool},
  k: Sigma<&2, &2, Ob.Obj, o => K.P2({Nb.Parts.find(Nu.Homes(rt, ps), h) == Some{o} : Maybe<&2, Ob.Obj>}, {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == Some{b} : Maybe<&2, Ob.Body>})>) ->
  Is(Nb.Slot.fn{h, u, b}, La.Slot.of(Nb.Slot.fn{h, u, b}, hs), rt, ps, l):
  (+o, r) = k
  (+ef, eb) = r
  is.home(h, u, b, rt, ps, l, hs, o, ef, eb, hne, Fd.find(hs, h, o, (%eh : {Nb.Parts.find(_, h) == Some{o} : Maybe<&2, Ob.Obj>}; ef)))

# All slots
# ---------

def All(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, rest}:
      K.P2(Is(s, La.Slot.of(s, hs), rt, ps, l), All(rest, hs, rt, ps, l))

# FACT: when each function of ss is one of the homes
def all(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked,
  +eh: {Nu.Homes(rt, ps) == Fd.Objs(hs) : List<&2, Nb.Part>},
  +hne: {Fd.Non_empty(hs) == True{} : Bool},
  k: Kn.Slots.known(ss, Nu.Homes(rt, ps))) -> All(ss, hs, rt, ps, l):
  match ss:
    case Nil{}:
      Unit{}
    case Con{Nb.Slot.empty{}, +rest}:
      (is.empty(rt, ps, l), all(rest, hs, rt, ps, l, eh, hne, k))
    case Con{Nb.Slot.fn{+h, +u, +b}, +rest}:
      (k1, k2) = k
      (is.fn(h, u, b, rt, ps, l, hs, eh, hne, k1), all(rest, hs, rt, ps, l, eh, hne, k2))

def is.t_out(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, i: Is(s, t, rt, ps, l)) ->
  {Nb.Body.type(Nb.Slot.body(s)) == Slot.t_out(t) : U32}:
  (_, r) = i
  (_, one) = r
  (et, _) = one
  et

def is.code(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +r: Bs(), i: Is(s, t, rt, ps, l)) ->
  {Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), r) == Slot.piece(t, Nu.Nums{rt, ps, l}, r) : Bs()}:
  (+tb, q) = i
  (er, one) = q
  (_, r1) = one
  (eb0, _) = r1
  +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
  %Equal.sym(Ob.Rows, Nb.Slot.rows(s, rt, ps, l), Nu.Rows(n, tb), er) : {Ob.Body.bytes(Nb.Slot.body(s), _, r) == Slot.piece(t, n, r) : Bs()}
  Equal.trans(Bs(), Ob.Body.bytes(Nb.Slot.body(s), Nu.Rows(n, tb), r), K.app(Word(8n), Ob.Body.bytes(Nb.Slot.body(s), Nu.Rows(n, tb), Nil{}), r), Slot.piece(t, n, r),
    body.bytes.app(Nb.Slot.body(s), Nu.Rows(n, tb), r),
    Equal.trans(Bs(), K.app(Word(8n), Ob.Body.bytes(Nb.Slot.body(s), Nu.Rows(n, tb), Nil{}), r), K.app(Word(8n), Slot.piece(t, n, Nil{}), r), Slot.piece(t, n, r),
      Equal.cong(Bs(), Bs(), x => K.app(Word(8n), x, r), Ob.Body.bytes(Nb.Slot.body(s), Nu.Rows(n, tb), Nil{}), Slot.piece(t, n, Nil{}), eb0),
      Equal.sym(Bs(), Slot.piece(t, n, r), K.app(Word(8n), Slot.piece(t, n, Nil{}), r), slot.piece.app(t, n, r))))

# FACT: their x86-64 codes, before r
def code(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +r: Bs(), a: All(ss, hs, rt, ps, l)) ->
  {Nb.Slots.code(ss, rt, ps, l, r) == Slots.bytes(La.Slots.of(ss, hs), Nu.Nums{rt, ps, l}, r) : Bs()}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (i, more) = a
      +t = La.Slot.of(s, hs)
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +z = Slots.bytes(La.Slots.of(rest, hs), n, r)
      Equal.trans(Bs(), Ob.Body.bytes(Nb.Slot.body(s), Nb.Slot.rows(s, rt, ps, l), Nb.Slots.code(rest, rt, ps, l, r)),
        Slot.piece(t, n, Nb.Slots.code(rest, rt, ps, l, r)), Slot.piece(t, n, z),
        is.code(s, t, rt, ps, l, Nb.Slots.code(rest, rt, ps, l, r), i),
        Equal.cong(Bs(), Bs(), x => Slot.piece(t, n, x), Nb.Slots.code(rest, rt, ps, l, r), z, code(rest, hs, rt, ps, l, r, more)))

def is.room(+s: Nb.Slot, +t: Sl.Slot, +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, i: Is(s, t, rt, ps, l)) ->
  {Ob.Body.room(Nb.Slot.body(s)) == List.length(&2, Word(8n), Slot.piece(t, Nu.Nums{rt, ps, l}, Nil{})) : Nat}:
  (_, q) = i
  (_, one) = q
  (_, r1) = one
  (_, es) = r1
  es

def len.app(xs: Bs(), +ys: Bs()) -> {List.length(&2, Word(8n), K.app(Word(8n), xs, ys)) == Nat.add(List.length(&2, Word(8n), xs), List.length(&2, Word(8n), ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Word(8n), K.app(Word(8n), rest, ys)), Nat.add(List.length(&2, Word(8n), rest), List.length(&2, Word(8n), ys)), len.app(rest, ys))

# FACT: the size of the x86-64 codes
def size(ss: La.Ns(), +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked, a: All(ss, hs, rt, ps, l)) ->
  {Nb.Slots.size(ss) == List.length(&2, Word(8n), Slots.bytes(La.Slots.of(ss, hs), Nu.Nums{rt, ps, l}, Nil{})) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (i, more) = a
      +t = La.Slot.of(s, hs)
      +n = {Nu.Nums{rt, ps, l} : Nu.Nums}
      +p = Slot.piece(t, n, Nil{})
      +z = Slots.bytes(La.Slots.of(rest, hs), n, Nil{})
      +ep = Equal.trans(Nat, List.length(&2, Word(8n), Slot.piece(t, n, z)), List.length(&2, Word(8n), K.app(Word(8n), p, z)),
        Nat.add(List.length(&2, Word(8n), p), List.length(&2, Word(8n), z)),
        Equal.cong(Bs(), Nat, x => List.length(&2, Word(8n), x), Slot.piece(t, n, z), K.app(Word(8n), p, z), slot.piece.app(t, n, z)),
        len.app(p, z))
      %Equal.sym(Nat, Ob.Body.room(Nb.Slot.body(s)), List.length(&2, Word(8n), p), is.room(s, t, rt, ps, l, i)) :
        {Nat.add(_, Nb.Slots.size(rest)) == List.length(&2, Word(8n), Slot.piece(t, n, z)) : Nat}
      %Equal.sym(Nat, Nb.Slots.size(rest), List.length(&2, Word(8n), z), size(rest, hs, rt, ps, l, more)) :
        {Nat.add(List.length(&2, Word(8n), p), _) == List.length(&2, Word(8n), Slot.piece(t, n, z)) : Nat}
      Equal.sym(Nat, List.length(&2, Word(8n), Slot.piece(t, n, z)), Nat.add(List.length(&2, Word(8n), p), List.length(&2, Word(8n), z)), ep)

# The largest type & Ob.Depth.ps < 2^31
# -------------------------------------

def U(x: U32) -> Nat:
  U32.to_nat(x)

def nat.lt(a: U32, b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U(a), U(b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, x, y), Nat.cmp(U(U32{x}), U(U32{y})), Q.cmp.to(32n, x, y))

def max.l.if(b: Bool, +x: U32, +y: U32, e: {Nat.is_lt(U(x), U(y)) == b : Bool}) -> {Nat.is_le(U(x), U(Bool.pick(U32, b, y, x))) == True{} : Bool}:
  match b:
    case True{}:
      K.lt.weak(U(x), U(y), e)
    case False{}:
      K.le.refl(U(x))

def max.r.if(b: Bool, +x: U32, +y: U32, e: {Nat.is_lt(U(x), U(y)) == b : Bool}) -> {Nat.is_le(U(y), U(Bool.pick(U32, b, y, x))) == True{} : Bool}:
  match b:
    case True{}:
      K.le.refl(U(y))
    case False{}:
      K.lt.not(U(x), U(y), e)

def max.l(a: U32, b: U32) -> {Nat.is_le(U(a), U(U32.max(a, b))) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      max.l.if(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U(U32{x}), U(U32{y})), nat.lt(U32{x}, U32{y})))

def max.r(a: U32, b: U32) -> {Nat.is_le(U(b), U(U32.max(a, b))) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      max.r.if(U32.is_lt(U32{x}, U32{y}), U32{x}, U32{y}, Equal.sym(Bool, U32.is_lt(U32{x}, U32{y}), Nat.is_lt(U(U32{x}), U(U32{y})), nat.lt(U32{x}, U32{y})))

def top.more(ss: La.Ns(), +r: U32) -> {Nat.is_le(U(r), U(Nb.Slots.top(ss, r))) == True{} : Bool}:
  match ss:
    case Nil{}:
      K.le.refl(U(r))
    case Con{+s, +rest}:
      +m = U32.max(Nb.Body.type(Nb.Slot.body(s)), r)
      K.le.trans(U(r), U(m), U(Nb.Slots.top(rest, m)), max.r(Nb.Body.type(Nb.Slot.body(s)), r), top.more(rest, m))

def body.t_out.if(ok: Bool, +ty: U32, h: {U32.is_lt(Ob.If.u32(ok, u => ty, u => 4294967295), 32768) == True{} : Bool}) ->
  K.P2({ok == True{} : Bool}, {Ob.If.u32(ok, u => ty, u => 4294967295) == ty : U32}):
  match ok:
    case True{}:
      ({==}, {==})
    case False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {4294967295 == ty : U32}), h)

def body.t_out.ok(b: Em.Body, h: {U32.is_lt(Xe.Body.t_out(b), 32768) == True{} : Bool}) ->
  K.P2({Sl.Body.ps_ok(b) == True{} : Bool}, {Xe.Body.t_out(b) == Va.Body.t(b) : U32}):
  match b:
    case Em.Body{+ty, _, +xs}:
      body.t_out.if(U32.is_lt(Ob.Depth.ps(Ob.Code.depth(xs, Ob.Depth{0, 0, 0})), 2147483648), ty, h)

def slot.t_out.ok(t: Sl.Slot, h: {U32.is_lt(Slot.t_out(t), 32768) == True{} : Bool}) ->
  K.P2({Sl.Body.ps_ok(Sl.Slot.body(t)) == True{} : Bool}, {Slot.t_out(t) == Va.Body.t(Sl.Slot.body(t)) : U32}):
  match t:
    case Sl.Slot.empty{}:
      ({==}, {==})
    case Sl.Slot.fun{+d}:
      body.t_out.ok(Em.Fun.put(d), h)
    case Sl.Slot.alloc{}:
      body.t_out.ok(Sl.Slot.body(Sl.Slot.alloc{}), h)
    case Sl.Slot.run{}:
      body.t_out.ok(Sl.Slot.body(Sl.Slot.run{}), h)
    case Sl.Slot.save{}:
      body.t_out.ok(Sl.Slot.body(Sl.Slot.save{}), h)
    case Sl.Slot.load{}:
      body.t_out.ok(Sl.Slot.body(Sl.Slot.load{}), h)

def u32.lt.of_le(+a: U32, +b: U32, +c: U32, hle: {Nat.is_le(U(a), U(b)) == True{} : Bool}, hlt: {U32.is_lt(b, c) == True{} : Bool}) ->
  {U32.is_lt(a, c) == True{} : Bool}:
  Xe.lt.u32.of_le.c(a, b, c, hle, hlt)

# FACT: when top < 32768, every slot satisfies Ob.Depth.ps < 2^31
def ps.ok(ss: La.Ns(), +r: U32, +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked,
  a: All(ss, hs, rt, ps, l), +htop: {U32.is_lt(Nb.Slots.top(ss, r), 32768) == True{} : Bool}) ->
  {Sl.Ps.ok(La.Slots.of(ss, hs)) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      (h, more) = a
      +t = La.Slot.of(s, hs)
      +y = Nb.Body.type(Nb.Slot.body(s))
      +m = U32.max(y, r)
      +hy_le = K.le.trans(U(y), U(m), U(Nb.Slots.top(rest, m)), max.l(y, r), top.more(rest, m))
      +hy_lt = u32.lt.of_le(y, Nb.Slots.top(rest, m), 32768, hy_le, htop)
      +ht_lt = {(%is.t_out(s, t, rt, ps, l, h) : {U32.is_lt(_, 32768) == True{} : Bool}; hy_lt) : {U32.is_lt(Slot.t_out(t), 32768) == True{} : Bool}}
      +ok1 = K.p2.fst({Sl.Body.ps_ok(Sl.Slot.body(t)) == True{} : Bool}, {Slot.t_out(t) == Va.Body.t(Sl.Slot.body(t)) : U32}, slot.t_out.ok(t, ht_lt))
      K.and.i(Sl.Body.ps_ok(Sl.Slot.body(t)), Sl.Ps.ok(La.Slots.of(rest, hs)), ok1, ps.ok(rest, m, hs, rt, ps, l, more, htop))

# FACT: when top < 32768, the type of the slot t is no larger than the largest one
def type.le(ss: La.Ns(), i: Nat, +r: U32, +t: Sl.Slot, +hs: La.Hs(), +rt: Ob.Obj, +ps: List<&2, Nb.Part>, +l: Lk.Linked,
  a: All(ss, hs, rt, ps, l),
  htop: {U32.is_lt(Nb.Slots.top(ss, r), 32768) == True{} : Bool},
  e: {Sl.At(La.Slots.of(ss, hs), i) == Some{t} : Maybe<&2, Sl.Slot>}) ->
  {Nat.is_le(U(Va.Body.t(Sl.Slot.body(t))), U(Nb.Slots.top(ss, r))) == True{} : Bool}:
  match ss i:
    case Nil{} +j:
      K.none.some(Sl.Slot, {Nat.is_le(U(Va.Body.t(Sl.Slot.body(t))), U(r)) == True{} : Bool}, t, e)
    case Con{+s, +rest} 0n:
      (h, _) = a
      +y = Nb.Body.type(Nb.Slot.body(s))
      +m = U32.max(y, r)
      +hy_le = K.le.trans(U(y), U(m), U(Nb.Slots.top(rest, m)), max.l(y, r), top.more(rest, m))
      +hy_lt = u32.lt.of_le(y, Nb.Slots.top(rest, m), 32768, hy_le, htop)
      +s0 = La.Slot.of(s, hs)
      +et_out = is.t_out(s, s0, rt, ps, l, h)
      +ht_lt = {(%et_out : {U32.is_lt(_, 32768) == True{} : Bool}; hy_lt) : {U32.is_lt(Slot.t_out(s0), 32768) == True{} : Bool}}
      +et_va = K.p2.snd({Sl.Body.ps_ok(Sl.Slot.body(s0)) == True{} : Bool}, {Slot.t_out(s0) == Va.Body.t(Sl.Slot.body(s0)) : U32}, slot.t_out.ok(s0, ht_lt))
      %K.some.inj(Sl.Slot, s0, t, e) : {Nat.is_le(U(Va.Body.t(Sl.Slot.body(_))), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      %et_va : {Nat.is_le(U(_), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      %et_out : {Nat.is_le(U(_), U(Nb.Slots.top(rest, m))) == True{} : Bool}
      hy_le
    case Con{+s, +rest} 1n+j:
      (_, more) = a
      type.le(rest, j, U32.max(Nb.Body.type(Nb.Slot.body(s)), r), t, hs, rt, ps, l, more, htop, e)

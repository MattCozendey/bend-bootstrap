# The host: what it has at a place after some patches
# ===================================================
#
# A place is a kind and an index. The host has there the last piece that it got for it. So
# after some patches it has what one of them gives, when all that are for this place give
# the same, or what it had (New).

import Base
import ../../../Compiler/Object/impl.bend as Ob
import ../../../Compiler/Link/impl.bend as Lk
import ../../../Compiler/shared/wasm/kit.bend as K
import ../spec.bend as Sp

def Bs() -> Data:
  List<&2, Word(8n)>

def Pieces() -> Data:
  List<&2, Lk.Piece>

def Patches() -> Data:
  List<&2, Lk.Patch>

# what is at k, i after the pieces ps, when it was d
def Put(ps: Pieces(), +k: U32, +i: U32, d: Bs()) -> Bs():
  match ps:
    case Nil{}:
      d
    case Con{+p, rest}:
      Put(rest, k, i, Sp.Host.at.if(Sp.Piece.is(p, k, i), p, u => d))

def New(qs: Patches(), +k: U32, +i: U32, d: Bs()) -> Bs():
  match qs:
    case Nil{}:
      d
    case Con{q, rest}:
      New(rest, k, i, Put(Lk.Patch.pieces(q), k, i, d))

def at.pieces(qs: Pieces(), +ps: Pieces(), +k: U32, +i: U32) -> {Sp.Host.at(Sp.Host.pieces(qs, ps), k, i) == Put(qs, k, i, Sp.Host.at(ps, k, i)) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      at.pieces(rest, Con{q, ps}, k, i)

# FACT
def at.patches(qs: Patches(), +ps: Pieces(), +k: U32, +i: U32) -> {Sp.Host.at(Sp.Host.patches(qs, ps), k, i) == New(qs, k, i, Sp.Host.at(ps, k, i)) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +rest}:
      +ms = Lk.Patch.pieces(q)
      Equal.trans(Bs(), Sp.Host.at(Sp.Host.patches(rest, Sp.Host.pieces(ms, ps)), k, i), New(rest, k, i, Sp.Host.at(Sp.Host.pieces(ms, ps), k, i)), New(rest, k, i, Put(ms, k, i, Sp.Host.at(ps, k, i))),
        at.patches(rest, Sp.Host.pieces(ms, ps), k, i), Equal.cong(Bs(), Bs(), d => New(rest, k, i, d), Sp.Host.at(Sp.Host.pieces(ms, ps), k, i), Put(ms, k, i, Sp.Host.at(ps, k, i)), at.pieces(ms, ps, k, i)))

def When(b: Bool, p: Data) -> Data:
  match b:
    case True{}:
      p
    case False{}:
      Unit

def when.true(b: Bool, -p: Data, e: {b == True{} : Bool}, h: When(b, p)) -> p:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(p, e)

# a piece with the bytes bs, when b; all such pieces give w
def one(b: Bool, -k: U32, -i: U32, +bs: Bs(), +d: Bs(), +w: Bs(), h: When(b, {bs == w : Bs()})) -> {Sp.Host.at.if(b, Lk.Piece{k, i, bs}, u => d) == Bool.pick(Bs(), b, w, d) : Bs()}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

# Parts
# -----

# the three pieces of a part
type Row is Data:
  Row.types{}
  Row.entries{}
  Row.names{}

def Row.kind(r: Row) -> U32:
  match r:
    case Row.types{}:
      84
    case Row.entries{}:
      88
    case Row.names{}:
      77

def Row.bytes(r: Row, q: Lk.Part, n: Lk.Naming) -> Bs():
  match r q:
    case Row.types{} Lk.Part{_, _, ss}:
      Lk.Slots.types(ss, Nil{})
    case Row.entries{} Lk.Part{_, i, ss}:
      Lk.Slots.entries(ss, i, Nil{})
    case Row.names{} Lk.Part{_, i, ss}:
      Lk.Slots.named(ss, i, n, Nil{})

def Index(q: Lk.Part) -> U32:
  match q:
    case Lk.Part{j, _, _}:
      j

def Patch.sends(p: Lk.Patch, +j: U32) -> Bool:
  match p:
    case Lk.Patch.part{Lk.Part{i, _, _}, _}:
      U32.is_eq(j, i)
    case _:
      False{}

# whether a part with the index j is among the patches
def Sends(qs: Patches(), +j: U32) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Bool.or(Patch.sends(p, j), Sends(rest, j))

# a part with the index of q is q, with the names n
def Patch.only(p: Lk.Patch, +q: Lk.Part, +n: Lk.Naming) -> Data:
  match p:
    case Lk.Patch.part{Lk.Part{+i, x, ss}, m}:
      When(U32.is_eq(Index(q), i), K.P2({Lk.Part{i, x, ss} == q : Lk.Part}, {m == n : Lk.Naming}))
    case _:
      Unit

def Only(qs: Patches(), +q: Lk.Part, +n: Lk.Naming) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Patch.only(p, q, n), Only(rest, q, n))

def when.bytes(b: Bool, +r: Row, +p: Lk.Part, +m: Lk.Naming, +q: Lk.Part, +n: Lk.Naming, h: When(b, K.P2({p == q : Lk.Part}, {m == n : Lk.Naming}))) -> When(b, {Row.bytes(r, p, m) == Row.bytes(r, q, n) : Bs()}):
  match b:
    case True{}:
      (e, f) = h
      %e : {Row.bytes(r, p, m) == Row.bytes(r, _, n) : Bs()}
      %f : {Row.bytes(r, p, m) == Row.bytes(r, p, _) : Bs()}
      {==}
    case False{}:
      Unit{}

def put.part(p: Lk.Patch, +r: Row, +q: Lk.Part, +n: Lk.Naming, +d: Bs(), o: Patch.only(p, q, n)) -> {Put(Lk.Patch.pieces(p), Row.kind(r), Index(q), d) == Bool.pick(Bs(), Patch.sends(p, Index(q)), Row.bytes(r, q, n), d) : Bs()}:
  match p r:
    case Lk.Patch.count{_, _} Row.types{}:
      {==}
    case Lk.Patch.count{_, _} Row.entries{}:
      {==}
    case Lk.Patch.count{_, _} Row.names{}:
      {==}
    case Lk.Patch.start{_, _, _} Row.types{}:
      {==}
    case Lk.Patch.start{_, _, _} Row.entries{}:
      {==}
    case Lk.Patch.start{_, _, _} Row.names{}:
      {==}
    case Lk.Patch.table{_, _, _} Row.types{}:
      {==}
    case Lk.Patch.table{_, _, _} Row.entries{}:
      {==}
    case Lk.Patch.table{_, _, _} Row.names{}:
      {==}
    case Lk.Patch.code{_, _} Row.types{}:
      {==}
    case Lk.Patch.code{_, _} Row.entries{}:
      {==}
    case Lk.Patch.code{_, _} Row.names{}:
      {==}
    case Lk.Patch.names{_, _} Row.types{}:
      {==}
    case Lk.Patch.names{_, _} Row.entries{}:
      {==}
    case Lk.Patch.names{_, _} Row.names{}:
      {==}
    case Lk.Patch.part{Lk.Part{+i, +x, +ss}, +m} Row.types{}:
      one(U32.is_eq(Index(q), i), 84, i, Lk.Slots.types(ss, Nil{}), d, Row.bytes(Row.types{}, q, n), when.bytes(U32.is_eq(Index(q), i), Row.types{}, Lk.Part{i, x, ss}, m, q, n, o))
    case Lk.Patch.part{Lk.Part{+i, +x, +ss}, +m} Row.entries{}:
      one(U32.is_eq(Index(q), i), 88, i, Lk.Slots.entries(ss, x, Nil{}), d, Row.bytes(Row.entries{}, q, n), when.bytes(U32.is_eq(Index(q), i), Row.entries{}, Lk.Part{i, x, ss}, m, q, n, o))
    case Lk.Patch.part{Lk.Part{+i, +x, +ss}, +m} Row.names{}:
      one(U32.is_eq(Index(q), i), 77, i, Lk.Slots.named(ss, x, m, Nil{}), d, Row.bytes(Row.names{}, q, n), when.bytes(U32.is_eq(Index(q), i), Row.names{}, Lk.Part{i, x, ss}, m, q, n, o))
    case Lk.Patch.fn{_, _, _} Row.types{}:
      {==}
    case Lk.Patch.fn{_, _, _} Row.entries{}:
      {==}
    case Lk.Patch.fn{_, _, _} Row.names{}:
      {==}

def pick.same(b: Bool, -w: Bs()) -> {w == Bool.pick(Bs(), b, w, w) : Bs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: a part that is there stays as it is
def part.same(qs: Patches(), +r: Row, +q: Lk.Part, +n: Lk.Naming, o: Only(qs, q, n)) -> {New(qs, Row.kind(r), Index(q), Row.bytes(r, q, n)) == Row.bytes(r, q, n) : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      (a, b) = o
      +w = Row.bytes(r, q, n)
      %Equal.sym(Bs(), Put(Lk.Patch.pieces(p), Row.kind(r), Index(q), w), Bool.pick(Bs(), Patch.sends(p, Index(q)), w, w), put.part(p, r, q, n, w, a)) : {New(rest, Row.kind(r), Index(q), _) == Row.bytes(r, q, n) : Bs()}
      %pick.same(Patch.sends(p, Index(q)), w) : {New(rest, Row.kind(r), Index(q), _) == Row.bytes(r, q, n) : Bs()}
      part.same(rest, r, q, n, b)

def sent.if(b: Bool, +rest: Patches(), +r: Row, +q: Lk.Part, +n: Lk.Naming, +d: Bs(), o: Only(rest, q, n), h: {Bool.or(b, Sends(rest, Index(q))) == True{} : Bool}, ih: {Sends(rest, Index(q)) == True{} : Bool} -> {New(rest, Row.kind(r), Index(q), d) == Row.bytes(r, q, n) : Bs()}) ->
  {New(rest, Row.kind(r), Index(q), Bool.pick(Bs(), b, Row.bytes(r, q, n), d)) == Row.bytes(r, q, n) : Bs()}:
  match b:
    case True{}:
      part.same(rest, r, q, n, o)
    case False{}:
      ih(h)

# FACT: a part that is sent is there
def part.sent(qs: Patches(), +r: Row, +q: Lk.Part, +n: Lk.Naming, +d: Bs(), o: Only(qs, q, n), h: {Sends(qs, Index(q)) == True{} : Bool}) -> {New(qs, Row.kind(r), Index(q), d) == Row.bytes(r, q, n) : Bs()}:
  match qs:
    case Nil{}:
      K.ff({d == Row.bytes(r, q, n) : Bs()}, h)
    case Con{+p, +rest}:
      (a, +b) = o
      %Equal.sym(Bs(), Put(Lk.Patch.pieces(p), Row.kind(r), Index(q), d), Bool.pick(Bs(), Patch.sends(p, Index(q)), Row.bytes(r, q, n), d), put.part(p, r, q, n, d, a)) : {New(rest, Row.kind(r), Index(q), _) == Row.bytes(r, q, n) : Bs()}
      sent.if(Patch.sends(p, Index(q)), rest, r, q, n, d, b, h, g => part.sent(rest, r, q, n, d, b, g))

# Functions
# ---------

def Patch.makes(p: Lk.Patch, +x: U32) -> Bool:
  match p:
    case Lk.Patch.fn{i, _, _}:
      U32.is_eq(x, i)
    case _:
      False{}

# whether a function with the number x is among the patches
def Makes(qs: Patches(), +x: U32) -> Bool:
  match qs:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Bool.or(Patch.makes(p, x), Makes(rest, x))

# a function with the number x has the bytes w
def Patch.gives(p: Lk.Patch, +x: U32, +w: Bs()) -> Data:
  match p:
    case Lk.Patch.fn{i, b, t}:
      When(U32.is_eq(x, i), {Ob.Body.bytes(b, t, Nil{}) == w : Bs()})
    case _:
      Unit

def Gives(qs: Patches(), +x: U32, +w: Bs()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2(Patch.gives(p, x, w), Gives(rest, x, w))

def put.fn(p: Lk.Patch, +x: U32, +w: Bs(), +d: Bs(), o: Patch.gives(p, x, w)) -> {Put(Lk.Patch.pieces(p), 70, x, d) == Bool.pick(Bs(), Patch.makes(p, x), w, d) : Bs()}:
  match p:
    case Lk.Patch.count{_, _}:
      {==}
    case Lk.Patch.start{_, _, _}:
      {==}
    case Lk.Patch.table{_, _, _}:
      {==}
    case Lk.Patch.code{_, _}:
      {==}
    case Lk.Patch.names{_, _}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _}:
      {==}
    case Lk.Patch.fn{+i, +b, +t}:
      one(U32.is_eq(x, i), 70, i, Ob.Body.bytes(b, t, Nil{}), d, w, o)

# FACT: a function that is there stays as it is
def fn.same(qs: Patches(), +x: U32, +w: Bs(), o: Gives(qs, x, w)) -> {New(qs, 70, x, w) == w : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      (a, b) = o
      %Equal.sym(Bs(), Put(Lk.Patch.pieces(p), 70, x, w), Bool.pick(Bs(), Patch.makes(p, x), w, w), put.fn(p, x, w, w, a)) : {New(rest, 70, x, _) == w : Bs()}
      %pick.same(Patch.makes(p, x), w) : {New(rest, 70, x, _) == w : Bs()}
      fn.same(rest, x, w, b)

def made.if(b: Bool, +rest: Patches(), +x: U32, +w: Bs(), +d: Bs(), o: Gives(rest, x, w), h: {Bool.or(b, Makes(rest, x)) == True{} : Bool}, ih: {Makes(rest, x) == True{} : Bool} -> {New(rest, 70, x, d) == w : Bs()}) -> {New(rest, 70, x, Bool.pick(Bs(), b, w, d)) == w : Bs()}:
  match b:
    case True{}:
      fn.same(rest, x, w, o)
    case False{}:
      ih(h)

# FACT: a function that is sent is there
def fn.sent(qs: Patches(), +x: U32, +w: Bs(), +d: Bs(), o: Gives(qs, x, w), h: {Makes(qs, x) == True{} : Bool}) -> {New(qs, 70, x, d) == w : Bs()}:
  match qs:
    case Nil{}:
      K.ff({d == w : Bs()}, h)
    case Con{+p, +rest}:
      (a, +b) = o
      %Equal.sym(Bs(), Put(Lk.Patch.pieces(p), 70, x, d), Bool.pick(Bs(), Patch.makes(p, x), w, d), put.fn(p, x, w, d, a)) : {New(rest, 70, x, _) == w : Bs()}
      made.if(Patch.makes(p, x), rest, x, w, d, b, h, g => fn.sent(rest, x, w, d, b, g))

# Heads
# -----

# a part or a function: a patch that touches no head
def Patch.is_low(p: Lk.Patch) -> Bool:
  match p:
    case Lk.Patch.part{_, _}:
      True{}
    case Lk.Patch.fn{_, _, _}:
      True{}
    case _:
      False{}

def Low(qs: Patches()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{p, rest}:
      K.P2({Patch.is_low(p) == True{} : Bool}, Low(rest))

type Head is Data:
  Head.start{}
  Head.table{}
  Head.code{}
  Head.names{}

def Head.kind(h: Head) -> U32:
  match h:
    case Head.start{}:
      65
    case Head.table{}:
      69
    case Head.code{}:
      67
    case Head.names{}:
      72

def low.put(p: Lk.Patch, h: Head, +d: Bs(), l: {Patch.is_low(p) == True{} : Bool}) -> {Put(Lk.Patch.pieces(p), Head.kind(h), 0, d) == d : Bs()}:
  match p h:
    case Lk.Patch.part{Lk.Part{_, _, _}, _} Head.start{}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _} Head.table{}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _} Head.code{}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _} Head.names{}:
      {==}
    case Lk.Patch.fn{_, _, _} Head.start{}:
      {==}
    case Lk.Patch.fn{_, _, _} Head.table{}:
      {==}
    case Lk.Patch.fn{_, _, _} Head.code{}:
      {==}
    case Lk.Patch.fn{_, _, _} Head.names{}:
      {==}
    case Lk.Patch.count{+n, +q} +h0:
      K.ff({Put(Lk.Patch.pieces(Lk.Patch.count{n, q}), Head.kind(h0), 0, d) == d : Bs()}, l)
    case Lk.Patch.start{+t, +n, +z} +h0:
      K.ff({Put(Lk.Patch.pieces(Lk.Patch.start{t, n, z}), Head.kind(h0), 0, d) == d : Bs()}, l)
    case Lk.Patch.table{+n, +a, +z} +h0:
      K.ff({Put(Lk.Patch.pieces(Lk.Patch.table{n, a, z}), Head.kind(h0), 0, d) == d : Bs()}, l)
    case Lk.Patch.code{+n, +z} +h0:
      K.ff({Put(Lk.Patch.pieces(Lk.Patch.code{n, z}), Head.kind(h0), 0, d) == d : Bs()}, l)
    case Lk.Patch.names{+k, +z} +h0:
      K.ff({Put(Lk.Patch.pieces(Lk.Patch.names{k, z}), Head.kind(h0), 0, d) == d : Bs()}, l)

# FACT: the heads stay
def head.same(qs: Patches(), +h: Head, +d: Bs(), l: Low(qs)) -> {New(qs, Head.kind(h), 0, d) == d : Bs()}:
  match qs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      (a, b) = l
      %Equal.sym(Bs(), Put(Lk.Patch.pieces(p), Head.kind(h), 0, d), d, low.put(p, h, d, a)) : {New(rest, Head.kind(h), 0, _) == d : Bs()}
      head.same(rest, h, d, b)

# the kinds N and P
def Count.kind(fns: Bool) -> U32:
  match fns:
    case True{}:
      78
    case False{}:
      80

def low.count(p: Lk.Patch, fns: Bool, +ps: Pieces(), l: {Patch.is_low(p) == True{} : Bool}) -> {Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(p), ps), Count.kind(fns)) == Sp.Host.count(ps, Count.kind(fns)) : U32}:
  match p fns:
    case Lk.Patch.part{Lk.Part{_, _, _}, _} True{}:
      {==}
    case Lk.Patch.part{Lk.Part{_, _, _}, _} False{}:
      {==}
    case Lk.Patch.fn{_, _, _} True{}:
      {==}
    case Lk.Patch.fn{_, _, _} False{}:
      {==}
    case Lk.Patch.count{+n, +q} +b:
      K.ff({Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.count{n, q}), ps), Count.kind(b)) == Sp.Host.count(ps, Count.kind(b)) : U32}, l)
    case Lk.Patch.start{+t, +n, +z} +b:
      K.ff({Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.start{t, n, z}), ps), Count.kind(b)) == Sp.Host.count(ps, Count.kind(b)) : U32}, l)
    case Lk.Patch.table{+n, +a, +z} +b:
      K.ff({Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.table{n, a, z}), ps), Count.kind(b)) == Sp.Host.count(ps, Count.kind(b)) : U32}, l)
    case Lk.Patch.code{+n, +z} +b:
      K.ff({Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.code{n, z}), ps), Count.kind(b)) == Sp.Host.count(ps, Count.kind(b)) : U32}, l)
    case Lk.Patch.names{+k, +z} +b:
      K.ff({Sp.Host.count(Sp.Host.pieces(Lk.Patch.pieces(Lk.Patch.names{k, z}), ps), Count.kind(b)) == Sp.Host.count(ps, Count.kind(b)) : U32}, l)

# FACT: how many functions and parts there are stays
def count.same(qs: Patches(), +fns: Bool, +ps: Pieces(), l: Low(qs)) -> {Sp.Host.count(Sp.Host.patches(qs, ps), Count.kind(fns)) == Sp.Host.count(ps, Count.kind(fns)) : U32}:
  match qs:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      (a, b) = l
      %low.count(p, fns, ps, a) : {Sp.Host.count(Sp.Host.patches(rest, Sp.Host.pieces(Lk.Patch.pieces(p), ps)), Count.kind(fns)) == _ : U32}
      count.same(rest, fns, Sp.Host.pieces(Lk.Patch.pieces(p), ps), b)

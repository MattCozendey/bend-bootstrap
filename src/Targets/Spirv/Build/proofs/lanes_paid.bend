# What a lane does not touch when it has said its half
# =====================================================
#
# At its start a lane writes its clock, and says the half of a record that it still had to say: then it owes nothing, and its word At.echo is 0. This is ./lanes_hush.bend for the two words of its slice. Zero: the new word is 0. Near says of the buffers before and after: each other word of each lane is the same, and the memory (the half was written before), the arrays and the program are. Sim says the same of what one lane sees. r: free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S

# The words
# ---------

def Has(xs: List<&2, Nat>, +n: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Nat.is_eq(n, x) || Has(rest, n)

# The words that the end of a lane may change. Another piece of code has other lists: then the same text says what it leaves, as each proof here only computes with them
# of the first words of a slice, those that the host reads
def Is.host(+p: Nat) -> Bool:
  Has(Nil{}, p)

# behind the machine, for each bank: the bank, the classes of the lanes that are away, and At.short; for the bank 0, and for the bank 1: the epoch, the pieces, the lanes, the free ones, and the board
def Is.link(+r: Bool, +q: Nat) -> Bool:
  Has([23n, 104n], q)

# whether the word p of the slice may change. links: where the machine ends
def Is.loose(+r: Bool, +links: Nat, +p: Nat) -> Bool:
  Is.host(p) || Is.link(r, Nat.sub(p, links))

# What a lane sees
# ----------------

def Word.sim(+b: Bool, +r: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Is.loose(r, links, p)), {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Maybe<&2, U32>})

def Words.sim(n: Nat, +b: Bool, +r: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Word.sim(b, r, links, v, u, p), Words.sim(p, b, r, links, v, u))

def Same.at(+u: Mm.Buffers, +v: Mm.Buffers, +p: Nat) -> Data:
  {Me.Read(u, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Maybe<&2, U32>}

# The status, and the words of a question. bs, cs: before and after; at: where the slice starts. They stay, or nothing was asked for, and perhaps the lane asks for pages now
def Status(+bs: Mm.Buffers, +cs: Mm.Buffers, +at: Nat) -> Data:
  Gc.Alt(S.Words.both(5n, cs, 0, at, bs, 0, at), Gc.And(S.Control.is(bs, Gr.U(at), 0), Gc.Alt(S.Control.is(cs, Gr.U(at), 0), S.Control.is(cs, Gr.U(at), 4))))

# those of the slice of the lane i: only the first lane asks
def Status.of(i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +at: Nat) -> Data:
  match i:
    case 0n:
      Status(bs, cs, at)
    case 1n++_:
      S.Words.both(5n, cs, 0, at, bs, 0, at)

def status.of(i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +at: Nat, h: S.Words.both(5n, cs, 0, at, bs, 0, at)) -> Status.of(i, bs, cs, at):
  match i:
    case 0n:
      Inl{h}
    case 1n++_:
      h

def status.any(i: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +at: Nat, h: Status.of(i, bs, cs, at)) -> Status(bs, cs, at):
  match i h:
    case 0n h:
      h
    case 1n++_ h:
      Inl{h}

# the lane owes nothing
def Zero(b: Bool, +two: Nat, +u: Mm.Buffers) -> Data:
  match b:
    case False{}:
      Unit
    case True{}:
      S.Link.is(u, two, G.At.echo(), 0)

def Zero.raw(b: Bool, +i: Nat, +two: Nat, +cs: Mm.Buffers) -> Data:
  match b:
    case False{}:
      Unit
    case True{}:
      Bt.Slot.is(cs, two, i, 104n, 0)

# b: whether it is the lane that ends
def Sim(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Words.sim(Sl.Slice.size(two), b, r, Sl.Slice.links(two), v, u), Gc.And(Status(v, u, 0n), Gc.And(Sc.Shared.same(u, v), Zero(b, two, u))))

# All lanes
# ---------

def Raw.sim(n: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Gc.Alt(S.Yes(b && Is.loose(r, links, p)), {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}), Raw.sim(p, b, r, links, start, bs, cs))

def One.sim(+i: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Raw.sim(Sl.Slice.size(two), Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), bs, cs), Gc.And(Status.of(i, bs, cs, Nat.mul(i, Sl.Slice.size(two))), Zero.raw(Nat.is_eq(i, l), i, two, cs)))

def Slices.sim(k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++i:
      Gc.And(One.sim(i, l, r, two, bs, cs), Slices.sim(i, l, r, two, bs, cs))

# the lane l ended: from bs to cs
# the first lane is short of memory (At.short): the word stays, or it was 1, and the lane asks now
def Wish(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt({S.Link(cs, two, G.At.short()) == S.Link(bs, two, G.At.short()) : Maybe<&2, U32>}, S.Link.is(bs, two, G.At.short(), 1))

def Near(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Gc.And(Sc.Shared.same(cs, bs), Gc.And(Slices.sim(64n, l, r, two, bs, cs), Wish(two, bs, cs))))

# One word
# --------

def loose.no(b: Bool, +q: Bool, +h: {q == False{} : Bool}) -> {b && q == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def word.of(+b: Bool, +r: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +nl: {b && Is.loose(r, links, p) == False{} : Bool}, h: Word.sim(b, r, links, v, u, p)) -> Same.at(u, v, p):
  match h:
    case Inl{e}:
      K.ff(Same.at(u, v, p), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e

def words.if(q: Bool, +n: Nat, +p: Nat, +b: Bool, +r: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: Word.sim(b, r, links, v, u, n), next: {Nat.is_lt(p, n) == True{} : Bool} -> Word.sim(b, r, links, v, u, p)) -> Word.sim(b, r, links, v, u, p):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Word.sim(b, r, links, v, u, _)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def words(n: Nat, +p: Nat, +b: Bool, +r: Bool, +links: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, w: Words.sim(n, b, r, links, v, u)) -> Word.sim(b, r, links, v, u, p):
  match n w:
    case 0n _:
      K.lt.zero((Word.sim(b, r, links, v, u, p)), p, h)
    case 1n++n Tuple{+x, +rest}:
      words.if(Nat.is_eq(p, n), n, p, b, r, links, v, u, {==}, h, x, g => words(n, p, b, r, links, v, u, g, rest))

# A word that may not change is the same
def same(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {b && Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, h: Sim(b, r, two, v, u)) -> Same.at(u, v, p):
  match h:
    case (w, _):
      word.of(b, r, Sl.Slice.links(two), v, u, p, nl, words(Sl.Slice.size(two), p, b, r, Sl.Slice.links(two), v, u, hp, w))

def host.no(+two: Nat, +q: Nat) -> {Is.host(Nat.add(Sl.Slice.links(two), q)) == False{} : Bool}:
  {==}

def link.loose(+b: Bool, +r: Bool, +two: Nat, +q: Nat, +nl: {b && Is.link(r, q) == False{} : Bool}) -> {b && Is.loose(r, Sl.Slice.links(two), Nat.add(Sl.Slice.links(two), q)) == False{} : Bool}:
  +z = Sl.Slice.links(two)
  %Equal.sym(Bool, Is.host(Nat.add(z, q)), False{}, host.no(two, q)) : {b && (_ || Is.link(r, Nat.sub(Nat.add(z, q), z))) == False{} : Bool}
  %Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : {b && Is.link(r, _) == False{} : Bool}
  nl

# A link stays
def link.at(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {b && Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  +z = Sl.Slice.links(two)
  %Gr.nat(z, q) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(Nat.add(z, q))), Me.Read(v, 0, Gr.U(Nat.add(z, q))), Some{x}, same(b, r, two, v, u, Nat.add(z, q), K.le.lt(Nat.add(z, q), Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(b, r, two, q, nl), s),
    (%Equal.sym(U32, Gr.U(Nat.add(z, q)), U32.add(Gr.U(z), Gr.U(q)), Gr.nat(z, q)) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def first.lt(+two: Nat, +p: Nat, +hp: Gc.Le(1n+p, 128n)) -> {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}:
  K.le.lt(p, Sl.Slice.size(two), K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}))

# the same for a number that is written out: it is none of the words that may change
def link(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  link.at(b, r, two, v, u, q, x, s, hq, loose.no(b, Is.link(r, q), nl), h)

def control.at(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {b && Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(u, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, same(b, r, two, v, u, p, first.lt(two, p, hp), nl, s), h)

# a word of the machine stays
def control(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +s: Sim(b, r, two, v, u), +hp: Gc.Le(1n+p, 128n), +nl: {Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, h: S.Control.is(v, Gr.U(p), x)) -> S.Control.is(u, Gr.U(p), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{x}, same(b, r, two, v, u, p, first.lt(two, p, hp), loose.no(b, Is.loose(r, Sl.Slice.links(two), p), nl), s), h)

# The memory
# ----------

def shared(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> Sc.Shared.same(u, v):
  match s:
    case (_, (_, (e, _))):
      e

def status(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> Status(v, u, 0n):
  match s:
    case (_, (e, _)):
      e

def memory(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Sim(b, r, two, v, u)) -> {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}:
  match s:
    case (_, (_, ((e, _), _))):
      e

# the word At.echo, when it was 0
def zero(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Sim(b, r, two, v, u), h: S.Link.is(v, two, G.At.echo(), 0)) -> S.Link.is(u, two, G.At.echo(), 0):
  match b s:
    case False{} s:
      link.at(False{}, r, two, v, u, 104n, 0, s, {==}, {==}, h)
    case True{} Tuple{_, Tuple{_, Tuple{_, z}}}:
      z

# a word of the memory stays
def read(+v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: Maybe<&2, U32>, +e: {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}, h: {Me.Read(v, 1, i) == x : Maybe<&2, U32>}) -> {Me.Read(u, 1, i) == x : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, i), Me.Read(v, 1, i), x, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Read.at(m, i), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e), h)

# A view
# ------

def raw.of(n: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +hn: Gc.Le(n, size), w: Raw.sim(n, b, r, links, start, bs, cs), +vw: Sc.Words.same(size, v, bs, start), +uw: Sc.Words.same(size, u, cs, start)) -> Words.sim(n, b, r, links, v, u):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, rest}:
      (Inl{e}, raw.of(p, b, r, links, start, size, bs, cs, v, u, K.le.trans(p, 1n+p, size, K.le.succ(p, p, K.le.refl(p)), hn), rest, vw, uw))
    case 1n++p Tuple{Inr{e}, rest}:
      +hp = {K.le.lt(p, size, hn) : {Nat.is_lt(p, size) == True{} : Bool}}
      (Inr{Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(cs, 0, U32.add(start, Gr.U(p))), Me.Read(v, 0, Gr.U(p)), Sc.words.at(size, u, cs, start, p, hp, uw),
          Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(start, Gr.U(p))), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Me.Read(v, 0, Gr.U(p)), e, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, U32.add(start, Gr.U(p))), Sc.words.at(size, v, bs, start, p, hp, vw))))},
        raw.of(p, b, r, links, start, size, bs, cs, v, u, K.le.trans(p, 1n+p, size, K.le.succ(p, p, K.le.refl(p)), hn), rest, vw, uw))

def all.if(q: Bool, +k: Nat, +i: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Nat.is_eq(i, k) == q : Bool}, +h: {Nat.is_lt(i, 1n+k) == True{} : Bool}, +x: One.sim(k, l, r, two, bs, cs),
  next: {Nat.is_lt(i, k) == True{} : Bool} -> One.sim(i, l, r, two, bs, cs)) -> One.sim(i, l, r, two, bs, cs):
  match q:
    case True{}:
      %Equal.sym(Nat, i, k, K.eq.nat(i, k, e)) : One.sim(_, l, r, two, bs, cs)
      x
    case False{}:
      next(K.lt.before(i, k, h, e))

def all(k: Nat, +i: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Nat.is_lt(i, k) == True{} : Bool}, w: Slices.sim(k, l, r, two, bs, cs)) -> One.sim(i, l, r, two, bs, cs):
  match k w:
    case 0n _:
      K.lt.zero((One.sim(i, l, r, two, bs, cs)), i, h)
    case 1n++k Tuple{+x, +rest}:
      all.if(Nat.is_eq(i, k), k, i, l, r, two, bs, cs, {==}, h, x, g => all(k, i, l, r, two, bs, cs, g, rest))

# the lane i sees u now, in place of v
def Seen(+b: Bool, +r: Bool, +i: Nat, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, two, u), Sim(b, r, two, v, u)))

def same.one(+u: Mm.Buffers, +cs: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, +k: U32, a: Sc.Buffer.same(u, cs, k), b: Sc.Buffer.same(cs, bs, k), c: Sc.Buffer.same(v, bs, k)) -> Sc.Buffer.same(u, v, k):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, k), Mm.Buffers.at(cs, k), Mm.Buffers.at(v, k), a, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, k), Mm.Buffers.at(bs, k), Mm.Buffers.at(v, k), b, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, k), Mm.Buffers.at(bs, k), c)))

def same.trans(+u: Mm.Buffers, +cs: Mm.Buffers, +bs: Mm.Buffers, +v: Mm.Buffers, a: Sc.Shared.same(u, cs), b: Sc.Shared.same(cs, bs), c: Sc.Shared.same(v, bs)) -> Sc.Shared.same(u, v):
  match a b c:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}} Tuple{c1, Tuple{c2, c3}}:
      (same.one(u, cs, bs, v, 1, a1, b1, c1), (same.one(u, cs, bs, v, 2, a2, b2, c2), same.one(u, cs, bs, v, 3, a3, b3, c3)))

def seen.word(+i: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +q: Nat, +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(i, two)), +hq: Gc.Le(1n+q, 128n)) -> {Me.Read(v, 0, Gr.U(q)) == Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), q))) : Maybe<&2, U32>}:
  %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), q)), U32.add(Sw.At(i, two), Gr.U(q)), Gr.nat(Nat.mul(i, Sl.Slice.size(two)), q)) : {Me.Read(v, 0, Gr.U(q)) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  Sc.words.at(Sl.Slice.size(two), v, bs, Sw.At(i, two), q, first.lt(two, q, hq), vw)

def seen.six(n: Nat, +i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(i, two)), +uw: Sc.Words.same(Sl.Slice.size(two), u, cs, Sw.At(i, two)), +hn: Gc.Le(n, 128n), h: S.Words.both(n, cs, 0, Nat.mul(i, Sl.Slice.size(two)), bs, 0, Nat.mul(i, Sl.Slice.size(two)))) -> S.Words.both(n, u, 0, 0n, v, 0, 0n):
  match n hn h:
    case 0n _ _:
      Unit{}
    case 1n++p +hn Tuple{x, more}:
      +at = {Nat.add(Nat.mul(i, Sl.Slice.size(two)), p) : Nat}
      (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(p)), Me.Read(cs, 0, Gr.U(at)), Me.Read(v, 0, Gr.U(p)), seen.word(i, two, u, cs, p, uw, hn), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Gr.U(at)), Me.Read(bs, 0, Gr.U(at)), Me.Read(v, 0, Gr.U(p)), x, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, Gr.U(at)), seen.word(i, two, v, bs, p, vw, hn)))),
        seen.six(p, i, two, v, u, bs, cs, vw, uw, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hn), more))

def seen.zero(+i: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +x: U32, +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(i, two)), h: S.Control.is(bs, Gr.U(Nat.mul(i, Sl.Slice.size(two))), x)) -> S.Control.is(v, Gr.U(0n), x):
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(0n)), Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), 0n))), Some{x}, seen.word(i, two, v, bs, 0n, vw, {==}), (%Equal.sym(Nat, Nat.add(Nat.mul(i, Sl.Slice.size(two)), 0n), Nat.mul(i, Sl.Slice.size(two)), K.add.zero(Nat.mul(i, Sl.Slice.size(two)))) : S.Control.is(bs, Gr.U(_), x); h))

def seen.status(+i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(i, two)), +uw: Sc.Words.same(Sl.Slice.size(two), u, cs, Sw.At(i, two)), h: Status(bs, cs, Nat.mul(i, Sl.Slice.size(two)))) -> Status(v, u, 0n):
  match h:
    case Inl{a}:
      Inl{seen.six(5n, i, two, v, u, bs, cs, vw, uw, {==}, a)}
    case Inr{Tuple{a, Inl{c}}}:
      Inr{(seen.zero(i, two, v, bs, 0, vw, a), Inl{seen.zero(i, two, u, cs, 0, uw, c)})}
    case Inr{Tuple{a, Inr{c}}}:
      Inr{(seen.zero(i, two, v, bs, 0, vw, a), Inr{seen.zero(i, two, u, cs, 4, uw, c)})}

def zero.view(b: Bool, +i: Nat, +two: Nat, +u: Mm.Buffers, +cs: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +w: S.View.of(cs, i, two, u), h: Zero.raw(b, i, two, cs)) -> Zero(b, two, u):
  match b h:
    case False{} _:
      Unit{}
    case True{} h:
      Sw.slot.link(cs, i, two, u, 104n, 0, f, {==}, w, h)

def seen.of(+l: Nat, +r: Bool, +i: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), w: One.sim(i, l, r, two, bs, cs), +sh: Sc.Shared.same(cs, bs), vw: S.View.of(bs, i, two, v), x: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, i, two, u)>) -> Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match w vw x:
    case Tuple{+w, Tuple{+st, z}} Tuple{+a, Tuple{_, +b}} Tuple{+u, Tuple{+c, Tuple{+d, +e}}}:
      (u, ((c, (d, e)), (raw.of(Sl.Slice.size(two), Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), Sl.Slice.size(two), bs, cs, v, u, K.le.refl(Sl.Slice.size(two)), w, a, c), (seen.status(i, two, v, u, bs, cs, a, c, status.any(i, bs, cs, Nat.mul(i, Sl.Slice.size(two)), st)), (same.trans(u, cs, bs, v, e, sh, b), zero.view(Nat.is_eq(i, l), i, two, u, cs, f, (c, (d, e)), z))))))

# EACH LANE SEES THE SAME, but for the words that may change
def seen(+l: Nat, +r: Bool, +i: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +sm: Sw.Small(two), n: Near(l, r, two, bs, cs), +vw: S.View.of(bs, i, two, v)) -> Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match n:
    case (+e, (+sh, (+w, _))):
      seen.of(l, r, i, two, v, bs, cs, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), all(64n, i, l, r, two, bs, cs, hi, w), sh, vw, Sw.view.move(i, two, v, bs, cs, sm, vw, e))

def stays.of(+l: Nat, +r: Bool, +i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(1n+i, two)), +c: Sc.Words.same(Sl.Slice.size(two), u, cs, Sw.At(1n+i, two)), h: One.sim(1n+i, l, r, two, bs, cs)) -> S.Words.both(5n, u, 0, 0n, v, 0, 0n):
  match h:
    case Tuple{_, Tuple{st, _}}:
      seen.six(5n, 1n+i, two, v, u, bs, cs, a, c, {==}, st)

# another lane than the first one: its status and the words of a question stay
def stays(+l: Nat, +r: Bool, +i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hi: {Nat.is_lt(1n+i, 64n) == True{} : Bool}, n: Near(l, r, two, bs, cs), a: S.View.of(bs, 1n+i, two, v), c: S.View.of(cs, 1n+i, two, u)) -> S.Words.both(5n, u, 0, 0n, v, 0, 0n):
  match n a c:
    case Tuple{_, Tuple{_, Tuple{+w, _}}} Tuple{+a, _} Tuple{+c, _}:
      stays.of(l, r, i, two, v, u, bs, cs, a, c, all(64n, 1n+i, l, r, two, bs, cs, hi, w))

# the first lane sees its slice also without a view
def raw.first(n: Nat, +b: Bool, +r: Bool, +links: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, w: Raw.sim(n, b, r, links, 0, bs, cs)) -> Words.sim(n, b, r, links, bs, cs):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Inl{e}, rest}:
      (Inl{e}, raw.first(p, b, r, links, bs, cs, rest))
    case 1n++p Tuple{Inr{e}, rest}:
      (Inr{(%Gr.zero.l(Gr.U(p)) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}; e)}, raw.first(p, b, r, links, bs, cs, rest))

def zero.first(b: Bool, +two: Nat, +cs: Mm.Buffers, h: Zero.raw(b, 0n, two, cs)) -> Zero(b, two, cs):
  match b h:
    case False{} _:
      Unit{}
    case True{} h:
      %Gr.nat(Sl.Slice.links(two), 104n) : {Me.Read(cs, 0, _) == Some{0} : Maybe<&2, U32>}
      h

def first.of(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sh: Sc.Shared.same(cs, bs), h: One.sim(0n, l, r, two, bs, cs)) -> Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  match h:
    case (w, (st, z)):
      (raw.first(Sl.Slice.size(two), Nat.is_eq(0n, l), r, Sl.Slice.links(two), bs, cs, w), (st, (sh, zero.first(Nat.is_eq(0n, l), two, cs, z))))

def first(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: Near(l, r, two, bs, cs)) -> Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  match n:
    case (_, (+sh, (+w, _))):
      first.of(l, r, two, bs, cs, sh, all(64n, 0n, l, r, two, bs, cs, {==}, w))

# A word of the slice of the lane i, without a view
# -------------------------------------------------

def Raw.word(+b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Is.loose(r, links, p)), {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>})

def raw.if(q: Bool, +n: Nat, +p: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: Raw.word(b, r, links, start, bs, cs, n), next: {Nat.is_lt(p, n) == True{} : Bool} -> Raw.word(b, r, links, start, bs, cs, p)) -> Raw.word(b, r, links, start, bs, cs, p):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Raw.word(b, r, links, start, bs, cs, _)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def raws(n: Nat, +p: Nat, +b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, w: Raw.sim(n, b, r, links, start, bs, cs)) -> Raw.word(b, r, links, start, bs, cs, p):
  match n w:
    case 0n _:
      K.lt.zero((Raw.word(b, r, links, start, bs, cs, p)), p, h)
    case 1n++n Tuple{+x, +rest}:
      raw.if(Nat.is_eq(p, n), n, p, b, r, links, start, bs, cs, {==}, h, x, g => raws(n, p, b, r, links, start, bs, cs, g, rest))

def raw.word(+b: Bool, +r: Bool, +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +nl: {b && Is.loose(r, links, p) == False{} : Bool}, h: Raw.word(b, r, links, start, bs, cs, p)) -> {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      K.ff(({Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e

def one.word(+i: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {Nat.is_eq(i, l) && Is.loose(r, Sl.Slice.links(two), p) == False{} : Bool}, h: One.sim(i, l, r, two, bs, cs)) ->
  {Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Maybe<&2, U32>}:
  match h:
    case (w, _):
      raw.word(Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), bs, cs, p, nl, raws(Sl.Slice.size(two), p, Nat.is_eq(i, l), r, Sl.Slice.links(two), Sw.At(i, two), bs, cs, hp, w))

# A link of the lane i stays, as board_text.bend of the machine says it
def slot(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, n: Near(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Is.link(r, q) == False{} : Bool}, h: Bt.Slot.is(bs, two, i, q, x)) -> Bt.Slot.is(cs, two, i, q, x):
  match n:
    case (_, (_, (w, _))):
      +p = {Nat.add(Sl.Slice.links(two), q) : Nat}
      +e = {Gr.nat(Nat.mul(i, Sl.Slice.size(two)), p) : {Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p)) == U32.add(Sw.At(i, two), Gr.U(p)) : U32}}
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p)), U32.add(Sw.At(i, two), Gr.U(p)), e) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))), Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))), Some{x},
        one.word(i, l, r, two, bs, cs, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, q, hq)), link.loose(Nat.is_eq(i, l), r, two, q, nl), all(64n, i, l, r, two, bs, cs, hi, w)), (%e : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

# The wish of the first lane for memory
# -------------------------------------

def not.both(+two: Nat, +bs: Mm.Buffers, -A: Data, a: S.Link.is(bs, two, G.At.short(), 0), b: S.Link.is(bs, two, G.At.short(), 1)) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(Maybe<&2, U32>, Bool, m => U32.is_eq(Maybe.default(&2, U32, m, 1), 1), Some{0}, Some{1}, Equal.trans(Maybe<&2, U32>, Some{0}, S.Link(bs, two, G.At.short()), Some{1}, Equal.sym(Maybe<&2, U32>, S.Link(bs, two, G.At.short()), Some{0}, a), b))))

# LEMMA. A lane without the wish has none later
def quiet.short(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: S.Link.is(bs, two, G.At.short(), 0), h: Wish(two, bs, cs)) -> S.Link.is(cs, two, G.At.short(), 0):
  match h:
    case Inl{e}:
      Equal.trans(Maybe<&2, U32>, S.Link(cs, two, G.At.short()), S.Link(bs, two, G.At.short()), Some{0}, e, a)
    case Inr{b}:
      not.both(two, bs, S.Link.is(cs, two, G.At.short(), 0), a, b)

def short.of(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: S.Link.is(bs, two, G.At.short(), 0), n: Near(l, r, two, bs, cs)) -> S.Link.is(cs, two, G.At.short(), 0):
  match n:
    case (_, (_, (_, w))):
      quiet.short(two, bs, cs, a, w)

# the wish as the lane i sees it: only the first lane has one
def Wish.lane(i: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match i:
    case 0n:
      Wish(two, v, u)
    case 1n+_:
      Unit

def wish.word(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +vw: Sc.Words.same(Sl.Slice.size(two), v, bs, Sw.At(0n, two))) -> {S.Link(v, two, G.At.short()) == S.Link(bs, two, G.At.short()) : Maybe<&2, U32>}:
  +p = {Nat.add(Sl.Slice.links(two), 89n) : Nat}
  %Gr.nat(Sl.Slice.links(two), 89n) : {Me.Read(v, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  %Gr.zero.l(Gr.U(p)) : {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  Sc.words.at(Sl.Slice.size(two), v, bs, Sw.At(0n, two), p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, 89n, {==})), vw)

def wish.both(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +a: {S.Link(v, two, G.At.short()) == S.Link(bs, two, G.At.short()) : Maybe<&2, U32>}, +c: {S.Link(u, two, G.At.short()) == S.Link(cs, two, G.At.short()) : Maybe<&2, U32>}, h: Wish(two, bs, cs)) -> Wish(two, v, u):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Maybe<&2, U32>, S.Link(u, two, G.At.short()), S.Link(cs, two, G.At.short()), S.Link(v, two, G.At.short()), c, Equal.trans(Maybe<&2, U32>, S.Link(cs, two, G.At.short()), S.Link(bs, two, G.At.short()), S.Link(v, two, G.At.short()), e, Equal.sym(Maybe<&2, U32>, S.Link(v, two, G.At.short()), S.Link(bs, two, G.At.short()), a)))}
    case Inr{o}:
      Inr{Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.short()), S.Link(bs, two, G.At.short()), Some{1}, a, o)}

# LEMMA. The wish as a lane sees it
def wish.view(i: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.View.of(bs, i, two, v), c: S.View.of(cs, i, two, u), n: Near(l, r, two, bs, cs)) -> Wish.lane(i, two, v, u):
  match i a c n:
    case 0n Tuple{a, _} Tuple{c, _} Tuple{_, Tuple{_, Tuple{_, w}}}:
      wish.both(two, v, u, bs, cs, wish.word(two, v, bs, a), wish.word(two, u, cs, c), w)
    case 1n+_ _ _ _:
      Unit{}

# LEMMA. Where the slice is the same
def wish.same(i: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, q: Sim(False{}, r, two, v, u)) -> Wish.lane(i, two, v, u):
  match i:
    case 0n:
      +p = {Nat.add(Sl.Slice.links(two), 89n) : Nat}
      Inl{(%Gr.nat(Sl.Slice.links(two), 89n) : {Me.Read(u, 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>}; same(False{}, r, two, v, u, p, K.le.lt(p, Sl.Slice.size(two), Sl.link.word(two, 89n, {==})), {==}, q))}
    case 1n+_:
      Unit{}

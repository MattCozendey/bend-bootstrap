# What the pass of a lane writes that gives its work up
# =====================================================
#
# It marks n offers of the lane from the place f on (Marked of ../../Machine/proofs/board_text.bend), and then it writes 5 at the link 17: Steps. LEMMAS word, bufs, like, slot, held: each other word of the control, the other memories, the
# zones, the links of the lane, and its entries.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/zones.bend as Zo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_alike.bend as Ak
import ./lanes_ended_pass.bend as Ep
import ./lanes_known_on.bend as Ko
import ./lanes_like_host.bend as Lk
import ./lanes_marks_shown.bend as Mk
import ./lanes_own_zones.bend as Oz
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Steps(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers) -> Data:
  Gc.And(Mk.Marks(n, f, bs, m1, two, l), {Bt.Hold.go(m1, two, l, 17n, 5) == Some{c1} : Ms()})

# Words that lie before the links of the lane
# -------------------------------------------

# the word p of the slice m
def Ow(+two: Nat, +m: Nat, +p: Nat) -> U32:
  U32.add(Gr.U(Nat.mul(m, Sl.Slice.size(two))), Gr.U(p))

def Below(+two: Nat, +l: Nat, +m: Nat, +p: Nat) -> Data:
  Gc.And(Gc.Le(1n+m, 64n), Gc.And(Gc.Le(1n+p, Sl.Slice.size(two)), Gc.Le(1n+Nat.add(Nat.mul(m, Sl.Slice.size(two)), p), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.links(two)))))

def miss.nat(+a: Nat, +b: Nat, +c: Nat, +i: Nat, +h: Gc.Le(1n+a, Nat.add(b, c))) -> No(Nat.is_eq(a, Nat.add(b, Nat.add(c, i)))):
  Mk.lt.ne(a, Nat.add(b, Nat.add(c, i)), Li.le([a, b, c, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, (h, Unit{}), {==}))

def same.nat(+a: Nat, +b: Nat, +e: {a == b : Nat}, +h: No(Nat.is_eq(a, b))) -> No(True{}):
  Equal.trans(Bool, True{}, Nat.is_eq(b, b), False{}, Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b)), (%e : No(Nat.is_eq(_, b)); h))

def miss.if(b: Bool, +two: Nat, +l: Nat, +i: Nat, +m: Nat, +p: Nat, +e: {U32.is_eq(Ow(two, m, p), P.At(l, two, i)) == b : Bool}, +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 128n), +ro: Re.Room(two), h: Below(two, l, m, p)) -> No(b):
  match b e h:
    case False{} _ _:
      {==}
    case True{} e Tuple{+hm, Tuple{+hp, +lt}}:
      +z = Sl.Slice.size(two)
      +q = Nat.add(Sl.Slice.links(two), i)
      +x = {No.eq.of(Ow(two, m, p), P.At(l, two, i), e) : {Ow(two, m, p) == P.At(l, two, i) : U32}}
      +y = {(%Equal.sym(U32, P.At(l, two, i), Ow(two, l, q), Gr.nat(Nat.mul(l, z), q)) : {U32.to_nat(_) == Nat.add(Nat.mul(l, z), q) : Nat}; Oz.place(l, two, q, hl, Sl.link.word(two, i, hi), ro)) : {U32.to_nat(P.At(l, two, i)) == Nat.add(Nat.mul(l, z), q) : Nat}}
      +n = {K.trans3(Nat, Nat.add(Nat.mul(m, z), p), U32.to_nat(Ow(two, m, p)), U32.to_nat(P.At(l, two, i)), Nat.add(Nat.mul(l, z), q), Equal.sym(Nat, U32.to_nat(Ow(two, m, p)), Nat.add(Nat.mul(m, z), p), Oz.place(m, two, p, hm, hp, ro)), Equal.cong(U32, Nat, w => U32.to_nat(w), Ow(two, m, p), P.At(l, two, i), x), y) : {Nat.add(Nat.mul(m, z), p) == Nat.add(Nat.mul(l, z), q) : Nat}}
      same.nat(Nat.add(Nat.mul(m, z), p), Nat.add(Nat.mul(l, z), q), n, miss.nat(Nat.add(Nat.mul(m, z), p), Nat.mul(l, z), Sl.Slice.links(two), i, lt))

def one.word(+two: Nat, +l: Nat, +i: Nat, +x: U32, +m: Nat, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 128n), +ro: Re.Room(two), +b: Below(two, l, m, p), +h: {Bt.Hold.go(bs, two, l, i, x) == Some{cs} : Ms()}) -> {Me.Read(cs, 0, Ow(two, m, p)) == Me.Read(bs, 0, Ow(two, m, p)) : Mu()}:
  Wr.other(bs, 0, P.At(l, two, i), x, cs, 0, Ow(two, m, p), h, (%Equal.sym(Bool, U32.is_eq(Ow(two, m, p), P.At(l, two, i)), False{}, miss.if(U32.is_eq(Ow(two, m, p), P.At(l, two, i)), two, l, i, m, p, {==}, hl, hi, ro, b)) : Yes(Bool.not(_)); {==}))

def Cut(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, ds => Gc.And({Bt.Hold.go(bs, two, l, Mk.Phase(f), 1) == Some{ds} : Ms()}, Mk.Marks(q, 1n+f, ds, cs, two, l)))

def cut(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Mk.Marks(1n+q, f, bs, cs, two, l)) -> Cut(q, f, two, l, bs, cs):
  Mk.cut(Bt.Hold.go(bs, two, l, Mk.Phase(f), 1), q, f, two, l, cs, h)

def pha.in(+q: Nat, +f: Nat, +h: Gc.Le(Nat.add(1n+q, f), 8n)) -> Gc.Le(1n+Mk.Phase(f), 128n):
  Mk.pha.low(f, K.le.trans(1n+f, 1n+Nat.add(q, f), 8n, K.le.right(q, f), h))

def word.step(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +m: Nat, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h8: Gc.Le(Nat.add(1n+q, f), 8n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +b: Below(two, l, m, p), next: @+ds: Mm.Buffers -> Mk.Marks(q, 1n+f, ds, cs, two, l) -> {Me.Read(cs, 0, Ow(two, m, p)) == Me.Read(ds, 0, Ow(two, m, p)) : Mu()}, s: Cut(q, f, two, l, bs, cs)) -> {Me.Read(cs, 0, Ow(two, m, p)) == Me.Read(bs, 0, Ow(two, m, p)) : Mu()}:
  match s:
    case Tuple{+ds, Tuple{+e, +g}}:
      Equal.trans(Mu(), Me.Read(cs, 0, Ow(two, m, p)), Me.Read(ds, 0, Ow(two, m, p)), Me.Read(bs, 0, Ow(two, m, p)), next(ds)(g), one.word(two, l, Mk.Phase(f), 1, m, p, bs, ds, hl, pha.in(q, f, h8), ro, b, e))

def marks.word(n: Nat, +f: Nat, +two: Nat, +l: Nat, +m: Nat, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +b: Below(two, l, m, p), h: Mk.Marks(n, f, bs, cs, two, l)) -> {Me.Read(cs, 0, Ow(two, m, p)) == Me.Read(bs, 0, Ow(two, m, p)) : Mu()}:
  match n:
    case 0n:
      Equal.cong(Mm.Buffers, Mu(), z => Me.Read(z, 0, Ow(two, m, p)), cs, bs, Equal.sym(Mm.Buffers, bs, cs, K.some.inj(Mm.Buffers, bs, cs, h)))
    case 1n+(+q):
      word.step(q, f, two, l, m, p, bs, cs, h8, hl, ro, b, +ds => g => marks.word(q, 1n+f, two, l, m, p, ds, cs, Mk.up.next(q, f, h8), hl, ro, b, g), cut(q, f, two, l, bs, cs, h))

# LEMMA
def word(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +m: Nat, +p: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +b: Below(two, l, m, p), h: Steps(n, f, two, l, bs, m1, c1)) -> {Me.Read(c1, 0, Ow(two, m, p)) == Me.Read(bs, 0, Ow(two, m, p)) : Mu()}:
  match h:
    case Tuple{+a, +c}:
      Equal.trans(Mu(), Me.Read(c1, 0, Ow(two, m, p)), Me.Read(m1, 0, Ow(two, m, p)), Me.Read(bs, 0, Ow(two, m, p)), one.word(two, l, 17n, 5, m, p, m1, c1, hl, {==}, ro, b, c), marks.word(n, f, two, l, m, p, bs, m1, h8, hl, ro, b, a))

# The sizes and the other memories
# --------------------------------

def Bufs(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, Sc.Shared.same(cs, bs))

def bufs.then(+bs: Mm.Buffers, +ds: Mm.Buffers, +cs: Mm.Buffers, a: Bufs(bs, ds), b: Bufs(ds, cs)) -> Bufs(bs, cs):
  match a b:
    case Tuple{+a0, Tuple{+a1, Tuple{+a2, +a3}}} Tuple{+b0, Tuple{+b1, Tuple{+b2, +b3}}}:
      (Equal.trans(Mu(), W.Size(cs, 0), W.Size(ds, 0), W.Size(bs, 0), b0, a0), (Equal.trans(Mb(), Mm.Buffers.at(cs, 1), Mm.Buffers.at(ds, 1), Mm.Buffers.at(bs, 1), b1, a1),
        (Equal.trans(Mb(), Mm.Buffers.at(cs, 2), Mm.Buffers.at(ds, 2), Mm.Buffers.at(bs, 2), b2, a2), Equal.trans(Mb(), Mm.Buffers.at(cs, 3), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), b3, a3))))

def one.bufs(+two: Nat, +l: Nat, +i: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Bt.Hold.go(bs, two, l, i, x) == Some{cs} : Ms()}) -> Bufs(bs, cs):
  +a = P.At(l, two, i)
  (W.size(bs, 0, a, x, cs, 0, h), (Sc.buffer.keep(bs, 0, a, x, cs, 1, {==}, h), (Sc.buffer.keep(bs, 0, a, x, cs, 2, {==}, h), Sc.buffer.keep(bs, 0, a, x, cs, 3, {==}, h))))

def bufs.step(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, next: @+ds: Mm.Buffers -> Mk.Marks(q, 1n+f, ds, cs, two, l) -> Bufs(ds, cs), s: Cut(q, f, two, l, bs, cs)) -> Bufs(bs, cs):
  match s:
    case Tuple{+ds, Tuple{+e, +g}}:
      bufs.then(bs, ds, cs, one.bufs(two, l, Mk.Phase(f), 1, bs, ds, e), next(ds)(g))

def marks.bufs(n: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Mk.Marks(n, f, bs, cs, two, l)) -> Bufs(bs, cs):
  match n:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, h) : Bufs(bs, _)
      ({==}, ({==}, ({==}, {==})))
    case 1n+(+q):
      bufs.step(q, f, two, l, bs, cs, +ds => g => marks.bufs(q, 1n+f, two, l, ds, cs, g), cut(q, f, two, l, bs, cs, h))

# LEMMA
def bufs(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, h: Steps(n, f, two, l, bs, m1, c1)) -> Bufs(bs, c1):
  match h:
    case Tuple{+a, +c}:
      bufs.then(bs, m1, c1, marks.bufs(n, f, two, l, bs, m1, a), one.bufs(two, l, 17n, 5, m1, c1, c))

# The zones
# ---------

def In(+zn: Zo.Zones(), +two: Nat, +l: Nat, +i: U32) -> Data:
  Yes(Tt.Writes(zn, 0, U32.add(Ko.Start(l, two), U32.add(Ko.Rel(two), i))))

# the phases of k places from j on
def Phases(k: Nat, +j: Nat, +zn: Zo.Zones(), +two: Nat, +l: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+q:
      Gc.And(In(zn, two, l, Gr.U(Mk.Phase(j))), Phases(q, 1n+j, zn, two, l))

def Zoned(+zn: Zo.Zones(), +two: Nat, +l: Nat) -> Data:
  Gc.And(Phases(8n, 0n, zn, two, l), In(zn, two, l, 17))

def phase.in(f: Nat, k: Nat, +j: Nat, +zn: Zo.Zones(), +two: Nat, +l: Nat, hf: Gc.Le(1n+f, k), h: Phases(k, j, zn, two, l)) -> In(zn, two, l, Gr.U(Mk.Phase(Nat.add(f, j)))):
  match f k hf h:
    case 0n 0n hf _:
      K.ff(In(zn, two, l, Gr.U(Mk.Phase(Nat.add(0n, j)))), hf)
    case 0n 1n+_ _ Tuple{a, _}:
      a
    case 1n+(+g) 0n hf _:
      K.ff(In(zn, two, l, Gr.U(Mk.Phase(Nat.add(1n+g, j)))), hf)
    case 1n+(+g) 1n+(+q) hf Tuple{_, b}:
      %K.add.succ(g, j) : In(zn, two, l, Gr.U(Mk.Phase(_)))
      phase.in(g, q, 1n+j, zn, two, l, hf, b)

def put(+two: Nat, +l: Nat, +i: Nat, +x: U32, +zn: Zo.Zones(), +bs: Mm.Buffers, +cs: Mm.Buffers, +o: In(zn, two, l, Gr.U(i)), +h: {Bt.Hold.go(bs, two, l, i, x) == Some{cs} : Ms()}) -> Sa.Like(zn, bs, cs):
  Ak.put(zn, bs, cs, P.At(l, two, i), x, (%P.own(l, two, i) : Yes(Tt.Writes(zn, 0, _)); o), h)

def like.step(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +zn: Zo.Zones(), +bs: Mm.Buffers, +cs: Mm.Buffers, +o: In(zn, two, l, Gr.U(Mk.Phase(f))), next: @+ds: Mm.Buffers -> Mk.Marks(q, 1n+f, ds, cs, two, l) -> Sa.Like(zn, ds, cs), s: Cut(q, f, two, l, bs, cs)) -> Sa.Like(zn, bs, cs):
  match s:
    case Tuple{+ds, Tuple{+e, +g}}:
      Ak.then(zn, bs, ds, cs, put(two, l, Mk.Phase(f), 1, zn, bs, ds, o, e), next(ds)(g))

def here(+q: Nat, +f: Nat, +two: Nat, +l: Nat, +zn: Zo.Zones(), +h8: Gc.Le(Nat.add(1n+q, f), 8n), +z: Phases(8n, 0n, zn, two, l)) -> In(zn, two, l, Gr.U(Mk.Phase(f))):
  %K.add.zero(f) : In(zn, two, l, Gr.U(Mk.Phase(_)))
  phase.in(f, 8n, 0n, zn, two, l, K.le.trans(1n+f, 1n+Nat.add(q, f), 8n, K.le.right(q, f), h8), z)

def marks.like(n: Nat, +f: Nat, +two: Nat, +l: Nat, +zn: Zo.Zones(), +bs: Mm.Buffers, +cs: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), +z: Phases(8n, 0n, zn, two, l), h: Mk.Marks(n, f, bs, cs, two, l)) -> Sa.Like(zn, bs, cs):
  match n:
    case 0n:
      %K.some.inj(Mm.Buffers, bs, cs, h) : Sa.Like(zn, bs, _)
      (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}})))
    case 1n+(+q):
      like.step(q, f, two, l, zn, bs, cs, here(q, f, two, l, zn, h8, z), +ds => g => marks.like(q, 1n+f, two, l, zn, ds, cs, Mk.up.next(q, f, h8), z, g), cut(q, f, two, l, bs, cs, h))

# LEMMA
def like(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +zn: Zo.Zones(), +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), z: Zoned(zn, two, l), h: Steps(n, f, two, l, bs, m1, c1)) -> Sa.Like(zn, bs, c1):
  match z h:
    case Tuple{+ph, +o} Tuple{+a, +c}:
      Ak.then(zn, bs, m1, c1, marks.like(n, f, two, l, zn, bs, m1, h8, ph, a), put(two, l, 17n, 5, zn, m1, c1, o, c))

# The links of the lane
# ---------------------

# LEMMA
def slot(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +q: Nat, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), +sq: Se.Small(q), +o: Mk.Off(n, f, q), +ne: No(Nat.is_eq(q, 17n)), h: Steps(n, f, two, l, bs, m1, c1)) -> {Bt.Slot(c1, two, l, q) == Bt.Slot(bs, two, l, q) : Mu()}:
  match h:
    case Tuple{+a, +c}:
      Equal.trans(Mu(), Bt.Slot(c1, two, l, q), Bt.Slot(m1, two, l, q), Bt.Slot(bs, two, l, q), Mk.write.other(l, two, 17n, q, 5, m1, c1, {==}, sq, ne, c), Mk.other(n, f, q, bs, m1, two, l, h8, sq, o, a))

def up.to(+a: Nat, +b: Nat, +h: Gc.Le(Nat.add(1n+a, b), 8n)) -> Gc.Le(1n+b, 8n):
  K.le.trans(1n+b, 1n+Nat.add(a, b), 8n, K.le.right(a, b), h)

# entries that the word 17 leaves
def held.on(es: List<&2, S.Entry>, +j: Nat, +two: Nat, +l: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +hj: Gc.Le(Nat.add(List.length(&2, S.Entry, es), j), 8n), +c: {Bt.Hold.go(bs, two, l, 17n, 5) == Some{cs} : Ms()}, h: Mk.Held(es, j, bs, two, l)) -> Mk.Held(es, j, cs, two, l):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, r}:
      +m = List.length(&2, S.Entry, rest)
      ((Mk.slot.move(bs, cs, two, l, Mk.Rec(j), 0, Mk.write.other(l, two, 17n, Mk.Rec(j), 5, bs, cs, {==}, Mk.rec.small(j, up.to(m, j, hj)), {==}, c), a), Mk.slot.move(bs, cs, two, l, Mk.Phase(j), 4, Mk.write.other(l, two, 17n, Mk.Phase(j), 5, bs, cs, {==}, Mk.pha.small(j, up.to(m, j, hj)), {==}, c), b)),
        held.on(rest, 1n+j, two, l, bs, cs, Mk.up.next(m, j, hj), c, r))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, r}:
      +m = List.length(&2, S.Entry, rest)
      ((Mk.slot.move(bs, cs, two, l, Mk.Rec(j), S.Bytes(id), Mk.write.other(l, two, 17n, Mk.Rec(j), 5, bs, cs, {==}, Mk.rec.small(j, up.to(m, j, hj)), {==}, c), a), Mk.slot.move(bs, cs, two, l, Mk.Phase(j), S.Phase.number(p), Mk.write.other(l, two, 17n, Mk.Phase(j), 5, bs, cs, {==}, Mk.pha.small(j, up.to(m, j, hj)), {==}, c), b)),
        held.on(rest, 1n+j, two, l, bs, cs, Mk.up.next(m, j, hj), c, r))

# From what the pass left
# -----------------------

# LEMMA. The link 17 was there
def steps(+n: Nat, +f: Nat, +two: Nat, +l: Nat, +x: U32, +bs: Mm.Buffers, +m1: Mm.Buffers, +c1: Mm.Buffers, +h8: Gc.Le(Nat.add(n, f), 8n), +a: Mk.Marks(n, f, bs, m1, two, l), +lk: Bt.Slot.is(bs, two, l, 17n, x), +e: {c1 == Ep.Five(two, l, m1) : Mm.Buffers}) -> Steps(n, f, two, l, bs, m1, c1):
  +i = P.At(l, two, 17n)
  +y = {Equal.trans(Mu(), Bt.Slot(m1, two, l, 17n), Bt.Slot(bs, two, l, 17n), Some{x}, Mk.other(n, f, 17n, bs, m1, two, l, h8, {==}, Inl{Li.le([f], Nil{}, Li.E.k{18n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Unit{}, {==})}, a), lk) : Bt.Slot.is(m1, two, l, 17n, x)}
  (a, (%Equal.sym(Mm.Buffers, c1, Ep.Five(two, l, m1), e) : {Bt.Hold.go(m1, two, l, 17n, 5) == Some{_} : Ms()};
    (%Equal.sym(U32, U32.add(Ep.At(l, two), U32.add(Gr.U(Sl.Slice.links(two)), 17)), P.At(l, two, 17n), P.own(l, two, 17n)) : {Bt.Hold.go(m1, two, l, 17n, 5) == Some{St.Do(m1, 0, _, 5)} : Ms()}; St.do.is(m1, 0, i, 5, Lk.in.of.read(m1, 0, i, x, y)))))

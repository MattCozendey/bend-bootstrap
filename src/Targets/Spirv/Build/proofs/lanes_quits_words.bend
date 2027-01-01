# The words of its task that a lane still finds when its turn has failed
# ======================================================================
#
# The state before the turn speaks of the save of that state (u). The turn did not start from there but from the buffers before that save (bs), and gave ds. The offers of the lane and its own work are
# in words that neither the save nor the turn writes, so ds has them too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/spared.bend as Sp
import ./lanes_state.bend as S
import ./lanes_places.bend as P
import ./lanes_back_waits.bend as Bw
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Rw
import ./lanes_joins_keeps.bend as Jk
import ./lanes_known_on.bend as Ko
import ./lanes_save_keeps.bend as Sk
import ./lanes_quits_wide.bend as Wi

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Nums() -> Data:
  List<&2, U32>

# The words
# ---------

def Up() -> Zo.Zones():
  List.append(&2, Zo.Zone, Rw.Rel(), [Sa.One.word(87n), Sa.One.word(88n)])

# what the save and the turn may write, for the slice that starts at a
def Few(+a: Nat, +two: Nat, +ps: Nums()) -> Zo.Zones():
  Con{Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}, List.append(&2, Zo.Zone, Rw.Moved(Up(), Nat.add(a, Sl.Slice.links(two))), Wi.Cells(ps))}

# the words that stay: what the lane does, its offers, its own work, the way back and the first lane's parked place
def Stay() -> Nums():
  [17, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 102, 104, 105, 119, 47, 49, 100, 48]

def good(+i: U32, h: Yes(Re.Told.has(Stay(), i))) -> Yes(Rw.Good(Up(), i)):
  Rw.good.of(Stay(), Up(), i, {==}, h)

def out(+a: Nat, +two: Nat, +ps: Nums(), +i: U32, +j: U32, +e: {U32.to_nat(j) == Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)) : Nat}, +h: Yes(Re.Told.has(Stay(), i))) -> No(Zo.Zones.have(Few(a, two, ps), Rw.At0(j))):
  +c = Nat.add(a, Sl.Slice.links(two))
  +z = {[Zo.Zone{True{}, 0, Nat.add(a, 6n), Nat.sub(Sl.Slice.links(two), 6n)}] : Zo.Zones()}
  Rw.app(z, List.append(&2, Zo.Zone, Rw.Moved(Up(), c), Wi.Cells(ps)), Rw.At0(j), V.out(z, j, 0n, c, (Inr{(K.le.of_zero(Nat.add(a, 6n)), Rw.low.end(a, two))}, Unit{}), Inr{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(c, U32.to_nat(i)), e) : Gc.Le(c, _); K.le.add(c, U32.to_nat(i)))}),
    Rw.app(Rw.Moved(Up(), c), Wi.Cells(ps), Rw.At0(j), Rw.moved(Up(), c, i, j, e, Rw.not.yes(Zo.Zones.have(Up(), Rw.At0(i)), K.and.l(Bool.not(Zo.Zones.have(Up(), Rw.At0(i))), Nat.is_le(1n+U32.to_nat(i), 128n), good(i, h)))), Wi.cells.no(ps, j)))

def same(+l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +h: Yes(Re.Told.has(Stay(), i)), +k: Sa.Keeps(Few(Jk.Start(l, two), two, ps), u, w)) -> Sp.Same(u, w, 0, Rw.Raw(l, two, i)):
  +a = Nat.mul(l, Sl.Slice.size(two))
  +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  +hp = Sl.link.word(two, U32.to_nat(i), K.and.r(Bool.not(Zo.Zones.have(Up(), Rw.At0(i))), Nat.is_le(1n+U32.to_nat(i), 128n), good(i, h)))
  +j = Rw.Raw(l, two, i)
  Pl.keeps(Few(a, two, ps), u, w, 0, j, out(a, two, ps, i, j, Equal.trans(Nat, U32.to_nat(j), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), V.here(l, two, p, V.places.fit(l, two, p, hl, hp, V.fits(two, ro))), Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))), h), k, {==})

def words(+l: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, h: S.View.of(bs, l, two, v)) -> Sc.Words.same(Sl.Slice.size(two), v, bs, Gr.U(Nat.mul(l, Sl.Slice.size(two)))):
  match h:
    case Tuple{a, _}:
      a

# what is the same on both sides, as each lemma below takes it
def Both(+l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)), Gc.And(Sa.Keeps(Few(Jk.Start(l, two), two, ps), u, w), Gc.And(S.View.of(u, l, two, vu), S.View.of(w, l, two, v))))

# LEMMA: one of these words
def link(+l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +i: U32, +x: U32, b: Both(l, two, ps, u, w, vu, v), +h: Yes(Re.Told.has(Stay(), i)), +e: S.Link.is(vu, two, i, x)) -> S.Link.is(v, two, i, x):
  match b:
    case Tuple{Tuple{+hl, +ro}, Tuple{+k, Tuple{+a, +c}}}:
      +hi = K.and.r(Bool.not(Zo.Zones.have(Up(), Rw.At0(i))), Nat.is_le(1n+U32.to_nat(i), 128n), good(i, h))
      +j = Rw.Raw(l, two, i)
      K.trans3(Maybe<&2, U32>, S.Link(v, two, i), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, Rw.seen(l, two, i, v, w, hi, words(l, two, v, w, c)), V.same.read(u, w, 0, j, same(l, two, ps, u, w, i, hl, ro, h, k)),
        Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, j), S.Link(vu, two, i), Some{x}, Equal.sym(Maybe<&2, U32>, S.Link(vu, two, i), Me.Read(u, 0, j), Rw.seen(l, two, i, vu, u, hi, words(l, two, vu, u, a))), e))

# The offers
# ----------

def All(n: Nat, +s: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+m:
      Re.Told.has(Stay(), Gr.U(s)) && All(m, 1n+s)

def all.at(i: Nat, n: Nat, +s: Nat, le: Gc.Le(1n+i, n), +h: Yes(All(n, s))) -> Yes(Re.Told.has(Stay(), Gr.U(Nat.add(s, i)))):
  match i n:
    case 0n 0n:
      K.ff(Yes(Re.Told.has(Stay(), Gr.U(Nat.add(s, 0n)))), le)
    case 1n+(+k) 0n:
      K.ff(Yes(Re.Told.has(Stay(), Gr.U(Nat.add(s, 1n+k)))), le)
    case 0n 1n+(+m):
      %Equal.sym(Nat, Nat.add(s, 0n), s, K.add.zero(s)) : Yes(Re.Told.has(Stay(), Gr.U(_)))
      K.and.l(Re.Told.has(Stay(), Gr.U(s)), All(m, 1n+s), h)
    case 1n+(+k) 1n+(+m):
      %Equal.sym(Nat, Nat.add(s, 1n+k), 1n+Nat.add(s, k), K.add.succ(s, k)) : Yes(Re.Told.has(Stay(), Gr.U(_)))
      all.at(k, m, 1n+s, le, K.and.r(Re.Told.has(Stay(), Gr.U(s)), All(m, 1n+s), h))

def at(+l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +x: U32, +li: Gc.Le(1n+i, 16n), +b: Both(l, two, ps, u, w, vu, v), e: S.Link.is(vu, two, Gr.U(Nat.add(64n, i)), x)) -> S.Link.is(v, two, Gr.U(Nat.add(64n, i)), x):
  link(l, two, ps, u, w, vu, v, Gr.U(Nat.add(64n, i)), x, b, all.at(i, 16n, 64n, li, {==}), e)

def pair(+l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +i: Nat, +x: U32, +y: U32, +li: Gc.Le(2n+i, 16n), +b: Both(l, two, ps, u, w, vu, v), h: Gc.And(S.Link.is(vu, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(vu, two, U32.inc(Gr.U(Nat.add(64n, i))), y))) ->
  Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, i)), x), S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, i))), y)):
  match h:
    case (a, c):
      (at(l, two, ps, u, w, vu, v, i, x, K.le.trans(1n+i, 2n+i, 16n, K.le.right(1n, 1n+i), li), b, a),
        (%Equal.sym(U32, U32.inc(Gr.U(Nat.add(64n, i))), Gr.U(Nat.add(65n, i)), P.inc(Nat.add(64n, i))) : S.Link.is(v, two, _, y);
          %K.add.succ(64n, i) : S.Link.is(v, two, Gr.U(_), y);
          at(l, two, ps, u, w, vu, v, 1n+i, y, li, b, (%Equal.sym(Nat, Nat.add(64n, 1n+i), Nat.add(65n, i), K.add.succ(64n, i)) : S.Link.is(vu, two, Gr.U(_), y); (%P.inc(Nat.add(64n, i)) : S.Link.is(vu, two, _, y); c)))))

# LEMMA
def offers(es: List<&2, S.Entry>, +l: Nat, +two: Nat, +ps: Nums(), +i: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +le: Gc.Le(Nat.add(Nat.double(List.length(&2, S.Entry, es)), i), 16n), +b: Both(l, two, ps, u, w, vu, v), h: S.Offers.at(es, vu, two, Gr.U(Nat.add(64n, i)))) -> S.Offers.at(es, v, two, Gr.U(Nat.add(64n, i))):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, more}:
      +n = List.length(&2, S.Entry, rest)
      (pair(l, two, ps, u, w, vu, v, i, 0, 4, Bw.few(n, i, le), b, a), Bw.back(rest, v, two, i, offers(rest, l, two, ps, 2n+i, u, w, vu, v, Bw.less(n, i, le), b, Bw.next(rest, vu, two, i, more))))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{a, more}:
      +n = List.length(&2, S.Entry, rest)
      (pair(l, two, ps, u, w, vu, v, i, S.Bytes(id), S.Phase.number(p), Bw.few(n, i, le), b, a), Bw.back(rest, v, two, i, offers(rest, l, two, ps, 2n+i, u, w, vu, v, Bw.less(n, i, le), b, Bw.next(rest, vu, two, i, more))))

def twice(+n: Nat, +l: Gc.Le(1n+n, 8n)) -> Gc.Le(Nat.add(Nat.double(n), 2n), 16n):
  Li.le([n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{2n}}, Li.E.k{16n}, (l, (l, Unit{})), {==})

# LEMMA: the own work
def own(o: S.Own, +l: Nat, +two: Nat, +ps: Nums(), +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +b: Both(l, two, ps, u, w, vu, v), h: S.Own.at(Some{o}, vu, two)) -> S.Own.at(Some{o}, v, two):
  match o h:
    case S.Own{+id, _, _} Tuple{x, Tuple{y, z}}:
      (link(l, two, ps, u, w, vu, v, 64, S.Bytes(id), b, {==}, x), (link(l, two, ps, u, w, vu, v, 65, 3, b, {==}, y), link(l, two, ps, u, w, vu, v, G.At.own(), S.Bytes(id), b, {==}, z)))

# The two steps
# -------------

# LEMMA: those of the save are among them
def slice(+l: Nat, +two: Nat, +ps: Nums()) -> Jk.Low(l, two, Few(Jk.Start(l, two), two, ps)):
  (Inl{{==}}, (Inr{Inl{{==}}}, (Inr{Inr{Inl{{==}}}}, (Inr{Inr{Inr{Inl{{==}}}}}, (Inr{Inr{Inr{Inr{Inl{{==}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}, (Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}, Unit{}))))))))

def spots(+l: Nat, +two: Nat, +ps: Nums(), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two)) -> Sk.Spots.in(Sk.Saved(), Few(Jk.Start(l, two), two, ps), Ko.Start(l, two), Ko.Rel(two)):
  Jk.saved(l, two, Few(Jk.Start(l, two), two, ps), hl, ro, slice(l, two, ps))

# LEMMA
def keeps(+l: Nat, +two: Nat, +ps: Nums(), +bs: Mm.Buffers, +u: Mm.Buffers, +ds: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), a: Sa.From(Few(Jk.Start(l, two), two, ps), bs, u), b: Sa.From(Wi.Words(Ko.Start(l, two), Ko.Rel(two), ps), bs, ds)) -> Sa.Keeps(Few(Jk.Start(l, two), two, ps), u, ds):
  +zs = Few(Jk.Start(l, two), two, ps)
  (bs, (ds, (Wi.turn(Ko.Start(l, two), Ko.Rel(two), ps, zs, bs, ds, (Jk.link(l, two, zs, G.At.full(), 87n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}), (Jk.link(l, two, zs, G.At.count(), 88n, {==}, {==}, hl, ro, Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}), Wi.cells.of(ps, Con{Zo.Zone{True{}, 0, Nat.add(Jk.Start(l, two), 6n), Nat.sub(Sl.Slice.links(two), 6n)}, Rw.Moved(Up(), Nat.add(Jk.Start(l, two), Sl.Slice.links(two)))}))), b), (a, Pl.from.none(zs, ds)))))

# lanes: the memory with the records of all entries
# =================================================
#
# ./lanes_records_memory.bend for each entry that gets a record. b: the word with the pointer to the frame of the first entry, in the watched frames; m0: the memory before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice_view.bend as Vw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_record_code.bend as Rc
import ./lanes_records.bend as Rs
import ./lanes_records_memory.bend as Rm
import ./lanes_control.bend as Ct
import ../../../../Shared/proofs/double.bend as D
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/floats/add.bend as Fa
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Sc

def One.makes(e: Rs.One) -> Bool:
  match e:
    case Rs.One{r, k, _, _, _, _, _}:
      Bool.and(r, k)

# the memory with a record at a, when the entry gets one
def One.mem(e: Rs.One, +m: H.Mem(), +a: Nat, +w: Nt.Wd) -> H.Mem():
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      Rm.Mem(m, a, w)
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      m
    case Rs.One{False{}, _, _, _, _, _, _}:
      m

def All.mem(es: Rs.Ones(), +a: Nat, +b: Nat, +m0: H.Mem(), m: H.Mem()) -> H.Mem():
  match es:
    case Nil{}:
      m
    case Con{+e, rest}:
      All.mem(rest, Rs.Next(e, a), 1n+b, m0, One.mem(e, m, a, Nt.Mem.get(m0, b)))

# the halves that the code copies are those of the word
def Pointer(e: Rs.One, +n: Lr.Nums, +ms: Lw.Marks(), +w: Nt.Wd) -> Data:
  match e:
    case Rs.One{True{}, True{}, _, _, +fl, +fh, _}:
      Lw.Is(n, ms, w, fl, fh)
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      Unit
    case Rs.One{False{}, _, _, _, _, _, _}:
      Unit

def Pointers(es: Rs.Ones(), +n: Lr.Nums, +ms: Lw.Marks(), +b: Nat, +m0: H.Mem()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Pointer(e, n, ms, Nt.Mem.get(m0, b)), Pointers(rest, n, ms, 1n+b, m0))

# The size
# --------

def Halves(+q: Nat) -> Nat:
  Q.times2(14n, q)

def big(+v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), e: Wa.Pages(v, q)) -> Rs.Big(v, Halves(q)):
  (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Halves(q))}, e, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Halves(q)), Fr.u32.mul.page(q, fq))),
    D.fits.times2(14n, Nu.n16(), q, fq))

def slots(j: Nat, +v: Mm.Buffers, +a: Nat, +sz: Nat, +g: Rs.Big(v, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Rs.Room(a, sz), +l: Gc.Le(j, 12n)) -> Rm.Slots(j, v, a):
  match j:
    case 0n:
      Unit{}
    case 1n++p:
      (Rs.room.in(v, a, p, sz, g, f, h, l), slots(p, v, a, sz, g, f, h, K.le.trans(p, 1n+p, 12n, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), l)))

# a room of halves is one of words
def room.words(+a: Nat, +q: Nat, h: Rs.Room(a, Halves(q))) -> Gc.Le(Nat.add(6n, a), Rm.P(q)):
  Fa.double.le(Nat.add(6n, a), Rm.P(q), Li.le([a, Rm.P(q)], [Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{12n}}, Li.E.d{Li.E.v{1n}}}], Li.E.d{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}},
    ((%Equal.sym(Nat, Nat.double(Rm.P(q)), Halves(q), Q.times2.out(13n, q)) : Gc.Le(Nat.add(Nat.double(a), 12n), _); h), Unit{}), {==}))

# One entry
# ---------

# the record is in the buffer
def rec.there(+bs: Mm.Buffers, +a: Nat, +fl: U32, +fh: U32, +sz: Nat, +g: Rs.Big(bs, sz), +f: {N.fits(Nu.n30(), sz) == True{} : Bool}, +h: Rs.Room(a, sz)) -> St.There(Rc.Written(S.Bytes(a), fl, fh), bs):
  (Rs.room.in(bs, a, 1n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 0n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 10n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 9n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 7n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 6n, sz, g, f, h, {==}),
    (Rs.room.in(bs, a, 3n, sz, g, f, h, {==}), (Rs.room.in(bs, a, 2n, sz, g, f, h, {==}), Unit{}))))))))

def in.over(+ps: St.Stores(), +cs: St.Stores(), +bs: Mm.Buffers, +t: St.There(cs, bs), +p: St.There(ps, bs), h: W.In(bs, 0, 16)) -> W.In(St.After(Kn.Over(ps, cs), bs), 0, 16):
  St.after.in(Kn.Over(ps, cs), bs, 0, 16, Sc.there.over(ps, cs, bs, p, t), h)

# writes to control leave the words of the memory
def control(+ps: St.Stores(), +v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +t: St.There(ps, v), +e: S.Yes(Ct.None1(ps)), h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(m, n, ms, St.After(ps, v), 1, 0n):
  Ct.cells(m, v, St.After(ps, v), Ct.same1(ps, v, t, e), n, ms, h)

def moved(+cs: St.Stores(), +bs: Mm.Buffers, +i: U32, +t: St.There(cs, bs), h: W.In(bs, 0, i)) -> W.In(St.After(cs, bs), 0, i):
  St.after.in(cs, bs, 0, i, t, h)

def pages(+cs: St.Stores(), +bs: Mm.Buffers, +q: Nat, +t: St.There(cs, bs), e: Wa.Pages(bs, q)) -> Wa.Pages(St.After(cs, bs), q):
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, bs), 1), W.Size(bs, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(cs, bs, 1, t), e)

# the register with the free memory is written last
def last(+v: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +a: Nat, +x: U32, +i: W.In(v, 0, 16), h: Rm.Has(v, m, n, ms, q, a)) -> Lw.Words(m, n, ms, St.After([St.Store{0, 16, x}], v), 1, 0n):
  (w, _) = h
  control([St.Store{0, 16, x}], v, m, n, ms, (i, Unit{}), {==}, w)

def made(+cs: St.Stores(), +bs: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +rel: U32, +i: U32, +a: Nat, +w: Nt.Wd, +fl: U32, +fh: U32, +t: St.There(cs, bs), +fq: Wa.Fits16(q), +e: Wa.Pages(bs, q), +i16: W.In(bs, 0, 16), +ia: W.In(bs, 0, Rc.Rec.at(rel, i)), +ib: W.In(bs, 0, Rc.Phase.at(rel, i)), +r: Rs.Room(a, Halves(q)),
  +p: Lw.Is(n, ms, w, fl, fh), h: Lw.Words(m, n, ms, St.After(cs, bs), 1, 0n)) -> Lw.Words(Rm.Mem(m, a, w), n, ms, St.After(Kn.Over(Rc.Recs(True{}, True{}, rel, i, S.Bytes(a), fl, fh), cs), bs), 1, 0n):
  +hp = S.Bytes(a)
  +l1 = Rc.Links1(rel, i, hp)
  +v0 = St.After(cs, bs)
  +t1 = {(moved(cs, bs, Rc.Phase.at(rel, i), t, ib), (moved(cs, bs, Rc.Rec.at(rel, i), t, ia), (moved(cs, bs, Rc.Phase.at(rel, i), t, ib), (moved(cs, bs, Rc.Rec.at(rel, i), t, ia), Unit{})))) : St.There(l1, v0)}
  +v1 = St.After(l1, v0)
  +cs1 = Kn.Over(l1, cs)
  +tb = {(ib, (ia, (ib, (ia, t)))) : St.There(cs1, bs)}
  +e1 = pages(cs1, bs, q, tb, e)
  +f30 = D.fits.times2(14n, Nu.n16(), q, fq)
  +sl = slots(12n, v1, a, Halves(q), big(v1, q, fq, e1), f30, r, {==})
  +g = Rm.record(v1, m, n, ms, q, a, w, fl, fh, fq, Rs.fits.at(a, Halves(q), f30, Rs.room.start(a, Halves(q), r)), room.words(a, q, r), p, (control(l1, v0, m, n, ms, t1, {==}, h), (e1, sl)))
  +v2 = St.After(Rc.Written(hp, fl, fh), v1)
  +cs2 = Kn.Over(Rc.Written(hp, fl, fh), cs1)
  last(v2, Rm.Mem(m, a, w), n, ms, q, a, U32.add(hp, 48), in.over(Rc.Written(hp, fl, fh), cs1, bs, tb, rec.there(bs, a, fl, fh, Halves(q), big(bs, q, fq, e), f30, r), i16), g)

def offered(+cs: St.Stores(), +bs: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +rel: U32, +i: U32, +t: St.There(cs, bs), +ia: W.In(bs, 0, Rc.Rec.at(rel, i)), +ib: W.In(bs, 0, Rc.Phase.at(rel, i)), h: Lw.Words(m, n, ms, St.After(cs, bs), 1, 0n)) ->
  Lw.Words(m, n, ms, St.After(Kn.Over(Rc.Links0(rel, i), cs), bs), 1, 0n):
  control(Rc.Links0(rel, i), St.After(cs, bs), m, n, ms, (moved(cs, bs, Rc.Phase.at(rel, i), t, ib), (moved(cs, bs, Rc.Rec.at(rel, i), t, ia), Unit{})), {==}, h)

def one(e: Rs.One, +cs: St.Stores(), +bs: Mm.Buffers, +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +rel: U32, +i: U32, +a: Nat, +w: Nt.Wd, +t: St.There(cs, bs), +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +i16: W.In(bs, 0, 16), +ia: W.In(bs, 0, Rc.Rec.at(rel, i)), +ib: W.In(bs, 0, Rc.Phase.at(rel, i)), +r: Rs.Room(a, Halves(q)),
  p: Pointer(e, n, ms, w), h: Lw.Words(m, n, ms, St.After(cs, bs), 1, 0n)) -> Lw.Words(One.mem(e, m, a, w), n, ms, St.After(Kn.Over(Rs.One.recs(e, rel, i, a), cs), bs), 1, 0n):
  match e p:
    case Rs.One{False{}, _, _, _, _, _, _} _:
      h
    case Rs.One{True{}, False{}, _, _, _, _, _} _:
      offered(cs, bs, m, n, ms, rel, i, t, ia, ib, h)
    case Rs.One{True{}, True{}, _, _, +fl, +fh, _} p0:
      made(cs, bs, m, n, ms, q, rel, i, a, w, fl, fh, t, fq, pg, i16, ia, ib, r, p0, h)

# LAW: after Record of all entries the buffer holds the memory with their records
def all(es: Rs.Ones(), +cs: St.Stores(), +bs: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +rel: U32, +i: U32, +a: Nat, +b: Nat, +t: St.There(cs, bs), +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +i16: W.In(bs, 0, 16), sl: Rs.Slots(es, i, rel, bs, a, Halves(q)), ps: Pointers(es, n, ms, b, m0),
  h: Lw.Words(m, n, ms, St.After(cs, bs), 1, 0n)) -> Lw.Words(All.mem(es, a, b, m0, m), n, ms, St.After(Rs.All(es, rel, i, a, cs), bs), 1, 0n):
  match es sl ps:
    case Nil{} _ _:
      h
    case Con{+e, +rest} Tuple{Tuple{_, Tuple{Tuple{+ia, +ib}, +r}}, sr} Tuple{p, pr}:
      +w = Nt.Mem.get(m0, b)
      +f30 = D.fits.times2(14n, Nu.n16(), q, fq)
      +cs1 = Kn.Over(Rs.One.recs(e, rel, i, a), cs)
      all(rest, cs1, bs, m0, One.mem(e, m, a, w), n, ms, q, rel, U32.inc(i), Rs.Next(e, a), 1n+b, Sc.there.over(Rs.One.recs(e, rel, i, a), cs, bs, Rs.one.there(e, bs, rel, i, a, Rs.rooms(bs, rel, i, a, Halves(q), big(bs, q, fq, pg), f30, i16, ia, ib, r)), t), fq, pg, i16, sr, pr,
        one(e, cs, bs, m, n, ms, q, rel, i, a, w, t, fq, pg, i16, ia, ib, r, p, h))

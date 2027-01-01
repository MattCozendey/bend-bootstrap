# The two words of the room, and the sizes, through a pass away
# =============================================================
#
# ./lanes_away_room.bend says what Top reads, from where the room and the watched frames are. No part of the pass writes these two words or changes a size, so the words are there behind the last part of Work.start.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Model/shared/shared/tree.bend as Tt
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched_there.bend as Th
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_away.bend as Aw
import ../../Machine/proofs/work_over_text.bend as P
import ../../Machine/proofs/writes.bend as W
import ./lanes_away_kept.bend as Ak
import ./lanes_away_marks.bend as Mr
import ./lanes_away_rests.bend as Ar
import ./lanes_away_room.bend as Ao
import ./lanes_away_words.bend as Wd
import ./lanes_end_rests.bend as Er
import ./lanes_end_there.bend as Et
import ./lanes_first_words.bend as Fw
import ./lanes_home_kept.bend as Hk
import ./lanes_left_watch.bend as Wa
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw
import ./lanes_noted_left.bend as Nd
import ./lanes_owner_last.bend as La
import ./lanes_owner_start.bend as Lo
import ./lanes_owner_writes.bend as Lw
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Reads(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, 0, 40) == Me.Read(bs, 0, 40) : Mu()}, {Me.Read(cs, 0, 54) == Me.Read(bs, 0, 54) : Mu()})

def Sizes(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({W.Size(cs, 0) == W.Size(bs, 0) : Mu()}, {W.Size(cs, 1) == W.Size(bs, 1) : Mu()})

def Same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Sizes(bs, cs), Reads(bs, cs))

def then(+a: Mm.Buffers, +b: Mm.Buffers, +c: Mm.Buffers, h: Same(a, b), g: Same(b, c)) -> Same(a, c):
  match h g:
    case Tuple{Tuple{+s0, +s1}, Tuple{+r0, +r1}} Tuple{Tuple{+t0, +t1}, Tuple{+q0, +q1}}:
      ((Equal.trans(Mu(), W.Size(c, 0), W.Size(b, 0), W.Size(a, 0), t0, s0), Equal.trans(Mu(), W.Size(c, 1), W.Size(b, 1), W.Size(a, 1), t1, s1)),
        (Equal.trans(Mu(), Me.Read(c, 0, 40), Me.Read(b, 0, 40), Me.Read(a, 0, 40), q0, r0), Equal.trans(Mu(), Me.Read(c, 0, 54), Me.Read(b, 0, 54), Me.Read(a, 0, 54), q1, r1)))

def sym(+a: Mm.Buffers, +b: Mm.Buffers, h: Same(a, b)) -> Same(b, a):
  match h:
    case Tuple{Tuple{+s0, +s1}, Tuple{+r0, +r1}}:
      ((Equal.sym(Mu(), W.Size(b, 0), W.Size(a, 0), s0), Equal.sym(Mu(), W.Size(b, 1), W.Size(a, 1), s1)), (Equal.sym(Mu(), Me.Read(b, 0, 40), Me.Read(a, 0, 40), r0), Equal.sym(Mu(), Me.Read(b, 0, 54), Me.Read(a, 0, 54), r1)))

# The parts of the pass
# ---------------------

def wrote(+two: Nat, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +h: Wd.Wrote(two, bs, us)) -> Same(us, bs):
  sym(bs, us, ((Kw.wrote.size(Wd.Pl(), Wd.Ss(two), bs, us, 0, h), Kw.wrote.size(Wd.Pl(), Wd.Ss(two), bs, us, 1, h)),
    (Equal.sym(Mu(), Me.Read(bs, 0, 40), Me.Read(us, 0, 40), Wd.same(Fw.Spot.low{40}, two, bs, us, sm, {==}, h)), Equal.sym(Mu(), Me.Read(bs, 0, 54), Me.Read(us, 0, 54), Wd.same(Fw.Spot.low{54}, two, bs, us, sm, {==}, h)))))

def read.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32, h: C.Kept(bs, cs, c, j)) -> {Me.Read(cs, c, j) == Me.Read(bs, c, j) : Mu()}:
  K.p2.fst({Me.Read(cs, c, j) == Me.Read(bs, c, j) : Mu()}, {W.Size(cs, c) == W.Size(bs, c) : Mu()}, h)

def size.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +j: U32, h: C.Kept(bs, cs, c, j)) -> {W.Size(cs, c) == W.Size(bs, c) : Mu()}:
  K.p2.snd({Me.Read(cs, c, j) == Me.Read(bs, c, j) : Mu()}, {W.Size(cs, c) == W.Size(bs, c) : Mu()}, h)

def of(+bs: Mm.Buffers, +cs: Mm.Buffers, +a: C.Kept(bs, cs, 0, 40), +b: C.Kept(bs, cs, 0, 54), +c: C.Kept(bs, cs, 1, 0)) -> Same(bs, cs):
  ((size.of(bs, cs, 0, 40, a), size.of(bs, cs, 1, 0, c)), (read.of(bs, cs, 0, 40, a), read.of(bs, cs, 0, 54, b)))

def near(+e: Lo.End, +kk: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +n: Ak.Near(e, kk, two, bs, cs)) -> Same(bs, cs):
  +rs = Ak.Rs(two)
  +ws = Lo.End.words(e)
  +fi = {Ln.fine(two, sm) : A.Areas.fine(rs)}
  +fr = La.frees(e, two)
  of(bs, cs, Nr.kept(kk, rs, 0, ws, bs, cs, fi, 0, 40, Mw.misses(ws, 0n, G.Reg.start(), rs, fi, {==}, {==}, K.p2.snd(La.Control.free(e, two, G.Reg.base()), La.Control.free(e, two, G.Reg.start()), fr)), n),
    Nr.kept(kk, rs, 0, ws, bs, cs, fi, 0, 54, Mw.misses(ws, 0n, G.Reg.base(), rs, fi, {==}, {==}, K.p2.fst(La.Control.free(e, two, G.Reg.base()), La.Control.free(e, two, G.Reg.start()), fr)), n),
    Nr.kept(kk, rs, 0, ws, bs, cs, fi, 1, 0, La.miss(ws, two, 1, 0, {==}, La.firsts(e, two)), n))

def marks(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +h: Mr.Wrote(two, cs, ds)) -> Same(cs, ds):
  ((Kw.wrote.size(Lw.Marks.places(), Lw.Symbols(Lw.Rel(two), 0), cs, ds, 0, h), Kw.wrote.size(Lw.Marks.places(), Lw.Symbols(Lw.Rel(two), 0), cs, ds, 1, h)),
    (Fw.same(Lw.Marks.places(), Fw.Spot.low{40}, two, 0, cs, ds, sm, {==}, h), Fw.same(Lw.Marks.places(), Fw.Spot.low{54}, two, 0, cs, ds, sm, {==}, h)))

def free(b: Bool, +q: U32, +two: Nat, +own: Nat, +y: U32, h: Gc.Alt({q == 40 : U32}, {q == 54 : U32})) -> {Ie.Free(P.Words(b, y, 1), 0n, q, P.Areas(Ar.Half(two), own)) == True{} : Bool}:
  match b h:
    case True{} Inl{+e}:
      %Equal.sym(U32, q, 40, e) : {Ie.Free(P.Words(True{}, y, 1), 0n, _, P.Areas(Ar.Half(two), own)) == True{} : Bool}
      {==}
    case True{} Inr{+e}:
      %Equal.sym(U32, q, 54, e) : {Ie.Free(P.Words(True{}, y, 1), 0n, _, P.Areas(Ar.Half(two), own)) == True{} : Bool}
      {==}
    case False{} Inl{+e}:
      %Equal.sym(U32, q, 40, e) : {Ie.Free(P.Words(False{}, y, 1), 0n, _, P.Areas(Ar.Half(two), own)) == True{} : Bool}
      {==}
    case False{} Inr{+e}:
      %Equal.sym(U32, q, 54, e) : {Ie.Free(P.Words(False{}, y, 1), 0n, _, P.Areas(Ar.Half(two), own)) == True{} : Bool}
      {==}

def size.run(+c: Sh.Code, +us: List<&2, U32>, +z: Mm.Buffers, +ws: List<&2, U32>, +m2: Mm.Buffers, +b: U32, +run: {Me.Code.run(c, 0, 0, 0, us, z) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}) -> {W.Size(m2, b) == W.Size(z, b) : Mu()}:
  K.trans3(Mu(), W.Size(m2, b), Tt.Tree.get(U32, Mz.Sizes(m2), b), Tt.Tree.get(U32, Mz.Sizes(z), b), W.Size(z, b), Equal.sym(Mu(), Tt.Tree.get(U32, Mz.Sizes(m2), b), W.Size(m2, b), Mz.size.at(m2, b)),
    Equal.cong(Tt.Tree<U32>, Mu(), y => Tt.Tree.get(U32, y, b), Mz.Sizes(m2), Mz.Sizes(z), Th.sizes(c, 0, 0, 0, us, z, Mz.Sizes(z), Me.St{ws, m2}, run, {==})), Mz.size.at(z, b))

# the last part
def ran(+two: Nat, +own: Nat, +b: Bool, +y: U32, +p: U32, +q: Bool, +us: List<&2, U32>, +ds: Mm.Buffers, +cs: Mm.Buffers, +fo: A.Areas.fine(P.Areas(Ar.Half(two), own)), +r: L.Room(us), +ha: L.Has.all(V.Un(P.Facts(0, b, p, 0, Me.Bit(q)), P.Areas(Ar.Half(two), own)), us), +ao: V.All(P.Words(b, y, 1), P.Areas(Ar.Half(two), own), 0, ds), +run: Aw.Ran(us, ds, cs, Ar.Half(two), own, y, 0)) -> Same(ds, cs):
  +rs = P.Areas(Ar.Half(two), own)
  +k0 = {Aw.stays(us, ds, cs, Ar.Half(two), own, 0, 0, b, y, p, Me.Bit(q), 0, 40, fo, r, ha, ao, run, Ie.misses(P.Words(b, y, 1), 0n, 40, rs, 0, fo, {==}, free(b, 40, two, own, y, Inl{{==}}))) : C.Kept(ds, cs, 0, 40)}
  +k1 = {Aw.stays(us, ds, cs, Ar.Half(two), own, 0, 0, b, y, p, Me.Bit(q), 0, 54, fo, r, ha, ao, run, Ie.misses(P.Words(b, y, 1), 0n, 54, rs, 0, fo, {==}, free(b, 54, two, own, y, Inr{{==}}))) : C.Kept(ds, cs, 0, 54)}
  ((size.of(ds, cs, 0, 40, k0), size.run(G.Group.slice(P.Runs()), L.Puts(V.Un(Nil{}, rs), us), ds, L.Puts(Aw.Sets(y, Ar.Half(two), own), us), cs, 1, run)), (read.of(ds, cs, 0, 40, k0), read.of(ds, cs, 0, 54, k1)))

# What Top needs then
# -------------------

def found(+q: Nat, +us: Mm.Buffers, +cs: Mm.Buffers, sm: Same(us, cs), h: Ao.Found(us, q)) -> Ao.Found(cs, q):
  match sm h:
    case Tuple{_, Tuple{+a, +b}} Tuple{S.Space{+start, +lim, +base, +old, +rr, +yy}, Tuple{Tuple{+c, +d}, +pl}}:
      (S.Space{start, lim, base, old, rr, yy}, ((Equal.trans(Mu(), Me.Read(cs, 0, 40), Me.Read(us, 0, 40), Some{S.Bytes(start)}, a, c), Equal.trans(Mu(), Me.Read(cs, 0, 54), Me.Read(us, 0, 54), Some{S.Bytes(base)}, b, d)), pl))

def sized(+q: Nat, +us: Mm.Buffers, +cs: Mm.Buffers, sm: Same(us, cs), h: Nd.Sized(us, q)) -> Nd.Sized(cs, q):
  match sm h:
    case Tuple{Tuple{_, +a}, _} Tuple{+e, +lt}:
      (Equal.trans(Mu(), W.Size(cs, 1), W.Size(us, 1), Some{U32.mul(U32.from_nat(q), 16384)}, a, e), lt)

def long(+two: Nat, +us: Mm.Buffers, +cs: Mm.Buffers, sm: Same(us, cs), h: Hk.Long(two, us)) -> Hk.Long(two, cs):
  match sm:
    case Tuple{Tuple{+a, _}, _}:
      Et.longs.move(two, us, cs, a, h)

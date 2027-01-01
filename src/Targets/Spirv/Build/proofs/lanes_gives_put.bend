# One write, exactly
# ==================
#
# ../../Machine/proofs/areas_run.bend says of a code which words it leaves. Here one write is taken alone, and the memory after it stays known as the one of this write. LEMMA put.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/lets.bend as L

def Xs() -> Data:
  List<&2, U32>

# ds: the memory after the write of v at the place k and i; the code goes on with d. b and j: a word that is none of ps
def Put(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +k: Nat, +i: U32, +v: A.Val, +ds: Mm.Buffers) -> Data:
  Gc.And(R.Writes(bs, ds, rs, s, k, i, v), Gc.And({R.Run(c, n, us, vs, bs, rs) == R.Run(d, n, us, vs, ds, rs) : Maybe<&2, Me.St>}, R.Wrote(bs, ds, us, vs, fs, V.Upd(ps, k, i, v), rs, s, b, j)))

def put.can(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +k: Nat, +i: U32, +y: A.Val, +v: A.Val, +be: {u == A.Buf(rs, k) : U32}, +hk: {A.Has(rs, k, i) == True{} : Bool}, +ha: {V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs) == Some{A.Addr(rs, s, k, i)} : Maybe<&2, U32>}, +hf: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}, +he: A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs),
    ca: Sigma<&2, &2, Mm.Buffers, ds => R.Writes(bs, ds, rs, s, k, i, v)>) -> Hp.Ex(Mm.Buffers, ds => Put(Sh.Code.put{u, a, e, d}, d, n, us, vs, fs, ps, bs, rs, s, b, j, k, i, v, ds)):
  match ca:
    case (+ds, +w):
      (ds, (w, (R.aim(u, a, e, d, n, us, vs, bs, ds, rs, s, k, i, v, be, ha, he, w), R.wrote(k, i, y, v, us, vs, fs, ps, bs, ds, rs, s, b, j, fi, hk, su, mi, hf, w))))

def put.aimed(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +k: Nat, +i: U32, +y: A.Val, +v: A.Val, ai: V.Aimed(u, V.At(u, a, n, L.Puts(V.Un(us, rs), vs), bs), rs, s, V.Spot{k, i}), +hf: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}, +he: A.Gives(R.Num(e, n, us, vs, bs, rs), v, rs)) -> Hp.Ex(Mm.Buffers, ds => Put(Sh.Code.put{u, a, e, d}, d, n, us, vs, fs, ps, bs, rs, s, b, j, k, i, v, ds)):
  match ai:
    case Tuple{+be, Tuple{+hk, +ha}}:
      put.can(u, a, e, d, n, us, vs, fs, ps, bs, rs, s, b, j, r, fi, su, mi, k, i, y, v, be, hk, ha, hf, he, R.can(bs, A.Buf(rs, k), A.Addr(rs, s, k, i), A.Real(y, rs), A.Real(v, rs), K.p2.fst({Me.Read(bs, A.Buf(rs, k), A.Addr(rs, s, k, i)) == Some{A.Real(y, rs)} : Maybe<&2, U32>}, {A.Has(rs, k, i) == True{} : Bool}, V.find(ps, k, i, y, rs, s, bs, R.all.of(us, vs, fs, ps, bs, rs, s, su), hf))))

# LEMMA. w: the address, as it is reckoned
def put(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +mi: R.Miss(ps, rs, s, b, j), +k: Nat, +i: U32, +w: A.Val, +y: A.Val, +v: A.Val, +hw: {V.Sx(a, us, fs, ps, rs) == Some{w} : Maybe<&2, A.Val>}, +hp: {V.Place(w, u, rs) == Some{V.Spot{k, i}} : Maybe<&2, V.Spot>}, +hf: {V.Find(ps, k, i) == Some{y} : Maybe<&2, A.Val>}, +he: {V.Sx(e, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) -> Hp.Ex(Mm.Buffers, ds => Put(Sh.Code.put{u, a, e, d}, d, n, us, vs, fs, ps, bs, rs, s, b, j, k, i, v, ds)):
  put.aimed(u, a, e, d, n, us, vs, fs, ps, bs, rs, s, b, j, r, fi, su, mi, k, i, y, v, V.at.place(V.Spot{k, i}, u, a, n, L.Puts(V.Un(us, rs), vs), bs, rs, s, w, R.base(us, vs, fs, ps, bs, rs, s, r, su), R.value(a, n, us, vs, fs, ps, bs, rs, s, w, r, fi, su, hw), V.place(w, u, rs, s, V.Spot{k, i}, hp)), hf, R.value(e, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, he))

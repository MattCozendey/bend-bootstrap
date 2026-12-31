import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T
import ./cells.bend as C
import ./spares.bend as Sp

# One memory for all words
# ========================
#
# The laws of ./areas_run.bend say of any word j that is not in the list that there is a memory after the run which has this word as before. A run ends with one memory, so this one has all such words as before.

def same.st(+ws: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, h: {Some{Me.St{ws, ds}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{ws, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{ws, ds}, Me.St{ws, cs}, h))

def stays.of(+m: Maybe<&2, Me.St>, +us: V.Facts(), +ps: V.Cells(), +vs: List<&2, U32>, +fs: V.Facts(), +bs: Mm.Buffers, +cs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}} : Maybe<&2, Me.St>}, x: R.Ends(m, R.State{us, ps}, vs, fs, bs, rs, s, b, j)) -> C.Kept(bs, cs, b, j):
  match x:
    case (+ds, (+run, (_, (_, +kp)))):
      +ws = L.Puts(V.Un(us, rs), vs)
      %same.st(ws, cs, ds, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, ds}}, m, Some{Me.St{ws, cs}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, ds}}, run), e)) : C.Kept(bs, _, b, j)
      kp

# THE WORD j OF THE BUFFER b STAYS, in the memory cs that the run gives
def stays(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +cs: Mm.Buffers, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}, +e: {R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, +mi: R.Miss(ps, rs, s, b, j)) -> C.Kept(bs, cs, b, j):
  stays.of(R.Run(c, n, us, vs, bs, rs), u1, p1, vs, fs, bs, cs, rs, s, b, j, e, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, p1}, rs, s, b, j, r, fi, su, mi, h))

# THAT MEMORY, with the words of the list in it, and d after c
def Whole(+c: Sh.Code, +d: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2({R.Run(c, n, us, vs, bs, rs) == Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}} : Maybe<&2, Me.St>}, K.P2({R.Run(T.Then(c, d), n, us, vs, bs, rs) == R.Run(d, n, u1, vs, cs, rs) : Maybe<&2, Me.St>}, R.Sure(u1, vs, fs, p1, cs, rs, s)))>

def whole.of(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +d: Sh.Code, +w: {T.Is.whole(c) == True{} : Bool}, x: R.Ends(R.Run(c, n, us, vs, bs, rs), R.State{u1, p1}, vs, fs, bs, rs, s, 2, 0)) -> Whole(c, d, n, us, u1, vs, fs, p1, bs, rs, s):
  match x:
    case (+cs, (+run, (+su, _))):
      +ws = L.Puts(V.Un(us, rs), vs)
      +w1 = L.Puts(V.Un(u1, rs), vs)
      (cs, (run, (Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(c, d), n, ws, bs), T.Goes(T.Code(c, n, ws, bs), d, n), T.Code(d, n, w1, cs), T.then(c, d, n, ws, bs, w), Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, m => T.Goes(m, d, n), T.Code(c, n, ws, bs), Some{Me.St{w1, cs}}, run)), su)))

def whole(+c: Sh.Code, +n: U32, +us: V.Facts(), +u1: V.Facts(), +vs: List<&2, U32>, +fs: V.Facts(), +ps: V.Cells(), +p1: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +d: Sh.Code, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +w: {T.Is.whole(c) == True{} : Bool}, h: {R.Go(c, us, fs, ps, rs) == Some{R.State{u1, p1}} : Maybe<&2, R.State>}) -> Whole(c, d, n, us, u1, vs, fs, p1, bs, rs, s):
  whole.of(c, n, us, u1, vs, fs, ps, p1, bs, rs, s, d, w, R.go(c, n, us, vs, fs, ps, bs, R.State{u1, p1}, rs, s, 2, 0, r, fi, su, Sp.misses(ps, rs, s), h))

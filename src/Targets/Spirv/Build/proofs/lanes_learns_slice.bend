# The walk of the first lane, as the shader runs it
# ================================================
#
# lanes_learns.bend says what the passes of the walk do to the view of the lane. The shader runs whole passes on all buffers. LEMMA passes: so these are passes of L.Passes (lanes_lane.bend), and at the end the lane sees what the
# view says. No other word of control changes: q is any one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/learn_pass.bend as Lp
import ../../Machine/proofs/pass_slice.bend as Pl
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L

def Vals() -> Data:
  List<&2, U32>

# j passes of the lane n from vs and bs come to ws and to buffers whose view is u
def Went(+j: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => K.P2(L.Passes(j, n, Me.St{vs, bs}, Me.St{ws, cs}), K.P2(Sc.View(u, cs, start, size), K.P2(Sc.Based(ws, start), Sc.Kept(start, size, bs, cs, q))))>

def test.of(+n: U32, +vs: Vals(), +bs: Mm.Buffers, h: Lp.Loops(vs)) -> Hp.Ex(U32, a => Gc.And({Me.Exp.eval(Pa.Test(), n, vs, bs) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})):
  (r, _) = h
  (1, (r, {==}))

def went.join(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +cs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +hl: Lp.Loops(vs), +r: {Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{xs, cs}} : Maybe<&2, Me.St>}, +k: Sc.Kept(start, size, bs, cs, q), h: Went(m, n, start, size, xs, cs, ws, u, q)) -> Went(1n+m, n, start, size, vs, bs, ws, u, q):
  (+ds, (p, (vw, (hb, k2)))) = h
  (ds, ((Me.St{xs, cs}, ((test.of(n, vs, bs, hl), r), p)), (vw, (hb, Sc.kept.trans(Sc.Slice.has(start, size, q), bs, cs, ds, q, k, k2)))))

def went.none(+n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +e: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> Went(0n, n, start, size, vs, bs, ws, u, q):
  %Equal.cong(Me.St, Vals(), s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, e) : Went(0n, n, start, size, vs, bs, _, u, q)
  %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, e) : Went(0n, n, start, size, vs, bs, vs, _, q)
  (bs, ({==}, (vw, (hb, Sc.kept.refl(Sc.Slice.has(start, size, q), bs, q)))))

def went.next(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +x: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +hl: Lp.Loops(vs), e: Pl.Lifted(n, start, size, vs, bs, xs, x, q), ih: @+cs: Mm.Buffers -> Sc.View(x, cs, start, size) -> Sc.Based(xs, start) -> Went(m, n, start, size, xs, cs, ws, u, q)) -> Went(1n+m, n, start, size, vs, bs, ws, u, q):
  (+cs, (+r, (vw, (hb, +k)))) = e
  went.join(m, n, start, size, vs, bs, xs, cs, ws, u, q, hl, r, k, ih(cs)(vw)(hb))

def one() -> Pl.Late(12, True{}):
  (({==}, {==}), ({==}, {==}))

# LEMMA
def passes(m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +q: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), h: Lp.Runs(m, 0, vs, v, ws, u)) -> Went(m, n, start, size, vs, bs, ws, u, q):
  match m h:
    case 0n e:
      went.none(n, start, size, vs, v, bs, ws, u, q, hb, vw, e)
    case 1n+(+k) Tuple{+xs, Tuple{+x, Tuple{Tuple{+hl, +e}, more}}}:
      went.next(k, n, start, size, vs, bs, xs, x, ws, u, q, hl, Pl.lifted(True{}, 12, n, 0, start, size, vs, v, bs, xs, x, q, fs, K.p2.snd(L.Var(Me.St{vs, bs}, Ma.Run(), 1), L.Var(Me.St{vs, bs}, G.Stage(), 12), hl), one(), hb, vw, e),
        +cs => +w2 => +b2 => passes(k, n, start, size, xs, x, cs, ws, u, q, fs, b2, w2, more))

def runs.app(m: Nat, +n: U32, +vs: Vals(), +v: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +zs: Vals(), +d: Mm.Buffers, h: Lp.Runs(m, n, vs, v, ws, u), +hl: Lp.Loops(ws), +e: {Me.Code.run(G.Learn.pass(), n, 0, 0, ws, u) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}) -> Lp.Runs(1n+m, n, vs, v, zs, d):
  match m h:
    case 0n +q:
      %Equal.sym(Vals(), vs, ws, Equal.cong(Me.St, Vals(), s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, q)) : Lp.Runs(1n, n, _, v, zs, d)
      %Equal.sym(Mm.Buffers, v, u, Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, q)) : Lp.Runs(1n, n, ws, _, zs, d)
      (zs, (d, ((hl, e), {==})))
    case 1n+(+k) Tuple{+xs, Tuple{+x, Tuple{a, more}}}:
      (xs, (x, (a, runs.app(k, n, xs, x, ws, u, zs, d, more, hl, e))))

# LEMMA: with the last pass, which gives zs and d
def all(+m: Nat, +n: U32, +start: U32, +size: Nat, +vs: Vals(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Vals(), +u: Mm.Buffers, +zs: Vals(), +d: Mm.Buffers, +q: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), h: Lp.Runs(m, 0, vs, v, ws, u), +hl: Lp.Loops(ws), +e: J.Runs(G.Learn.pass(), ws, u, zs, d)) -> Went(1n+m, n, start, size, vs, bs, zs, d, q):
  passes(1n+m, n, start, size, vs, v, bs, zs, d, q, fs, hb, vw, runs.app(m, 0, vs, v, ws, u, zs, d, h, hl, e))

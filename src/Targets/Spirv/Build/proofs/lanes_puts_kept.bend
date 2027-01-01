# The memory behind the operation, when the slice is as before
# ============================================================
#
# A turn that writes nothing before its quiet end: what the lane sees behind the operation is v, as before. A pass changes no word out of the slice of its lane (./../../Machine/proofs/slice.bend), so each word is as before. LEMMA kept: the words out of the slice. LEMMA same: each word of the four buffers.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/end_means.bend as Em
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# One code
# --------

def At(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +cs: Mm.Buffers) -> Data:
  Gc.And({L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, Gc.And(V.Sees(ws, u, cs, start, size), Sc.Kept(start, size, bs, cs, q)))

def Ends(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +start: U32, +size: Nat, +q: U32) -> Data:
  Hp.Ex(Mm.Buffers, cs => At(c, n, vs, bs, ws, u, start, size, q, cs))

def ends(+c: Sh.Code, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +f: {N.fits(Nu.n32(), size) == True{} : Bool}, h: Sc.Ends(L.Does(c, n, Me.St{vs, bs}), start, size, bs, ws, u, q)) -> Ends(c, n, vs, bs, ws, u, start, size, q):
  (+cs, (+e, (+v, (+b, +k)))) = h
  (cs, (e, ((f, (b, v)), k)))

def does(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +ok: {Sc.Code.is_local(c) == True{} : Bool}, s: V.Sees(vs, v, bs, start, size), run: J.Runs(c, vs, v, ws, u)) -> Ends(c, n, vs, bs, ws, u, start, size, q):
  match s:
    case Tuple{+f, Tuple{+b, +w}}:
      ends(c, n, vs, bs, ws, u, start, size, q, f, Sc.slice(c, n, 0, 0, 0, vs, v, bs, start, size, ws, u, q, f, ok, b, w, run))

def trans(b: Bool, +x: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, +q: U32, h: Sc.Kept.if(b, x, y, q), k: Sc.Kept.if(b, y, z, q)) -> Sc.Kept.if(b, x, z, q):
  match b h k:
    case True{} _ _:
      Unit{}
    case False{} h k:
      Equal.trans(Mu(), Me.Read(z, 0, q), Me.Read(y, 0, q), Me.Read(x, 0, q), k, h)

# The four codes up to the operation
# ----------------------------------

def Out(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32) -> Data:
  Hp.Ex(Mm.Buffers, b4 => Gc.And({Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, Sc.Kept(start, size, bs, b4, q)))

def four(+o: Bh.Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +b3: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Ms()},
  +r3: {L.Does(L.Before.code(), n, Me.St{Pt.On(xs, g), b2}) == Some{Me.St{ws, b3}} : Ms()}, +k3: Sc.Kept(start, size, bs, b3, q), k: Js.Codes.in(o, vs, xs, c, g, a, ws), h: Ends(L.Op.code(), n, ws, b3, ps, u, start, size, q)) -> Out(n, vs, bs, ps, start, size, q):
  match k h:
    case Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, +ha}}, Tuple{+ht, +hf}}} Tuple{+b4, Tuple{+r4, Tuple{+s4, +k4}}}:
      +x = {Me.St{vs, bs} : Me.St}
      +x1 = {Me.St{xs, b1} : Me.St}
      +x2 = {Me.St{Pt.On(xs, g), b2} : Me.St}
      +x3 = {Me.St{ws, b3} : Me.St}
      +x4 = {Me.St{ps, b4} : Me.St}
      +j = {((r1, (r2, (r3, r4))), ((st, Js.which(o, n, xs, b1, c, hc, co)), ((g, (hg, gn)), ((a, ha), Js.unchanged(n, ws, b3, ht, hf))))) : Bh.Steps(o, n, x, x1, x2, x3, x4)}
      (b4, (Bh.is.behind(o, n, x, x1, x2, x3, x4, lx, j), trans(Sc.Slice.has(start, size, q), bs, b3, b4, q, k3, k4)))

def three(+o: Bh.Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{Pt.On(xs, g), b2}} : Ms()},
  +k2: Sc.Kept(start, size, bs, b2, q), +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), h: Ends(L.Before.code(), n, Pt.On(xs, g), b2, ws, u, start, size, q)) -> Out(n, vs, bs, ps, start, size, q):
  (+b3, (+r3, (+s3, +k3))) = h
  four(o, n, vs, bs, xs, c, g, a, ws, u, ps, start, size, q, lx, b1, b2, b3, r1, r2, r3, trans(Sc.Slice.has(start, size, q), bs, b2, b3, q, k2, k3), k, does(L.Op.code(), n, ws, u, b3, ps, u, start, size, q, {==}, s3, op))

def two(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +b1: Mm.Buffers, +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()},
  +k1: Sc.Kept(start, size, bs, b1, q), +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), +bef: J.Runs(L.Before.code(), Pt.On(xs, g), v, ws, u), h: Ends(Bh.Op(o), n, xs, b1, Pt.On(xs, g), v, start, size, q)) -> Out(n, vs, bs, ps, start, size, q):
  (+b2, (+r2, (+s2, +k2))) = h
  three(o, n, vs, bs, xs, c, g, a, ws, u, ps, start, size, q, lx, b1, b2, r1, r2, trans(Sc.Slice.has(start, size, q), bs, b1, b2, q, k1, k2), k, op, does(L.Before.code(), n, Pt.On(xs, g), v, b2, ws, u, start, size, q, {==}, s2, bef))

def one(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +op: J.Runs(L.Op.code(), ws, u, ps, u), +bef: J.Runs(L.Before.code(), Pt.On(xs, g), v, ws, u),
  +mk: J.Runs(Bh.Op(o), xs, v, Pt.On(xs, g), v), h: Ends(L.Fetch.code(), n, vs, bs, xs, v, start, size, q)) -> Out(n, vs, bs, ps, start, size, q):
  (+b1, (+r1, (+s1, +k1))) = h
  two(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, q, lx, b1, r1, k1, k, op, bef, does(Bh.Op(o), n, xs, v, b1, Pt.On(xs, g), v, start, size, q, Js.local(o), s1, mk))

def out(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), h: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps)) -> Out(n, vs, bs, ps, start, size, q):
  match h:
    case Tuple{Tuple{+head, Tuple{+mk, Tuple{+bef, +op}}}, Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, Tuple{+ha, +sp}}}, Tuple{+ht, Tuple{+hf, +hk}}}}}:
      one(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, q, lx, ((st, (hc, co)), ((gn, (hg, ha)), (ht, hf))), Js.op.run(o, ws, u, ps, c, ht, hf, hk, co, op), Js.before.run(Pt.On(xs, g), v, ws, u, sp, bef), mk, does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, q, {==}, s, head))

def same.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +b4: Mm.Buffers, +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, h: Out(n, vs, bs, ps, start, size, q)) -> Sc.Kept(start, size, bs, b4, q):
  (+b5, (+e5, +k)) = h
  %Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{ps, b5}, Me.St{ps, b4}, Equal.trans(Me.St, Me.St{ps, b5}, Lc.Behind(n, Me.St{vs, bs}), Me.St{ps, b4}, Equal.sym(Me.St, Lc.Behind(n, Me.St{vs, bs}), Me.St{ps, b5}, e5), e)) : Sc.Kept(start, size, bs, _, q)
  k

# LEMMA
def kept(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +q: U32, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +f: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps), +b4: Mm.Buffers, +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}) -> Sc.Kept(start, size, bs, b4, q):
  same.of(n, vs, bs, ps, start, size, q, b4, e, out(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, q, lx, s, f))

# Each word
# ---------

def control.if(b: Bool, +vs: Vs(), +ps: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +b4: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +e: {Sc.Slice.has(start, size, q) == b : Bool}, +s: V.Sees(vs, v, bs, start, size), +s4: V.Sees(ps, v, b4, start, size), h: Sc.Kept.if(b, bs, b4, q)) -> {Me.Read(b4, 0, q) == Me.Read(bs, 0, q) : Mu()}:
  match b s s4 h:
    case False{} _ _ h:
      h
    case True{} Tuple{+f, Tuple{_, Tuple{+w, _}}} Tuple{_, Tuple{_, Tuple{+w4, _}}} _:
      +j = {U32.sub(q, start) : U32}
      %Em.back(start, q) : {Me.Read(b4, 0, _) == Me.Read(bs, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(b4, 0, U32.add(start, j)), Me.Read(v, 0, j), Me.Read(bs, 0, U32.add(start, j)), Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(b4, 0, U32.add(start, j)), Sc.word.at(v, b4, start, size, j, f, e, w4)), Sc.word.at(v, bs, start, size, j, f, e, w))

def buffer(+v: Mm.Buffers, +bs: Mm.Buffers, +b4: Mm.Buffers, +b: U32, +q: U32, +x: Sc.Buffer.same(v, bs, b), +y: Sc.Buffer.same(v, b4, b)) -> {Me.Read(b4, b, q) == Me.Read(bs, b, q) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, q)), Mm.Buffers.at(b4, b), Mm.Buffers.at(bs, b), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(b4, b), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, b), Mm.Buffers.at(b4, b), y), x))

def pick(-A: Data, b0: Bool, b1: Bool, b2: Bool, b3: Bool, +e: {(b0 || (b1 || (b2 || b3))) == True{} : Bool}, h0: {b0 == True{} : Bool} -> A, h1: {b1 == True{} : Bool} -> A, h2: {b2 == True{} : Bool} -> A, h3: {b3 == True{} : Bool} -> A) -> A:
  match b0 b1 b2 b3:
    case True{} _ _ _:
      h0({==})
    case False{} True{} _ _:
      h1({==})
    case False{} False{} True{} _:
      h2({==})
    case False{} False{} False{} True{}:
      h3({==})
    case False{} False{} False{} False{}:
      K.ff(A, e)

def words(+vs: Vs(), +ps: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +b4: Mm.Buffers, +start: U32, +size: Nat, +b: U32, +q: U32, +ok: {Sc.Buffer.is_known(b) == True{} : Bool}, +s: V.Sees(vs, v, bs, start, size), +s4: V.Sees(ps, v, b4, start, size), +k: Sc.Kept(start, size, bs, b4, q)) -> {Me.Read(b4, b, q) == Me.Read(bs, b, q) : Mu()}:
  match s s4:
    case Tuple{+f, Tuple{+x, Tuple{+w, Tuple{+z, Tuple{+y1, Tuple{+y2, +y3}}}}}} Tuple{+f4, Tuple{+x4, Tuple{+w4, Tuple{+z4, Tuple{+z1, Tuple{+z2, +z3}}}}}}:
      pick({Me.Read(b4, b, q) == Me.Read(bs, b, q) : Mu()}, U32.is_eq(b, 0), U32.is_eq(b, 1), U32.is_eq(b, 2), U32.is_eq(b, 3), ok,
        e => (%Equal.sym(U32, b, 0, Q.eq.of(b, 0, e)) : {Me.Read(b4, _, q) == Me.Read(bs, _, q) : Mu()}; control.if(Sc.Slice.has(start, size, q), vs, ps, v, bs, b4, start, size, q, {==}, (f, (x, (w, (z, (y1, (y2, y3)))))), (f4, (x4, (w4, (z4, (z1, (z2, z3)))))), k)),
        e => (%Equal.sym(U32, b, 1, Q.eq.of(b, 1, e)) : {Me.Read(b4, _, q) == Me.Read(bs, _, q) : Mu()}; buffer(v, bs, b4, 1, q, y1, z1)),
        e => (%Equal.sym(U32, b, 2, Q.eq.of(b, 2, e)) : {Me.Read(b4, _, q) == Me.Read(bs, _, q) : Mu()}; buffer(v, bs, b4, 2, q, y2, z2)),
        e => (%Equal.sym(U32, b, 3, Q.eq.of(b, 3, e)) : {Me.Read(b4, _, q) == Me.Read(bs, _, q) : Mu()}; buffer(v, bs, b4, 3, q, y3, z3)))

# LEMMA
def same(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +ps: Vs(), +start: U32, +size: Nat, +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +f: Js.Four(o, vs, v, xs, c, g, a, ws, v, ps), +b4: Mm.Buffers, +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, +s4: V.Sees(ps, v, b4, start, size), +b: U32, +q: U32, +ok: {Sc.Buffer.is_known(b) == True{} : Bool}) ->
  {Me.Read(b4, b, q) == Me.Read(bs, b, q) : Mu()}:
  words(vs, ps, v, bs, b4, start, size, b, q, ok, s, s4, kept(o, n, vs, v, bs, xs, c, g, a, ws, v, ps, start, size, q, lx, s, f, b4, e))

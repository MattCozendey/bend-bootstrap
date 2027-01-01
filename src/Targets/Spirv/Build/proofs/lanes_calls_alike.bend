# The buffers behind the operation
# ================================
# The head, the mark, Before and the operation, one after the other, as LEMMA chain of ./lanes_behind_keeps.bend, up to the state behind the operation. None of them writes a word of control, and Before may write the cells ks. LEMMA alike: so the
# buffers there are Like those before the pass (./lanes_behind_reads.bend), and the pass is what comes behind that state.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_keeps.bend as Kp
import ./lanes_behind_reads.bend as Rd
import ./lanes_behind_stays.bend as Bs2
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_on_view.bend as V
import ./lanes_pass_behind.bend as Bh
import ./lanes_pops_turn.bend as Pt
import ./lanes_turn_keeps.bend as Tk

def Vs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def On(+xs: Vs(), +g: U32) -> Vs():
  Pt.On(xs, g)

# b4: the buffers behind the operation
def At(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +b4: Mm.Buffers) -> Data:
  Gc.And(Rd.Like(bs, b4), Gc.And({Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(Lc.After.code(), n, Me.St{ps, b4}) : Ms()}))

def Ends(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs()) -> Data:
  Hp.Ex(Mm.Buffers, b4 => At(n, vs, bs, ps, b4))

def made(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +b4: Mm.Buffers, +l: Rd.Like(bs, b4), +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, +r: {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(Lc.After.code(), n, Lc.Behind(n, Me.St{vs, bs})) : Ms()}) -> Ends(n, vs, bs, ps):
  (b4, (l, (e, (%e : {L.Run(Pa.Pass(), n, Me.St{vs, bs}) == L.Does(Lc.After.code(), n, _) : Ms()}; r))))

def fourth(+o: Bh.Jump, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers, +b3: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{On(xs, g), b2}} : Ms()}, +r3: {L.Does(L.Before.code(), n, Me.St{On(xs, g), b2}) == Some{Me.St{ws, b3}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Rd.Like(bs, b3), +s3: V.Sees(ws, u, b3, start, size), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  h: V.Ended(L.Op.code(), n, ws, b3, ps, u, start, size)) -> Ends(n, vs, bs, ps):
  match k h:
    case Tuple{Tuple{+st, Tuple{+hc, +co}}, Tuple{Tuple{+gn, Tuple{+hg, +ha}}, Tuple{+ht, +hf}}} Tuple{+b4, Tuple{+r4, +s4}}:
      +x = {Me.St{vs, bs} : Me.St}
      +x1 = {Me.St{xs, b1} : Me.St}
      +x2 = {Me.St{On(xs, g), b2} : Me.St}
      +x3 = {Me.St{ws, b3} : Me.St}
      +x4 = {Me.St{ps, b4} : Me.St}
      +j = {((r1, (r2, (r3, r4))), ((st, Js.which(o, n, xs, b1, c, hc, co)), ((g, (hg, gn)), ((a, ha), Js.unchanged(n, ws, b3, ht, hf))))) : Bh.Steps(o, n, x, x1, x2, x3, x4)}
      made(n, vs, bs, ps, b4, Kp.like.then(Rd.Free(), bs, b3, b4, lk, Kp.part(L.Op.code(), n, ws, u, b3, ps, u, b4, start, size, Nil{}, Nil{}, Rd.Free(), {==}, {==}, s3, op, Unit{}, Unit{}, Kp.none(u), r4)), Bh.is.behind(o, n, x, x1, x2, x3, x4, lx, j), Bh.behind(o, n, x, x1, x2, x3, x4, lx, j))

def third(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +ks: Vs(), +lx: Pt.Long(xs), +b1: Mm.Buffers, +b2: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +r2: {L.Does(Bh.Op(o), n, Me.St{xs, b1}) == Some{Me.St{On(xs, g), b2}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Rd.Like(bs, b2), +s2: V.Sees(On(xs, g), v, b2, start, size), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +w: J.Writes(v, u, Nil{}, ks), +ik: Tk.Cells.in(ks, Rd.Free()), h: V.Ended(L.Before.code(), n, On(xs, g), b2, ws, u, start, size)) -> Ends(n, vs, bs, ps):
  (+b3, (+r3, +s3)) = h
  fourth(o, n, vs, bs, xs, c, g, a, ws, u, ps, start, size, lx, b1, b2, b3, r1, r2, r3, k, Kp.like.then(Rd.Free(), bs, b2, b3, lk, Kp.part(L.Before.code(), n, On(xs, g), v, b2, ws, u, b3, start, size, Nil{}, ks, Rd.Free(), {==}, {==}, s2, bef, Unit{}, ik, w, r3)), s3, op,
    V.does(L.Op.code(), n, ws, u, b3, ps, u, start, size, {==}, s3, op))

def second(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +ks: Vs(), +lx: Pt.Long(xs), +b1: Mm.Buffers,
  +r1: {L.Does(L.Fetch.code(), n, Me.St{vs, bs}) == Some{Me.St{xs, b1}} : Ms()}, +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +lk: Rd.Like(bs, b1), +s1: V.Sees(xs, v, b1, start, size), +mk: J.Runs(Bh.Op(o), xs, v, On(xs, g), v), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +w: J.Writes(v, u, Nil{}, ks), +ik: Tk.Cells.in(ks, Rd.Free()), h: V.Ended(Bh.Op(o), n, xs, b1, On(xs, g), v, start, size)) -> Ends(n, vs, bs, ps):
  (+b2, (+r2, +s2)) = h
  third(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, ks, lx, b1, b2, r1, r2, k, Kp.like.then(Rd.Free(), bs, b1, b2, lk, Kp.part(Bh.Op(o), n, xs, v, b1, On(xs, g), v, b2, start, size, Nil{}, Nil{}, Rd.Free(), {==}, Js.local(o), s1, mk, Unit{}, Unit{}, Kp.none(v), r2)), s2, bef, op, w, ik,
    V.does(L.Before.code(), n, On(xs, g), v, b2, ws, u, start, size, {==}, s2, bef))

def first(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +ks: Vs(), +lx: Pt.Long(xs), +k: Js.Codes.in(o, vs, xs, c, g, a, ws), +s: V.Sees(vs, v, bs, start, size), +head: J.Runs(L.Fetch.code(), vs, v, xs, v), +mk: J.Runs(Bh.Op(o), xs, v, On(xs, g), v), +bef: J.Runs(L.Before.code(), On(xs, g), v, ws, u), +op: J.Runs(L.Op.code(), ws, u, ps, u),
  +w: J.Writes(v, u, Nil{}, ks), +ik: Tk.Cells.in(ks, Rd.Free()), h: V.Ended(L.Fetch.code(), n, vs, bs, xs, v, start, size)) -> Ends(n, vs, bs, ps):
  (+b1, (+r1, +s1)) = h
  second(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, ks, lx, b1, r1, k, Kp.part(L.Fetch.code(), n, vs, v, bs, xs, v, b1, start, size, Nil{}, Nil{}, Rd.Free(), {==}, {==}, s, head, Unit{}, Unit{}, Kp.none(v), r1), s1, mk, bef, op, w, ik,
    V.does(Bh.Op(o), n, xs, v, b1, On(xs, g), v, start, size, Js.local(o), s1, mk))

def chain(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +start: U32, +size: Nat, +ks: Vs(), +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +w: J.Writes(v, u, Nil{}, ks), +ik: Tk.Cells.in(ks, Rd.Free()),
  h1: Gc.And(J.Runs(L.Fetch.code(), vs, v, xs, v), Js.Codes.in(o, vs, xs, c, g, a, ws)), h2: Gc.And(J.Runs(Bh.Op(o), xs, v, On(xs, g), v), Gc.And(J.Runs(L.Before.code(), On(xs, g), v, ws, u), J.Runs(L.Op.code(), ws, u, ps, u)))) -> Ends(n, vs, bs, ps):
  (+head, +k) = h1
  (+mk, (+bef, +op)) = h2
  first(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, ks, lx, k, s, head, mk, bef, op, w, ik, V.does(L.Fetch.code(), n, vs, v, bs, xs, v, start, size, {==}, s, head))

def same.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ps: Vs(), +b4: Mm.Buffers, +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}, h: Ends(n, vs, bs, ps)) -> At(n, vs, bs, ps, b4):
  match h:
    case Tuple{+c4, Tuple{+l, Tuple{+a, +r}}}:
      %Bs2.bufs(Lc.Behind(n, Me.St{vs, bs}), ps, c4, ps, b4, a, e) : At(n, vs, bs, ps, _)
      (l, (a, r))

# LEMMA
def alike(+o: Bh.Jump, +n: U32, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +c: U32, +g: U32, +a: U32, +ws: Vs(), +u: Mm.Buffers, +ps: Vs(), +b4: Mm.Buffers, +start: U32, +size: Nat, +ks: Vs(), +lx: Pt.Long(xs), +s: V.Sees(vs, v, bs, start, size), +f: Js.Four(o, vs, v, xs, c, g, a, ws, u, ps), +w: J.Writes(v, u, Nil{}, ks), +ik: Tk.Cells.in(ks, Rd.Free()), +e: {Lc.Behind(n, Me.St{vs, bs}) == Me.St{ps, b4} : Me.St}) -> At(n, vs, bs, ps, b4):
  same.of(n, vs, bs, ps, b4, e, chain(o, n, vs, v, bs, xs, c, g, a, ws, u, ps, start, size, ks, lx, s, w, ik, Kp.four.head(o, vs, v, xs, c, g, a, ws, u, ps, f), Kp.four.next(o, vs, v, xs, c, g, a, ws, u, ps, f)))

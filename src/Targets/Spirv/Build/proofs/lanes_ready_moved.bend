# A lane that rests with new results only
# =======================================
#
# Between the memories u and w the slice of the lane l changed the word of its results only (Moved; Sim of ./lanes_ready_slice.bend). LEMMA own: then the task that the lane 1 + k leaves is still as the state says. LEMMA slot: so is what the
# state says of the lane itself.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_give.bend as Gv
import ./lanes_kept_back.bend as Kb
import ./lanes_left_which.bend as Wh
import ./lanes_links.bend as Ln
import ./lanes_ready_slice.bend as R
import ./lanes_reads.bend as Lr
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ro
import ./lanes_still_lane.bend as L
import ./lanes_still_state.bend as Sa

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# What moved
# ----------

# rs: the new results
def Moved(+two: Nat, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Mm.Buffers, x => Gc.And(Gc.And(S.View.of(u, l, two, v), S.View.of(w, l, two, x)), Gc.And(R.Sim(two, v, x), S.Link.is(x, two, G.At.ready(), rs)))))

def Seen(+two: Nat, +l: Nat, +rs: U32, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, l, two, x), Gc.And(R.Sim(two, v, x), S.Link.is(x, two, G.At.ready(), rs))))

def one(+two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: R.One.sim(Sl.Slice.links(two), v, x, p)) -> R.One.sim(Sl.Slice.links(two), a, x, p):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      +m = {Me.Read(u, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Maybe<&2, U32>}
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(a, 0, Gr.U(p)), e,
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), m, Me.Read(a, 0, Gr.U(p)), Kb.in.view(v, u, l, two, p, lt, vv), Equal.sym(Maybe<&2, U32>, Me.Read(a, 0, Gr.U(p)), m, Kb.in.view(a, u, l, two, p, lt, va))))}

def words(n: Nat, +two: Nat, +l: Nat, +u: Mm.Buffers, +a: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +va: S.View.of(u, l, two, a), +vv: S.View.of(u, l, two, v), h: R.Words(n, Sl.Slice.links(two), v, x)) -> R.Words(n, Sl.Slice.links(two), a, x):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{b, more}:
      (one(two, l, u, a, v, x, p, K.le.lt(p, Sl.Slice.size(two), hn), va, vv, b), words(p, two, l, u, a, v, x, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), va, vv, more))

def shared.of(+two: Nat, +l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, h: S.View.of(u, l, two, v)) -> Sc.Shared.same(v, u):
  match h:
    case Tuple{_, Tuple{_, e}}:
      e

def buffer(+a: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +b: U32, +ea: Sc.Buffer.same(a, u, b), +ev: Sc.Buffer.same(v, u, b), +ex: Sc.Buffer.same(x, v, b)) -> Sc.Buffer.same(x, a, b):
  Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), Mm.Buffers.at(a, b), ex, Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(a, b), ev, Equal.sym(Mb(), Mm.Buffers.at(a, b), Mm.Buffers.at(u, b), ea)))

def shared(+a: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, ea: Sc.Shared.same(a, u), ev: Sc.Shared.same(v, u), ex: Sc.Shared.same(x, v)) -> Sc.Shared.same(x, a):
  match ea ev ex:
    case Tuple{+a1, Tuple{+a2, +a3}} Tuple{+b1, Tuple{+b2, +b3}} Tuple{+c1, Tuple{+c2, +c3}}:
      (buffer(a, v, u, x, 1, a1, b1, c1), (buffer(a, v, u, x, 2, a2, b2, c2), buffer(a, v, u, x, 3, a3, b3, c3)))

# LEMMA. From any view of the slice before
def any(+two: Nat, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +a: Mm.Buffers, +va: S.View.of(u, l, two, a), h: Moved(two, l, rs, u, w)) -> Seen(two, l, rs, a, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, Tuple{Tuple{+ws, +sh}, +lk}}}}:
      (x, (vx, ((words(Sl.Slice.size(two), two, l, u, a, v, x, K.le.refl(Sl.Slice.size(two)), va, vv, ws), shared(a, v, u, x, shared.of(two, l, u, a, va), shared.of(two, l, u, v, vv), sh)), lk)))

def shares(+u: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +w: Mm.Buffers, a: Sc.Shared.same(v, u), b: Sc.Shared.same(x, w), c: Sc.Shared.same(x, v)) -> L.Memory.same(u, w):
  match a b c:
    case Tuple{+a1, _} Tuple{+b1, _} Tuple{+c1, _}:
      Equal.trans(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(x, 1), Mm.Buffers.at(u, 1), Equal.sym(Mb(), Mm.Buffers.at(x, 1), Mm.Buffers.at(w, 1), b1), Equal.trans(Mb(), Mm.Buffers.at(x, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), c1, a1))

def memory(+two: Nat, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, h: Moved(two, l, rs, u, w)) -> L.Memory.same(u, w):
  match h:
    case Tuple{+v, Tuple{+x, Tuple{Tuple{+vv, +vx}, Tuple{Tuple{_, +sh}, _}}}}:
      shares(u, v, x, w, shared.of(two, l, u, v, vv), shared.of(two, l, w, x, vx), sh)

# The task that it leaves
# -----------------------

def leaves.seen(+g: N.Prog, +c: U32, +e: U32, +said: Sa.Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +rs: U32, +v: Mm.Buffers, +w: Mm.Buffers, +rn: N.Ready.now(rs, S.Own.count(own), es, said), h: Sa.At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, v), z: Seen(N.Prog.two(g), i, rs, v, w)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(w, i, N.Prog.two(g), u), Sa.At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u))):
  match h z:
    case Tuple{Tuple{a1, _}, Tuple{Tuple{a3, a4}, Tuple{+p, Tuple{a5, a6}}}} Tuple{+u, Tuple{vw, Tuple{+m, +lk}}}:
      +two = {N.Prog.two(g) : Nat}
      +x = R.memory(two, v, u, m)
      (u, (vw, ((R.link(two, v, u, 47n, e, m, {==}, {==}, a1), (rs, (lk, rn))), ((L.left.at(ks, v, u, c, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, q, fs}, es}, x, a3), L.note(v, u, id, U32.add(6, N.Other(c)), 0, x, a4)),
        (p, (a5, R.leaves(g, i, own, es, q, fs, id, ks, p, v, u, m, a6)))))))

def leaves(+g: N.Prog, +c: U32, +e: U32, +said: Sa.Nats(), +ks: S.Cells, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +mv: Moved(N.Prog.two(g), l, rs, u, w), +rn: N.Ready.now(rs, S.Own.count(own), es, said), h: N.Task.leaves(g, c, e, said, ks, u, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es})) ->
  N.Task.leaves(g, c, e, said, ks, w, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es}):
  match h:
    case Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, +x}}}}:
      (a, (a1, leaves.seen(g, c, e, said, ks, l, own, id, o, q, fs, es, rs, v, w, rn, x, any(N.Prog.two(g), l, rs, u, w, v, vw, mv))))

# the new results are right for the task
def Rd(u: S.Task, +rs: U32, +said: Sa.Nats()) -> Data:
  match u:
    case S.Task{+own, _, _, +es}:
      N.Ready.now(rs, S.Own.count(own), es, said)

# for each task of the lane l
def Rds(ts: Re.Tasks(), +l: Nat, +rs: U32, +said: Sa.Nats()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, +h, +p, +es}, rest}:
      Gc.And(Gc.Alt(S.Yes(Re.Hand.not(Re.Hand.lanes(h), l)), Rd(S.Task{own, h, p, es}, rs, said)), Rds(rest, l, rs, said))

# the bank of the turn or the other one says it
def bank(b: Bool, c: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +wd: Nat, +n: Nat, +said: Sa.Nats(), +ks: S.Cells, +w: Mm.Buffers, +u: S.Task, h: N.Task.leaves(g, Me.Bit(b), e, said, ks, w, u)) -> N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, w, u):
  match b c:
    case True{} True{}:
      Inr{Inr{Inl{h}}}
    case False{} False{}:
      Inr{Inr{Inl{h}}}
    case True{} False{}:
      Inr{Inr{Inr{Inl{h}}}}
    case False{} True{}:
      Inr{Inr{Inr{Inl{h}}}}

def still(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +said: Sa.Nats(), +ks: S.Cells, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +t: S.Task, +mv: Moved(N.Prog.two(g), l, rs, u, w), +rd: Rd(t, rs, said), h: Wh.Leaving(t, g, e, said, ks, u, l)) -> N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, w, t):
  match h:
    case Tuple{+b, Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+r, Tuple{+fs, Tuple{+es, Tuple{+ez, +a}}}}}}}}:
      +z = {S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, r, fs}, es} : S.Task}
      %Equal.sym(S.Task, t, z, ez) : N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, w, _)
      bank(b, c, ix, g, q, s, e, wd, n, said, ks, w, z, leaves(g, Me.Bit(b), e, said, ks, l, rs, u, w, own, id, o, r, fs, es, mv, (%ez : Rd(_, rs, said); rd), a))

def Is.runs(t: S.Task) -> Bool:
  match t:
    case S.Task{_, S.Hand.runs{_}, _, _}:
      True{}
    case _:
      False{}

def runs.no(+t: S.Task, +g: N.Prog, +e: U32, +said: Sa.Nats(), +ks: S.Cells, +u: Mm.Buffers, +l: Nat, +er: {Is.runs(t) == True{} : Bool}, h: Wh.Leaving(t, g, e, said, ks, u, l)) -> Empty:
  match h:
    case Tuple{+b, Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+r, Tuple{+fs, Tuple{+es, Tuple{+ez, _}}}}}}}}:
      K.ff(Empty, (%ez : {Is.runs(_) == True{} : Bool}; er))

def not.of(+z: Bool, +e: {z == False{} : Bool}) -> S.Yes(Bool.not(z)):
  %Equal.sym(Bool, z, False{}, e) : S.Yes(Bool.not(_))
  {==}

def runs(z: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +said: Sa.Nats(), +ks: S.Cells, +l: Nat, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Wh.Says(u, N.Prog.two(g), l), +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: L.Entries(), +ez: {S.Nats.has([j], l) == z : Bool},
  h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, u, S.Task{own, S.Hand.runs{j}, p, es})) -> S.Yes(Re.Hand.not([j], l)):
  match z:
    case False{}:
      not.of(S.Nats.has([j], l), ez)
    case True{}:
      +t = {S.Task{own, S.Hand.runs{j}, p, es} : S.Task}
      Empty.absurd(S.Yes(Re.Hand.not([j], l)), runs.no(t, g, e, said, ks, u, l, {==}, Wh.task(ix, g, q, s, c, e, wd, n, said, ks, u, l, sm, sa, t, ez, h)))

def left(z: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +m: Nat, +said: Sa.Nats(), +ks: S.Cells, +l: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Wh.Says(u, N.Prog.two(g), l), +mv: Moved(N.Prog.two(g), l, rs, u, w), +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +es: L.Entries(), +ez: {S.Nats.has([j], l) == z : Bool},
  rd: Gc.Alt(S.Yes(Re.Hand.not([j], l)), Rd(S.Task{own, S.Hand.leaves{j}, p, es}, rs, said)), +h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, u, S.Task{own, S.Hand.leaves{j}, p, es})) ->
    Gc.Alt(S.Yes(Re.Hand.not([j], l)), N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, wd}, m, said, ks, w, S.Task{own, S.Hand.leaves{j}, p, es})):
  match z rd:
    case False{} _:
      Inl{not.of(S.Nats.has([j], l), ez)}
    case True{} Inl{+a}:
      Inl{a}
    case True{} Inr{+a}:
      +t = {S.Task{own, S.Hand.leaves{j}, p, es} : S.Task}
      Inr{still(ix, g, q, s, c, e, wd, m, said, ks, l, rs, u, w, t, mv, a, Wh.task(ix, g, q, s, c, e, wd, n, said, ks, u, l, sm, sa, t, ez, h))}

# LEMMA. What the state says of the tasks of the lane 1 + k. d: how many offers are given
def own(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +n: Nat, +d: Nat, +said: Sa.Nats(), +ks: S.Cells, +k: Nat, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +sa: Wh.Says(u, N.Prog.two(g), 1n+k), +mv: Moved(N.Prog.two(g), 1n+k, rs, u, w), rd: Rds(ts, 1n+k, rs, said),
  h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(c), e, wd}, n, said, ks, u)) -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, d, ts), 1n+k, N.Turn{g, q, s, Me.Bit(c), e, wd}, said, ks, w):
  match ts rd h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+ow, S.Hand.runs{+j}, +p, +es}, +rest} Tuple{_, rm} Tuple{a, more}:
      (Inl{runs(S.Nats.has([j], 1n+k), ix, g, q, s, c, e, wd, n, said, ks, 1n+k, u, sm, sa, ow, j, p, es, {==}, a)}, own(rest, ix, g, q, s, c, e, wd, n, d, said, ks, k, rs, u, w, sm, sa, mv, rm, more))
    case Con{S.Task{+ow, S.Hand.leaves{+j}, +p, +es}, +rest} Tuple{r, rm} Tuple{+a, more}:
      (left(S.Nats.has([j], 1n+k), ix, g, q, s, c, e, wd, n, 2n+k, said, ks, 1n+k, rs, u, w, sm, sa, mv, ow, j, p, es, {==}, r, a), own(rest, ix, g, q, s, c, e, wd, n, d, said, ks, k, rs, u, w, sm, sa, mv, rm, more))
    case Con{S.Task{+ow, S.Hand.parks{}, +p, +es}, +rest} Tuple{_, rm} Tuple{_, more}:
      (Inl{{==}}, own(rest, ix, g, q, s, c, e, wd, n, d, said, ks, k, rs, u, w, sm, sa, mv, rm, more))
    case Con{S.Task{+ow, S.Hand.left{}, +p, +es}, +rest} Tuple{_, rm} Tuple{_, more}:
      (Inl{{==}}, own(rest, ix, g, q, s, c, e, wd, n, d, said, ks, k, rs, u, w, sm, sa, mv, rm, more))

# The lane itself
# ---------------

def echo(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +ho: Gc.Le(1n+l, o), +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +notes: Re.Spots(), +v: Mm.Buffers, +x: Mm.Buffers, +m: R.Sim(N.Prog.two(g), v, x),
  h: N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), v, u, notes, ts, said)) -> N.Echo.now(N.Turn{g, q, s, r, e, wd}, o, N.Prog.two(g), x, w, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{R.link(N.Prog.two(g), v, x, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+y, Tuple{a, Tuple{b, Tuple{c, Tuple{n, Tuple{d, z}}}}}}}}}:
      Inr{(id, (i, (y, (R.link(N.Prog.two(g), v, x, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a), (R.link(N.Prog.two(g), v, x, 105n, y, m, {==}, {==}, b), (c, (n, (d,
        Ro.last(g, l, Nil{}, Nil{}, Nil{}, cs, cs, u, w, q, s, r, e, wd, o, ho, hw, hr, id, kp, ts, {y == 3 : U32}, Gc.Alt(S.Yes(S.Nats.has(said, id)), S.Yes(Bool.not(S.Nats.has(S.Tasks.wants(ts), id)))), z)))))))))}

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +x: Mm.Buffers, +m: R.Sim(N.Prog.two(g), v, x), +mm: L.Memory.same(u, w),
  h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, v, p, n, c, k)) -> Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, x, p, n, c, k):
  match h:
    case Inl{Tuple{Tuple{+y, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((y, (R.link(N.Prog.two(g), v, x, 47n, y, m, {==}, {==}, a), a1)), (R.made(N.Prog.two(g), v, x, e, m, a2), a3))}
    case Inr{Tuple{a, Tuple{a0, Tuple{a1, Tuple{a2, a3}}}}}:
      Inr{(R.link(N.Prog.two(g), v, x, 47n, e, m, {==}, {==}, a), (R.full(N.Prog.two(g), v, x, m, a0), (echo(g, 1n+k, cs, u, w, q, s, r, e, wd, 2n+k, K.le.refl(2n+k), hw, hr, kp, ts, said, N.Cells.notes(cs), v, x, m, a1),
        (R.has.free(N.Prog.two(g), v, x, u, w, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+k)), mm, m, a2), R.piece(g, e, k, cs, u, w, v, x, p, n, c, S.Nats.has(S.Tasks.lanes(ts), 1n+k), m, a3)))))}

def slot.seen(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +v: Mm.Buffers, +mm: L.Memory.same(u, w),
  +st: N.Status.right(v), +bk: Lr.Blank(g, v), h: Sa.Knows(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, v, p, n, c, k), z: Seen(N.Prog.two(g), 1n+k, rs, v, w)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, p, n, c, k):
  match z:
    case Tuple{+x, Tuple{+vx, Tuple{+m, _}}}:
      (x, ((vx, (R.control(N.Prog.two(g), v, x, 0n, 0, m, {==}, R.low.of(N.Prog.two(g), 0n, {==}), st), R.blank(N.Prog.nums(g), N.Prog.two(g), v, x, Nt.Wd.raw{Nil{}}, m, bk))), knows(g, q, s, r, e, wd, k, cs, u, w, hw, hr, kp, ts, said, p, n, c, v, x, m, mm, h)))

# LEMMA. What the state says of the lane 1 + k. ts: the tasks after its offers are given
def slot(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +k: Nat, +cs: S.Cells, +rs: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kp: Ro.Buf(g, 1n+k, Nil{}, Nil{}, Nil{}, cs, cs, u, w), +ts: Re.Tasks(), +said: Sa.Nats(), +p: U32, +n: U32, +c: U32, +mv: Moved(N.Prog.two(g), 1n+k, rs, u, w),
  h: Lr.One(k, N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, u, p, n, c)) -> Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+k, ts, said, cs, w, p, n, c, k):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, Tuple{+st, +bk}}, +kn}}:
      slot.seen(g, q, s, r, e, wd, k, cs, rs, u, w, hw, hr, kp, ts, said, p, n, c, v, memory(N.Prog.two(g), 1n+k, rs, u, w, mv), st, bk, kn, any(N.Prog.two(g), 1n+k, rs, u, w, v, vw, mv))

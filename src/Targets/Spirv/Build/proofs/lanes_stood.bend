# lanes: the first lane is out of the way
# =======================================
#
# N.Root.stood says more than N.Root.new: here is what is left when it is not needed any more, as the last lane ends.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_pieces.bend as P
import ./lanes_state.bend as S
import ./lanes_still_task.bend as T

def two(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case (_, b):
      b

# LEMMA
def halts(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +b: Nat, +cs: S.Cells, +v: Mm.Buffers, h: N.Halts.first.far(i, g, q, c, ck, b, cs, v)) -> N.Halts.at.far(i, g, q, c, ck, v):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+last, Tuple{+ps, a}}}}}}:
      (x, (z, (u, (w, (0n, (last, (ps, T.asked(i, 0n, N.Far.on{False{}, 0n, last}, Gc.And(P.Cover(ps, N.Root.places(N.Prog.layout(g), b, cs)), N.Halts.body(g, q, c, ck, v, x, z, u, w, 0n, last, ps)), N.Halts.body(g, q, c, ck, v, x, z, u, w, 0n, last, ps),
        h => two(P.Cover(ps, N.Root.places(N.Prog.layout(g), b, cs)), N.Halts.body(g, q, c, ck, v, x, z, u, w, 0n, last, ps), h), a))))))))

def walk(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +c: Ss.Call, +m: List<&2, Nt.Wd>, +x: S.Space, +bs: Mm.Buffers, h: N.Root.walk.far(i, g, e, c, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, x, bs)) -> N.Task.goes.far(i, g, e, Nil{}, S.Cells{m, Nil{}, Nil{}, [S.Lane{0n, x}]}, bs, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}):
  match h:
    case Tuple{+v, Tuple{a1, Tuple{a2, Tuple{a3, a4}}}}:
      (Unit{}, (v, (a1, (a2, (a3, (x, ({==}, Inr{Inl{a4}})))))))

# LEMMA
def back(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +c: Ss.Call, +b: Nat, +bs: Mm.Buffers, h: N.Root.aside.far(i, g, q, e, c, b, bs)) -> N.Root.back.far(i, g, q, e, c, bs):
  match h:
    case Tuple{+m, Tuple{+x, Tuple{_, Tuple{Tuple{a1, Tuple{a2, a3}}, a4}}}}:
      (m, (x, ((a1, (a2, walk(i, g, e, c, m, x, bs, a3))), a4)))

# LEMMA
def new(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +r: U32, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.stood.far(i, g, q, r, e, a, cs, bs)) -> N.Root.new.far(i, g, q, r, e, a, bs):
  match h:
    case Tuple{+b, Tuple{_, Inl{Tuple{+c, Tuple{x, Tuple{Tuple{+v, Tuple{y, z}}, u}}}}}}:
      Inl{(c, (x, ((v, (y, halts(i, g, q, c, N.All.check(a), b, cs, v, z))), u)))}
    case Tuple{+b, Tuple{_, Inr{Tuple{+c, Tuple{x, Tuple{y, Tuple{Tuple{z, u}, f}}}}}}}:
      Inr{(c, (x, (y, ((back(i, g, q, U32.inc(e), c, b, bs, z), u), f))))}

# LEMMA
def lane(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, h: L.Root.stood.far(i, g, q, e, a, cs, bs)) -> L.Root.new.far(i, g, q, e, a, bs):
  match h:
    case Tuple{+b, Tuple{_, Inl{Tuple{+c, Tuple{x, Tuple{Tuple{+v, Tuple{y, z}}, u}}}}}}:
      Inl{(c, (x, ((v, (y, halts(i, g, q, c, N.All.check(a), b, cs, v, z))), u)))}
    case Tuple{+b, Tuple{_, Inr{Tuple{+c, Tuple{x, Tuple{y, Tuple{z, f}}}}}}}:
      Inr{(c, (x, (y, (back(i, g, q, U32.inc(e), c, b, bs, z), f))))}

# The next turn of the first lane, seen from its call
# ===================================================
#
# The first lane has no one beside it, and it stays at its call c: each turn behind c came to no start of a function (In of ./lanes_track.bend). So Road.law of ./lanes_road.bend is used at c alone, and not along more calls than one
# (./lanes_next_turn.bend). LEMMA first: from the place zh and vh a turn goes on, with a mark or without, or the run has its end there or had it. LEMMA second: the turn without a mark went to y and w. Then it is known what it touched
# (Step.says), and how the lane stands: at c again behind a collection (Again), at the next call (Comes), or in its call still (Rest). A run of c that goes wrong is a case of both.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_quits.bend as Qt
import ./lanes_meets.bend as Mt
import ./lanes_over_run.bend as Ov
import ./lanes_big.bend as Bg
import ./lanes_road.bend as Rl
import ./lanes_road_law.bend as Rw
import ./lanes_next_turn.bend as Nx

def T() -> Tr.Act:
  Tr.Act.turn{}

def Wrong(+x: Ss.Fix, +c: Mt.Pose) -> Data:
  Mt.Near(x, c)

# The way does not come to a next call before it ends
# ---------------------------------------------------

def enters.same(+g: N.Prog, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), o: Tr.One(d, u, hs, zb, ub, hb), h: {N.Enters(g, d) == False{} : Bool}) -> {N.Enters(g, zb) == False{} : Bool}:
  match o:
    case Tuple{+a, _}:
      %a : {N.Enters(g, _) == False{} : Bool}
      h

def enters.cut(+bs: Tr.Acts(), +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), t: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), h: Tr.Cut.in(bs, r, g, z, v, zh, vh, hh)) -> {N.Enters(g, zb) == False{} : Bool}:
  match h:
    case Tuple{+d, Tuple{+u, Tuple{+ps, Tuple{+qs, Tuple{k, Tuple{_, Tuple{_, o}}}}}}}:
      enters.same(g, zb, ub, hb, d, u, ps, Tr.same(bs, N.Prog.two(g), z, v, d, u, ps, zb, ub, hb, k, t), o)

# behind bs, which ends with a turn, the lane is at no start of a function
def enters.not(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, t: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), i: Tr.In(as, g, z, v, zh, vh, hh)) -> {N.Enters(g, zb) == False{} : Bool}:
  enters.cut(bs, r, g, z, v, zh, vh, hh, zb, ub, hb, t, Tr.cut.in(bs, r, g, z, v, zh, vh, hh, lt, (%j : Tr.In(_, g, z, v, zh, vh, hh); i)))

def wrong.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +no: {N.Enters(g, zb) == False{} : Bool}, nx: Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), h: Gc.Alt({N.Enters(g, zb) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step})) -> Wrong(x, c):
  match nx h:
    case _ Inl{en}:
      K.ft(Wrong(x, c), Equal.trans(Bool, True{}, N.Enters(g, zb), False{}, Equal.sym(Bool, N.Enters(g, zb), True{}, en), no))
    case Tuple{b, _} Inr{+w}:
      Mt.near.one(x, N.Prog.blocks(g), c, d, e, b, w)

def call.not(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool},
  +t: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +i: Tr.In(as, g, z, v, zh, vh, hh), h: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), Mt.Returned(bs, g, z, v))) -> Wrong(x, c):
  match h:
    case Inl{+nx}:
      wrong.of(g, x, l, c, cs, d, zb, ub, hb, e, enters.not(as, bs, r, g, z, v, zh, vh, hh, zb, ub, hb, j, lt, t, i), nx, Rl.next.enters(g, x, l, c, cs, d, zb, ub, hb, nx))
    case Inr{k}:
      Empty.absurd(Wrong(x, c), Nx.returned.cut(as, Nil{}, g, z, v, zh, vh, hh, Tr.in.on(as, g, z, v, zh, vh, hh, i), (%Equal.sym(Tr.Acts(), Tr.Join(as, Nil{}), as, Mt.join.nil(as)) : Mt.Returned(_, g, z, v); (%Equal.sym(Tr.Acts(), as, Tr.Join(bs, r), j) : Mt.Returned(_, g, z, v); Rl.returned.more(bs, r, g, z, v, k)))))

# LEMMA first
# -----------

def First(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Wrong(x, c), Nx.There(q, last, g, x, l, c, cs, zh, vh))

def first.call(r: Tr.Acts(), +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh)) -> First(q, last, g, x, l, c, cs, zh, vh):
  match r j kn:
    case Nil{} +j Tuple{Tuple{Tuple{+e, _}, _}, _}:
      Inl{call.not(g, x, l, c, z, v, cs, as, zh, vh, hh, bs, Nil{}, d, z2, u, hs, e, Nx.nil.is(as, bs, j), lt, tr, i, nx)}
    case Con{+a, +r} +j Tuple{Tuple{_, +o}, Tuple{Tuple{+on, _}, +fl}}:
      Inr{Nx.before(a, r, Some{d}, q, last, g, x, l, c, cs, z, v, as, bs, zh, vh, hh, z2, u, hs, j, o, Tr.on.track(as, g, z, v, zh, vh, hh, on), fl, tr, al, s, (hs, Nx.next.fin(as, Con{a, r}, bs, g, x, l, c, cs, d, z, v, zh, vh, hh, z2, u, hs, j, on, nx)))}

def know.blocks(+last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), h: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh)) -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}:
  (((e, _), _), _) = h
  e

def first(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), sk: Nx.Stuck(q, last, l, g, z, v, as, zh, vh), h: Rl.Road(q, Nil{}, g, x, l, c, z, v, cs, as)) -> First(q, last, g, x, l, c, cs, zh, vh):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inl{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, _}}}}}}}}}}}:
      Inl{call.not(g, x, l, c, z, v, cs, as, zh, vh, hh, bs, r, d, z2, u, hs, know.blocks(last, g, x, l, z, v, as, zh, vh, hh, kn), j, lt, tr, i, nx)}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inr{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, s}}}}}}}}}}}:
      first.call(r, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, d, z2, u, hs, j, lt, tr, al, nx, s, i, kn)
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+w, Tuple{Tuple{Tuple{+r, a}, Tuple{_, b}}, Tuple{+tr, Tuple{y, Tuple{Tuple{+al, Tuple{_, +wy}}, s}}}}}}}}}}}:
      Inr{Nx.end(w, r, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, hs, tr, y, al, s, wy, kn, a, b, sk)}

# Cuts of the way
# ---------------

def join.snoc(as: Tr.Acts(), +r: Tr.Acts()) -> {Tr.Join(Tr.Join(as, [T()]), r) == Tr.Join(as, Con{T(), r}) : Tr.Acts()}:
  match as:
    case Nil{}:
      {==}
    case Con{+a, +q}:
      %join.snoc(q, r) : {Con{a, Tr.Join(Tr.Join(q, [T()]), r)} == Con{a, _} : Tr.Acts()}
      {==}

def ends.snoc(as: Tr.Acts()) -> {Tr.Ends.turn(Tr.Join(as, [T()])) == True{} : Bool}:
  match as:
    case Nil{}:
      {==}
    case Con{Tr.Act.turn{}, Nil{}}:
      {==}
    case Con{Tr.Act.turn{}, Con{+b, +q}}:
      ends.snoc(Con{b, q})
    case Con{Tr.Act.bulk{_, _}, +q}:
      ends.snoc(q)
    case Con{Tr.Act.host{_}, +q}:
      ends.snoc(q)

# the place behind as and the one behind b1, each before a turn of one way
def Split(+as: Tr.Acts(), +b1: Tr.Acts()) -> Data:
  Gc.Alt({as == b1 : Tr.Acts()}, Gc.Alt(Hp.Ex(Tr.Acts(), q => {as == Tr.Join(Tr.Join(b1, [T()]), q) : Tr.Acts()}), Hp.Ex(Tr.Acts(), q => {b1 == Tr.Join(as, Con{T(), q}) : Tr.Acts()})))

def con.same(+a: Tr.Act, +b: Tr.Act, +as: Tr.Acts(), +bs: Tr.Acts(), +p: {a == b : Tr.Act}, +q: {as == bs : Tr.Acts()}) -> {Con{a, as} == Con{b, bs} : Tr.Acts()}:
  %p : {Con{a, as} == Con{_, bs} : Tr.Acts()}
  %q : {Con{a, as} == Con{a, _} : Tr.Acts()}
  {==}

def split.con(+a: Tr.Act, +b: Tr.Act, +as: Tr.Acts(), +b1: Tr.Acts(), +p: {a == b : Tr.Act}, h: Split(as, b1)) -> Split(Con{a, as}, Con{b, b1}):
  match h:
    case Inl{+e}:
      Inl{con.same(a, b, as, b1, p, e)}
    case Inr{Inl{Tuple{+q, +e}}}:
      Inr{Inl{(q, con.same(a, b, as, Tr.Join(Tr.Join(b1, [T()]), q), p, e))}}
    case Inr{Inr{Tuple{+q, +e}}}:
      Inr{Inr{(q, con.same(b, a, b1, Tr.Join(as, Con{T(), q}), Equal.sym(Tr.Act, a, b, p), e))}}

def split(as: Tr.Acts(), b1: Tr.Acts(), +r: Tr.Acts(), +b2: Tr.Acts(), +e: {Tr.Join(as, Con{T(), r}) == Tr.Join(b1, Con{T(), b2}) : Tr.Acts()}) -> Split(as, b1):
  match as b1:
    case Nil{} Nil{}:
      Inl{{==}}
    case Nil{} Con{+b, +q}:
      Inr{Inr{(q, con.same(b, T(), q, q, Equal.cong(Tr.Acts(), Tr.Act, l => Mt.Head(l), Con{b, Tr.Join(q, Con{T(), b2})}, Con{T(), r}, Equal.sym(Tr.Acts(), Con{T(), r}, Con{b, Tr.Join(q, Con{T(), b2})}, e)), {==}))}}
    case Con{+a, +q} Nil{}:
      Inr{Inl{(q, con.same(a, T(), q, q, Equal.cong(Tr.Acts(), Tr.Act, l => Mt.Head(l), Con{a, Tr.Join(q, Con{T(), r})}, Con{T(), b2}, e), {==}))}}
    case Con{+a, +q} Con{+b, +p}:
      split.con(a, b, q, p, Equal.cong(Tr.Acts(), Tr.Act, l => Mt.Head(l), Con{a, Tr.Join(q, Con{T(), r})}, Con{b, Tr.Join(p, Con{T(), b2})}, e), split(q, p, r, b2, Equal.cong(Tr.Acts(), Tr.Acts(), l => Mt.Tail(l), Con{a, Tr.Join(q, Con{T(), r})}, Con{b, Tr.Join(p, Con{T(), b2})}, e)))

# what is said of a way on which the lane made one turn more, is said without it too
def says.less(as: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Sy.Says(Tr.Join(as, Con{T(), r}), List.length(&2, Tr.Act, Tr.Join(as, [T()])), waits, q, Nil{}, two, d, v)) -> Sy.Says(Tr.Join(as, Con{T(), r}), List.length(&2, Tr.Act, as), waits, q, Nil{}, two, d, v):
  match as h:
    case Nil{} h:
      h
    case Con{+a, +rest} Tuple{+e, Tuple{+y, Tuple{+gs, Tuple{s, Tuple{k, Tuple{p, Tuple{+b, Tuple{w, h}}}}}}}}:
      (e, (y, (gs, (s, (k, (p, (b, (w, (%Equal.sym(Nat, Nat.sub(List.length(&2, Tr.Act, rest), 0n), List.length(&2, Tr.Act, rest), K.sub.zero(List.length(&2, Tr.Act, rest))) : Sy.Says(Tr.Join(rest, Con{T(), r}), _, b, q, Nil{}, two, e, y);
        says.less(rest, r, b, q, two, e, y, (%K.sub.zero(List.length(&2, Tr.Act, Tr.Join(rest, [T()]))) : Sy.Says(Tr.Join(rest, Con{T(), r}), _, b, q, Nil{}, two, e, y); h)))))))))))

# No way back from a collection
# -----------------------------

def backs.at(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +y: U32, +e: {U32.is_ne(y, 0) == False{} : Bool}, h: Tu.Turn.back(two, d, v, d1, u, y)) -> Tr.Backs(False{}, two, d, v):
  (+vs, (+ws, (a, (b, (_, k))))) = h
  (vs, (ws, (u, (y, (a, (b, (k, e)))))))

def never.at(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tu.Never(as, two, d, u)) -> Tu.Never(as, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tu.Never(as, two, _, u2)
      %b : Tu.Never(as, two, d, _)
      h

def never.cut(as: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), t: Tr.Track(as, two, z, v, zh, vh, hh), h: Tu.Never(Tr.Join(as, Con{T(), r}), two, z, v)) -> Tr.Backs(False{}, two, zh, vh):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{_, Tuple{k, _}}}}}:
      %Equal.sym(S.Cpu, zh, z, a) : Tr.Backs(False{}, two, _, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : Tr.Backs(False{}, two, z, _)
      backs.at(two, z, v, d, u, 0, {==}, k)
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{s1, Tuple{_, h}}}}}:
      never.cut(rest, r, two, d1, y, zh, vh, ks, t, never.at(Tr.Join(rest, Con{T(), r}), two, e1, y1, gs1, d1, y, gs, Tr.step.one(a, two, z, v, e1, y1, gs1, d1, y, gs, s1, s), h))

# At the call again
# -----------------

# behind a collection the lane stands at c, in the function o with the words us, with the memory m and the space s1
def Again(+g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +cs: S.Cells, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  match c:
    case Mt.Pose{+d, _, _, +s, +zs}:
      Hp.Ex(Bl.Where, p => Hp.Ex(Nat, i => Hp.Ex(Ss.Go, o => Hp.Ex(Bl.Words(), m => Hp.Ex(S.Space, s1 => Hp.Ex(Hp.Eng, e => Hp.Ex(Bl.Words(), us =>
        Gc.And(Gc.And(Tu.Stands(g, x, l, d, y, w, S.Cells.with(cs, m), s1, p, e, Lc.take(i, zs), us, o), Tu.Fresh(g, d, w)), Gc.And(Tu.Space.like(s, s1), N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)))))))))))

def Kept(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.Alt(Wrong(x, c), Gc.Alt(Again(g, x, l, c, cs, y, w), Tr.Backs(False{}, N.Prog.two(g), zh, vh)))

def again.at(+g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Ss.Call, +cs: S.Cells, +m: Bl.Words(), +s1: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +us: Bl.Words(), +o: Ss.Go, +z1: S.Cpu, +v1: Mm.Buffers, +gs1: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), k: Tr.One(z1, v1, gs1, y, w, gs), h: Gc.And(Tu.Stands(g, x, l, d, z1, v1, S.Cells.with(cs, m), s1, p, e, zs, us, o), Tu.Fresh(g, d, v1))) ->
  Gc.And(Tu.Stands(g, x, l, d, y, w, S.Cells.with(cs, m), s1, p, e, zs, us, o), Tu.Fresh(g, d, w)):
  match k:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Gc.And(Tu.Stands(g, x, l, d, _, w, S.Cells.with(cs, m), s1, p, e, zs, us, o), Tu.Fresh(g, d, w))
      %b : Gc.And(Tu.Stands(g, x, l, d, z1, _, S.Cells.with(cs, m), s1, p, e, zs, us, o), Tu.Fresh(g, d, _))
      h

def step.at(+two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tr.Step(T(), two, d, u, y, w, ks)) -> Tr.Step(T(), two, d2, u2, y, w, ks):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tr.Step(T(), two, _, u2, y, w, ks)
      %b : Tr.Step(T(), two, d, _, y, w, ks)
      h

def stood.not(-X: Data, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z1: S.Cpu, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +no: {N.Enters(g, z1) == False{} : Bool}, h: Gc.Alt({N.Enters(g, z1) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(c)) == Fl.Step.wrong{} : Fl.Step})) -> Gc.Alt(Wrong(x, c), X):
  match h:
    case Inl{en}:
      K.ft(Gc.Alt(Wrong(x, c), X), Equal.trans(Bool, True{}, N.Enters(g, z1), False{}, Equal.sym(Bool, N.Enters(g, z1), True{}, en), no))
    case Inr{+w}:
      Inl{Rl.wrong.at(x, N.Prog.blocks(g), c, e, w)}

def kept.again(+g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Ss.Call, +kw: Nt.Wd, +m0: Bl.Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +p: Bl.Where, +i: Nat, +o: Ss.Go, +b1: Tr.Acts(), +d0: S.Cpu, +v0: Mm.Buffers, +z1: S.Cpu, +v1: Mm.Buffers, +m: Bl.Words(), +s1: S.Space, +e: Hp.Eng, +us: Bl.Words(),
  +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +n: Tr.In(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +t1: Tr.Track(b1, N.Prog.two(g), z, v, d0, v0, Nil{}), +s2: Tr.Step(T(), N.Prog.two(g), d0, v0, z1, v1, Nil{}), +sd: Gc.And(Tu.Stands(g, x, l, d, z1, v1, S.Cells.with(cs, m), s1, p, e, Lc.take(i, zs), us, o), Tu.Fresh(g, d, v1)),
  li: Tu.Space.like(s, s1), sy: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), +ne: Tu.Never(b1, N.Prog.two(g), z, v), h: Split(as, b1)) -> Kept(g, x, l, Mt.Pose{d, kw, m0, s, zs}, cs, zh, vh, y, w):
  match h:
    case Inl{+q}:
      +o1 = {Tr.same(b1, N.Prog.two(g), z, v, d0, v0, Nil{}, zh, vh, hh, t1, (%q : Tr.Track(_, N.Prog.two(g), z, v, zh, vh, hh); t)) : Tr.One(d0, v0, Nil{}, zh, vh, hh)}
      Inr{Inl{(p, (i, (o, (m, (s1, (e, (us, (again.at(g, x, l, d, cs, m, s1, p, e, Lc.take(i, zs), us, o, z1, v1, Nil{}, y, w, gs, Tr.step.one(T(), N.Prog.two(g), zh, vh, z1, v1, Nil{}, y, w, gs, step.at(N.Prog.two(g), d0, v0, Nil{}, zh, vh, hh, z1, v1, Nil{}, o1, s2), st), sd), (li, sy)))))))))}}
    case Inr{Inl{Tuple{+q, +j}}}:
      stood.not(Gc.Alt(Again(g, x, l, Mt.Pose{d, kw, m0, s, zs}, cs, y, w), Tr.Backs(False{}, N.Prog.two(g), zh, vh)), g, x, Mt.Pose{d, kw, m0, s, zs}, z1, eb,
        enters.not(as, Tr.Join(b1, [T()]), q, g, z, v, zh, vh, hh, z1, v1, Nil{}, j, ends.snoc(b1), Mt.track.snoc(b1, N.Prog.two(g), z, v, d0, v0, Nil{}, z1, v1, t1, s2), n),
        Rw.calls.of(g, x, l, d, z1, v1, S.Cells.with(cs, m), s1, p, e, Lc.take(i, zs), us, o, K.p2.fst(Tu.Stands(g, x, l, d, z1, v1, S.Cells.with(cs, m), s1, p, e, Lc.take(i, zs), us, o), Tu.Fresh(g, d, v1), sd)))
    case Inr{Inr{Tuple{+q, +j}}}:
      Inr{Inr{never.cut(as, q, N.Prog.two(g), z, v, zh, vh, hh, t, (%j : Tu.Never(_, N.Prog.two(g), z, v); ne))}}

# the turn from zh and vh is the way back from a collection, and then the lane stands at c again, or it is none
def kept(+g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +r: Tr.Acts(), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +n: Tr.In(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs),
  h: Rl.Ways(g, x, l, c, z, v, cs, Tr.Join(as, Con{T(), r}))) -> Kept(g, x, l, c, cs, zh, vh, y, w):
  match c h:
    case Mt.Pose{+d, +kw, +m0, +s, +zs} Tuple{+p, Tuple{+i, Tuple{+o, Inl{Tuple{_, ne}}}}}:
      Inr{Inr{never.cut(as, r, N.Prog.two(g), z, v, zh, vh, hh, t, ne)}}
    case Mt.Pose{+d, +kw, +m0, +s, +zs} Tuple{+p, Tuple{+i, Tuple{+o, Inr{Tuple{+b1, Tuple{+b2, Tuple{+d0, Tuple{+v0, Tuple{+z1, Tuple{+v1, Tuple{+m, Tuple{+s1, Tuple{+e, Tuple{+us, Tuple{+q, Tuple{Tuple{+t1, Tuple{+s2, _}}, Tuple{+sd, Tuple{Tuple{li, _}, Tuple{sy, Tuple{+ne, _}}}}}}}}}}}}}}}}}}}}:
      kept.again(g, x, l, d, kw, m0, s, zs, z, v, cs, as, zh, vh, hh, y, w, gs, p, i, o, b1, d0, v0, z1, v1, m, s1, e, us, eb, t, n, st, t1, s2, sd, li, sy, ne, split(as, b1, r, b2, q))

# LEMMA second
# ------------

# at the next call
def Comes(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Mt.Pose, e => Hp.Ex(N.Halfs(), hs => Gc.And(N.Above(y), Mt.Next(1n, g, x, l, c, cs, e, y, w, hs))))

# in the call c still (more), or at the end of the run
def Rest(+more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And({N.Enters(g, y) == False{} : Bool}, Gc.Alt(Gc.And({more == True{} : Bool}, N.Above(y)), Hp.Ex(Maybe<&2, Nt.Res>, r => Gc.And(Rl.Why(l, x, Mt.Pose.call(c), r), Tu.Stops(g, l, y, w, r)))))

def After(+more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.Alt(Again(g, x, l, c, cs, y, w), Gc.Alt(Comes(g, x, l, c, cs, y, w), Rest(more, g, x, l, c, y, w)))

# more: with it, the status of the turn is no end
def Turned(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Hp.Ex(Bool, more => Gc.And(Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, y, w), After(more, g, x, l, c, cs, y, w)))

def alone.not(+g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, h: Tu.Alone(g, zh, vh, y), b: Tr.Backs(False{}, N.Prog.two(g), zh, vh)) -> {N.Enters(g, y) == False{} : Bool}:
  match h:
    case Inl{Tuple{+o, _}}:
      o
    case Inr{k}:
      Tr.backs.not({N.Enters(g, y) == False{} : Bool}, N.Prog.two(g), zh, vh, k, b)

def after.of(more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, b: Tr.Backs(False{}, N.Prog.two(g), zh, vh), h: Nx.Ahead(more, g, x, l, c, cs, zh, vh, y, w)) -> After(more, g, x, l, c, cs, y, w):
  match more h:
    case True{} Tuple{al, ab}:
      Inr{Inr{(alone.not(g, zh, vh, y, al, b), Inl{({==}, ab)})}}
    case False{} Inl{Inl{Tuple{+e, Tuple{+hs, Tuple{Tuple{ab, _}, nx}}}}}:
      Inr{Inl{(e, (hs, (ab, nx)))}}
    case False{} Inl{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, k}}}}}}}:
      Tr.backs.not(After(False{}, g, x, l, c, cs, y, w), N.Prog.two(g), zh, vh, k, b)
    case False{} Inr{Tuple{+r, Tuple{Tuple{al, wy}, st}}}:
      Inr{Inr{(alone.not(g, zh, vh, y, al, b), Inr{(r, (wy, st))})}}

def after(+more: Bool, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, k: Kept(g, x, l, c, cs, zh, vh, y, w), h: Gc.And(Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, y, w), Nx.Ahead(more, g, x, l, c, cs, zh, vh, y, w))) -> Gc.Alt(Wrong(x, c), Turned(q, last, g, x, l, c, cs, zh, vh, y, w)):
  match k h:
    case Inl{e} _:
      Inl{e}
    case Inr{Inl{a}} Tuple{s, _}:
      Inr{(more, (s, Inl{a}))}
    case Inr{Inr{b}} Tuple{s, n}:
      Inr{(more, (s, after.of(more, g, x, l, c, cs, zh, vh, y, w, b, n)))}

# what the way says of its turn from zh and vh, which the lane made to y and w
def turn.of(+r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), t: Tr.Track(Con{T(), r}, N.Prog.two(g), zh, vh, z2, u2, ks),
  c: Tu.Clear(Con{T(), r}, Nx.Call.of(f), g, zh, vh), s: Sy.Says(Con{T(), r}, 0n, last, q, Nil{}, N.Prog.two(g), zh, vh), h: Nx.Fin(f, Con{T(), r}, g, x, l, d, cs, zh, vh, z2, u2)) -> Gc.And(Sy.Step.says(T(), False{}, Sy.Is.more(r), last, q, N.Prog.two(g), zh, vh, y, w), Nx.Ahead(Sy.Is.more(r), g, x, l, d, cs, zh, vh, y, w)):
  match t c s:
    case Tuple{+z1, Tuple{+u1, Tuple{+g1, Tuple{+k1, Tuple{+s1, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+g2, Tuple{+s2, Tuple{c, _}}}}} Tuple{+e2, Tuple{+y2, Tuple{+g3, Tuple{+s3, Tuple{k, _}}}}}:
      (Nx.step.says.at(Sy.Is.more(r), last, q, N.Prog.two(g), zh, vh, e2, y2, g3, y, w, gs, Tr.step.one(T(), N.Prog.two(g), zh, vh, e2, y2, g3, y, w, gs, s3, st), k),
        Nx.ahead(r, f, g, x, l, d, cs, zh, vh, y, w, z2, u2, k1, Nx.track.at(r, N.Prog.two(g), z1, u1, g1, y, w, gs, z2, u2, k1, Tr.step.one(T(), N.Prog.two(g), zh, vh, z1, u1, g1, y, w, gs, s1, st), t),
          Nx.clear.at(r, Nx.Call.of(f), g, zh, vh, e1, y1, g2, y, w, gs, Tr.step.one(T(), N.Prog.two(g), zh, vh, e1, y1, g2, y, w, gs, s2, st), c), h))

# the way bs of the road goes through that turn
def through.at(+r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +z2: S.Cpu, +u2: Mm.Buffers, +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +n: Tr.In(as, g, z, v, zh, vh, hh), fl: Nx.Flag(as, False{}, last, N.Prog.two(g), z, v), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  cl: Tu.Clear(Tr.Join(as, Con{T(), r}), Nx.Call.of(f), g, z, v), s: Sy.Says(Tr.Join(as, Con{T(), r}), List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), fi: Nx.Fin(f, Con{T(), r}, g, x, l, c, cs, zh, vh, z2, u2), wy: Rl.Ways(g, x, l, c, z, v, cs, Tr.Join(as, Con{T(), r})), h: Hp.Ex(N.Halfs(), ks => Tr.Track(Con{T(), r}, N.Prog.two(g), zh, vh, z2, u2, ks))) -> Gc.Alt(Wrong(x, c), Turned(q, last, g, x, l, c, cs, zh, vh, y, w)):
  match h:
    case Tuple{+ks, tc}:
      after(Sy.Is.more(r), q, last, g, x, l, c, cs, zh, vh, y, w, kept(g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, r, eb, t, n, st, wy),
        turn.of(r, f, q, last, g, x, l, c, cs, zh, vh, z2, u2, ks, y, w, gs, st, tc, Nx.clear.cut(as, Con{T(), r}, Nx.Call.of(f), g, z, v, zh, vh, hh, t, cl), Nx.says.cut(as, Con{T(), r}, False{}, last, q, N.Prog.two(g), z, v, zh, vh, hh, t, fl, says.less(as, r, False{}, q, N.Prog.two(g), z, v, s)), fi))

def through(+bs: Tr.Acts(), +r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +z2: S.Cpu, +u2: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, Con{T(), r}) : Tr.Acts()}, +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +n: Tr.In(as, g, z, v, zh, vh, hh), fl: Nx.Flag(as, False{}, last, N.Prog.two(g), z, v), +eb: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u2, hs), cl: Tu.Clear(bs, Nx.Call.of(f), g, z, v), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), fi: Nx.Fin(f, Con{T(), r}, g, x, l, c, cs, zh, vh, z2, u2), wy: Rl.Ways(g, x, l, c, z, v, cs, bs)) -> Gc.Alt(Wrong(x, c), Turned(q, last, g, x, l, c, cs, zh, vh, y, w)):
  through.at(r, f, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, z2, u2, st, t, n, fl, eb, (%j : Tu.Clear(_, Nx.Call.of(f), g, z, v); cl), (%j : Sy.Says(_, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v); s), fi, (%j : Rl.Ways(g, x, l, c, z, v, cs, _); wy),
    Nx.track.cut(as, Con{T(), r}, N.Prog.two(g), z, v, zh, vh, hh, z2, u2, hs, t, (%j : Tr.Track(_, N.Prog.two(g), z, v, z2, u2, hs); tr)))

# the end of the run is there already
def past(+r: Nt.Res, +q: Tr.Acts(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +o: S.Control.is(vh, 0, 0), +y: Rl.Why(l, x, Mt.Pose.call(d), Some{r}), e: Qt.Quits(g, l, z2, u, r), +b: Bg.Root(l, u), +h: Ov.Ups(q, N.Prog.two(g), z2, u, zh, vh)) -> Nx.Past(g, x, l, d, zh, vh):
  match r y e:
    case Nt.Res.ret{+w, +t} +y +e:
      (Nt.Res.ret{w, t}, (z2, (u, (q, (((y, b), e), (h, Nx.ret.on(q, g, z2, u, zh, vh, Ov.of.returns(g, l, z2, u, w, t, e), h)))))))
    case Nt.Res.trap{} _ +e:
      Nx.trap.on(q, Nx.Past(g, x, l, d, zh, vh), g, z2, u, zh, vh, e, o, h)
    case Nt.Res.wrong{} _ e:
      Empty.absurd(Nx.Past(g, x, l, d, zh, vh), e)
    case Nt.Res.more{} _ e:
      Empty.absurd(Nx.Past(g, x, l, d, zh, vh), e)

def Second(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.Alt(Wrong(x, c), Gc.Alt(Turned(q, last, g, x, l, c, cs, zh, vh, y, w), Nx.Past(g, x, l, c, zh, vh)))

def second.of(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, h: Gc.Alt(Wrong(x, c), Turned(q, last, g, x, l, c, cs, zh, vh, y, w))) -> Second(q, last, g, x, l, c, cs, zh, vh, y, w):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{t}:
      Inr{Inl{t}}

# the premises, which the cases share. r: what the way has behind the turn, and the way ends there or before
def second.call(+r: Tr.Acts(), +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), wy: Rl.Ways(g, x, l, c, z, v, cs, bs), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), +j: {bs == Tr.Join(as, Con{T(), r}) : Tr.Acts()}) -> Second(q, last, g, x, l, c, cs, zh, vh, y, w):
  match kn:
    case Tuple{Tuple{Tuple{+e, _}, _}, Tuple{Tuple{+on, _}, +fl}}:
      second.of(q, last, g, x, l, c, cs, zh, vh, y, w, through(bs, r, Some{d}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, z2, u, hs, j, st, Tr.on.track(as, g, z, v, zh, vh, hh, on), i, fl, e, tr, al, s, (hs, Nx.next.fin(as, Con{T(), r}, bs, g, x, l, c, cs, d, z, v, zh, vh, hh, z2, u, hs, j, on, nx)), wy))

def snoc.nil(+as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +j: {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}) -> {bs == Tr.Join(as, Con{T(), r}) : Tr.Acts()}:
  Equal.trans(Tr.Acts(), bs, Tr.Join(Tr.Join(as, [T()]), r), Tr.Join(as, Con{T(), r}), j, join.snoc(as, r))

def second.past(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), wy: Rl.Ways(g, x, l, c, z, v, cs, bs), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), h: Mt.Snoc(as, bs, r)) -> Second(q, last, g, x, l, c, cs, zh, vh, y, w):
  match kn h:
    case +kn Inl{Tuple{_, +j}}:
      second.call(Nil{}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, d, z2, u, hs, st, lt, tr, al, nx, wy, s, i, kn, j)
    case Tuple{Tuple{Tuple{+e, _}, _}, _} Inr{Tuple{+p, Tuple{_, +j}}}:
      Inl{call.not(g, x, l, c, z, v, cs, as, zh, vh, hh, bs, p, d, z2, u, hs, e, j, lt, tr, i, nx)}

def end.turn(+r: Tr.Acts(), +f: Maybe<&2, Nt.Res>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), e: Tu.Stops(g, l, z2, u, f),
  +al: Tu.Clear(bs, None{}, g, z, v), wy: Rl.Ways(g, x, l, c, z, v, cs, bs), +why: Rl.Why(l, x, Mt.Pose.call(c), f), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), +j: {bs == Tr.Join(as, Con{T(), r}) : Tr.Acts()}) -> Second(q, last, g, x, l, c, cs, zh, vh, y, w):
  match kn:
    case Tuple{Tuple{Tuple{+eb, _}, _}, Tuple{Tuple{+on, _}, +fl}}:
      second.of(q, last, g, x, l, c, cs, zh, vh, y, w, through(bs, r, None{}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, z2, u, hs, j, st, Tr.on.track(as, g, z, v, zh, vh, hh, on), i, fl, eb, tr, al, s, (f, (why, e)), wy))

def end.past(+f: Nt.Res, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +e: Qt.Quits(g, l, z2, u, f),
  +al: Tu.Clear(bs, None{}, g, z, v), wy: Rl.Ways(g, x, l, c, z, v, cs, bs), +why: Rl.Why(l, x, Mt.Pose.call(c), Some{f}), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), h: Mt.Snoc(as, bs, r)) -> Second(q, last, g, x, l, c, cs, zh, vh, y, w):
  match kn h:
    case +kn Inl{Tuple{_, +j}}:
      end.turn(Nil{}, Some{f}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, z2, u, hs, st, tr, e, al, wy, why, s, i, kn, j)
    case Tuple{Tuple{Tuple{_, +b}, +o}, Tuple{Tuple{+on, _}, _}} Inr{Tuple{+p, Tuple{_, +j}}}:
      Inr{Inr{past(f, p, g, x, l, c, z2, u, zh, vh, o, why, e, Bg.root(l, bs, N.Prog.two(g), z, v, z2, u, hs, tr, b), Ov.ups.cut(bs, p, N.Prog.two(g), z, v, z2, u, hs, zh, vh, tr, (%j : Ov.Ups(_, N.Prog.two(g), z, v, zh, vh); Ov.ups.on(as, g, z, v, zh, vh, hh, on))))}}

def end(f: Maybe<&2, Nt.Res>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +e: Tu.Stops(g, 0n, z2, u, f),
  +al: Tu.Clear(bs, None{}, g, z, v), wy: Rl.Ways(g, x, 0n, c, z, v, cs, bs), +why: Rl.Why(0n, x, Mt.Pose.call(c), f), s: Sy.Says(bs, List.length(&2, Tr.Act, Tr.Join(as, [T()])), False{}, q, Nil{}, N.Prog.two(g), z, v), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), a: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Second(q, last, g, x, 0n, c, cs, zh, vh, y, w):
  match f e why a:
    case None{} _ +why _:
      K.ff(Second(q, last, g, x, 0n, c, cs, zh, vh, y, w), why)
    case Some{+f} +e +why Inl{+j}:
      end.past(f, q, last, g, x, 0n, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, r, z2, u, hs, st, tr, e, al, wy, why, s, i, kn, Mt.snoc(as, bs, r, j))
    case Some{+f} +e +why Inr{+j}:
      end.turn(r, Some{f}, q, last, g, x, 0n, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, z2, u, hs, st, tr, e, al, wy, why, s, i, kn, snoc.nil(as, bs, r, j))

def second(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, y, w, gs), +i: Tr.In(as, g, z, v, zh, vh, hh), +kn: Nx.Know(last, g, x, 0n, z, v, as, zh, vh, hh), h: Rl.Road(q, Nil{}, g, x, 0n, c, z, v, cs, Tr.Join(as, [T()]))) -> Second(q, last, g, x, 0n, c, cs, zh, vh, y, w):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inl{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{+nx, +wy}, +s}}}}}}}}}}}:
      second.past(q, last, g, x, 0n, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, r, d, z2, u, hs, st, lt, tr, al, nx, wy, s, i, kn, Mt.snoc(as, bs, r, j))
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inr{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{+nx, +wy}, +s}}}}}}}}}}}:
      second.call(r, q, last, g, x, 0n, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, d, z2, u, hs, st, lt, tr, al, nx, wy, s, i, kn, snoc.nil(as, bs, r, j))
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+f, Tuple{Tuple{Tuple{+r, a}, _}, Tuple{+tr, Tuple{+e, Tuple{Tuple{+al, Tuple{+wy, +why}}, +s}}}}}}}}}}}:
      end(f, q, last, g, x, c, z, v, cs, as, zh, vh, hh, y, w, gs, bs, r, z2, u, hs, st, tr, e, al, wy, why, s, i, kn, a)

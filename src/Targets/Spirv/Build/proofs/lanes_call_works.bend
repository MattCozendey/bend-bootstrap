# The lane at the call works (L.Works), and its loop ends
# =======================================================
#
# t: the turn, d: the dispatch. The lane stands at the call c with the program behind it; us is what its save leaves, and the turn counts from there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_open_now.bend as On
import ./lanes_went.bend as We
import ./lanes_boots.bend as B
import ./lanes_first.bend as Fi
import ./lanes_solo_call.bend as Ca
import ./lanes_lane_proof.bend as Lp

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Here(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers) -> L.Here:
  L.Here{t, d, 0n, w0, most, N.Alone(c, None{}), N.Far.on{j, la}, us}

def comes(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step})) -> S.Comes(N.Prog.blocks(g), s, Ss.Call.step(N.Prog.blocks(g), c)):
  match h:
    case Tuple{+n, +e}:
      (n, e)

def means(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +c: Ss.Call, h: Ca.Called(g, s, c)) -> N.Means(N.Turn{g, q, s, r, e, w}, N.Alone(c, None{})):
  match h:
    case Tuple{n, Tuple{+held, +good}}:
      Fi.means(N.Prog.blocks(g), s, c, good, comes(g, s, c, n), held)

def near(+most: Nat, +j: Nat, +la: Bool) -> We.Near(most, N.Far.on{j, la}):
  +d = Nat.sub(most, j)
  Li.lin([most, d], [Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.v{0n}}], Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}}, {==}, (K.sub.le(most, j), {==}))

# the lane did not go yet
def went(+t: N.Turn, +two: Nat, +a: S.All, +r: Nat, +us: Mm.Buffers) -> L.Went.now(False{}, t, 0n, We.Seen(two, a, us), r, us, We.Seen(two, a, us), r, us):
  Inr{(Nil{}, ({==}, ({==}, ({==}, {==}))))}

def asked(+t: N.Turn, +w0: Nat, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, o: L.Open.far(Some{N.Far.on{j, la}}, t, 0n, w0, N.Alone(c, None{}), us)) -> L.Question.open(us, N.Turn.two(t)):
  match o:
    case Tuple{Tuple{_, Tuple{q, _}}, _}:
      q

def after(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, m: N.Means(t, N.Alone(c, None{})), +o: L.Open.far(Some{N.Far.on{j, la}}, t, 0n, w0, N.Alone(c, None{}), us), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), us)) -> L.After.open(False{}, Here(t, d, w0, most, c, j, la, us), us):
  +two = {M.Turn.two(t) : Nat}
  +r = {We.Left(most, N.Far.on{j, la}) : Nat}
  +e = {On.none(two, us, asked(t, w0, c, j, la, us, o)) : {N.Started(two, us) == us : Mm.Buffers}}
  (N.Alone(c, None{}), (N.Far.on{j, la}, (m, (o, (f, (({==}, ({==}, ({==}, {==}))), ((near(most, j, la), Unit{}),
    (%Equal.sym(Mm.Buffers, N.Started(two, us), us, e) : L.Went.now(False{}, t, 0n, We.Seen(two, N.Alone(c, None{}), _), r, _, We.Seen(two, N.Alone(c, None{}), us), r, us); went(t, two, N.Alone(c, None{}), r, us)))))))))

def known(+h: L.Here, +x: Me.St, k: L.Knows(h, x)) -> Gc.And(L.Known(h, x), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), x)):
  match k:
    case Tuple{+a, Tuple{+b, _}}:
      (a, b)

# LEMMA
def works(+t: N.Turn, +d: M.Disp, +w0: Nat, +most: Nat, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, +zs: Vs(), +ds: Mm.Buffers, +ws: Vs(), +hs: L.Var(Me.St{zs, ds}, G.Stage(), 0), +hr: L.Var(Me.St{zs, ds}, Ma.Run(), 1), +kn: L.Knows(Here(t, d, w0, most, c, j, la, us), Me.St{zs, ds}), +wa: L.Watches(0, Me.St{zs, ds}), +pk: S.Link.is(ds, M.Turn.two(t), G.At.park(), 0),
  +e: {L.Does(L.Save.code(), 0, Me.St{zs, ds}) == Some{Me.St{ws, us}} : Mst()}, m: N.Means(t, N.Alone(c, None{})), +o: L.Open.far(Some{N.Far.on{j, la}}, t, 0n, w0, N.Alone(c, None{}), us), +f: M.Fits(d, M.Turn.two(t), M.Turn.w(t), us)) -> L.Works(Here(t, d, w0, most, c, j, la, us), Me.St{zs, ds}):
  ((hs, (hr, (kn, (wa, Inl{pk})))), (known(Here(t, d, w0, most, c, j, la, us), Me.St{zs, ds}, kn), (Me.St{ws, us}, (e, after(t, d, w0, most, c, j, la, us, m, o, f)))))

# The loop
# --------

def saved(+k: Nat, +h: L.Here, +x: Me.St, laws: L.Turn.copies(1n+k), rights: L.Rights(1n+k, L.Here.t(h)), +i: Lp.In(h), +bo: L.Bounds(h), ends: Lp.Fine(k, L.Here.n(h), x) -> S.Yes(Maybe.is_some(&2, Me.St, Lp.Loop(k, L.Here.n(h), x))), w: L.Works(h, x)) -> Sigma<&2, &1, Me.St, y => {Lp.Loop(k, L.Here.n(h), x) == Some{y} : Mst()} & L.Saved(True{}, h, y)>:
  (one, more) = laws
  (right, rest) = rights
  Lp.ended(k, h, x, ends, Lp.walk(k, h, x, more, rest, i, bo, Inr{Lp.step(h, x, one, right, i, bo, w)}))

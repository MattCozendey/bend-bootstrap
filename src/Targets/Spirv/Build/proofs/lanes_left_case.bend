# The state after the pass of a lane that left, from its parts
# ============================================================
#
# After.law of ./lanes_left_law.bend by what the lane finds in the record that it waits for. Case is all that is known: what Decides gives, the state opened, and the words that the lane reads. b: all lanes work in this epoch; else the
# first lane has begun a new one. Ts, Ix: the tasks that the state speaks of then, and what it knows of the offers.
#
#   Stay.law    PREMISE: no result, and not yet given up: it waits on                                  ./lanes_waits_top.bend
#   Gives.law   PREMISE: no result, and it gave its work up in the last dispatch: now it is free
#   Back.law    PREMISE: there is a result: it works again, or its own work does not count any more
#   after       LEMMA, from them

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_bridge.bend as Br
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_decided.bend as De
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_given.bend as Gv
import ./lanes_left_law.bend as Ll
import ./lanes_left_offers.bend as Lf
import ./lanes_left_read_law.bend as Rl
import ./lanes_left_shared.bend as Sh
import ./lanes_left_state.bend as Lt
import ./lanes_left_way.bend as Lw
import ./lanes_left_ways.bend as Wy
import ./lanes_left_ways_join.bend as Lj
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_reads.bend as Lr
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_done.bend as Wd
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

# What the state speaks of
# ------------------------

def Ix(b: Bool, +j: N.Far) -> Maybe<&2, N.Far>:
  Bool.pick(Maybe<&2, N.Far>, b, Some{j}, None{})

def Ts(b: Bool, +a: S.All) -> Re.Tasks():
  Bool.pick(Re.Tasks(), b, N.All.tasks(a), S.Tasks.rest(N.All.tasks(a)))

# the state between two lanes, opened
def Mode(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  match b:
    case True{}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, n => Hp.Ex(U32, z => Wn.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)))))
    case False{}:
      Hp.Ex(U32, p => Hp.Ex(U32, m => Hp.Ex(U32, z => Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, m, z))))

# the first word of the slice: no wrong jump
def Right(+two: Nat, +l: Nat, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, l, two, v), S.Control.is(v, 0, 0)))

def Pre(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Gc.And(Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Gc.Le(2n+k, 64n), Gc.And(Sv.Twin(cs, bs), Gc.And(N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), Gc.And(La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), Ag.Still(G.Group.slice(Ma.Machine.resume(G.V(G.Turns()))), Gr.U(1n+k), vs, bs)))))),
    Gc.And(O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), Gc.And(Gc.And(Sw.Small(N.Prog.two(g)), Gc.And(Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), Gc.And(Lh.Says(cs, N.Prog.two(g), 1n+k), Rd.State(a, g, cl, cs)))), Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl))))

# ALL THAT IS KNOWN
def Case(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat) -> Data:
  Gc.And(Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), Gc.And(S.Control.is(v, 0, 0), Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)))

# the lane has a task, or none
def Mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +i: Nat, +id: Nat) -> Data:
  Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(S.Offer, o => Hp.Ex(Nc.Beside, r => Hp.Ex(S.Frames(), fr => Hp.Ex(List<&2, S.Entry>, es => Gc.And(N.Task.in(Ts(b, a), Lj.Task(own, k, id, o, r, fr, es)), Gc.And({i == 1n+List.length(&2, S.Entry, es) : Nat}, Gc.And(Lt.Mine(g, own, 1n+k, id, cl, v), Lj.Cpu(cs, 1n+k, N.Prog.two(g))))))))))

def Gone(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +id: Nat) -> Data:
  Gc.And(N.Lane.gone(N.Prog.two(g), v, cs, N.Cells.notes(cl), S.Tasks.owns(N.All.tasks(a)), S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a))), Gc.And(Lt.Nothing(cs, id), {S.Nats.has(S.Tasks.lanes(Ts(b, a)), 1n+k) == False{} : Bool}))

# wc, u0: the cells and the buffers before the pass
def Run(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Ll.Now(q, h, y, wc, u0)

# The premises
# ------------

def Stay.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+v: Mm.Buffers -> @+p: U32 -> @+f: U32 -> @+w: U32 -> @+bw: U32 -> @+xs: Xs() -> @+i: Nat -> @+id: Nat -> @+sa: U32 -> @+lf: Bool -> @+t: U32 -> @+y: U32 ->
    Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id) -> Gc.Alt(Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)) -> {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>} -> Lx.Record(cs, id, Bool.not(c), y, lf, t) -> {(Et.Here(Gr.U(1n+k), w) && lf) == False{} : Bool} -> N.Means(O.T(g, q, s, c, e, wd), a) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs)

def Gives.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+v: Mm.Buffers -> @+p: U32 -> @+f: U32 -> @+w: U32 -> @+bw: U32 -> @+xs: Xs() -> @+i: Nat -> @+id: Nat -> @+sa: U32 -> @+lf: Bool -> @+t: U32 -> @+y: U32 ->
    Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id) -> Gc.Alt(Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)) -> {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>} -> Lx.Record(cs, id, Bool.not(c), y, lf, t) -> {(Et.Here(Gr.U(1n+k), w) && lf) == True{} : Bool} -> N.Means(O.T(g, q, s, c, e, wd), a) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs)

def Back.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+v: Mm.Buffers -> @+p: U32 -> @+f: U32 -> @+w: U32 -> @+bw: U32 -> @+xs: Xs() -> @+i: Nat -> @+id: Nat ->
    Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id) -> Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id) -> Wy.Some.found(k, N.Prog.two(g), i, id, Bool.not(c), cs, v, cl) -> N.Means(O.T(g, q, s, c, e, wd), a) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs)

# The cases
# ---------

def none.of(z: Bool, stay: Stay.law(), gives: Gives.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +sa: U32, +lf: Bool, +t: U32, +y: U32, ca: Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), wh: Gc.Alt(Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)), hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, rc: Lx.Record(cs, id, Bool.not(c), y, lf, t), m: N.Means(O.T(g, q, s, c, e, wd), a), +ez: {(Et.Here(Gr.U(1n+k), w) && lf) == z : Bool}) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match z ez:
    case False{} ez:
      stay(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(v)(p)(f)(w)(bw)(xs)(i)(id)(sa)(lf)(t)(y)(ca)(wh)(hs)(rc)(ez)(m)
    case True{} ez:
      gives(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(v)(p)(f)(w)(bw)(xs)(i)(id)(sa)(lf)(t)(y)(ca)(wh)(hs)(rc)(ez)(m)

def none(stay: Stay.law(), gives: Gives.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ca: Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), wh: Gc.Alt(Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, i, id), Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, id)), h: Wy.None.found(id, Bool.not(c), cs, v), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+sa, Tuple{+lf, Tuple{+t, Tuple{+y, Tuple{+hs, +rc}}}}}:
      none.of((Et.Here(Gr.U(1n+k), w) && lf), stay, gives, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, sa, lf, t, y, ca, wh, hs, rc, m, {==})

def mine(stay: Stay.law(), gives: Gives.law(), back: Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, +ca: Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id), h: Lj.Mine(g, c, e, k, Ts(b, a), cl, cs, vs, bs, v, p, f, w, bw, xs, i, id, tn), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+x1, Tuple{+x2, Tuple{Tuple{+x3, +x4}, Inl{+no}}}}}}}}}:
      none(stay, gives, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ca, Inl{(own, (o, (r, (fr, (es, (x1, (x2, (x3, x4))))))))}, no, m)
    case Tuple{+own, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+x1, Tuple{+x2, Tuple{Tuple{+x3, +x4}, Inr{+so}}}}}}}}}:
      back(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(tn)(v)(p)(f)(w)(bw)(xs)(i)(id)(ca)((own, (o, (r, (fr, (es, (x1, (x2, (x3, x4)))))))))(so)(m)

def view(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, h: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> S.View.of(cs, 1n+k, N.Prog.two(g), v):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+vw, _}}}}}:
      vw

def right(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +v: Mm.Buffers, +p: U32, +f: U32, +w: U32, +bw: U32, +xs: Xs(), +i: Nat, +id: Nat, h: Right(N.Prog.two(g), 1n+k, cs), +ba: Lj.Base(g, c, e, k, cl, cs, tn, vs, bs, v, p, f, w, bw, xs, i, id)) -> S.Control.is(v, 0, 0):
  match h:
    case Tuple{+x, Tuple{+vx, +s0}}:
      Wd.ctl(N.Prog.two(g), 1n+k, 0n, 0, cs, x, v, {==}, vx, view(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ba), s0)

def split(stay: Stay.law(), gives: Gives.law(), back: Back.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +pr: Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), +ri: Right(N.Prog.two(g), 1n+k, cs), h: Lj.Got(Ix(b, j), g, q, s, c, e, wd, k, a, Ts(b, a), cl, cs, tn, vs, bs), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Run(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), vs, bs, Some{cl}, cs):
  match h:
    case Tuple{+v, Tuple{+p, Tuple{+f, Tuple{+w, Tuple{+bw, Tuple{+xs, Tuple{+i, Tuple{+id, Tuple{+ba, Inl{+x}}}}}}}}}}:
      mine(stay, gives, back, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, (pr, (right(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ri, ba), ba)), x, m)
    case Tuple{+v, Tuple{+p, Tuple{+f, Tuple{+w, Tuple{+bw, Tuple{+xs, Tuple{+i, Tuple{+id, Tuple{+ba, Inr{Tuple{+x1, Tuple{Tuple{+x2, +x3}, +no}}}}}}}}}}}}:
      none(stay, gives, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, (pr, (right(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, v, p, f, w, bw, xs, i, id, ri, ba), ba)), Inr{(x1, (x2, x3))}, no, m)

# What the state gives
# --------------------

def state(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +a: S.All, +us: Re.Tasks(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +z: U32, +wh: M.Whole(cs, 1), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, m, z)) -> Rd.State(a, g, cl, cs):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{+re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+rq, +no}, _}, _}}}}:
      ((no, (re, wh)), rq)

def status(+two: Nat, +k: Nat, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Re.Tasks(), +said: Re.Nats(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +z: U32, h: Lr.One(k, t, g, e, o, ts, said, cl, cs, p, m, z)) -> Right(N.Prog.two(g), 1n+k, cs):
  match h:
    case Tuple{+v, Tuple{Tuple{+vw, Tuple{+st, _}}, _}}:
      (v, (vw, st))

def one(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +k: Nat, +a: S.All, +us: Re.Tasks(), +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +z: U32, +l64: Gc.Le(2n+k, 64n), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, wd}, o, a, us, cl, cs, p, m, z)) -> Right(N.Prog.two(g), 1n+k, cs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +la}}}}}:
      status(N.Prog.two(g), k, N.Turn{g, q, s, r, e, wd}, g, e, o, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, z, Lr.lane.at(63n, k, N.Turn{g, q, s, r, e, wd}, g, e, o, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, z, la, l64))

# X2: the laws that it takes from the other tracks
# ================================================
#
# UNFINISHED: statements only, each with its owner. With them lanes_x2.bend has its two laws, a dispatch and the host.
#   Module.law      lanesslice    what the host starts for the module of many lanes
#   Works.law       simrow        X1 of lanes_main.bend, and what the next dispatch and the host need: what the first lane asks for (codec), that the rank falls (simrole), one more epoch (stop), the sizes
#   Works.host.law  codec         the host after such a dispatch
#   Right.law       lanesmajor    M.Right at the start of each turn of a session. The other laws have the premise Legal and take it from there
#   Boots.law       lanesorder    Turn.law of lanes_boots.bend, and what the next dispatch and the host need when the first call came in it
#   Done.law        lanesorder    after the last call the state is Boots, with the number of steps as a function
#   Boots.host.law  lanesorder    Host.law of lanes_boots.bend, and that the buffers keep their sizes and the module

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_bound.bend as Bo

# The program
# -----------

# s is the start of a turn of a session of the program. This can be used as often as one wants
def Legal(+z: X.Fixed, +s: Fl.Step) -> Data:
  Gc.And(X.Fixed.fine(z), Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), us => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j =>
    Gc.And(F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j), {s == X.Start(k, j) : Fl.Step}))))))))

# LAW, lanesmajor: spirv.right of lanes_right_turn.bend, for the blocks of z. It is proven alone, so it can be used for each lane and each pass
def Right.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> Legal(z, s) -> M.Right(X.Turn.of(z, s, r, e, w))

# LAW, lanesmajor: the program stays in the limit that the state says
def Bound.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> Legal(z, s) -> Bo.Bound(X.Fixed.g(z), X.Fixed.x(z), s)

# LAW, codec: with a free driver, which has the memory of the law, an input that starts a turn has fewer than 2^32 bytes. A response that no turn reads may have more: the law asks for no memory for it
def Fit.law() -> Type:
  @+z: X.Fixed -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> X.Fixed.fine(z) -> F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j) ->
    Gc.Alt({X.Run.free(X.Fixed.run(z)) == False{} : Bool}, {Sv.Spirv.input.fits(List.length(&2, Word(8n), j)) == True{} : Bool})

# A dispatch of many lanes
# ------------------------

# the buffers of the module of many lanes, in the whole run
def Kept(+z: X.Fixed, +u: Mm.Buffers) -> Data:
  Gc.And(X.Sized(z, u), S.Control.is(u, 1, 1))

# the lanes that the host starts, for the round of ts
def Started(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +bs: Mm.Buffers) -> Type:
  +b1 = {On.Fresh(bs, Sv.Spirv.turn(ts)) : Mm.Buffers}
  Sigma<M.Disp, d => Sigma<Od.Lanes(), ls => Sigma<Ln.Code, c => Sigma<Nat, r =>
    Gc.And({Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs) == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{ls, Mm.Buffers.settle(b1)}, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}, Lo.Le(Nat.mul(M.Disp.n(d), r), X.Fixed.b(z))) &
      M.Starts(d, ls, c, r, Mm.Buffers.settle(b1)) & M.Fits(d, X.Fixed.two(z), M.Wide(M.Disp.n(d)), Mm.Buffers.settle(b1))>>>>

def Module.law() -> Type:
  @+z: X.Fixed -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+bs: Mm.Buffers -> X.Fixed.fine(z) -> S.Control.is(Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts))), 1, 1) ->
    X.Sized(z, Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))) -> Started(z, order, ts, gs, xs, qs, bs)

# the turn is at its last call, with the value v, and no other lane has work. The program is loaded, and the question for the host is one of those that a dispatch leaves
def Over(+t: N.Turn, +u: Mm.Buffers) -> Type:
  Sigma<Fl.Val, v => N.Means(t, N.Alone(Ss.Call.done{v}, None{})) & Gc.And(N.Works.now(t, N.Alone(Ss.Call.done{v}, None{}), u), Gc.And(N.Loaded(t, u), N.Question.now(u, N.Turn.two(t))))>

# What a dispatch leaves in the buffers u, all without marks. t: the turn with the epoch as it is now. c: the rank before, which is more than c2, the one after it. A program that never ends has none
def Left(+z: X.Fixed, +t: N.Turn, +c: Maybe<&2, Nat>, +u: Mm.Buffers) -> Type:
  Sigma<Maybe<&2, Nat>, c2 => (Over(t, u) | X.Work(False{}, z, t, u, c2) & X.Asked(z, X.Turn.s(t), u)) & Gc.And(X.Fewer(c, c2), Gc.And(X.Sized(z, u), S.Control.is(u, 1, 1)))>

def Epoch.few(+e: U32) -> Data:
  S.Yes(U32.is_lt(U32.inc(e), 4294967294))

# (a call takes few arguments, so the premises are a type of their own)
def Works.after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), m), k, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & Sigma<U32, e2 => Epoch.few(e2) & Left(z, X.Turn.of(z, s, r, e2, w), c, u)>>

def Works.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> Type:
  Legal(z, s) -> X.Lanes.fine(w0) -> X.Work(True{}, z, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), bs, c) -> M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)) -> M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs)) -> M.Starts(d, ls, k, m, Mm.Buffers.settle(bs)) ->
    Gc.And(Kept(z, Mm.Buffers.settle(bs)), Epoch.few(e)) ->
      Works.after(z, s, r, e, w, d, w0, c, bs, ls, k, m, order)

# LAW, X1 as X2 wants it. The premises up to Starts are those of M.X1.law
def Works.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> @+w0: Nat -> @+c: Maybe<&2, Nat> -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+k: Ln.Code -> @+m: Nat -> @+order: List<&2, Nat> -> Works.goes(z, s, r, e, w, d, w0, c, bs, ls, k, m, order)

# The lanes end in u one after the other, and the first one does not say that it has no memory left. But a driver with limits may have none
def Quiet(free: Bool, x: Maybe<&2, Mm.Buffers>) -> Data:
  match x:
    case None{}:
      Unit
    case Some{+u}:
      Gc.Alt({free == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Control.is(u, 0, q), {U32.is_eq(q, 5) == False{} : Bool})))

def Memory.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Type:
  +t0 = {M.Turn.last(X.Turn.of(z, s, r, e, w), w0) : N.Turn}
  Legal(z, s) -> X.Lanes.fine(w0) -> N.Means(t0, a) -> Gc.And(N.Between(t0, a, N.Started(X.Fixed.two(z), bs)), X.Heard(True{}, z, t0, a, bs)) -> M.Fits(d, X.Fixed.two(z), w, bs) -> M.Answered(X.Fixed.two(z), bs) -> Gc.And(Kept(z, bs), Epoch.few(e)) ->
    N.Means(t0, a) & Quiet(X.Run.free(X.Fixed.run(z)), Mp.Runs(M.Disp.n(d), 0n, d, bs))

# LAW, lanesways: with a free driver no dispatch ends for want of memory (status 5). Such a driver says no only to what is more than the most pages (X.Heard). The program stays in its limit (Bound.law), so it is a leap that it says no to, and then the program asks for 16 pages, and they are there
def Memory.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Memory.goes(z, s, r, e, w, d, w0, a, bs)

# The host
# --------

# before the next dispatch
def Before(+z: X.Fixed, +t: N.Turn, +a: S.All, +c: Maybe<&2, Nat>, +w: Mm.Buffers) -> Data:
  Gc.And(N.Between(t, a, N.Started(X.Fixed.two(z), w)), Gc.And(X.Ranked(c, z, t, a, N.Started(X.Fixed.two(z), w)), Gc.And(M.Answered(X.Fixed.two(z), w), Gc.And(X.Sized(z, w), S.Control.is(w, 1, 1)))))

# status 5, and the driver has limits; or the host goes on with the buffers v
def Works.host.after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers) -> Type:
  Gc.Alt(Gc.And({Sv.Spirv.control(bs, 0) == 5 : U32}, {X.Run.free(X.Fixed.run(z)) == False{} : Bool}), Gc.And({Sv.Spirv.control(bs, 0) == 6 : U32}, N.Stuck(X.Fixed.g(z), s))) | N.Means(X.Turn.of(z, s, r, e, w), a) & Sigma<Mm.Buffers, v => Gc.And(X.Given(Sv.Spirv.control(bs, 0), bs, x, X.Fixed.most(z), v), Before(z, X.Turn.of(z, s, r, e, w), a, c, Mm.Buffers.settle(On.Fresh(v, n))))>

def Works.host.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +c: Maybe<&2, Nat>, +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers) -> Type:
  X.Fixed.fine(z) -> Br.Driver.gives(X.Fixed.driver(z), x) -> Gc.And(Epoch.few(e), X.Lanes.fine(w)) -> N.Means(X.Turn.of(z, s, r, e, w), a) -> Gc.And(N.Between(X.Turn.of(z, s, r, e, w), a, Mm.Buffers.settle(bs)), X.Ranked(c, z, X.Turn.of(z, s, r, e, w), a, Mm.Buffers.settle(bs))) -> X.Asked(z, s, Mm.Buffers.settle(bs)) -> Kept(z, Mm.Buffers.settle(bs)) -> Works.host.after(z, s, r, e, w, a, c, x, n, bs)

# LAW, codec, and simrole for the rank: bs is what the lanes left, with or without marks, and the next round has 1 + n turns. With the status 5 or 6 the run ends
def Works.host.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+odd: Bool -> @+e: U32 -> @+w: Nat -> @+a: S.All -> @+c: Maybe<&2, Nat> -> @+x: Maybe<&2, Nat> -> @+n: Nat -> @+bs: Mm.Buffers -> Works.host.goes(z, s, X.Bank(odd), e, w, a, c, x, n, bs)

# after the host's answer h: Host.keeps of lanes_boots.bend, and the buffers have all that they have in the whole run
def Boots.keeps(h: Br.Served.to, +z: X.Fixed, +t: N.Turn, +k: Nat) -> Type:
  match h:
    case Br.Served.on{+o, +xs, +bs}:
      Sigma<Nat, j => Lo.Le(j, k) & Br.Boots(True{}, j, X.Fixed.driver(z), o, t, xs, bs) & Kept(z, Mm.Buffers.settle(bs))>
    case Br.Served.end{}:
      Unit
    case Br.Served.bad{}:
      Empty

# for the status q
def Boots.host.after(+q: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers) -> Type:
  Br.Host.fits(q, o, X.Fixed.driver(z), X.Fixed.g(z), s, Br.Host.said(bs)) & Boots.keeps(Br.Host.does(q, bs, o, xs, x, X.Fixed.most(z), n), z, X.Turn.of(z, s, r, e, w), k)

def Boots.host.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +x: Maybe<&2, Nat>, +n: Nat, +bs: Mm.Buffers) -> Type:
  X.Fixed.fine(z) -> Br.Driver.gives(X.Fixed.driver(z), x) -> Br.Boots(False{}, k, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, Mm.Buffers.settle(bs)) -> Kept(z, Mm.Buffers.settle(bs)) -> Boots.host.after(Br.Status(bs), z, s, r, e, w, k, o, xs, x, n, bs)

# LAW, lanesorder: Host.law of lanes_boots.bend, with Kept
def Boots.host.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+k: Nat -> @+o: Br.Says -> @+xs: X.Bs() -> @+x: Maybe<&2, Nat> -> @+n: Nat -> @+bs: Mm.Buffers -> Boots.host.goes(z, s, r, e, w, k, o, xs, x, n, bs)

# as Legal, and the host still has the responses xs behind this turn. So a free driver has the memory for the next input
def Turn.at(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs()) -> Data:
  Gc.And(X.Fixed.fine(z), Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j =>
    Gc.And(F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), xs, asked, k, j), {s == X.Start(k, j) : Fl.Step})))))))

# what the last dispatch of the turn leaves, as Left says it
def Last(+z: X.Fixed, +t: N.Turn, +v: Fl.Val, +bs: Mm.Buffers) -> Data:
  Gc.And(N.Works.now(t, N.Alone(Ss.Call.done{v}, None{}), bs), Gc.And(N.Loaded(t, bs), Gc.And(N.Question.now(bs, X.Fixed.two(z)), Kept(z, bs))))

def Done.goes(+z: X.Fixed, +s: Fl.Step, +v: Fl.Val, +xs: X.Bs(), +r: U32, +e: U32, +w: Nat, +bs: Mm.Buffers) -> Type:
  Turn.at(z, s, xs) -> N.Means(X.Turn.of(z, s, r, e, w), N.Alone(Ss.Call.done{v}, None{})) -> Last(z, X.Turn.of(z, s, r, e, w), v, Mm.Buffers.settle(bs)) ->
    Br.Boots(False{}, X.Done.steps(X.Fixed.size(z), s, v, xs), X.Fixed.driver(z), Br.Says.gives{Fs.Val.turn(v)}, X.Turn.of(z, Br.Start.next(Fs.Val.turn(v), xs, s), r, e, w), xs, bs)

# LAW, lanesorder: after the last call the state is Boots, with the number of steps X.Done.steps
def Done.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+v: Fl.Val -> @+xs: X.Bs() -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+bs: Mm.Buffers -> Done.goes(z, s, v, xs, r, e, w, bs)

# Between two turns
# -----------------

# q: the turn at s ends in so many steps of Flow, when that is known
def Ends(q: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step) -> Data:
  match q:
    case Some{+b}:
      Hp.Ex(Fl.Val, v => {Fl.State.run(b, X.Fixed.blocks(z), s) == Fl.Step.done{v} : Fl.Step})
    case None{}:
      Unit

# the rank before the first call of this turn: one more than at the call
def Start(q: Maybe<&2, Nat>, +z: X.Fixed) -> Maybe<&2, Nat>:
  match q:
    case Some{+b}:
      Some{1n+X.Cap(X.Fixed.size(z), b)}
    case None{}:
      None{}

# the first call of the turn at s came in the dispatch, and the first lane went on: now all lanes work, or the turn is even over
def Begun(+z: X.Fixed, +s: Fl.Step, +r: U32, +w: Nat, +u: Mm.Buffers) -> Type:
  @+q: Maybe<&2, Nat> -> Ends(q, z, s) -> Sigma<U32, e => Epoch.few(e) & Left(z, X.Turn.of(z, s, r, e, w), Start(q, z), u)>

# it did not come yet, and fewer steps are left, or it came
def Booted(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  Gc.And(Lo.Le(1n, k), Gc.And(X.Sized(z, u), S.Control.is(u, 1, 1))) & (Sigma<Nat, j => Lo.Le(1n+j, k) & Br.Boots(False{}, j, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, u)> | {o == Br.Says.has{} : Br.Says} & Begun(z, s, r, w, u))

def Boots.after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => Od.Done(Nat.mul(M.Disp.n(d), m), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & Booted(z, s, r, e, w, k, o, xs, u)>

def Boots.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>) -> Type:
  Legal(z, s) -> X.Lanes.fine(w0) -> Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs) -> M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)) -> M.Starts(d, ls, c, m, Mm.Buffers.settle(bs)) ->
    Gc.And(Kept(z, Mm.Buffers.settle(bs)), Epoch.few(e)) ->
      Boots.after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order)

# LAW, lanesorder: a dispatch between two turns
def Boots.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> @+w0: Nat -> @+k: Nat -> @+o: Br.Says -> @+xs: X.Bs() -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+m: Nat -> @+order: List<&2, Nat> -> Boots.goes(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order)

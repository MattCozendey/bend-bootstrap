# The lane comes to a call in a dispatch of many lanes: the proof of Call.law
# ===========================================================================
#
# Call.law of ./lanes_boots_mids.bend. The turns of the first lane stopped at a call, or behind one, with passes left (./lanes_boots_loop.bend). Then the lane works like any other lane that has a task: what it knows is ./lanes_call_knows.bend,
# its save and the state behind it is ./lanes_call_lands.bend, its turns are those of ./lanes_call_works.bend, they end (./lanes_call_ends.bend), and the end of the step is ./lanes_end_law.bend.
#
# Two premises, which other files prove: Behind.law, and the laws of a turn of a lane (Turn.laws of ./lanes_lane.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/block.bend as Lb
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/host/model.bend as Mo
import ../../Machine/proofs/passes_start.bend as Ps
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/banks_text.bend as Bn
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/touched.bend as Tc
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/code_kept.bend as Ckd
import ../../Machine/proofs/width_text.bend as Wt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_went.bend as We
import ./lanes_open_now.bend as On
import ./lanes_lane_proof.bend as Lp
import ./lanes_live.bend as V
import ./lanes_bound.bend as Bo
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc
import ./lanes_idle_after.bend as Af
import ./lanes_idle_law.bend as Iw
import ./lanes_idle_ready.bend as Rd
import ../../Machine/proofs/lets.bend as Ls
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_close.bend as Cl
import ./lanes_boots_first.bend as Bf
import ./lanes_boots_host.bend as Bh
import ./lanes_boots_halt.bend as Hl
import ./lanes_boots_loop.bend as Bl
import ./lanes_boots_mid.bend as Md
import ./lanes_boots_mids.bend as Mi
import ./lanes_boots_near.bend as Ne
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_run.bend as Br
import ./lanes_boots_seen.bend as Sn
import ./lanes_boots_start.bend as Bs
import ./lanes_end_law.bend as En
import ./lanes_far_plain.bend as Fp
import ./lanes_first_turn.bend as Ft
import ./lanes_make_numbers.bend as Mn
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Sa
import ./lanes_next_call.bend as Nx
import ./lanes_solo_call.bend as Ca
import ./lanes_unasked.bend as Qu
import ./lanes_call_kept.bend as Kp
import ./lanes_call_goes.bend as Cg
import ./lanes_call_save.bend as Cs
import ./lanes_call_lands.bend as Ld
import ./lanes_call_knows.bend as Kn
import ./lanes_call_works.bend as Cw
import ./lanes_call_ends.bend as Ce
import ./lanes_call_quiet.bend as Cq
import ./lanes_boots_opened.bend as Ot
import ./lanes_near_law.bend as Nl
import ./lanes_last_may.bend as Lm
import ./lanes_boots_laps.bend as Lps
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as Tg
import ../../Machine/proofs/lane_union.bend as Lun
import ./lanes_boots_turn.bend as Tu

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# LAW, a premise. The steps since a call: the lane stands in the block of the call, or the turn is over there
def Behind.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+z: S.Cpu -> @+v: Mm.Buffers -> (V.Never(N.Prog.blocks(g), s) & Bo.Bound(g, fx, s)) -> Ca.Home(g, fx, v) -> Ac.Fits(N.Prog.two(g)) -> B.Came(False{}, g, fx, s, z, v) -> Gc.Alt(Ca.Stands(g, fx, s, z, v), Ca.Over(g, fx, s, z, v))

# The buffers at the call
# -----------------------

def same.at(+two: Nat, +cs: Mm.Buffers, +ds: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +vu: S.View.of(cs, 0n, two, u), +vw: S.View.of(ds, 0n, two, w), +hs: B.Host.stay(u, w), h: Bl.Space(cs, ds)) -> Mi.Same(cs, ds):
  match h:
    case Tuple{+z, +c}:
      ((Mi.buffer.size(cs, ds, 0, z), (Mi.buffer.size(cs, ds, 1, z), (Mi.buffer.size(cs, ds, 2, z), c))),
        Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 2), Me.Read(u, 0, 2), Me.Read(ds, 0, 2), Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 2), Me.Read(cs, 0, 2), Ft.inside(u, cs, Sl.Slice.size(two), 2n, {==}, vu)),
          Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 2), Me.Read(w, 0, 2), Me.Read(ds, 0, 2), Bh.both.at(2n, 1n, u, 0, 1n, w, {==}, hs), Ft.inside(w, ds, Sl.Slice.size(two), 2n, {==}, vw))))

# What the lane knows
# -------------------

def seen.on(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, rt: B.Regs.there(w), h: Sn.Seeing(B.Says.has{}, two, zs, w, ds)) -> Sn.Seen(two, zs, w, ds):
  match rt h:
    case Tuple{+a, Tuple{+ha, +n}} Inl{+z}:
      K.ft(Sn.Seen(two, zs, w, ds), Equal.sym(Bool, False{}, True{}, Sn.no.regs(w, a, ha, n, z)))
    case Tuple{_, _} Inr{+x}:
      x

def seen(+o: B.Says, +two: Nat, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +eo: {o == B.Says.has{} : B.Says}, +rt: B.Regs.there(w), +h: Sn.Seeing(o, two, zs, w, ds)) -> Sn.Seen(two, zs, w, ds):
  seen.on(two, zs, w, ds, rt, (%eo : Sn.Seeing(_, two, zs, w, ds); h))

# two values of one link
def one(+ds: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, +a: S.Link.is(ds, two, i, x), +b: S.Link.is(ds, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(ds, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(ds, two, i), Some{x}, a), b))

def class(+two: Nat, +e: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +c: U32, +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), +lc: S.Link.is(ds, two, G.At.class(), c), rq: B.Root.quiet(two, e, bs)) -> Mn.Class(c):
  match rq:
    case Tuple{_, Tuple{_, Tuple{Tuple{+c0, Tuple{+l0, +lt}}, _}}}:
      %one(ds, two, G.At.class(), c0, c, Hl.carry(two, bs, ds, 100n, c0, {==}, ca, l0), lc) : Mn.Class(_)
      Mn.class(c0, lt)

def few(+two: Nat, +e: U32, +bs: Mm.Buffers, +le: S.Link.is(bs, two, G.At.epoch(), e), h: M.Few(two, bs)) -> S.Yes(U32.is_lt(U32.inc(e), 4294967294)):
  match h:
    case Tuple{+e1, Tuple{+l1, +f}}:
      %one(bs, two, G.At.epoch(), e1, e, l1, le) : S.Yes(U32.is_lt(U32.inc(_), 4294967294))
      f

def still(+two: Nat, +e: U32, +bs: Mm.Buffers, rq: B.Root.quiet(two, e, bs)) -> Gc.And(S.Link.is(bs, two, G.At.epoch(), e), Gc.And(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, G.At.echo(), 0))):
  match rq:
    case Tuple{_, Tuple{Tuple{Tuple{+lp, +lc}, Tuple{_, Tuple{+le, _}}}, _}}:
      (le, (lp, lc))

def fixed(+two: Nat, +n: Nat, +k: Nat, +b: Bool, +tn: U32, +md: U32, +i: U32, +ws: Vs(), +ys: Vs(), +vs: Vs(), +y: S.Cpu, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +bas: Sc.Based(Bl.All(ws, ys), Gr.U(0n)), +kn: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +lv: Bf.Lane.vars(vs, n, b, tn), +f: B.Full(ws, Ma.Vars.count()), +hi: S.Vars.has(ws, Ma.Two(), Gr.U(two)), +hj: S.Vars.has(ws, Ma.Run(), 1), +id: B.Idle(two, md, ys)) ->
  Ls.Has.all(Kn.Turn(two, Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn), Bl.All(ws, ys)):
  match kn lv id:
    case Tuple{_, Tuple{+k1, Tuple{+k2, _}}} Tuple{_, Tuple{+hb, +ht}} Tuple{Tuple{_, Tuple{_, Tuple{+r, _}}}, _}:
      +zs = Bl.All(ws, ys)
      (bas, (Gt.at.app(ws, ys, Ma.Two(), 0, Gr.U(two), hi), (Bl.own(ws, ys, G.Rel(), Gr.U(Sl.Slice.links(two)), f, r, {==}), (Mi.by.kept(vs, zs, G.Turns(), tn, k1, ht), ((%Mi.bit.other(b) : S.Vars.has(Bl.All(ws, ys), G.Bank(), _); Mi.by.kept(vs, zs, G.Bank(), Me.Bit(b), k2, hb)),
        (Mi.width.at(vs, zs, n, k, b, tn, ew, kn, lv), (Gt.at.app(ws, ys, Ma.Run(), 0, 1, hj), Unit{})))))))

# what it reads in its slice and in the code
def words(+two: Nat, +b: Bool, +e: U32, +tn: U32, +md: U32, +cl: U32, +bs: Mm.Buffers, +ds: Mm.Buffers, +sa: Mi.Same(bs, ds), +ca: Hl.Carried(Hl.Asked.links(), two, bs, ds), +par: S.Link.is(bs, two, G.At.parity(), Me.Bit(b)), +h2: S.Control.is(bs, 2, tn), +hm: S.Link.is(ds, two, G.At.mode(), md), +hc: S.Link.is(ds, two, G.At.class(), cl), mem: K.P2(M.Whole(ds, 1), K.P2(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>})), rq: Gc.And(S.Link.is(bs, two, G.At.epoch(), e), Gc.And(S.Link.is(bs, two, G.At.park(), 0), S.Link.is(bs, two, G.At.echo(), 0)))) ->
  Kn.Words(ds, two, tn, N.Other(Me.Bit(Bool.not(b))), md, cl):
  match sa mem rq:
    case Tuple{_, +e2} Tuple{_, Tuple{_, +code}} Tuple{_, Tuple{+lp, +lc}}:
      ((code, (%e2 : {_ == Some{tn} : Maybe<&2, U32>}; h2)), ((%Mi.bit.other(b) : S.Link.is(ds, two, G.At.parity(), _); Hl.carry(two, bs, ds, 48n, Me.Bit(b), {==}, ca, par)),
        (hm, (Hl.carry(two, bs, ds, 119n, 0, {==}, ca, lp), (hc, Hl.carry(two, bs, ds, 104n, 0, {==}, ca, lc))))))

# The lane works
# --------------

def size.of(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, +b: U32, +n: U32, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(ds, b) : Mb()}, +h: {W.Size(ds, b) == Some{n} : Maybe<&2, U32>}) -> {W.Size(w, b) == Some{n} : Maybe<&2, U32>}:
  %Equal.sym(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(ds, b), e) : {W.Size.of(_) == Some{n} : Maybe<&2, U32>}
  h

def memory(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, v: S.View.of(ds, 0n, two, w), h: M.Whole(ds, 1)) -> B.Memory(w):
  match v h:
    case Tuple{_, Tuple{_, Tuple{+e, _}}} Tuple{+n, Tuple{+s, +p}}:
      (n, (size.of(two, w, ds, 1, n, e, s), p))

def arrays(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, v: S.View.of(ds, 0n, two, w), h: M.Whole(ds, 2)) -> M.Whole(w, 2):
  match v h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}} Tuple{+n, Tuple{+s, +p}}:
      (n, (size.of(two, w, ds, 2, n, e, s), p))

def control(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, v: S.View.of(ds, 0n, two, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}:
  (_, (s, _)) = v
  s

def fits.arrays(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +wd: Nat, +ds: Mm.Buffers, +h: M.Fits(M.Disp{n, size, kk}, two, wd, ds)) -> M.Whole(ds, 2):
  K.p2.fst(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, K.p2.snd(M.Whole(ds, 1), K.P2(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), Mi.fits.memory(n, size, kk, two, wd, ds, h)))

def sized(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +f30: Ac.Fits(two), v: S.View.of(ds, 0n, two, w)) -> So.Sized(two, w):
  match v:
    case Tuple{_, Tuple{+s, _}}:
      (Nu.fits.le(Nm.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), f30), s)

def status(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w), +h: S.Control.is(w, 0, 0)) -> S.Control.is(ds, 0, 0):
  %Ft.inside(w, ds, Sl.Slice.size(two), 0n, K.lt.le.lt(0n, 128n, Sl.Slice.size(two), {==}, {==}), vw) : {_ == Some{0} : Maybe<&2, U32>}
  h

def second(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, v: S.View.of(ds, 0n, two, w)) -> {Mm.Buffers.at(w, 2) == Mm.Buffers.at(ds, 2) : Mb()}:
  match v:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}:
      e

def far.link(+two: Nat, +w: Mm.Buffers, +ds: Mm.Buffers, +vw: S.View.of(ds, 0n, two, w), h: Hp.Ex(U32, x => S.Link.is(w, two, Gr.U(63n), x))) -> Hp.Ex(U32, x => S.Link.is(ds, two, 63, x)):
  match h:
    case Tuple{+x, +l}:
      (x, Hl.of.view(two, w, ds, 63n, x, {==}, vw, l))

def rights(a: Nat, b: Nat, +t: N.Turn, le: Gc.Le(a, b), h: M.Rights(b, t)) -> L.Rights(a, t):
  match a b h:
    case 0n _ _:
      Unit{}
    case 1n+p 0n _:
      K.ff(L.Rights(1n+p, t), le)
    case 1n+p 1n+q Tuple{x, more}:
      (x, rights(p, q, t, le, more))

def never(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, h: V.Right(N.Prog.blocks(g), s) & Bo.Bound(g, fx, s) & V.Knows(N.Prog.blocks(g), s)) -> V.Never(N.Prog.blocks(g), s) & Bo.Bound(g, fx, s):
  ((n, _), (b, _)) = h
  (n, b)

def room(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +wd: Nat, +ds: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, wd, ds)) -> Gc.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+r, _}}}}:
      r

# The end
# -------

def closed(y: Me.St, +r: Me.St, c: {L.Run(L.End(), 0, y) == Some{r} : Mst()}) -> {Me.St.then(Some{y}, as => bs => Me.Code.run(Il.Close(), 0, 0, 0, as, bs)) == Some{r} : Mst()}:
  match y:
    case Me.St{_, _}:
      c

def close(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +n: Nat, +zs: Vs(), +ds: Mm.Buffers, +y: Me.St, +r: Me.St, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(n, zs, ds) : Mst()}, +b: {Lp.Loop(n, 0, Me.St{zs, ds}) == Some{y} : Mst()}, +c: {L.Run(L.End(), 0, y) == Some{r} : Mst()}) -> {Bs.Finish(p, vs, cs) == Some{r} : Mst()}:
  %Equal.sym(Mst(), Bp.Loop(p, vs, cs), Some{y}, Equal.trans(Mst(), Bp.Loop(p, vs, cs), Bp.Loop(n, zs, ds), Some{y}, a, b)) : {Me.St.then(_, as => bs => Me.Code.run(Il.Close(), 0, 0, 0, as, bs)) == Some{r} : Mst()}
  closed(y, r, c)

def comes.of(+g: N.Prog, +s: Fl.Step, +c: Ss.Call, h: Ca.Called(g, s, c)) -> Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}):
  match h:
    case Tuple{+a, _}:
      a

def called(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +zs: Vs(), +ds: Mm.Buffers, +y: Me.St, +r: Me.St, +th: Hp.Ex(Nat, t => Tn.Big(t)), +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers,
  +cal: Ca.Called(g, s, c), +eo: {o == B.Says.has{} : B.Says}, +nn: {N.Started(N.Prog.two(g), us) == us : Mm.Buffers}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +h1: {Lp.Loop(m, 0, Me.St{zs, ds}) == Some{y} : Mst()}, +h2: {L.Run(L.End(), 0, y) == Some{r} : Mst()}, h: L.After(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us), C.St.bs(r))) ->
  Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match r h:
    case Me.St{+xv, +us2} Tuple{+a2, Tuple{+i, Tuple{me, Tuple{+wi, Tuple{+ft, Tuple{_, Tuple{+ne, +mo}}}}}}}:
      (xv, (us2, (close(p, vs, cs, m, zs, ds, y, Me.St{xv, us2}, a, h1, h2), (eo, ((c, (j, (la, (us, (a2, (i, (me, (comes.of(g, s, c, cal), (wi, (ne, (%nn : We.Moved(True{}, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, We.Seen(N.Prog.two(g), N.Alone(c, None{}), _), We.Left(Mc.Calls(th), N.Far.on{j, la}), _, We.Seen(N.Prog.two(g), a2, us2), We.Left(Mc.Calls(th), i), us2); mo))))))))))), ft)))))

# What is known where the lane is at the call
# -------------------------------------------

def pow.low(k: Nat, h: Gc.Le(k, 6n)) -> Gc.Le(Bn.Pow(k), N.Lanes.most()):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n++p:
      K.ff(Gc.Le(Bn.Pow(7n+p), N.Lanes.most()), h)

def width.low(+w: Nat, h: Sigma<&2, &2, Nat, k => K.P2(Gc.Le(k, 6n), {w == Bn.Pow(k) : Nat})>) -> Gc.Le(w, N.Lanes.most()):
  match h:
    case Tuple{+k, Tuple{+hk, +q}}:
      %Equal.sym(Nat, w, Bn.Pow(k), q) : Gc.Le(_, N.Lanes.most())
      pow.low(k, hk)

# the buffers of the start and of the call
def Kept(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +bs: Mm.Buffers, +w: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  K.P2({Wt.Wide(n) == Bn.Pow(k) : Nat}, K.P2(Ac.Fits(N.Prog.two(g)), K.P2(M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), K.P2(Sw.Small(N.Prog.two(g)), K.P2(S.View.of(ds, 0n, N.Prog.two(g), w), K.P2(Af.Slices.kept(64n, 0n, N.Prog.two(g), bs, ds),
    K.P2(Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds), K.P2(Mi.Same(bs, ds), K.P2(Mi.Before(g, b, e, w0, k, bs), K.P2(B.Code.there(g, fx, bs), K.P2(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), K.P2(S.Link.is(bs, N.Prog.two(g), G.At.parity(), Me.Bit(b)), S.Control.is(bs, 2, tn)))))))))))))

# the lane: its variables, and what it sees
def Lane(+g: N.Prog, +b: Bool, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +y: S.Cpu, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  K.P2(K.P2(Ls.Room(zs), K.P2(Sc.Based(zs, Gr.U(0n)), {List.length(&2, U32, zs) == List.length(&2, U32, M.Vars(M.Disp{n, size, kk})) : Nat})), K.P2(K.P2(S.Vars.cpu(zs, y), K.P2(Ls.Has.all(Kn.Own(md), zs), K.P2(Ls.Has.all(Kn.Turn(N.Prog.two(g), Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn), zs), K.P2(Kn.Late(md, zs), S.Vars.has(zs, Ma.Left(), i))))),
    K.P2(K.P2(S.Control.is(w, 0, 0), K.P2(S.Link.is(w, N.Prog.two(g), G.At.asks(), 0), K.P2(S.Link.is(w, N.Prog.two(g), G.At.short(), sh), {U32.is_eq(sh, 2) == False{} : Bool}))), K.P2(K.P2(B.Calm.mode(md), S.Link.is(w, N.Prog.two(g), G.At.mode(), md)), K.P2(K.P2(N.Counted(w), B.Memory(w)), Sn.Seen(N.Prog.two(g), zs, w, ds))))))

# the call
def Call(+g: N.Prog, +fx: Ss.Fix, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +y: S.Cpu, +e0: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2(S.Placed(y), K.P2(Ca.Space(g, fx, m, x, e0), K.P2(Ca.Places(g, m, x, e0), K.P2(Ca.Walk(g, c, m, x, hs, y, e0), Qu.Rides(N.Prog.two(g), e0, w)))))

# The save
# --------

def quiet(+g: N.Prog, +b: Bool, +k: Nat, +tn: U32, +md: U32, +zs: Vs(), +w: Mm.Buffers, +rm: Ls.Room(zs), +sz: So.Sized(N.Prog.two(g), w), +st: S.Control.is(w, 0, 0), o: Ls.Has.all(Kn.Own(md), zs), t: Ls.Has.all(Kn.Turn(N.Prog.two(g), Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn), zs)) -> So.Quiet(N.Prog.two(g), zs, w, 0):
  match o t:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hf, _}}}}}} Tuple{_, Tuple{_, Tuple{+hr, _}}}:
      ((rm, sz), ((hf, hr), (st, {==})))

def idle(+two: Nat, +md: U32, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, o: Ls.Has.all(Kn.Own(md), zs), sn: Sn.Seen(two, zs, w, ds)) -> Cg.Idle(zs):
  match o sn:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+he, Tuple{+hc, Tuple{+hr, Tuple{_, Tuple{+hj, _}}}}}}}}}}}}} Tuple{Tuple{+hd, _}, _}:
      (he, (hc, (hr, (hj, hd))))

def runs(+two: Nat, +w: Nat, +b: U32, +tn: U32, +zs: Vs(), t: Ls.Has.all(Kn.Turn(two, w, b, tn), zs)) -> Gc.And(S.Vars.has(zs, Ma.Two(), Gr.U(two)), S.Vars.has(zs, Ma.Run(), 1)):
  match t:
    case Tuple{_, Tuple{+h2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+hr, _}}}}}}}:
      (h2, hr)

def stage(+md: U32, +zs: Vs(), o: Ls.Has.all(Kn.Own(md), zs)) -> S.Vars.has(zs, G.Stage(), 0):
  match o:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+h, _}}}}:
      h

# the buffers behind the save
def save.same(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(), +sz: So.Sized(two, w), +vw: S.View.of(ds, 0n, two, w), +uw: S.View.of(us, 0n, two, So.Out(two, zs, w)), +r: {Me.Code.run(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds) == Some{Me.St{ws, us}} : Mst()}) -> Mi.Same(ds, us):
  +z = Tt.sizes(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds, Mz.Sizes(ds), Me.St{ws, us}, r, {==})
  ((Mi.buffer.size(ds, us, 0, z), (Mi.buffer.size(ds, us, 1, z), (Mi.buffer.size(ds, us, 2, z), Ckd.code(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds, 3, Me.St{ws, us}, {==}, r)))),
    Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 2), Me.Read(w, 0, 2), Me.Read(us, 0, 2), Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, 2), Me.Read(ds, 0, 2), Ft.inside(w, ds, Sl.Slice.size(two), 2n, {==}, vw)),
      Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, 2), Me.Read(So.Out(two, zs, w), 0, 2), Me.Read(us, 0, 2), Cg.low(two, zs, w, 2n, sz, {==}, {==}), Ft.inside(So.Out(two, zs, w), us, Sl.Slice.size(two), 2n, {==}, uw))))

def code.same(+bs: Mm.Buffers, +us: Mm.Buffers, h: Mi.Same(bs, us)) -> Lb.Same3(bs, us):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, +e}}}, _}:
      e

def view.shared(+v: Mm.Buffers, +bs: Mm.Buffers, +two: Nat, h: S.View.of(bs, 0n, two, v)) -> Sc.Shared.same(v, bs):
  match h:
    case Tuple{_, Tuple{_, +s}}:
      s

def sees.shared(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: Nx.Sees(two, w, v)) -> Gc.And(Sc.Buffer.same(w, v, 1), Gc.And(Sc.Buffer.same(w, v, 2), Sc.Buffer.same(w, v, 3))):
  match h:
    case Tuple{+s, _}:
      s

def opens(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +y: S.Cpu, +e0: Mm.Buffers, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(),
  +p64: Gc.Le(Bn.Pow(k), N.Lanes.most()), +sz: So.Sized(N.Prog.two(g), w), +uw: S.View.of(us, 0n, N.Prog.two(g), So.Out(N.Prog.two(g), zs, w)), +s2: Af.Slices.kept(64n, 0n, N.Prog.two(g), ds, us), +su: Mi.Same(ds, us), qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds), ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds), qc: Call(g, fx, c, m, x, hs, y, e0, w),
  t: Sigma<&2, &2, Mm.Buffer, d1 => Sigma<&2, &2, Mm.Buffer, d2 => Sigma<&2, &2, Mm.Buffer, d3 => Md.Three(ds, d1, d2, d3)>>>) -> Ld.State(g, fx, s, b, e, k, w0, c, us):
  match qk ql qc t:
    case Tuple{_, Tuple{+f30, Tuple{_, Tuple{+sm, Tuple{+vw, Tuple{+sl, Tuple{+ca, Tuple{+sa, Tuple{+be, Tuple{+co, _}}}}}}}}}} Tuple{_, Tuple{Tuple{+cp, Tuple{+ow, _}}, Tuple{Tuple{+st, Tuple{+as, Tuple{+hsh, +nsh}}}, Tuple{Tuple{+cm, +hm}, Tuple{Tuple{+cn, Tuple{+k1, Tuple{+s1, _}}}, +sn}}}}} Tuple{+pz, Tuple{+sp, Tuple{+pl, Tuple{+wk, +rd}}}} Tuple{+d1, Tuple{+d2, Tuple{+d3, +th}}}:
      +tw = N.Prog.two(g)
      Ld.opened(g, fx, s, b, e, k, w0, c, m, x, hs, y, e0, bs, zs, w, us, md, sh, k1, d1, d2, d3, p64, f30, sm, sz, uw, Bp.kept.then(64n, 0n, tw, bs, ds, us, sl, s2),
        Cs.three.of(ds, us, d1, d2, d3, Cs.shared.of(ds, w, So.Out(tw, zs, w), us, view.shared(w, ds, tw, vw), sees.shared(tw, w, So.Out(tw, zs, w), Sa.sees(tw, zs, w, sz)), view.shared(So.Out(tw, zs, w), us, tw, uw)), th),
        Kp.carried(tw, zs, w, bs, ds, us, sz, vw, uw, ca), idle(tw, md, zs, w, ds, ow, sn), cp, pz, st, as, hsh, nsh, cm, hm, be, co, code.same(bs, us, Mi.same.then(bs, ds, us, sa, su)), cn, s1, sp, pl, wk, rd)

def quiet.of(+g: N.Prog, +b: Bool, +e: U32, +w0: Nat, +k: Nat, +bs: Mm.Buffers, h: Mi.Before(g, b, e, w0, k, bs)) -> B.Root.quiet(N.Prog.two(g), e, bs):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +rq}}}}}}:
      rq

def knows(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +c: Ss.Call, +y: S.Cpu, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +most: Nat, +j: Nat, +la: Bool,
  qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds), ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds)) -> L.Knows(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us), Me.St{zs, ds}):
  match qk ql:
    case Tuple{_, Tuple{_, Tuple{+fd, Tuple{+sm, Tuple{+vw, Tuple{_, Tuple{+ca, Tuple{+sa, Tuple{+be, Tuple{_, Tuple{+few, Tuple{+par, +h2}}}}}}}}}}}} Tuple{Tuple{+rm, Tuple{_, +ln}}, Tuple{Tuple{_, Tuple{+ow, Tuple{+fi, Tuple{+lat, _}}}}, Tuple{Tuple{+st, _}, Tuple{Tuple{_, +hm}, Tuple{_, Tuple{Tuple{_, Tuple{+ha, +hp}}, Tuple{Tuple{Tuple{+cl, Tuple{+lc, +pc}}, +fl}, _}}}}}}}:
      +tw = N.Prog.two(g)
      +rq = {quiet.of(g, b, e, w0, k, bs, be) : B.Root.quiet(N.Prog.two(g), e, bs)}
      +lcd = {Hl.of.view(N.Prog.two(g), w, ds, 100n, cl, {==}, vw, lc) : S.Link.is(ds, N.Prog.two(g), G.At.class(), cl)}
      +ep = {Hl.carry(N.Prog.two(g), bs, ds, 47n, e, {==}, ca, K.p2.fst(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), G.At.echo(), 0)), still(N.Prog.two(g), e, bs, rq))) : S.Link.is(ds, N.Prog.two(g), G.At.epoch(), e)}
      Kn.knows(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, N.Alone(c, None{}), N.Far.on{j, la}, us, zs, w, ds, tn, md, cl, rm, sm, status(tw, w, ds, vw, st), (w, (vw, Ld.back(tw, w, ds, 47n, e, {==}, vw, ep))), few, ln, second(tw, w, ds, vw),
        far.link(tw, w, ds, vw, Cq.some(w, ds, 0n, tw, 63n, {==}, sm, vw)), class(tw, e, bs, ds, cl, ca, lcd, rq), ha, hp, pc, fl, lat, ow, fi,
        words(tw, b, e, tn, md, cl, bs, ds, sa, ca, par, h2, Hl.of.view(tw, w, ds, 49n, md, {==}, vw, hm), lcd, Mi.fits.memory(n, size, kk, tw, Bn.Pow(k), ds, fd), still(tw, e, bs, rq)))

# The walk
# --------

def watches(+two: Nat, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, h: Sn.Seen(two, zs, w, ds)) -> L.Watches(0, Me.St{zs, ds}):
  match h:
    case Tuple{_, Tuple{_, +x}}:
      x

def parks(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +bs: Mm.Buffers, +w: Mm.Buffers, +ds: Mm.Buffers, qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds)) -> S.Link.is(ds, N.Prog.two(g), G.At.park(), 0):
  match qk:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ca, Tuple{_, Tuple{+be, _}}}}}}}}}:
      +tw = N.Prog.two(g)
      Hl.carry(tw, bs, ds, 119n, 0, {==}, ca, K.p2.fst(S.Link.is(bs, tw, G.At.park(), 0), S.Link.is(bs, tw, G.At.echo(), 0), K.p2.snd(S.Link.is(bs, tw, G.At.epoch(), e), Gc.And(S.Link.is(bs, tw, G.At.park(), 0), S.Link.is(bs, tw, G.At.echo(), 0)), still(tw, e, bs, quiet.of(g, b, e, w0, k, bs, be)))))

def works(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +c: Ss.Call, +y: S.Cpu, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(), +most: Nat, +j: Nat, +la: Bool,
  +r: {Me.Code.run(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds) == Some{Me.St{ws, us}} : Mst()}, +fu: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), us), +qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds), +ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds), +cal: Ca.Called(g, s, c),
  +o: L.Open.far(Some{N.Far.on{j, la}}, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, 0n, w0, N.Alone(c, None{}), us)) -> L.Works(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us), Me.St{zs, ds}):
  match ql:
    case Tuple{+q1, Tuple{Tuple{+cp, Tuple{+ow, Tuple{+fi, +q2}}}, Tuple{+q3, Tuple{+q4, Tuple{+q5, +sn}}}}}:
      +tw = N.Prog.two(g)
      Cw.works(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us, zs, ds, ws, stage(md, zs, ow), K.p2.snd(S.Vars.has(zs, Ma.Two(), Gr.U(tw)), S.Vars.has(zs, Ma.Run(), 1), runs(tw, Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn, zs, fi)),
        knows(g, fx, s, b, e, k, n, size, kk, w0, tn, md, i, sh, c, y, bs, zs, w, ds, us, most, j, la, qk, (q1, ((cp, (ow, (fi, q2))), (q3, (q4, (q5, sn)))))), watches(tw, zs, w, ds, sn), parks(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds, qk), r, Cw.means(g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k), c, cal), o, fu)

def ends(+g: N.Prog, +b: Bool, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +y: S.Cpu, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +m: Nat, +le: Gc.Le(1n+Bl.Left(N.Prog.two(g), i), m), +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds)) ->
  Lp.Fine(m, 0, Me.St{zs, ds}) -> S.Yes(Maybe.is_some(&2, Me.St, Lp.Loop(m, 0, Me.St{zs, ds}))):
  match ql:
    case Tuple{_, Tuple{Tuple{_, Tuple{+ow, Tuple{+fi, Tuple{+lat, +hl}}}}, _}}:
      +tw = N.Prog.two(g)
      Ce.ends(m, tw, i, md, zs, ds, Ps.two.fits(tw, size, room(n, size, kk, tw, Bn.Pow(k), ds, fd)), le, K.p2.fst(S.Vars.has(zs, Ma.Two(), Gr.U(tw)), S.Vars.has(zs, Ma.Run(), 1), runs(tw, Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn, zs, fi)), hl, stage(md, zs, ow), lat)

def ends.run(+m: Nat, +zs: Vs(), +ds: Mm.Buffers, y: Me.St, +z: Me.St, +h1: {Lp.Loop(m, 0, Me.St{zs, ds}) == Some{y} : Mst()}, +h2: {L.Run(L.End(), 0, y) == Some{z} : Mst()}) -> {Nl.Whole(m, zs, ds) == Some{z} : Mst()}:
  match y h1 h2:
    case Me.St{+ws, +es} +h1 +h2:
      %Equal.sym(Mst(), Bp.Loop(m, zs, ds), Some{Me.St{ws, es}}, h1) : {Me.St.then(_, a => c => Me.Code.run(Lun.End(), 0, 0, 0, a, c)) == Some{z} : Mst()}
      h2

# the end of the dispatch, behind the walk
def finish(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +zs: Vs(), +ds: Mm.Buffers, +y: Me.St, +th: Hp.Ex(Nat, t => Tn.Big(t)), +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers,
  +cal: Ca.Called(g, s, c), +eo: {o == B.Says.has{} : B.Says}, +nn: {N.Started(N.Prog.two(g), us) == us : Mm.Buffers}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, near: Nl.Stays(Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k)), m, zs, ds), +h1: {Lp.Loop(m, 0, Me.St{zs, ds}) == Some{y} : Mst()}, r: L.Rests(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us), y)) ->
  Zo.Inside(Ot.Tail(m, zs, ds), Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k))) & Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match r:
    case Tuple{+r1, Tuple{+h2, h}}:
      (near(r1)(ends.run(m, zs, ds, y, r1, h1, h2)), called(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, zs, ds, y, r1, th, c, j, la, us, cal, eo, nn, a, h1, h2, h))

def walked(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +zs: Vs(), +ds: Mm.Buffers, +th: Hp.Ex(Nat, t => Tn.Big(t)), +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, +p1: Gc.Le(1n, Bn.Pow(k)),
  +cal: Ca.Called(g, s, c), +eo: {o == B.Says.has{} : B.Says}, +nn: {N.Started(N.Prog.two(g), us) == us : Mm.Buffers}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, near: Nl.Stays(Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k)), m, zs, ds), x: Sigma<&2, &1, Me.St, y => {Lp.Loop(m, 0, Me.St{zs, ds}) == Some{y} : Mst()} & L.Saved(True{}, Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us), y)>) ->
  Zo.Inside(Ot.Tail(m, zs, ds), Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k))) & Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match x:
    case Tuple{+y, Tuple{+h1, sv}}:
      finish(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, zs, ds, y, th, c, j, la, us, cal, eo, nn, a, near, h1, En.end.law()(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us))(y)(p1)(sv))

# The law
# -------

def rights.enough(+m: Nat, +p: Nat, +kk: Nat, +ek: {1n+p == kk : Nat}, +le: Gc.Le(m, p)) -> Gc.Le(1n+m, 2n+kk):
  %ek : Gc.Le(1n+m, 2n+_)
  K.le.trans(m, p, 2n+p, le, K.le.right(2n, p))

def rights.more(+m: Nat, +p: Nat, +kk: Nat, +ek: {1n+p == kk : Nat}, +le: Gc.Le(m, p)) -> Gc.Le(2n+m, 2n+kk):
  %ek : Gc.Le(2n+m, 2n+_)
  K.le.trans(m, p, 1n+p, le, K.le.right(1n, p))

# What the lane touches from the call on
# -------------------------------------

def size.same(+ds: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +e: {W.Size(ds, b) == W.Size(bs, b) : Maybe<&2, U32>}) -> {Ot.Size(ds, b) == Ot.Size(bs, b) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), W.Size(ds, b), W.Size(bs, b), e)

def zones.same(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +b: Bool, +w: Nat, +ts: Tg.Touches(), a: Mi.Same(bs, ds), h: Zo.Inside(ts, Ot.Zs(two, ds, b, w))) -> Zo.Inside(ts, Ot.Zs(two, bs, b, w)):
  match a:
    case Tuple{Tuple{_, Tuple{+s1, Tuple{+s2, +s3}}}, _}:
      +e3 = {Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), s3) : {W.Size(ds, 3) == W.Size(bs, 3) : Maybe<&2, U32>}}
      %size.same(ds, bs, 1, s1) : Zo.Inside(ts, Lps.Zs(two, Lps.Room{b, Gr.U(w), Ot.Size(bs, 3), Ot.Size(bs, 2), _}))
      %size.same(ds, bs, 2, s2) : Zo.Inside(ts, Lps.Zs(two, Lps.Room{b, Gr.U(w), Ot.Size(bs, 3), _, Ot.Size(ds, 1)}))
      %size.same(ds, bs, 3, e3) : Zo.Inside(ts, Lps.Zs(two, Lps.Room{b, Gr.U(w), _, Ot.Size(ds, 2), Ot.Size(ds, 1)}))
      h

def tail.near(+zs: Zo.Zones(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +ws: Vs(), +ds: Mm.Buffers, +e: {Bp.Loop(p, vs, cs) == Bp.Loop(m, ws, ds) : Mst()}, a: Lps.Near(zs, p, vs, cs, m, ws, ds), h: Zo.Inside(Ot.Tail(m, ws, ds), zs)) -> Zo.Inside(Ot.Tail(p, vs, cs), zs):
  match a:
    case Tuple{+ts, Tuple{i, +f}}:
      %Equal.sym(Mst(), Bp.Loop(p, vs, cs), Bp.Loop(m, ws, ds), e) : Zo.Inside(Tg.Both(Lps.Loop(p, vs, cs), Tg.After(_, a => c => Ot.End(a, c))), zs)
      %Equal.sym(Tg.Touches(), Lps.Loop(p, vs, cs), Tg.Both(ts, Lps.Loop(m, ws, ds)), f) : Zo.Inside(Tg.Both(_, Tg.After(Bp.Loop(m, ws, ds), a => c => Ot.End(a, c))), zs)
      %Equal.sym(Tg.Touches(), Tg.Both(Tg.Both(ts, Lps.Loop(m, ws, ds)), Tg.After(Bp.Loop(m, ws, ds), a => c => Ot.End(a, c))), Tg.Both(ts, Ot.Tail(m, ws, ds)), Lps.three(ts, Lps.Loop(m, ws, ds), Tg.After(Bp.Loop(m, ws, ds), a => c => Ot.End(a, c)))) : Zo.Inside(_, zs)
      Lun.both(ts, Ot.Tail(m, ws, ds), zs, i, h)

def same.kept(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +tn: U32, +bs: Mm.Buffers, +w: Mm.Buffers, +ds: Mm.Buffers, h: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds)) -> Mi.Same(bs, ds):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}:
      a

def near.walked(+th: Hp.Ex(Nat, t => Tn.Big(t)), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +bs: Mm.Buffers, +zs: Vs(), +ds: Mm.Buffers,
  +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +sa: Mi.Same(bs, ds), +ne: Lps.Near(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, m, zs, ds), h: Zo.Inside(Ot.Tail(m, zs, ds), Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k))) & Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs)) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match h:
    case Tuple{+i, c}:
      (tail.near(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, m, zs, ds, a, ne, zones.same(N.Prog.two(g), bs, ds, b, Bn.Pow(k), Ot.Tail(m, zs, ds), sa, i)), c)

def walk.ends(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +bs: Mm.Buffers, +zs: Vs(), +ds: Mm.Buffers, +th: Hp.Ex(Nat, t => Tn.Big(t)), +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, +p1: Gc.Le(1n, Bn.Pow(k)),
  +cal: Ca.Called(g, s, c), +eo: {o == B.Says.has{} : B.Says}, +nn: {N.Started(N.Prog.two(g), us) == us : Mm.Buffers}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +sa: Mi.Same(bs, ds), +ne: Lps.Near(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, m, zs, ds), fine: Lp.Fine(m, 0, Me.St{zs, ds}) -> S.Yes(Maybe.is_some(&2, Me.St, Lp.Loop(m, 0, Me.St{zs, ds}))), h: Nl.Goes(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us), Ot.Zs(N.Prog.two(g), ds, b, Bn.Pow(k)), m, zs, ds)) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Mi.Called(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match h:
    case Tuple{near, out}:
      near.walked(th, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, bs, zs, ds, a, sa, ne, walked(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, zs, ds, th, c, j, la, us, p1, cal, eo, nn, a, near, Lp.ended(m, Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, Mc.Calls(th), c, j, la, us), Me.St{zs, ds}, fine, out)))

def walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +c: Ss.Call, +y: S.Cpu, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +us: Mm.Buffers, +ws: Vs(),
  +p1: Gc.Le(1n, Bn.Pow(k)), +p64: Gc.Le(Bn.Pow(k), N.Lanes.most()), +eo: {o == B.Says.has{} : B.Says}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +le: Gc.Le(1n+Bl.Left(N.Prog.two(g), i), m), +r: {Me.Code.run(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds) == Some{Me.St{ws, us}} : Mst()}, +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds), +su: Mi.Same(ds, us),
  +qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds), +ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds), +cal: Ca.Called(g, s, c), +ne: Lps.Near(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, m, zs, ds), mays: Nl.May.copies(2n+m), last: Nl.Last.may.law(), copies: L.Turn.copies(1n+m), right2: L.Rights(2n+m, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}), right: L.Rights(1n+m, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}), t: Hp.Ex(Nat, t => Tn.Big(t)), st: Ld.State(g, fx, s, b, e, k, w0, c, us)) ->
  Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Mi.Called(t, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match t st:
    case Tuple{+t1, +big} Tuple{+j, Tuple{+la, +op}}:
      +most = Tn.Most(t1)
      walk.ends(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, bs, zs, ds, (t1, big), c, j, la, us, p1, cal, eo, On.none(N.Prog.two(g), us, Cw.asked(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, w0, c, j, la, us, op)), a, same.kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds, qk), ne, ends(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds, m, le, fd, ql),
        Nl.from(m, Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us), b, k, n, size, kk, zs, ds, {==}, {==}, Nl.same.bit(b), {==}, p1, (t1, (big, {==})), p64, fd, copies, mays, last, right, right2, Nl.knows(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us), zs, ds, works(g, fx, s, b, e, k, n, size, kk, w0, tn, md, i, sh, c, y, bs, zs, w, ds, us, ws, most, j, la, r, Mi.fits.after(n, size, kk, N.Prog.two(g), Bn.Pow(k), ds, us, su, fd), qk, ql, cal, op))))

def lands(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +tn: U32, +md: U32, +i: U32, +sh: U32, +y: S.Cpu, +bs: Mm.Buffers, +zs: Vs(), +w: Mm.Buffers, +ds: Mm.Buffers, +ws: Vs(),
  +p1: Gc.Le(1n, Bn.Pow(k)), +p64: Gc.Le(Bn.Pow(k), N.Lanes.most()), +sz: So.Sized(N.Prog.two(g), w), +vw: S.View.of(ds, 0n, N.Prog.two(g), w), +eo: {o == B.Says.has{} : B.Says}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +le: Gc.Le(1n+Bl.Left(N.Prog.two(g), i), m), +fd: M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds),
  +qk: Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds), +ql: Lane(g, b, k, n, size, kk, tn, md, i, sh, y, zs, w, ds), +ne: Lps.Near(Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k)), p, vs, cs, m, zs, ds), mays: Nl.May.copies(2n+m), last: Nl.Last.may.law(), copies: L.Turn.copies(1n+m), right2: L.Rights(2n+m, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}), right: L.Rights(1n+m, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}), st: Ca.Stood(g, fx, s, y, w),
  sv: Bp.Both(N.Prog.two(g), Me.Code.run(G.Group.slice(L.Save.code()), 0, 0, 0, zs, ds), ds, ws, So.Out(N.Prog.two(g), zs, w))) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Mi.Called(Tn.big(), g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match st sv:
    case Tuple{+pz, Tuple{+c, Tuple{+mm, Tuple{+x, Tuple{+hs, Tuple{+e0, Tuple{Tuple{+cal, Tuple{+sp, Tuple{+pl, +wk}}}, +rd}}}}}}} Tuple{+us, Tuple{+r, Tuple{+uw, +s2}}}:
      +su = {save.same(N.Prog.two(g), zs, w, ds, us, ws, sz, vw, uw, r) : Mi.Same(ds, us)}
      walk(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, tn, md, i, sh, c, y, bs, zs, w, ds, us, ws, p1, p64, eo, a, le, r, fd, su, qk, ql, cal, ne, mays, last, copies, right2, right, Tn.big(),
        opens(g, fx, s, b, e, k, n, size, kk, w0, tn, md, i, sh, c, mm, x, hs, y, e0, bs, zs, w, ds, us, ws, p64, sz, uw, s2, su, qk, ql, (pz, (sp, (pl, (wk, rd)))), Mi.three(ds, N.Prog.two(g), Mi.fits.memory(n, size, kk, N.Prog.two(g), Bn.Pow(k), ds, fd))))

def fits30(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +wd: Nat, +ds: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, wd, ds)) -> Ac.Fits(two):
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, +fz}, Tuple{+r, _}}}}:
      +a = Nat.mul(64n, Sl.Slice.size(two))
      Nu.fits.le(Nm.n30(), a, U32.to_nat(size), K.le.trans(a, Nat.add(a, 64n), U32.to_nat(size), K.le.add(a, 64n), r), fz)

def pow.one(+n: Nat, +size: U32, +kk: Nat, +two: Nat, +wd: Nat, +ds: Mm.Buffers, h: M.Fits(M.Disp{n, size, kk}, two, wd, ds)) -> Gc.Le(1n, wd):
  match h:
    case Tuple{_, Tuple{Tuple{+p, _}, _}}:
      p

def few.of(+g: N.Prog, +b: Bool, +e: U32, +w0: Nat, +k: Nat, +bs: Mm.Buffers, +h: Mi.Before(g, b, e, w0, k, bs), fw: M.Few(N.Prog.two(g), bs)) -> S.Yes(U32.is_lt(U32.inc(e), 4294967294)):
  few(N.Prog.two(g), e, bs, K.p2.snd(S.Link.is(bs, N.Prog.two(g), 17, 0), S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), Mi.before.quiet(g, b, e, w0, k, bs, h)), fw)

def short.link(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, l: Bl.Links(two, u, w)) -> Hl.Link.same(two, u, w, 89n):
  match l:
    case Tuple{Tuple{_, +l2}, _}:
      Hl.at.link(46n, two, u, w, 50n, 39n, {==}, l2)

# the lane sees the program of the start
def code.at(+two: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, v: S.View.of(ds, 0n, two, w), h: Mi.Same(bs, ds)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}:
  match v h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}} Tuple{Tuple{_, Tuple{_, Tuple{_, +b}}}, _}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(ds, 3), Mm.Buffers.at(bs, 3), a, b)

# from what the start says (Begun) and where the turns stopped (Came)
def joined(beh: Behind.law(), mays: @+k: Nat -> Nl.May.copies(k), last: Nl.Last.may.law(), copies: @+k: Nat -> L.Turn.copies(k), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +bs: Mm.Buffers, +v: Mm.Buffers, right: Tu.Twice(3n+kk, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}),
  +fw: M.Few(N.Prog.two(g), bs), +co: B.Code.there(g, fx, bs), +p: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +tn: U32, be: Mi.Begun(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, v, vs, u, cs), q: K.P2({1n+p == kk : Nat}, S.Control.is(bs, 2, tn)), h: Bl.Came(Ot.Rm(bs, b, Bn.Pow(k)), g, fx, s, o, p, vs, u, cs)) -> Zo.Inside(Ot.Tail(p, vs, cs), Ot.Zs(N.Prog.two(g), bs, b, Bn.Pow(k))) & Mi.Called(Tn.big(), g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match right be q h:
    case Tuple{Tuple{_, rest2}, Tuple{r0, rest}} Tuple{+lk, Tuple{+sl0, Tuple{+lv, Tuple{Tuple{_, Tuple{+sh, Tuple{+hsu, +nsh}}}, Tuple{+sa0, Tuple{Tuple{+rm, +lg}, Tuple{Tuple{+vb, +vu}, Tuple{+par, Tuple{+bef, +fb}}}}}}}}} Tuple{+ek, +h2}
      Tuple{+ws, Tuple{+ys, Tuple{+y, Tuple{+w, Tuple{+ds, Tuple{+i, Tuple{+md, Tuple{+m, Tuple{Tuple{Tuple{+lo, +ne}, Tuple{Tuple{+le, +lm}, Tuple{Tuple{Tuple{+vw, +sl1}, Tuple{+sp, Tuple{Tuple{+kn, +shp}, Tuple{+hst, +ln}}}}, Tuple{Tuple{Tuple{Tuple{+f, Tuple{+cp, Tuple{+h2s, Tuple{+hr, +hl}}}}, Tuple{+id, Tuple{+cm, Tuple{+hm, _}}}}, Tuple{Tuple{+st, Tuple{+as, _}}, Tuple{Tuple{_, +bas}, _}}}, Tuple{+eo, +sn}}}}}, Tuple{Tuple{s0, Tuple{+cn, +rt}}, more}}}}}}}}}}:
      +tw = N.Prog.two(g)
      +zs = Bl.All(ws, ys)
      +ewl = {Iw.wide.is(N.Prog.two(g), Bn.Pow(k), n, size, kk, bs, fb) : Gc.And({Bn.Pow(k) == Wt.Wide(n) : Nat}, Li.Le(Bn.Pow(k), n))}
      +ek2 = {K.p2.fst({Bn.Pow(k) == Wt.Wide(n) : Nat}, Li.Le(Bn.Pow(k), n), ewl) : {Bn.Pow(k) == Wt.Wide(n) : Nat}}
      +ew = {Equal.sym(Nat, Bn.Pow(k), Wt.Wide(n), ek2) : {Wt.Wide(n) == Bn.Pow(k) : Nat}}
      +sa = {Mi.same.then(bs, cs, ds, sa0, same.at(N.Prog.two(g), cs, ds, u, w, vu, vw, hst, sp)) : Mi.Same(bs, ds)}
      +fd = {Mi.fits.after(n, size, kk, N.Prog.two(g), Bn.Pow(k), bs, ds, sa, fb) : M.Fits(M.Disp{n, size, kk}, N.Prog.two(g), Bn.Pow(k), ds)}
      +f30 = {fits30(n, size, kk, N.Prog.two(g), Bn.Pow(k), ds, fd) : Ac.Fits(N.Prog.two(g))}
      +sm = {Rd.fit.small(ds, N.Prog.two(g), size, Iw.fit.of(N.Prog.two(g), Bn.Pow(k), n, size, kk, ds, f30, fd)) : Sw.Small(N.Prog.two(g))}
      +ca = {Hl.carried(N.Prog.two(g), bs, v, u, w, ds, vb, vw, lk, (hst, ln)) : Hl.Carried(Hl.Asked.links(), N.Prog.two(g), bs, ds)}
      +rz = {Cl.room.shape(Bl.All(ws, ys), vs, shp, rm) : Ls.Room(Bl.All(ws, ys))}
      +sz = {sized(N.Prog.two(g), w, ds, sm, f30, vw) : So.Sized(N.Prog.two(g), w)}
      +mem = {memory(N.Prog.two(g), w, ds, vw, K.p2.fst(M.Whole(ds, 1), K.P2(M.Whole(ds, 2), {Me.Read(ds, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Maybe<&2, U32>}), Mi.fits.memory(n, size, kk, N.Prog.two(g), Bn.Pow(k), ds, fd))) : B.Memory(w)}
      +ow = {Kn.own(N.Prog.two(g), md, ws, ys, f, id) : Ls.Has.all(Kn.Own(md), Bl.All(ws, ys))}
      +fi = {fixed(N.Prog.two(g), n, k, b, tn, md, i, ws, ys, vs, y, ew, bas, kn, lv, f, h2s, hr, id) : Ls.Has.all(Kn.Turn(N.Prog.two(g), Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn), Bl.All(ws, ys))}
      +qk = {(ew, (f30, (fd, (sm, (vw, (Bp.kept.then(64n, 0n, N.Prog.two(g), bs, cs, ds, sl0, sl1), (ca, (sa, (bef, (co, (few.of(g, b, e, w0, k, bs, bef, fw), (par, h2)))))))))))) : Kept(g, fx, s, b, e, k, n, size, kk, w0, tn, bs, w, ds)}
      +ql = {((rz, (bas, Equal.trans(Nat, List.length(&2, U32, Bl.All(ws, ys)), List.length(&2, U32, vs), List.length(&2, U32, M.Vars(M.Disp{n, size, kk})), Br.len.same(Bl.All(ws, ys), vs, shp), lg))), ((Mi.cpu.app(ws, ys, y, cp), (ow, (fi, (Kn.late(N.Prog.two(g), md, ws, ys, f, id), Gt.at.app(ws, ys, Ma.Left(), 0, i, hl))))), ((st, (as, (Hl.link.to(N.Prog.two(g), u, w, 89n, sh, short.link(N.Prog.two(g), u, w, ln), hsu), nsh))), ((cm, hm), ((cn, mem), seen(o, N.Prog.two(g), Bl.All(ws, ys), w, ds, eo, rt, sn)))))) : Lane(g, b, k, n, size, kk, tn, md, i, sh, y, Bl.All(ws, ys), w, ds)}
      lands(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs, m, tn, md, i, sh, y, bs, zs, w, ds, So.Out.vars(tw, zs, w), pow.one(n, size, kk, tw, Bn.Pow(k), ds, fd), width.low(Bn.Pow(k), Iw.power(n, Bn.Pow(k), ek2)), sz, vw, eo, lo, le, fd, qk, ql, ne, mays(2n+m), last, copies(1n+m), rights(2n+m, 2n+kk, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, rights.more(m, p, kk, ek, lm), rest2),
        rights(1n+m, 2n+kk, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, rights.enough(m, p, kk, ek, lm), rest), Ca.stood(g, fx, s, y, w, beh(g)(fx)(s)(y)(w)(never(g, fx, s, r0))((Ca.there(g, fx, bs, w, code.at(N.Prog.two(g), bs, ds, w, vw, sa), co), (control(N.Prog.two(g), w, ds, vw), (mem, arrays(N.Prog.two(g), w, ds, vw, fits.arrays(n, size, kk, N.Prog.two(g), Bn.Pow(k), ds, fd))))))(f30)(((s0, (cn, rt)), more))),
        Cs.saved(tw, zs, w, ds, f30, bas, vw, quiet(g, b, k, tn, md, zs, w, rz, sz, st, ow, fi)))

# LAW
def call.law(beh: Behind.law(), mays: @+k: Nat -> Nl.May.copies(k), copies: @+k: Nat -> L.Turn.copies(k)) -> Mi.Call.law():
  +g => +fx => +s => +b => +e => +k => +n => +size => +kk => +w0 => +k0 => +d => +o => +xs => +bs => +v => right => few => there => +p => +vs => +u => +cs => +tn => be => q => h =>
    joined(beh, mays, Lm.last.may.law(), copies, g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, bs, v, right, few, there, p, vs, u, cs, tn, be, q, h)

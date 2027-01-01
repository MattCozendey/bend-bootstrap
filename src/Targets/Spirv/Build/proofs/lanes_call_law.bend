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
import ./lanes_lane_proof.bend as Lp
import ./lanes_live.bend as V
import ./lanes_most_turns.bend as Tn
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

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# LAW, a premise. The steps since a call: the lane stands in the block of the call
def Behind.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+z: S.Cpu -> @+v: Mm.Buffers -> V.Never(N.Prog.blocks(g), s) -> B.Memory(v) -> Ac.Fits(N.Prog.two(g)) -> B.Came(False{}, g, fx, s, z, v) -> Ca.Stands(g, fx, s, z, v)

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

def fixed(+two: Nat, +n: Nat, +k: Nat, +b: Bool, +tn: U32, +md: U32, +i: U32, +ws: Vs(), +ys: Vs(), +vs: Vs(), +y: S.Cpu, +ew: {Wt.Wide(n) == Bn.Pow(k) : Nat}, +bas: Sc.Based(Bl.All(ws, ys), Gr.U(0n)), +kn: Tc.Kept(Bl.Names(), vs, Bl.All(ws, ys)), +lv: Bf.Lane.vars(vs, n, b, tn), +rn: B.Runs(Bl.All(ws, ys), two, y, i), +f: B.Full(ws, Ma.Vars.count()), +id: B.Idle(two, md, ys)) ->
  Ls.Has.all(Kn.Turn(two, Bn.Pow(k), N.Other(Me.Bit(Bool.not(b))), tn), Bl.All(ws, ys)):
  match kn lv rn id:
    case Tuple{_, Tuple{+k1, Tuple{+k2, _}}} Tuple{_, Tuple{+hb, +ht}} Tuple{_, Tuple{_, Tuple{+h2, Tuple{+hr, _}}}} Tuple{Tuple{_, Tuple{_, Tuple{+r, _}}}, _}:
      +zs = Bl.All(ws, ys)
      (bas, (h2, (Bl.own(ws, ys, G.Rel(), Gr.U(Sl.Slice.links(two)), f, r, {==}), (Mi.by.kept(vs, zs, G.Turns(), tn, k1, ht), ((%Mi.bit.other(b) : S.Vars.has(Bl.All(ws, ys), G.Bank(), _); Mi.by.kept(vs, zs, G.Bank(), Me.Bit(b), k2, hb)),
        (Mi.width.at(vs, zs, n, k, b, tn, ew, kn, lv), (hr, Unit{})))))))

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

def never(+g: N.Prog, +s: Fl.Step, h: V.Right(N.Prog.blocks(g), s)) -> V.Never(N.Prog.blocks(g), s):
  match h:
    case Tuple{n, _}:
      n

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

def called(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +k: Nat, +n: Nat, +size: U32, +kk: Nat, +w0: Nat, +k0: Nat, +d: B.Driver, +o: B.Says, +xs: Mo.Bytes(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +m: Nat, +zs: Vs(), +ds: Mm.Buffers, +y: Me.St, +r: Me.St, +most: Nat, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers,
  +eo: {o == B.Says.has{} : B.Says}, +a: {Bp.Loop(p, vs, cs) == Bp.Loop(m, zs, ds) : Mst()}, +h1: {Lp.Loop(m, 0, Me.St{zs, ds}) == Some{y} : Mst()}, +h2: {L.Run(L.End(), 0, y) == Some{r} : Mst()}, h: L.After(Cw.Here(N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, M.Disp{n, size, kk}, w0, most, c, j, la, us), C.St.bs(r))) ->
  Mi.Called(g, fx, s, b, e, k, n, size, kk, w0, k0, d, o, xs, p, vs, cs):
  match r h:
    case Me.St{+xv, +us2} Tuple{+a2, Tuple{+i, Tuple{me, Tuple{+wi, Tuple{+ft, _}}}}}:
      (xv, (us2, (close(p, vs, cs, m, zs, ds, y, Me.St{xv, us2}, a, h1, h2), (eo, ((a2, (me, Fp.within(Some{i}, N.Turn{g, fx, s, Me.Bit(Bool.not(b)), e, Bn.Pow(k)}, 1n, w0, a2, us2, wi))), ft)))))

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
  K.P2(S.Placed(y), K.P2(Ca.Space(g, fx, m, x), K.P2(Ca.Places(g, m, x, e0), K.P2(Ca.Walk(g, c, m, x, hs, y, e0), Qu.Rides(N.Prog.two(g), e0, w)))))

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

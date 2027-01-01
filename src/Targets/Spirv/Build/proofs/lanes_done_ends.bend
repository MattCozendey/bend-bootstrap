# Ends.law and Goes.law from their parts
# ======================================
#
# The turn of a program ended, or the program is at the last jump of its start. Then the first lane comes to the next call, or the run ends, in so many steps (Ends.law of ./lanes_x2_over.bend, Goes.law of ./lanes_done_boot.bend). LEMMA ends, LEMMA goes: both, from
#   the four laws of the parts (St.Laws of ./lanes_done_stand.bend), Comes.law (./lanes_done_early.bend), Many.law (./lanes_done_solo.bend), and the one here: Starts.law.
# A law is a function and is used once, so the laws of the steps come as copies (Copies).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/low.bend as Lo
import ../../tuning.bend as Tun
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_follow.bend as Fo
import ./lanes_solo.bend as So
import ./lanes_x2.bend as X
import ./lanes_done_parts.bend as Dp
import ./lanes_done_near.bend as Ne
import ./lanes_done_give.bend as Gi
import ./lanes_done_begin.bend as Bg
import ./lanes_done_state.bend as Ds
import ./lanes_done_turn.bend as Du
import ./lanes_done_answer.bend as An
import ./lanes_done_whole.bend as Wh
import ./lanes_done_way.bend as Wa
import ./lanes_done_stand.bend as St
import ./lanes_done_closed.bend as Cl
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/host/mark.bend as Mk
import ./lanes_done_turned.bend as Td
import ./lanes_x2_word.bend as Xw
import ./lanes_done_look.bend as Lk
import ./lanes_done_go.bend as Go
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_solo_goes.bend as Ge
import ./lanes_done_put.bend as Pt
import ./lanes_done_served.bend as Se
import ./lanes_done_input.bend as In
import ./lanes_done_said.bend as Sa
import ./lanes_done_next.bend as Dx
import ./lanes_done_steps.bend as Dn
import ./lane_done_way.bend as Dw
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as I
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_x2_laws.bend as L
import ./lanes_done_grow.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_done_end.bend as En
import ./lanes_done_join.bend as Jn
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ./lanes_boots_host.bend as Bh
import ./lanes_done_step.bend as Sp
import ./lanes_done_keeps.bend as Ke
import ./lanes_done_pass.bend as Pa
import ./lanes_done_page.bend as Pg
import ./lanes_done_behind.bend as Bd
import ./lanes_solo_turn.bend as Ot

import ./lanes_done_early.bend as Ea
import ../../../../Shared/proofs/double.bend as Db
import ./lanes_done_solo.bend as Sm
import ./lanes_done_boot.bend as Bo
import ./lanes_x2_over.bend as Ov
import ./lanes_solo_call.bend as Ca
import ../../Machine/proofs/slice.bend as Sc

def Mu() -> Data:
  Maybe<&2, U32>

# The start
# ---------

# what it gives
def Begins(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +x: S.Cpu, +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(B.Count.zero(cs), So.Roomy(St.Two(z), cs)), Hp.Ex(Fl.Val, r => Gc.And(Ov.Gives(z, s, r), Hp.Ex(Mm.Buffers, e =>
    Gc.And(St.Start(St.Seg.said{r}, z, Ov.Then(s, xs, r), Ov.Said(r), xs, x, e), Gc.And(S.Placed(x), Gc.And(Wh.Whole(e, St.Two(z)), Ds.Inv(St.Two(z), Ds.Base(), False{}, False{}, e, cs))))))))

# LAW, open: the walk of the last call ends at e, and the first part starts there. cs: all buffers, v: what the first lane sees of them
def Starts.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+xs: X.Bs() -> @+x: S.Cpu -> @+v: Mm.Buffers -> @+cs: Mm.Buffers -> L.Turn.at(z, s, xs) -> Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, x, v) -> Ov.Sized(z, v) -> S.View.of(cs, 0n, St.Two(z), v) -> S.Control.is(cs, 5, 0) -> Begins(z, s, xs, x, cs)

# the steps of a dispatch are enough for all turns behind a call, for the answers between them, and for the step that ends the first part
def steps(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +r: Fl.Val) -> Gc.Le(Nat.add(Nat.double(St.Most(St.Seg.said{r}, X.Fixed.x(z))), St.Rest(St.Seg.said{r}, X.Fixed.x(z), xs)), Ov.Steps(z, s, xs, r)):
  +x = X.Fixed.x(z)
  +a = Dn.Said.turns(x, r)
  +b = Nat.add(Dn.Asks.turns(x), Nat.double(Dn.Takes.turns(x, Dn.First(xs))))
  %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Db.double.add(a, b)) : Gc.Le(Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+_)
  %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+Nat.add(Nat.double(a), Nat.double(b)), K.add.succ(Nat.double(a), Nat.double(b))) : Gc.Le(_, 1n+Nat.add(Nat.double(a), Nat.double(b)))
  K.le.refl(1n+Nat.add(Nat.double(a), Nat.double(b)))

# The copies, for each number of steps
def Early.copies() -> Type:
  @+k: Nat -> Ea.Copies(k)

def Way.copies() -> Type:
  @+k: Nat -> Sm.Copies(k)

# Behind the last call
# --------------------

def fine(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (fi, _) = t
  fi

def stand(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +x: S.Cpu, +cs: Mm.Buffers, +r: Fl.Val, h: Hp.Ex(Mm.Buffers, e => Gc.And(St.Start(St.Seg.said{r}, z, Ov.Then(s, xs, r), Ov.Said(r), xs, x, e), Gc.And(S.Placed(x), Gc.And(Wh.Whole(e, St.Two(z)), Ds.Inv(St.Two(z), Ds.Base(), False{}, False{}, e, cs)))))) ->
  St.Stand(St.Seg.said{r}, z, Ov.Then(s, xs, r), Ov.Steps(z, s, xs, r), False{}, Ov.Said(r), xs, x, cs):
  (+e, (+st, (+pl, (+wh, +i)))) = h
  En.begin(St.Seg.said{r}, z, Ov.Then(s, xs, r), Ov.Steps(z, s, xs, r), False{}, Ov.Said(r), xs, x, e, cs, st, pl, wh, i, steps(z, s, xs, r))

def slice(+z: X.Fixed, +s: Fl.Step, +x: S.Cpu, +v: Mm.Buffers, h: Ca.Over(X.Fixed.g(z), X.Fixed.x(z), s, x, v)) -> Sm.Slice(z, v):
  ((_, (a, _)), _) = h
  a

def way.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +x: S.Cpu, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +sl: Sm.Slice(z, v), ws: Way.copies(), h: Begins(z, s, xs, x, v)) -> B.Count.zero(v) & Ov.Ends.to(d => o => s2 => k => So.Way(k, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o, xs, x, v), z, s, xs):
  ((+c, _), (+r, (+to, +b))) = h
  (c, (r, (to, Sm.way(Ov.Steps(z, s, xs, r), St.Seg.said{r}, z, Ov.Then(s, xs, r), False{}, Ov.Said(r), xs, x, v, v, fi, stand(z, s, xs, x, v, r, b), sl, Ke.kept.same(v), ws(Ov.Steps(z, s, xs, r))))))

def early.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +x: S.Cpu, +cs: Mm.Buffers, +fi: X.Fixed.fine(z), +wi: S.Control.is(cs, G.Wait.wide(), 0), es: Early.copies(), h: Begins(z, s, xs, x, cs)) -> So.Early.count(cs) & Ov.Ends.to(d => o => s2 => k => So.Early(k, False{}, d, X.Fixed.g(z), X.Fixed.x(z), s2, False{}, o, xs, x, cs), z, s, xs):
  ((+c, +ro), (+r, (+to, +b))) = h
  (Inr{c}, (r, (to, Ea.early(Ov.Steps(z, s, xs, r), False{}, St.Seg.said{r}, z, Ov.Then(s, xs, r), False{}, Ov.Said(r), xs, x, cs, cs, fi, stand(z, s, xs, x, cs, r, b), (wi, ro), Ke.kept.same(cs), es(Ov.Steps(z, s, xs, r))))))

# LEMMA
def ends(st1: Starts.law(), st2: Starts.law(), ws: Way.copies(), es: Early.copies()) -> Ov.Ends.law():
  +z => +s => +xs => +t =>
    (+x => +v => +ov => +sz => +bl => +f5 => way.of(z, s, xs, x, v, fine(z, s, xs, t), slice(z, s, x, v, ov), ws, st1(z)(s)(xs)(x)(v)(v)(t)(ov)(sz)(Sm.view.self(St.Two(z), v, slice(z, s, x, v, ov)))(f5)),
      +x => +v => +cs => +ov => +sz => +vw => +wi => +f5 => early.of(z, s, xs, x, cs, fine(z, s, xs, t), wi, es, st2(z)(s)(xs)(x)(v)(cs)(t)(ov)(sz)(vw)(f5)))

# At the last jump of the start
# -----------------------------

# the first turn of a session
def first.at(+z: X.Fixed, +fi: X.Fixed.fine(z)) -> L.Turn.at(z, Bo.First(z), X.Run.rs(X.Fixed.run(z))):
  (fi, (0n, (0n, (Nil{}, (None{}, (X.Run.i(X.Fixed.run(z)), (({==}, ({==}, {==})), {==})))))))

def Asks() -> St.Seg:
  St.Seg.asks{None{}}

def Most(+z: X.Fixed) -> Nat:
  Nat.add(Nat.double(St.Most(Asks(), X.Fixed.x(z))), St.Rest(Asks(), X.Fixed.x(z), Bo.Inputs(z)))

# no scan is open there
def whole(+z: X.Fixed, +i: Nat, +d: S.Cpu, +m: Mm.Buffers, h: Dp.Rests(z, None{}, i, d, m)) -> Gc.And(Wh.Whole(m, St.Two(z)), Sm.Slice(z, m)):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, ((_, (sc, (_, (a, _)))), _))))))))))) = h
  (Wh.none(m, St.Two(z), sc), a)

def begun(+z: X.Fixed, +j: Nat, +zc: S.Cpu, +m: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: Gc.Le(Most(z), j), h: Bo.Begun(z, zc, m, v)) -> St.Stand(Asks(), z, Bo.First(z), j, False{}, B.Says.wants{}, Bo.Inputs(z), zc, v):
  (+r, (+pl, +i)) = h
  En.begin(Asks(), z, Bo.First(z), j, False{}, B.Says.wants{}, Bo.Inputs(z), zc, m, v, ({==}, (({==}, first.at(z, fi)), (fi, Inr{Inr{r}}))), pl, K.p2.fst(Wh.Whole(m, St.Two(z)), Sm.Slice(z, m), whole(z, Dp.Enter(), zc, m, r)), i, le)

def alone(+z: X.Fixed, +j: Nat, +zc: S.Cpu, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: Gc.Le(Most(z), j), cs: Ea.Copies(j), h: Bo.Alone(z, zc, v)) -> So.Early(j, True{}, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Bo.First(z), False{}, B.Says.wants{}, Bo.Inputs(z), zc, v):
  (+al, (+m, +b)) = h
  Ea.early(j, True{}, Asks(), z, Bo.First(z), False{}, B.Says.wants{}, Bo.Inputs(z), zc, v, v, fi, begun(z, j, zc, m, v, fi, le, b), al, Ke.kept.same(v), cs)

def slices(+z: X.Fixed, +j: Nat, +zc: S.Cpu, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: Gc.Le(Most(z), j), cs: Sm.Copies(j), +h: Bo.Begun(z, zc, v, v)) -> So.Way(j, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), Bo.First(z), False{}, B.Says.wants{}, Bo.Inputs(z), zc, v):
  (+r, _) = h
  Sm.way(j, Asks(), z, Bo.First(z), False{}, B.Says.wants{}, Bo.Inputs(z), zc, v, v, fi, begun(z, j, zc, v, v, fi, le, h), K.p2.snd(Wh.Whole(v, St.Two(z)), Sm.Slice(z, v), whole(z, Dp.Enter(), zc, v, r)), Ke.kept.same(v), cs)

# LEMMA
def goes(ws: Way.copies(), es: Early.copies()) -> Bo.Goes.law():
  +z => +fi => (Most(z), (+j => +le => +zc => +v => +h => alone(z, j, zc, v, fi, le, es(j), h), +j => +le => +zc => +v => +h => slices(z, j, zc, v, fi, le, ws(j), h)))

# The copies come from the laws, when each is a def of its own
# ------------------------------------------------------------

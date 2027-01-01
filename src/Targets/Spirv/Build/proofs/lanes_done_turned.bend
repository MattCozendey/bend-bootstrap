# A turn of the way, made by the real lane
# ========================================
#
# For Done.law. The way has the turn from m to m2 (Tr.Step of ./lanes_track.bend), and the real lane has the buffers u with the bond to m. LEMMA step: the dispatch makes the same turn on u, and the bond holds behind it.

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Machine/proofs/status_frame.bend as Msf
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_boots.bend as B
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as Ac
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_walk_more.bend as Wm
import ./lanes_walk_reads.bend as Wr
import ./lanes_follow_keeps.bend as Fk
import ./lane_group.bend as Lg
import ./lanes_solo_turn.bend as Ot
import ./lanes_done_touches.bend as Dt
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_bar.bend as Dr
import ./lanes_done_asks.bend as Da
import ./lanes_done_told.bend as Td
import ./lanes_done_turn.bend as Du

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def T0(+vs: B.Vars(), +v: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)

# Which counts the turn may read
# ------------------------------

def true.not(+p: U32, +h: Yes(U32.is_lt(p, p)), A: Data) -> A:
  K.ft(A, Equal.trans(Bool, True{}, U32.is_lt(p, p), False{}, Equal.sym(Bool, U32.is_lt(p, p), True{}, h), Q.lt.not(p, p, h)))

# when the count of the memory is the true one on the way, it is the same in the real lane
def thirty(+m: Mm.Buffers, +u: Mm.Buffers, t: Wy.Count.true(m, 34, 1), +s: B.Same.size(m, u, 1), h: Ne.Memory.said(m, u)) -> Ne.Eqs(m, u, 34):
  match t h:
    case _ Inl{e}:
      e
    case Tuple{+x, Tuple{+ex, Tuple{+lx, +sx}}} Inr{Inl{Tuple{+y, Tuple{+ey, Tuple{+ly, +sy}}}}}:
      +xy = {Td.one(x, y, lx, ly, W.Size(m, 1), sx, Equal.trans(Mu(), W.Size(m, 1), W.Size(u, 1), Some{U32.mul(y, 16384)}, Equal.sym(Mu(), W.Size(u, 1), W.Size(m, 1), s), sy)) : {x == y : U32}}
      Equal.trans(Mu(), Me.Read(m, 0, 34), Some{x}, Me.Read(u, 0, 34), ex, (%Equal.sym(U32, x, y, xy) : {Some{_} == Me.Read(u, 0, 34) : Mu()}; Equal.sym(Mu(), Me.Read(u, 0, 34), Some{y}, ey)))
    case Tuple{+x, Tuple{+ex, Tuple{+lx, +sx}}} Inr{Inr{Tuple{Tuple{+y, Tuple{+p, Tuple{+ey, Tuple{Tuple{+lp, +sp}, +lt}}}}, _}}}:
      +yx = {K.some.inj(U32, y, x, Equal.trans(Mu(), Some{y}, Me.Read(m, 0, 34), Some{x}, Equal.sym(Mu(), Me.Read(m, 0, 34), Some{y}, ey), ex)) : {y == x : U32}}
      +xp = {Td.one(x, p, lx, lp, W.Size(m, 1), sx, sp) : {x == p : U32}}
      true.not(p, (%xp : Yes(U32.is_lt(_, p)); (%yx : Yes(U32.is_lt(_, p)); lt)), Ne.Eqs(m, u, 34))

# the count is free, and then no touch wants it, or it is the same
def Flag(+off: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  Sigma<&2, &2, Bool, t => K.P2(Gc.Alt({t == False{} : Bool}, {off == False{} : Bool}), Du.Keeps(t, m, u, i))>

def flag.thirty(+off: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(m, u, 1), +h: Ne.Memory.said(m, u), l: Gc.Alt({off == False{} : Bool}, Wy.Count.true(m, 34, 1))) -> Flag(off, m, u, 34):
  match l:
    case Inl{e}:
      (True{}, (Inr{e}, Inl{{==}}))
    case Inr{t}:
      (False{}, (Inl{{==}}, Inr{thirty(m, u, t, s, h)}))

def flag.eight(+off: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(m, u, 2), +h: B.Pages.near(m, u, 38, 2), l: Gc.Alt({off == False{} : Bool}, Wy.Count.true(m, 38, 2))) -> Flag(off, m, u, 38):
  match l:
    case Inl{e}:
      (True{}, (Inr{e}, Inl{{==}}))
    case Inr{t}:
      (False{}, (Inl{{==}}, Inr{Td.eight(m, u, t, s, h)}))

# The turn
# --------

def Runs(+vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers) -> Data:
  {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, w}} : R.End()}

# what the real lane has behind the turn
def Out(+two: Nat, +b: U32, +i: U32, +q: U32, +vs: B.Vars(), +d1: S.Cpu, +u: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, B.Vars(), ws => Sigma<&2, &2, Mm.Buffers, u2 => K.P2(Runs(vs, u, ws, u2), K.P2(Yes(Ls.Touches.may(Gr.U(two), T0(vs, u))), K.P2(B.Ran(ws, two, d1, i, q), K.P2(S.Placed(d1), Ne.Bond(two, b, Du.Keep(q), False{}, m2, u2)))))>>

# what the turn on the way says of its touches, for the variables of the dispatch
def Ok(+two: Nat, +last: Bool, +m: Mm.Buffers, +ts: T.Touches()) -> Data:
  K.P2(K.P2(Yes(Ls.Touches.may(Gr.U(two), ts)), Yes(Wr.Reads.own(ts, two, last))), K.P2(Gc.Alt({Ls.Touches.pages(ts) == False{} : Bool}, Wy.Count.true(m, 34, 1)), Gc.Alt({Ls.Touches.arrays(ts) == False{} : Bool}, Wy.Count.true(m, 38, 2))))

def sizes(+vs: B.Vars(), +m: Mm.Buffers, +ws: B.Vars(), +m2: Mm.Buffers, +run: Runs(vs, m, ws, m2)) -> Du.Sizes(m, m2):
  (Fk.run.size(vs, m, ws, m2, run, 0), (Fk.run.size(vs, m, ws, m2, run, 1), Fk.run.size(vs, m, ws, m2, run, 2)))

def hundred(+two: Nat, +f: Ac.Fits(two)) -> Du.Fits(two):
  Ac.link.fits(100n, two, f, {==})

def base(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +vs: B.Vars(), +ws: B.Vars(), +m: Mm.Buffers, +u: Mm.Buffers, +u2: Mm.Buffers, +run: Runs(vs, u, ws, u2), +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, u))), h: Ne.Bond(two, b, keep, last, m, u)) -> S.Control.is(u2, G.Reg.base(), b):
  (_, (_, (_, (e, _)))) = h
  Equal.trans(Mu(), Me.Read(u2, 0, G.Reg.base()), Me.Read(u, 0, G.Reg.base()), Some{b}, Ot.kept(Gr.U(two), vs, u, ws, u2, run, may, G.Reg.base(), {==}), e)

def mode(+two: Nat, +f: Ac.Fits(two), +vs: B.Vars(), +ws: B.Vars(), +u: Mm.Buffers, +u2: Mm.Buffers, +run: Runs(vs, u, ws, u2), +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, u)))) -> Du.Mode(two, u, u2):
  %Gr.nat(Sl.Slice.links(two), 49n) : {Me.Read(u, 0, _) == Me.Read(u2, 0, _) : Mu()}
  Equal.sym(Mu(), Me.Read(u2, 0, Gr.U(Nat.add(Sl.Slice.links(two), 49n))), Me.Read(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), 49n))), Ot.kept(Gr.U(two), vs, u, ws, u2, run, may, Gr.U(Nat.add(Sl.Slice.links(two), 49n)), Ot.past(two, f, 49n, {==})))

# the turn on u is there
def made(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +t: Bool, +e: Bool, +i: U32, +q: U32, +vs: B.Vars(), +ws: B.Vars(), +d1: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, tu: Da.Turned(Dr.Fr(two, t, e, last), vs, m, u, ws, m2), +f: Ac.Fits(two), +run: Runs(vs, m, ws, m2), +rn: B.Ran(ws, two, d1, i, q), +pl: S.Placed(d1), +s: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool},
  +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), +sp: Du.Spares(b, m, m2), +h: Ne.Bond(two, b, keep, last, m, u)) -> Out(two, b, i, q, vs, d1, u, m2):
  (+u2, (+run2, (+l2, (+ets, (_, (+as, +ol)))))) = tu
  +may2 = {(%Equal.sym(T.Touches(), T0(vs, u), T0(vs, m), ets) : Yes(Ls.Touches.may(Gr.U(two), _)); may) : Yes(Ls.Touches.may(Gr.U(two), T0(vs, u)))}
  (ws, (u2, (run2, (may2, (rn, (pl, Du.bond(two, b, keep, last, t, e, q, m, u, m2, u2, hundred(two, f), sizes(vs, m, ws, m2, run), sizes(vs, u, ws, u2, run2), l2, as, ol, s, n6, base(two, b, keep, last, vs, ws, m, u, u2, run2, may2, h), mode(two, f, vs, ws, u, u2, run2, may2), sp, h)))))))

# the two counts are settled
def go(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +i: U32, +q: U32, +vs: B.Vars(), +ws: B.Vars(), +d1: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, ft: Flag(Ls.Touches.pages(T0(vs, m)), m, u, 34), fe: Flag(Ls.Touches.arrays(T0(vs, m)), m, u, 38), +f: Ac.Fits(two), +run: Runs(vs, m, ws, m2), +hr: S.Vars.has(vs, Ma.Run(), 1), +rn: B.Ran(ws, two, d1, i, q), +pl: S.Placed(d1), +z0: S.Control.is(m, 0, 0), +s: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool},
  +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), +ow: Yes(Wr.Reads.own(T0(vs, m), two, last)), +sp: Du.Spares(b, m, m2), +h: Ne.Bond(two, b, keep, last, m, u)) -> Out(two, b, i, q, vs, d1, u, m2):
  (+t, (+t1, +k34)) = ft
  (+e, (+e1, +k38)) = fe
  made(two, b, keep, last, t, e, i, q, vs, ws, d1, m, u, m2, Da.turn(Dr.Fr(two, t, e, last), Gr.U(two), vs, m, u, ws, m2, run, Dr.bar(T0(vs, m), two, t, e, last, Ot.two.fits(two, f), may, ow, t1, e1), may, Du.likes(two, b, keep, last, t, e, m, u, k34, k38, h), hr, z0), f, run, rn, pl, s, n6, may, sp, h)

def flags(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +i: U32, +q: U32, +vs: B.Vars(), +ws: B.Vars(), +d1: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +f: Ac.Fits(two), +run: Runs(vs, m, ws, m2), +hr: S.Vars.has(vs, Ma.Run(), 1), +rn: B.Ran(ws, two, d1, i, q), +pl: S.Placed(d1), +z0: S.Control.is(m, 0, 0), +s: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool},
  ok: Ok(two, last, m, T0(vs, m)), +sp: Du.Spares(b, m, m2), +h: Ne.Bond(two, b, keep, last, m, u)) -> Out(two, b, i, q, vs, d1, u, m2):
  ((+may, +ow), (l34, l38)) = ok
  ((_, (+c34, +c38)), (((_, (+w2, _)), +sz), _)) = h
  go(two, b, keep, last, i, q, vs, ws, d1, m, u, m2, flag.thirty(Ls.Touches.pages(T0(vs, m)), m, u, sz, c34, l34), flag.eight(Ls.Touches.arrays(T0(vs, m)), m, u, Ne.whole.size(m, u, 2, w2), c38, l38), f, run, hr, rn, pl, z0, s, n6, may, ow, sp, h)

# the touches are the same for any variables with the machine d
def like(+two: Nat, +i: U32, +vs: B.Vars(), +us: Tr.Vs(), +d: S.Cpu, +m: Mm.Buffers, +ws: B.Vars(), +m2: Mm.Buffers, rn: B.Runs(vs, two, d, i), g: Tr.From(two, us, d), +run: Runs(vs, m, ws, m2)) -> {T0(us, m) == T0(vs, m) : T.Touches()}:
  (+fu, (+cz, (+t, _))) = rn
  (+fv, (+cu, +tu)) = g
  Equal.sym(T.Touches(), T0(vs, m), T0(us, m), Dt.turn(vs, us, m, Me.St{ws, m2}, Wm.agree(vs, us, d, Gr.U(two), Lg.full.to(vs, fu), fv, cz, cu, t, tu), Lg.full.to(vs, fu), fv, run))

def runs.run(+vs: B.Vars(), +two: Nat, +d: S.Cpu, +i: U32, rn: B.Runs(vs, two, d, i)) -> S.Vars.has(vs, Ma.Run(), 1):
  (_, (_, (_, (hr, _)))) = rn
  hr

def says.status(+more: Bool, +last: Bool, +r: Ck.Rule, +two: Nat, +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2)) -> Sy.Status(d1, m2, more):
  (h, _) = says
  h

# what the way says of its touches, for the variables of the dispatch
def ok(+two: Nat, +last: Bool, +more: Bool, +r: Ck.Rule, +i: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +ws: B.Vars(), +rn: B.Runs(vs, two, d, i), +run: Runs(vs, m, ws, m2), says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), lk: Wy.Looks(Tr.Act.turn{}, two, d, m)) -> Ok(two, last, m, T0(vs, m)):
  (_, (+us, ((+fv, (+cu, +tu)), (+mu, (_, +ow))))) = says
  (+xs, ((+fx, (+cx, +tx)), (+l34, +l38))) = lk
  +e = {like(two, i, vs, us, d, m, ws, m2, rn, (fv, (cu, tu)), run) : {T0(us, m) == T0(vs, m) : T.Touches()}}
  +g = {like(two, i, vs, xs, d, m, ws, m2, rn, (fx, (cx, tx)), run) : {T0(xs, m) == T0(vs, m) : T.Touches()}}
  (((%e : Yes(Ls.Touches.may(Gr.U(two), _)); mu), (%e : Yes(Wr.Reads.own(_, two, last)); ow)), ((%g : Gc.Alt({Ls.Touches.pages(_) == False{} : Bool}, Wy.Count.true(m, 34, 1)); l34), (%g : Gc.Alt({Ls.Touches.arrays(_) == False{} : Bool}, Wy.Count.true(m, 38, 2)); l38)))

def ran(+two: Nat, +i: U32, +q: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +ws: B.Vars(), +d1: S.Cpu, +m2: Mm.Buffers, +rn: B.Runs(vs, two, d, i), +run: Runs(vs, m, ws, m2), +cy: S.Vars.cpu(ws, d1), +z0: S.Control.is(m, 0, 0), +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), +s: S.Control.is(m2, 0, q)) -> B.Ran(ws, two, d1, i, q):
  (+fu, (+cz, (+t, (+hr, +hl)))) = rn
  (Lg.full.back(ws, Gt.turn.full(vs, m, ws, m2, Lg.full.to(vs, fu), run)), (cy, (Wm.two.turn(vs, m, ws, m2, Gr.U(two), t, run), Ot.counts(vs, m, ws, m2, i, q, hr, hl, (%s : Sa.Alt(Yes(Mst.Nope(_)), Mst.Stopped(ws)); Mst.stops(Gr.U(two), vs, m, ws, m2, z0, may, run)), run, Gt.mid(vs, m, Me.St{ws, m2}, run)))))

def placed(+two: Nat, +i: U32, +q: U32, +more: Bool, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +ws: B.Vars(), +d1: S.Cpu, +m2: Mm.Buffers, rn: B.Runs(vs, two, d, i), +run: Runs(vs, m, ws, m2), +cy: S.Vars.cpu(ws, d1), +z0: S.Control.is(m, 0, 0), +may: Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), +s: S.Control.is(m2, 0, q), +pl: S.Placed(d), st: Sy.Status(d1, m2, more)) -> S.Placed(d1):
  (_, (cz, _)) = rn
  Ot.placed(d1, d, q, more, vs, ws, Me.Read(m2, 0, 3), Me.Read(m2, 0, 5), cz, cy, pl, (%s : Yes(Sy.Status.of(_, more, Ru.Asks.of(_, Some{Sy.Cpu.fp(d1)}, Me.Read(m2, 0, 3), Me.Read(m2, 0, 5)))); st), (%s : Sa.Alt(Yes(Mst.Nope(_)), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Mu()}); Msf.stays(Gr.U(two), vs, m, ws, m2, z0, may, run)))

def step.of(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +more: Bool, +r: Ck.Rule, +i: U32, +q: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +u: Mm.Buffers, mk: Lg.Makes(vs, m, d1, m2), +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +pl: S.Placed(d), +z0: S.Control.is(m, 0, 0), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), +s: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool}, +sp: Du.Spares(b, m, m2), +h: Ne.Bond(two, b, keep, last, m, u)) -> Out(two, b, i, q, vs, d1, u, m2):
  (+ws, (+run, +cy)) = mk
  +k = {ok(two, last, more, r, i, vs, d, m, d1, m2, ws, rn, run, says, lk) : Ok(two, last, m, T0(vs, m))}
  +may = {K.p2.fst(Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), Yes(Wr.Reads.own(T0(vs, m), two, last)), K.p2.fst(K.P2(Yes(Ls.Touches.may(Gr.U(two), T0(vs, m))), Yes(Wr.Reads.own(T0(vs, m), two, last))), K.P2(Gc.Alt({Ls.Touches.pages(T0(vs, m)) == False{} : Bool}, Wy.Count.true(m, 34, 1)), Gc.Alt({Ls.Touches.arrays(T0(vs, m)) == False{} : Bool}, Wy.Count.true(m, 38, 2))), k)) : Yes(Ls.Touches.may(Gr.U(two), T0(vs, m)))}
  flags(two, b, keep, last, i, q, vs, ws, d1, m, u, m2, f, run, runs.run(vs, two, d, i, rn), ran(two, i, q, vs, d, m, ws, d1, m2, rn, run, cy, z0, may, s), placed(two, i, q, more, vs, d, m, ws, d1, m2, rn, run, cy, z0, may, s, pl, says.status(more, last, r, two, d, m, d1, m2, says)), z0, s, n6, k, sp, h)

# LEMMA
def step(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +more: Bool, +r: Ck.Rule, +i: U32, +q: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +u: Mm.Buffers, +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +pl: S.Placed(d), +z0: S.Control.is(m, 0, 0), st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), +s: S.Control.is(m2, 0, q), +n6: {U32.is_eq(q, 6) == False{} : Bool}, +sp: Du.Spares(b, m, m2), +h: Ne.Bond(two, b, keep, last, m, u)) -> Out(two, b, i, q, vs, d1, u, m2):
  step.of(two, b, keep, last, more, r, i, q, vs, d, m, d1, m2, u, Lg.step(two, i, vs, d, m, d1, m2, gs, rn, st), f, rn, pl, z0, says, lk, s, n6, sp, h)

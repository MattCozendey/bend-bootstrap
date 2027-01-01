# A dispatch of the first module behind the first call
# ====================================================
#
# As lanes_solo_turns.bend and lanes_solo_first.bend, for the state Stands of lanes_solo_call.bend: LEMMA turns, the loop from any point behind a call, on all buffers; LEMMA ends, the first lane saves its registers, and the host has the
# buffers u; LAW comes: when the first call comes in a dispatch (Comes), the dispatch ends with the state Halts. LAW starts: so does a dispatch that begins behind a call. Each turn uses Next.law once (Uses).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Sx
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh0
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Ss
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo_turns.bend as Tn
import ./lanes_solo_first.bend as Fs
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_came.bend as Cm
import ../../Machine/proofs/writes.bend as W
import ./lanes_main.bend as Mn
import ./lanes_rides.bend as Ri

# The loop
# --------

# the loop on all buffers is over, with the status q, still behind a call. v, w: the view of the first lane, before and after
def Halted(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, cs2 => Sigma<U32, q => Gc.And({Tn.Loop(m, vs, cs) == Some{Me.St{ws, cs2}} : Tn.Mst()}, Gc.And(S.Vars.cpu(ws, y),
    Gc.And(Gc.And(S.Control.is(w, 0, q), Ca.Pages(q, w)), Gc.And(Gc.And(Tn.Same(N.Prog.two(g), v, w), Ca.Wide(v, w)), Tn.Held(N.Prog.two(g), cs, cs2, w))))) & Ca.Stands(g, fx, s, y, w)>>>>>

# with n passes of the loop left the loop goes on, or its turns are over
def Runs(+ws: B.Vars(), +two: Nat, +y: S.Cpu, +n: Nat) -> Data:
  Gc.Alt(Hp.Ex(U32, i => Gc.And(B.Runs(ws, two, y, i), Gc.Le(1n+U32.to_nat(i), n))), Gc.And(Gc.And(B.Full(ws, Ma.Vars.count()), S.Vars.cpu(ws, y)), S.Vars.has(ws, Ma.Run(), 0)))

def runs(+ws: B.Vars(), +two: Nat, +y: S.Cpu, +i: U32, +n: Nat, +le: Gc.Le(U32.to_nat(i), n), h: B.Ran(ws, two, y, i, 0)) -> Runs(ws, two, y, n):
  match h:
    case Tuple{f, Tuple{cpu, Tuple{t, Inl{Tuple{+on, Tuple{run, left}}}}}}:
      Inl{(U32.sub(i, 1), ((f, (cpu, (t, (run, left)))), (%Tn.pred(i, on) : Gc.Le(_, n); le)))}
    case Tuple{f, Tuple{cpu, Tuple{_, Inr{off}}}}:
      Inr{((f, cpu), off)}

# the turn ended in this dispatch, at the last call: the machine is there, with n passes of the loop l left. The same words stay as in Halted
def Past(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +l: Tn.Mst(), +v: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, cs2 => Sigma<Nat, n => Gc.And({l == Tn.Loop(n, ws, cs2) : Tn.Mst()}, Gc.And(Runs(ws, N.Prog.two(g), y, n),
    Gc.And(S.Control.is(w, 0, 0), Gc.And(Gc.And(Tn.Same(N.Prog.two(g), v, w), Gc.And(Ca.Wide(v, w), Tn.Like(cs, cs2))), Tn.Held(N.Prog.two(g), cs, cs2, w))))) & Ca.Over(g, fx, s, y, w)>>>>>

def After(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Either<Halted(g, fx, s, m, vs, v, cs), Past(g, fx, s, Tn.Loop(m, vs, cs), v, cs)>

def lift.past(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +l: Tn.Mst(), +v: Mm.Buffers, +cs: Mm.Buffers, +l1: Tn.Mst(), +v1: Mm.Buffers, +cs1: Mm.Buffers, +e: {l == l1 : Tn.Mst()}, +b: Tn.Same(N.Prog.two(g), v, v1), +wi: Ca.Wide(v, v1), +lk: Tn.Like(cs, cs1), +t: Fr.Tail(N.Prog.two(g), cs, cs1), h: Past(g, fx, s, l1, v1, cs1)) ->
  Past(g, fx, s, l, v, cs):
  (+ws, (+y, (+w, (+cs2, (+n, ((+e1, (rn, (st, ((+a, (+wa, +la)), r)))), o)))))) = h
  (ws, (y, (w, (cs2, (n, ((Equal.trans(Tn.Mst(), l, l1, Tn.Loop(n, ws, cs2), e, e1), (rn, (st, ((Tn.same.then(N.Prog.two(g), v, v1, w, b, a), (Ca.wide.then(v, v1, w, wi, wa), Tn.like.then(cs, cs1, cs2, lk, la))), Tn.held.then(N.Prog.two(g), cs, cs1, cs2, w, t, r))))), o))))))

def lift.on(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +us: B.Vars(), +v1: Mm.Buffers, +cs1: Mm.Buffers, +e: {Tn.Loop(1n+m, vs, cs) == Tn.Loop(m, us, cs1) : Tn.Mst()}, +b: Tn.Same(N.Prog.two(g), v, v1), +wi: Ca.Wide(v, v1), +t: Fr.Tail(N.Prog.two(g), cs, cs1),
  h: Halted(g, fx, s, m, us, v1, cs1)) -> Halted(g, fx, s, 1n+m, vs, v, cs):
  (+ws, (+y, (+w, (+cs2, (+q, ((+l, (+c, (+st, ((+a, +wa), r)))), n)))))) = h
  (ws, (y, (w, (cs2, (q, ((Equal.trans(Tn.Mst(), Tn.Loop(1n+m, vs, cs), Tn.Loop(m, us, cs1), Some{Me.St{ws, cs2}}, e, l), (c, (st, ((Tn.same.then(N.Prog.two(g), v, v1, w, b, a), Ca.wide.then(v, v1, w, wi, wa)), Tn.held.then(N.Prog.two(g), cs, cs1, cs2, w, t, r))))), n))))))

def lift(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +us: B.Vars(), +v1: Mm.Buffers, +cs1: Mm.Buffers, +e: {Tn.Loop(1n+m, vs, cs) == Tn.Loop(m, us, cs1) : Tn.Mst()}, +b: Tn.Same(N.Prog.two(g), v, v1), +wi: Ca.Wide(v, v1), +lk: Tn.Like(cs, cs1), +t: Fr.Tail(N.Prog.two(g), cs, cs1),
  h: After(g, fx, s, m, us, v1, cs1)) -> After(g, fx, s, 1n+m, vs, v, cs):
  match h:
    case Inl{h}:
      Inl{lift.on(g, fx, s, m, vs, v, cs, us, v1, cs1, e, b, wi, t, h)}
    case Inr{h}:
      Inr{lift.past(g, fx, s, Tn.Loop(1n+m, vs, cs), v, cs, Tn.Loop(m, us, cs1), v1, cs1, e, b, wi, lk, t, h)}

def Rest(+m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step) -> Type:
  @+i: U32 -> @+vs: B.Vars() -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: Mm.Buffers -> Gc.Le(1n+U32.to_nat(i), m) -> B.Runs(vs, N.Prog.two(g), z, i) -> S.View.of(cs, 0n, N.Prog.two(g), v) -> S.Control.is(v, 0, 0) -> Ca.Stands(g, fx, s, z, v) ->
    After(g, fx, s, m, vs, v, cs)

def went.on(+m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs1: Mm.Buffers, +q: U32, +e: {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()},
  +e1: {Tn.Turn(vs, cs) == Some{Me.St{ws, cs1}} : Tn.Mst()}, +v1: S.View.of(cs1, 0n, N.Prog.two(g), w), +t: Fr.Tail(N.Prog.two(g), cs, cs1), ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q),
  +b: S.Words.both(128n, v, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), pg: Ca.Pages(q, w), +wi: Ca.Wide(v, w), n: Ca.Stands(g, fx, s, y, w), go: Rest(m, g, fx, s)) -> After(g, fx, s, 1n+m, vs, v, cs):
  match ran:
    case Tuple{f, Tuple{cpu, Tuple{two, Inl{Tuple{+on, Tuple{run, left}}}}}}:
      +q0 : {q == 0 : U32} = Q.eq.of(q, 0, K.and.l(U32.is_eq(q, 0), U32.is_lt(0, i), on))
      +i0 : {U32.is_lt(0, i) == True{} : Bool} = K.and.r(U32.is_eq(q, 0), U32.is_lt(0, i), on)
      lift(g, fx, s, m, vs, v, cs, ws, w, cs1, Tn.loop.step(m, vs, cs, ws, cs1, r, e1), Tn.same.turn(N.Prog.two(g), vs, v, ws, w, e, b), wi, Tn.like.turn(vs, cs, ws, cs1, e1), t,
        go(U32.sub(i, 1))(ws)(y)(w)(cs1)((%Tn.pred(i, i0) : Gc.Le(_, m); le))((f, (cpu, (two, (run, left)))))(v1)((%q0 : S.Control.is(w, 0, _); st))(n))
    case Tuple{f, Tuple{cpu, Tuple{_, Inr{off}}}}:
      Inl{(ws, (y, (w, (cs1, (q, ((Equal.trans(Tn.Mst(), Tn.Loop(1n+m, vs, cs), Tn.Loop(m, ws, cs1), Some{Me.St{ws, cs1}}, Tn.loop.step(m, vs, cs, ws, cs1, r, e1), Tn.loop.stop(m, ws, cs1, off)),
        (cpu, ((st, pg), ((Tn.same.turn(N.Prog.two(g), vs, v, ws, w, e, b), wi), (v1, t))))), n))))))}

# what is at the last call has the status 0
def zero(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +y: S.Cpu, +w: Mm.Buffers, h: Ca.Over(g, fx, s, y, w)) -> S.Control.is(w, 0, 0):
  (_, (z, _)) = h
  z

def one(-a: Maybe<&2, U32>, +p: U32, -q: U32, e: {a == Some{p} : Maybe<&2, U32>}, f: {a == Some{q} : Maybe<&2, U32>}) -> {p == q : U32}:
  K.some.inj(U32, p, q, (%e : {_ == Some{q} : Maybe<&2, U32>}; f))

def went(+m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs1: Mm.Buffers, +q: U32, +e: {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()},
  +e1: {Tn.Turn(vs, cs) == Some{Me.St{ws, cs1}} : Tn.Mst()}, +v1: S.View.of(cs1, 0n, N.Prog.two(g), w), +t: Fr.Tail(N.Prog.two(g), cs, cs1), +ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q),
  +b: S.Words.both(128n, v, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), pg: Ca.Pages(q, w), +wi: Ca.Wide(v, w), n: Ca.Behind(g, fx, s, y, w), go: Rest(m, g, fx, s)) -> After(g, fx, s, 1n+m, vs, v, cs):
  match n:
    case Inl{n}:
      went.on(m, g, fx, s, i, vs, v, cs, le, r, ws, y, w, cs1, q, e, e1, v1, t, ran, st, b, pg, wi, Ca.fresh(g, fx, s, y, w, n), go)
    case Inr{+o}:
      +z0 = {zero(g, fx, s, y, w, o) : S.Control.is(w, 0, 0)}
      Inr{(ws, (y, (w, (cs1, (m, ((Tn.loop.step(m, vs, cs, ws, cs1, r, e1), (runs(ws, N.Prog.two(g), y, i, m, le, (%one(Me.Read(w, 0, 0), q, 0, st, z0) : B.Ran(ws, N.Prog.two(g), y, i, _); ran)), (z0, ((Tn.same.turn(N.Prog.two(g), vs, v, ws, w, e, b), (wi, Tn.like.turn(vs, cs, ws, cs1, e1))), (v1, t))))), o))))))}

def turn.on(+m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +e: {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()},
  ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q), +b: S.Words.both(128n, v, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), pg: Ca.Pages(q, w), +wi: Ca.Wide(v, w), n: Ca.Behind(g, fx, s, y, w), go: Rest(m, g, fx, s), h: Ft.Both(N.Prog.two(g), Tn.Turn(vs, cs), cs, ws, w)) -> After(g, fx, s, 1n+m, vs, v, cs):
  (+cs1, (+e1, (+v1, +t))) = h
  went(m, g, fx, s, i, vs, v, cs, le, r, ws, y, w, cs1, q, e, e1, v1, t, ran, st, b, pg, wi, n, go)

def turn(+m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(U32.to_nat(i), m), +r: S.Vars.has(vs, Ma.Run(), 1), +view: S.View.of(cs, 0n, N.Prog.two(g), v), go: Rest(m, g, fx, s), h: Ca.Stepped(g, fx, s, i, vs, v)) -> After(g, fx, s, 1n+m, vs, v, cs):
  (+ws, (+y, (+w, (+q, (((+e, (ran, (+st, (+b, (_, (pg, +wi)))))), _), n))))) = h
  turn.on(m, g, fx, s, i, vs, v, cs, le, r, ws, y, w, q, e, ran, st, b, pg, wi, n, go, Ft.both(Ma.Turn(), N.Prog.two(g), vs, v, cs, ws, w, fw, Sc.turn.local(), view, e, b))

# LEMMA. m: the most passes that are left
def turns(m: Nat, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, uses: Ca.Uses(m, g, fx, s), +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(1n+U32.to_nat(i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +view: S.View.of(cs, 0n, N.Prog.two(g), v), +st: S.Control.is(v, 0, 0), n: Ca.Stands(g, fx, s, z, v)) ->
  After(g, fx, s, m, vs, v, cs):
  match m uses:
    case 0n _:
      K.ff(After(g, fx, s, 0n, vs, v, cs), le)
    case 1n++p Tuple{Tuple{nx, Tuple{never, +bd}}, more}:
      turn(p, g, fx, s, i, vs, v, cs, fw, le, Tn.runs.on(vs, N.Prog.two(g), z, i, runs), view, +i2 => +us => +y => +w => +ds => +l2 => +r2 => +v2 => +s2 => n2 => turns(p, g, fx, s, i2, us, y, w, ds, more, fw, l2, r2, v2, s2, n2),
        Ca.step(nx, g, fx, s, z, v, vs, i, fw, never, bd, n, st, runs))

# The end of the dispatch
# -----------------------

# the first lane has saved its registers z in the slice that was w, and the host reads u. cs: before the dispatch, or at any time in it. The words behind the machine are as before in all slices
def Halts(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +cs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, w => Gc.And(Ca.Stands(g, fx, s, z, w), Gc.And(Fs.Wrote5(z, w), Gc.And(S.View.of(u, 0n, N.Prog.two(g), Fs.Saves(z, w)), Gc.And(Fr.Tail(N.Prog.two(g), cs, u), Hp.Ex(U32, q => Gc.And(S.Control.is(w, 0, q), Ca.Pages(q, w)))))))))

# the turn ended in the dispatch, and the lane goes on from there. u0: the buffers some time in the dispatch before that
def Passes(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +u0: Mm.Buffers) -> Type:
  Sigma<Mm.Buffers, v => Gc.And(S.View.of(u0, 0n, N.Prog.two(g), v), Gc.And(Fr.Tail(N.Prog.two(g), cs, u0), Fs.Shares(v, cs))) & Past(g, fx, s, Fs.Works(m, cs), v, u0)>

# the lane is still behind the call at the end of the dispatch, and the words of Ca.Wide are those of u0, some time in it
def Stood(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +u0: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<Mm.Buffers, u => {Fs.Run(m, cs) == Some{Me.St{ws, u}} : Tn.Mst()} & Gc.And(Halts(g, fx, s, cs, u), Ca.Wide(u0, u))>>

# the words of Ca.Wide in the view of the first lane
def viewed(+two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +h: S.View.of(cs, 0n, two, v)) -> Ca.Wide(cs, v):
  (Ft.inside(v, cs, Sl.Slice.size(two), 52n, K.lt.le.lt(52n, 53n, Sl.Slice.size(two), {==}, {==}), h), Ft.inside(v, cs, Sl.Slice.size(two), 5n, K.lt.le.lt(5n, 6n, Sl.Slice.size(two), {==}, {==}), h))

# the high half of an answer is 0, as it was
def five(+v: Mm.Buffers, +w: Mm.Buffers, e: Ca.Wide(v, w), h: S.Control.is(v, 5, 0)) -> S.Control.is(w, 5, 0):
  (_, x) = e
  Equal.trans(Ca.Mu(), Me.Read(w, 0, 5), Me.Read(v, 0, 5), Some{0}, x, h)

def wide.zero(+v: Mm.Buffers, +w: Mm.Buffers, e: Ca.Wide(v, w), h: S.Control.is(v, 52, 0)) -> S.Control.is(w, 52, 0):
  (x, _) = e
  Equal.trans(Ca.Mu(), Me.Read(w, 0, 52), Me.Read(v, 0, 52), Some{0}, x, h)

def five.of(+v: Mm.Buffers, +w: Mm.Buffers, e: Ca.Wide(w, v), h: S.Control.is(v, 5, 0)) -> S.Control.is(w, 5, 0):
  five(v, w, Ca.wide.back(w, v, e), h)

# v0: the view of u0. w: the view at the end, before the lane saves. u: behind that
def wide(+two: Nat, +y: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +v0: Mm.Buffers, +u0: Mm.Buffers, +g5: Fs.Wrote5(y, w), a: S.View.of(u0, 0n, two, v0), b: S.View.of(u, 0n, two, Fs.Saves(y, w)), +wi: Ca.Wide(v0, w)) -> Ca.Wide(u0, u):
  +x = Fs.Saves(y, w)
  +s1 = {K.p2.fst({Me.Read(w, 0, 52) == Me.Read(x, 0, 52) : Ca.Mu()}, Unit, Fs.words(1n, y, w, 52n, {==}, {==}, g5)) : {Me.Read(w, 0, 52) == Me.Read(x, 0, 52) : Ca.Mu()}}
  +s2 = {Fs.near(y, w, 5, {==}, {==}, {==}, {==}, {==}, g5) : {Me.Read(w, 0, 5) == Me.Read(x, 0, 5) : Ca.Mu()}}
  Ca.wide.then(u0, v0, u, viewed(two, v0, u0, a), Ca.wide.then(v0, w, u, wi, Ca.wide.then(w, x, u, (Equal.sym(Ca.Mu(), Me.Read(w, 0, 52), Me.Read(x, 0, 52), s1), Equal.sym(Ca.Mu(), Me.Read(w, 0, 5), Me.Read(x, 0, 5), s2)), Ca.wide.back(u, x, viewed(two, x, u, b)))))

def saves(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs2: Mm.Buffers, +q: U32, +g5: Fs.Wrote5(y, w), +b: {Fs.Works(m, cs) == Some{Me.St{ws, cs2}} : Tn.Mst()}, +st: Gc.And(S.Control.is(w, 0, q), Ca.Pages(q, w)), t: Fr.Tail(N.Prog.two(g), cs, cs2), n: Ca.Stands(g, fx, s, y, w),
  +v0: Mm.Buffers, +u0: Mm.Buffers, +v0u: S.View.of(u0, 0n, N.Prog.two(g), v0), +wi: Ca.Wide(v0, w), h: Ft.Both(N.Prog.two(g), Me.Code.run(Ma.Machine.save(), 0, 0, 0, ws, cs2), cs2, ws, Fs.Saves(y, w))) -> Stood(g, fx, s, m, cs, u0):
  (+u, (e, (+vw, t2))) = h
  (ws, (u, (Fs.run(m, cs, ws, cs2, u, b, e), ((y, (w, (n, (g5, (vw, (Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(N.Prog.two(g))), Sl.Slice.links(N.Prog.two(g))), cs, cs2, u, Sl.Slice.links(N.Prog.two(g)), t, t2), (q, st))))))), wide(N.Prog.two(g), y, w, u, v0, u0, g5, v0u, vw, wi)))))

def ends.of(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +cs2: Mm.Buffers, +q: U32, +fw: A.Fits(N.Prog.two(g)), +g5: Fs.Wrote5(y, w), b: {Fs.Works(m, cs) == Some{Me.St{ws, cs2}} : Tn.Mst()}, cpu: S.Vars.cpu(ws, y), st: Gc.And(S.Control.is(w, 0, q), Ca.Pages(q, w)), +vw: S.View.of(cs2, 0n, N.Prog.two(g), w),
  t: Fr.Tail(N.Prog.two(g), cs, cs2), n: Ca.Stands(g, fx, s, y, w), +v0: Mm.Buffers, +u0: Mm.Buffers, +v0u: S.View.of(u0, 0n, N.Prog.two(g), v0), +wi: Ca.Wide(v0, w)) -> Stood(g, fx, s, m, cs, u0):
  saves(g, fx, s, m, cs, ws, y, w, cs2, q, g5, b, st, t, n, v0, u0, v0u, wi, Ft.both(Ma.Machine.save(), N.Prog.two(g), ws, w, cs2, ws, Fs.Saves(y, w), fw, {==}, vw, Fs.save(y, ws, w, cpu, g5), Fs.links.saves(N.Prog.two(g), y, w, fw, g5)))

# the loop goes on from vs, v and u with n passes, some time after the start of the dispatch
def ends.on(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +n: Nat, +vs: B.Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {Fs.Works(m, cs) == Tn.Loop(n, vs, u) : Tn.Mst()}, +t: Fr.Tail(N.Prog.two(g), cs, u), +v0u: S.View.of(u, 0n, N.Prog.two(g), v), h: Halted(g, fx, s, n, vs, v, u)) -> Stood(g, fx, s, m, cs, u):
  (+ws, (+y, (+w, (+cs2, (+q, ((+l, (cpu, (st, ((_, +wi), (+vw, t2))))), x)))))) = h
  ends.of(g, fx, s, m, cs, ws, y, w, cs2, q, fw, Fs.writes(y, w, Fs.big(N.Prog.two(g), cs2, w, fw, vw)), Equal.trans(Tn.Mst(), Fs.Works(m, cs), Tn.Loop(n, vs, u), Some{Me.St{ws, cs2}}, e, l), cpu, st, vw,
    Bh.both.trans(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(N.Prog.two(g))), Sl.Slice.links(N.Prog.two(g))), cs, u, cs2, Sl.Slice.links(N.Prog.two(g)), t, t2), x, v, u, v0u, wi)

# what a dispatch gives: the lane is still behind a call at its end, or the turn ended in it
def Lasts(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +u0: Mm.Buffers) -> Type:
  Either<Stood(g, fx, s, m, cs, u0), Passes(g, fx, s, m, cs, u0)>

def past.from(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +l: Tn.Mst(), +l1: Tn.Mst(), +v: Mm.Buffers, +cs: Mm.Buffers, +e: {l == l1 : Tn.Mst()}, h: Past(g, fx, s, l1, v, cs)) -> Past(g, fx, s, l, v, cs):
  (+ws, (+y, (+w, (+cs2, (+n, ((+e1, r), o)))))) = h
  (ws, (y, (w, (cs2, (n, ((Equal.trans(Tn.Mst(), l, l1, Tn.Loop(n, ws, cs2), e, e1), r), o))))))

# LEMMA. The loop goes on from vs, v and u with n passes, some time after the start of the dispatch
def ends(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +n: Nat, +vs: B.Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +e: {Fs.Works(m, cs) == Tn.Loop(n, vs, u) : Tn.Mst()}, +t: Fr.Tail(N.Prog.two(g), cs, u), +v0u: S.View.of(u, 0n, N.Prog.two(g), v), +sh: Fs.Shares(v, cs), h: After(g, fx, s, n, vs, v, u)) -> Lasts(g, fx, s, m, cs, u):
  match h:
    case Inl{h}:
      Inl{ends.on(g, fx, s, m, cs, n, vs, v, u, fw, e, t, v0u, h)}
    case Inr{h}:
      Inr{(v, ((v0u, (t, sh)), past.from(g, fx, s, Fs.Works(m, cs), Tn.Loop(n, vs, u), v, u, e, h)))}

def came.zero(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +y: S.Cpu, +v: Mm.Buffers, h: B.Came(True{}, g, fx, s, y, v)) -> S.Control.is(v, 0, 0) & B.Came(True{}, g, fx, s, y, v):
  ((+st, q), r) = h
  (st, ((st, q), r))

# the lane comes to a call in this dispatch, or is behind one
def behind(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +n: Nat, +fw: A.Fits(N.Prog.two(g)), +e: {Fs.Works(m, cs) == Tn.Loop(n, ws, u) : Tn.Mst()}, rn: B.Runs(ws, N.Prog.two(g), y, i), le: Gc.Le(1n+U32.to_nat(i), n),
  +vw: S.View.of(u, 0n, N.Prog.two(g), v), t: Fr.Tail(N.Prog.two(g), cs, u), +sh: Fs.Shares(v, cs), st: S.Control.is(v, 0, 0), uses: Ca.Uses(n, g, fx, s), x: Ca.Stands(g, fx, s, y, v)) -> Lasts(g, fx, s, m, cs, u):
  ends(g, fx, s, m, cs, n, ws, v, u, fw, e, t, vw, sh, turns(n, g, fx, s, i, ws, y, v, u, uses, fw, le, rn, vw, st, x))

def arrives.of(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +n: Nat, uses: @+k: Nat -> Ca.Uses(k, g, fx, s), +fw: A.Fits(N.Prog.two(g)), +e: {Fs.Works(m, cs) == Tn.Loop(n, ws, u) : Tn.Mst()}, +rn: B.Runs(ws, N.Prog.two(g), y, i), +le: Gc.Le(1n+U32.to_nat(i), n),
  +vw: S.View.of(u, 0n, N.Prog.two(g), v), +t: Fr.Tail(N.Prog.two(g), cs, u), +sh: Fs.Shares(v, cs), +st: S.Control.is(v, 0, 0), h: Gc.Alt(Ca.Stands(g, fx, s, y, v), Ca.Over(g, fx, s, y, v))) -> Lasts(g, fx, s, m, cs, u):
  match h:
    case Inl{x}:
      behind(g, fx, s, m, cs, ws, y, v, u, i, n, fw, e, rn, le, vw, t, sh, st, uses(n), x)
    case Inr{o}:
      Inr{(v, ((vw, (t, sh)), (ws, (y, (v, (u, (n, ((e, (Inl{(i, (rn, le))}, (st, ((Tn.same.refl(N.Prog.two(g), v), (({==}, {==}), ({==}, {==}))), Tn.held.refl(N.Prog.two(g), u, v, vw))))), o))))))))}

def whole(+v: Mm.Buffers, +cs: Mm.Buffers, sh: Fs.Shares(v, cs), h: Mn.Whole(cs, 2)) -> Mn.Whole(v, 2):
  (_, (_, +s2)) = sh
  (+n, (+e, p)) = h
  (n, (Equal.trans(Ca.Mu(), W.Size(v, 2), W.Size(cs, 2), Some{n}, s2, e), p))

def kept.code(+v: Mm.Buffers, +cs: Mm.Buffers, h: Fs.Shares(v, cs)) -> {Mm.Buffers.at(v, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}:
  (e, _) = h
  e

def home(+g: N.Prog, +fx: Sx.Fix, +v: Mm.Buffers, +u: Mm.Buffers, +cs: Mm.Buffers, +vw: S.View.of(u, 0n, N.Prog.two(g), v), co: B.Code.there(g, fx, cs), +sh: Fs.Shares(v, cs), mm: B.Memory(v), wh: Mn.Whole(cs, 2)) -> Ca.Home(g, fx, v):
  (Ca.there(g, fx, cs, v, kept.code(v, cs, sh), co), (Ri.sized(N.Prog.two(g), u, v, vw), (mm, whole(v, cs, sh, wh))))

def comes.home(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +y: S.Cpu, +v: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), h: Ca.Home(g, fx, v), av: S.Control.is(v, 5, 0), a: S.Control.is(v, 0, 0) & B.Came(True{}, g, fx, s, y, v)) -> S.Control.is(v, 0, 0) & Gc.Alt(Ca.Stands(g, fx, s, y, v), Ca.Over(g, fx, s, y, v)):
  (co, m) = h
  (st, c) = a
  (st, Cm.came(g, fx, s, y, v, fw, co, m, av, c))

def arrives(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +n: Nat, uses: @+k: Nat -> Ca.Uses(k, g, fx, s), +fw: A.Fits(N.Prog.two(g)), +e: {Fs.Works(m, cs) == Tn.Loop(n, ws, u) : Tn.Mst()}, +rn: B.Runs(ws, N.Prog.two(g), y, i), +le: Gc.Le(1n+U32.to_nat(i), n),
  +vw: S.View.of(u, 0n, N.Prog.two(g), v), +t: Fr.Tail(N.Prog.two(g), cs, u), +sh: Fs.Shares(v, cs), h: S.Control.is(v, 0, 0) & Gc.Alt(Ca.Stands(g, fx, s, y, v), Ca.Over(g, fx, s, y, v))) -> Lasts(g, fx, s, m, cs, u):
  (+st, x) = h
  arrives.of(g, fx, s, m, cs, ws, y, v, u, i, n, uses, fw, e, rn, le, vw, t, sh, st, x)

# LAW. uses: of the law of a turn, for each number of them: the steps since the call and the passes that are left
def comes(+o: B.Says, +g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +r: U32, +w0: Nat, +m: Nat, +cs: Mm.Buffers, uses: @+n: Nat -> Ca.Uses(n, g, fx, s), co: B.Code.there(g, fx, cs), wh: Mn.Whole(cs, 2), +fw: A.Fits(N.Prog.two(g)), h: Fs.Comes(o, g, fx, s, r, w0, m, cs)) -> Sigma<Mm.Buffers, u => S.Control.is(u, 5, 0) & Lasts(g, fx, s, m, cs, u)>:
  (+ws, (+y, (+v, (+u, (+i, (+n, ((+e, ((rn, le), (((+vw, (+t, +sh)), _), (mm, (_, (_, (_, +f5))))))), a))))))) = h
  (u, (five.of(v, u, viewed(N.Prog.two(g), v, u, vw), f5), arrives(g, fx, s, m, cs, ws, y, v, u, i, n, uses, fw, e, rn, le, vw, t, sh, comes.home(g, fx, s, y, v, fw, home(g, fx, v, u, cs, vw, co, sh, mm, wh), f5, came.zero(g, fx, s, y, v, a)))))

# A dispatch that begins behind a call
# ------------------------------------

# the first lane finds its registers z in its slice, and no question is open
def Waits(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +cs: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, v => Gc.And(Ca.Stands(g, fx, s, z, v), Gc.And(S.Cpu.saved(z, v), Gc.And(S.View.of(cs, 0n, N.Prog.two(g), v), S.Control.is(v, 0, 0))))))

def tail.refl(+two: Nat, +cs: Mm.Buffers) -> Fr.Tail(two, cs, cs):
  Bh.both(Nat.sub(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), Sl.Slice.links(two)), cs, 0, Sl.Slice.links(two))

def placed(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Ca.Stands(g, fx, s, z, v)) -> S.Placed(z):
  (_, (p, _)) = h
  p

# LAW. n: the turns after the first one, as the host wrote them
def starts(+g: N.Prog, +fx: Sx.Fix, +s: Fl.Step, +m: Nat, +cs: Mm.Buffers, +n: U32, uses: @+i: Nat -> Ca.Uses(i, g, fx, s), +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(1n+U32.to_nat(n), m), r2: S.Control.is(cs, 2, n), r4: {Me.Read(cs, 3, 4) == Some{Gr.U(N.Prog.two(g))} : Ca.Mu()}, h: Waits(g, fx, s, cs)) -> Lasts(g, fx, s, m, cs, cs):
  (+z, (+v, (+x, (sd, (+vw, +st))))) = h
  +two = N.Prog.two(g)
  arrives.of(g, fx, s, m, cs, Fs.Vs(z, two, n), z, v, cs, n, m, uses, fw, Fs.works(m, cs, Fs.Vs(z, two, n), Fs.start(z, two, n, v, cs, fw, vw, sd, placed(g, fx, s, z, v, x), r2, r4)), Fs.runs(z, two, n), le, vw, tail.refl(two, cs), Fs.shares.view(two, v, cs, vw), st, Inl{x})

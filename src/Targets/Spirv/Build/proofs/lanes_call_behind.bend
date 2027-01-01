# From a call to the state behind it, in the module of many lanes
# ===============================================================
#
# Came of ./lanes_boots.bend says that the lane was at a call some steps ago, and that the way from there ends at buffers e that may differ from those of the lane in the word 5 (Fives). LAW behind: at e the turn goes on behind the call (Fresh), or
# it is over there (Over). No answer of the host waits there, for the word 5 is its high half, and the lane may have another one.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_solo_call.bend as Ca
import ./lanes_solo_came.bend as Sc
import ./lanes_fives.bend as Fi

# LAW. e: where the way ends, v: the buffers of the lane
def Behind.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+z: S.Cpu -> @+v: Mm.Buffers -> Ca.Home(g, fx, v) -> A.Fits(N.Prog.two(g)) -> B.Came(True{}, g, fx, s, z, v) -> Hp.Ex(Mm.Buffers, e => Gc.And(B.Fives(N.Prog.two(g), e, v), Gc.Alt(Ca.Fresh(g, fx, s, z, e), Ca.Over(g, fx, s, z, e))))

def went(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +e: Mm.Buffers, co: Ca.Home(g, fx, e), h: Gc.Alt(Ca.Fresh.walk(g, fx, s, z, e), Ca.Over.walk(g, fx, s, z, e))) -> Gc.Alt(Ca.Fresh(g, fx, s, z, e), Ca.Over(g, fx, s, z, e)):
  match h:
    case Inl{h}:
      Inl{(co, h)}
    case Inr{+h}:
      Inr{(co, (Ca.over.zero(g, fx, s, z, e, h), h))}

def on(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), co: Ca.Home(g, fx, v), +v0: Mm.Buffers, +e: Mm.Buffers, pl: S.Placed(z), +x: B.Fives(N.Prog.two(g), e, v), +rd: Qu.Rides(N.Prog.two(g), v0, e), a: B.Arrives(g, fx, s, z, v0)) -> Gc.Alt(Ca.Fresh(g, fx, s, z, e), Ca.Over(g, fx, s, z, e)):
  went(g, fx, s, z, e, Fi.home(g, fx, e, v, f, x, co), Ca.over.on(g, fx, s, z, v0, e, f, rd, Ca.entered(g, fx, s, z, v0, pl, Ca.rides.size(N.Prog.two(g), v0, e, rd, Fi.size(N.Prog.two(g), e, v, f, x)), a)))

def came(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, co: Ca.Home(g, fx, v), +f: A.Fits(N.Prog.two(g)), h: B.Came(True{}, g, fx, s, z, v)) -> Hp.Ex(Mm.Buffers, e => Gc.And(B.Fives(N.Prog.two(g), e, v), Gc.Alt(Ca.Fresh(g, fx, s, z, e), Ca.Over(g, fx, s, z, e)))):
  (_, (+z0, (+v0, ((+pl, (+e, (+x, (+r, (+hs, ((+b, +rd), +t)))))), a)))) = h
  +q = {Equal.sym(S.Cpu, z, z0, Sc.still(r, False{}, N.Prog.two(g), z0, v0, z, e, hs, b, t)) : {z0 == z : S.Cpu}}
  (e, (x, on(g, fx, s, z, v, f, co, v0, e, (%q : S.Placed(_); pl), x, rd, (%q : B.Arrives(g, fx, s, _, v0); a))))

# LAW
def behind() -> Behind.law():
  +g => +fx => +s => +z => +v => co => +f => h => came(g, fx, s, z, v, co, f, h)

# For those who need only what the two cases have in common
# ---------------------------------------------------------

# Stood of ./lanes_solo_call.bend, and no answer of the host waits
def Stood(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(S.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Ca.Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Hp.Ex(Mm.Buffers, e => Gc.And(Gc.And(Ca.Called(g, s, c), Gc.And(Ca.Space(g, fx, m, x, e), Gc.And(Ca.Places(g, m, x, e), Ca.Walk.read(g, c, m, x, hs, z, e)))), Qu.Rides(N.Prog.two(g), e, v))))))))

def Ends(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, e => Gc.And(B.Fives(N.Prog.two(g), e, v), Stood(g, fx, s, z, e)))

def stood(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Gc.Alt(Ca.Fresh(g, fx, s, z, v), Ca.Over(g, fx, s, z, v))) -> Stood(g, fx, s, z, v):
  match h:
    case Inl{Tuple{_, Tuple{p, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{Tuple{Tuple{a, Tuple{b, Tuple{d, _}}}, r}, rd}}}}}}}}}:
      (p, (c, (m, (x, (hs, (e, (((a, (b, d)), r), rd)))))))
    case Inr{Tuple{_, Tuple{_, Tuple{p, Tuple{+r, Tuple{+m, Tuple{+x, Tuple{+e, Tuple{Tuple{a, Tuple{Tuple{sp, pl}, Tuple{_, Tuple{Tuple{+scan, +size}, Tuple{+w, calls}}}}}, rd}}}}}}}}}:
      (p, (Ss.Call.done{r}, (m, (x, (Nil{}, (e, ((a, (sp, (pl, (scan, (z, (e, (w, (0n, (((scan, size), calls), ({==}, ({==}, (Ca.cpu.self(z, Gr.U(N.Prog.two(g))), {==})))))))))))), rd)))))))

def ends.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Hp.Ex(Mm.Buffers, e => Gc.And(B.Fives(N.Prog.two(g), e, v), Gc.Alt(Ca.Fresh(g, fx, s, z, e), Ca.Over(g, fx, s, z, e))))) -> Ends(g, fx, s, z, v):
  match h:
    case Tuple{+e, Tuple{x, a}}:
      (e, (x, stood(g, fx, s, z, e, a)))

# LEMMA
def ends(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, co: Ca.Home(g, fx, v), +f: A.Fits(N.Prog.two(g)), h: B.Came(True{}, g, fx, s, z, v)) -> Ends(g, fx, s, z, v):
  ends.of(g, fx, s, z, v, behind()(g)(fx)(s)(z)(v)(co)(f)(h))

# Walked of ./lanes_solo_call.bend, and no answer waits
def Walked(+g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Gc.And(Gc.And(N.Calls.in(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), N.Since(j, 0n, g, x0, u, z, v, False{}, hs))))))

# LEMMA. The walk as the state says it
def since(+g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, h: Ca.Walk.read(g, c, m, x, hs, z, v)) -> Walked(g, c, m, x, hs, z, v):
  (_, (+x0, (+u, (+w, (+j, (a, k)))))) = h
  (x0, (u, (w, (j, (a, Ca.goes.within(j, False{}, False{}, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, k))))))

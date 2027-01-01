# Lent.law, from what the state says at the turn
# ==============================================
#
# LAW lent: Lent.law of ./lanes_fails_kind.bend (the state by its parts), from one premise.
# PREMISE Turn.law: the turn gives its value to a frame. w is the word of this frame, with the frames js, and the variable YL is its low half. The word at place i of the watched ones, xs, has the frames gs, one more than the b frames that waited below the call, and the variable Watch is its low half.
#   It follows from the next turn (Next.law of ./lanes_next_turn.bend), from Looks (number 20 of handover/worker/round.txt: what Watch is) and from Frames.new (number 34: where a new frame is).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Nop
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/refs.bend as Rf
import ../../../../Shared/proofs/numop.bend as Q
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ./lanes_fail_writes.bend as Fw
import ./lanes_fails_kind.bend as Fk
import ./lanes_fails_law.bend as Fa
import ./lanes_inside_law.bend as I
import ./lanes_now.bend as N
import ./lanes_stay_kind.bend as Skd
import ./lanes_lane.bend as L
import ./lanes_meets.bend as Mt
import ./lanes_state.bend as S
import ./lanes_halt_frames.bend as Hf
import ./lanes_more_count.bend as Mc
import ./lanes_next_over.bend as Ov
import ./lanes_place_fresh.bend as Fr
import ./lanes_place_one.bend as One
import ./lanes_place_law.bend as Pw

def Vs() -> Data:
  List<&2, U32>

# the frames and the words
def Frames(+js: S.Frames(), +gs: S.Frames(), +b: Nat, +i: Nat, +xs: Fr.Words(), +m: Fr.Words(), +w: Nt.Wd) -> Data:
  Gc.And(Gc.And({One.Len(gs) == 1n+b : Nat}, Gc.Alt(Gc.Le(One.Len(js), b), Mt.Lacks(xs, w))), Gc.And(Fr.Held(js, m, w), Fr.Held(gs, m, One.At(xs, i))))

# their halves in the variables
def Halves(+n: Lr.Nums, +w: Nt.Wd, +x: Nt.Wd, +vs: Vs()) -> Data:
  Gc.And(Hp.Ex(U32, y => Hp.Ex(U32, h => Gc.And(S.Vars.has(vs, Ma.YL(), y), Lr.Is(n, w, y, h)))), Hp.Ex(U32, v => Hp.Ex(U32, h => Gc.And(S.Vars.has(vs, G.Watch(), v), Lr.Is(n, x, v, h)))))

def Tells(+vs: Vs()) -> Data:
  Hp.Ex(Lr.Nums, n => Hp.Ex(S.Frames(), js => Hp.Ex(S.Frames(), gs => Hp.Ex(Nat, b => Hp.Ex(Nat, i => Hp.Ex(Fr.Words(), xs => Hp.Ex(Fr.Words(), m => Hp.Ex(Nt.Wd, w => Gc.And(Frames(js, gs, b, i, xs, m, w), Halves(n, w, One.At(xs, i), vs))))))))))

# PREMISE
def Turn.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+w: Skd.Cells() -> Fk.Ri(h, a) -> I.Wide(h) -> Fk.Old(h, x, u, a, i, w) -> @+m: Me.St -> Fa.Headed(h, x, m) -> Fa.Lent(C.St.vs(m)) -> @+j: U32 -> L.Var(x, G.Join(), j) -> {U32.is_eq(j, 0) == False{} : Bool} ->
    S.Vars.has(C.St.vs(m), Ma.Code(), Fw.Goto()) -> @+z: U32 -> S.Vars.has(C.St.vs(m), Ma.XHi(), z) -> {U32.is_eq(z, 1920) == False{} : Bool} -> Tells(C.St.vs(m)) & Fk.Ri(h, a)

# The halves
# ----------

def fit.if(b: Bool, +q: Bool, +w: Nt.Wd, +e: {q == b : Bool}, h: {Nt.Op.fit(q, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {q == True{} : Bool}:
  match b e:
    case True{} +e:
      e
    case False{} +e:
      Empty.absurd({q == True{} : Bool}, K.none.some(Nt.Wd, Empty, w, (%e : {Nt.Op.fit(_, w) == Some{w} : Maybe<&2, Nt.Wd>}; h)))

def low.ptr(n: Lr.Nums, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +y: U32, +h: U32, r: Lr.Is(n, Nt.Wd.ptr{t, d, a, o}, y, h)) -> Gc.And({y == Cd.Low8(a) : U32}, {Nt.Nat.fits8(a) == True{} : Bool}):
  match n r:
    case Lr.Nums{_, _, _} Tuple{Tuple{+f, _}, Tuple{+e, _}}:
      (e, fit.if(Nt.Nat.fits8(a), Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, o}, {==}, f))

def times.step(+k: Nat, +a: Nat, +b: Nat, e: {Q.times2(1n+k, a) == Q.times2(1n+k, b) : Nat}) -> {Q.times2(k, a) == Q.times2(k, b) : Nat}:
  Ov.halves(Q.times2(k, a), Q.times2(k, b), Equal.trans(Nat, Nat.double(Q.times2(k, a)), Q.times2(1n+k, a), Nat.double(Q.times2(k, b)), Q.times2.out(k, a), Equal.trans(Nat, Q.times2(1n+k, a), Q.times2(1n+k, b), Nat.double(Q.times2(k, b)), e, Equal.sym(Nat, Nat.double(Q.times2(k, b)), Q.times2(1n+k, b), Q.times2.out(k, b)))))

def adr.of(+a: Nat, +b: Nat, +fa: {Nt.Nat.fits8(a) == True{} : Bool}, +fb: {Nt.Nat.fits8(b) == True{} : Bool}, +e: {Cd.Low8(a) == Cd.Low8(b) : U32}) -> {a == b : Nat}:
  times.step(0n, a, b, times.step(1n, a, b, times.step(2n, a, b, Mc.nat.same(Q.times2(3n, a), Q.times2(3n, b), Rf.fits8.fits(a, fa), Rf.fits8.fits(b, fb),
    Equal.trans(U32, Gr.U(Q.times2(3n, a)), Cd.Low8(a), Gr.U(Q.times2(3n, b)), Equal.sym(U32, Cd.Low8(a), Gr.U(Q.times2(3n, a)), Ce.low8.u(a)), Equal.trans(U32, Cd.Low8(a), Cd.Low8(b), Gr.U(Q.times2(3n, b)), e, Ce.low8.u(b)))))))

def Low(+y: U32, +a: Nat) -> Data:
  Gc.And({y == Cd.Low8(a) : U32}, {Nt.Nat.fits8(a) == True{} : Bool})

def adr.two(+w: Nt.Wd, +x: Nt.Wd, +y: U32, +t: Nt.Cell, +d: Bool, +p: Nat, +o: Bool, +t2: Nt.Cell, +d2: Bool, +q: Nat, +o2: Bool, +e1: {w == Nt.Wd.ptr{t, d, p, o} : Nt.Wd}, +e2: {x == Nt.Wd.ptr{t2, d2, q, o2} : Nt.Wd}, a: Low(y, p), b: Low(y, q)) -> {Sm.ptr.adr(w) == Sm.ptr.adr(x) : Nat}:
  match a b:
    case Tuple{+l1, +f1} Tuple{+l2, +f2}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, p, o}, e1) : {Sm.ptr.adr(_) == Sm.ptr.adr(x) : Nat}
      %Equal.sym(Nt.Wd, x, Nt.Wd.ptr{t2, d2, q, o2}, e2) : {p == Sm.ptr.adr(_) : Nat}
      adr.of(p, q, f1, f2, Equal.trans(U32, Cd.Low8(p), y, Cd.Low8(q), Equal.sym(U32, y, Cd.Low8(p), l1), l2))

def adr.same(+n: Lr.Nums, +w: Nt.Wd, +x: Nt.Wd, +y: U32, +h: U32, +k: U32, +pw: Hf.Points(w), +px: Hf.Points(x), +a: Lr.Is(n, w, y, h), +b: Lr.Is(n, x, y, k)) -> Fr.Same(w, x):
  (+t, (+d, (+p, (+o, +e1)))) = pw
  (+t2, (+d2, (+q, (+o2, +e2)))) = px
  ((pw, px), adr.two(w, x, y, t, d, p, o, t2, d2, q, o2, e1, e2, low.ptr(n, t, d, p, o, y, h, (%e1 : Lr.Is(n, _, y, h); a)), low.ptr(n, t2, d2, q, o2, y, k, (%e2 : Lr.Is(n, _, y, k); b))))

# The value goes to another frame
# -------------------------------

def other.if(q: Bool, +y: U32, +v: U32, +e: {U32.is_eq(y, v) == q : Bool}, no: {y == v : U32} -> Empty) -> {U32.is_eq(y, v) == False{} : Bool}:
  match q e:
    case False{} +e:
      e
    case True{} +e:
      Empty.absurd({U32.is_eq(y, v) == False{} : Bool}, no(Nop.eq.of(y, v, e)))

def other.no(+n: Lr.Nums, +js: S.Frames(), +gs: S.Frames(), +b: Nat, +i: Nat, +xs: Fr.Words(), +m: Fr.Words(), +w: Nt.Wd, +y: U32, +h: U32, +v: U32, +k: U32, +n1: {One.Len(gs) == 1n+b : Nat}, +fr: Gc.Alt(Gc.Le(One.Len(js), b), Mt.Lacks(xs, w)), +h1: Fr.Held(js, m, w), +h2: Fr.Held(gs, m, One.At(xs, i)), +a: Lr.Is(n, w, y, h), +c: Lr.Is(n, One.At(xs, i), v, k), +e: {y == v : U32}) -> Empty:
  One.apart(js, gs, b, i, xs, m, w, n1, h1, h2, fr, adr.same(n, w, One.At(xs, i), y, h, k, One.points(js, m, w, h1), One.points(gs, m, One.At(xs, i), h2), a, (%Equal.sym(U32, y, v, e) : Lr.Is(n, One.At(xs, i), _, k); c)))

def past(+vs: Vs(), t: Tells(vs)) -> Pw.Past(vs):
  match t:
    case Tuple{+n, Tuple{+js, Tuple{+gs, Tuple{+b, Tuple{+i, Tuple{+xs, Tuple{+m, Tuple{+w, Tuple{Tuple{Tuple{+n1, +fr}, Tuple{+h1, +h2}}, Tuple{Tuple{+y, Tuple{+h, Tuple{+hy, +a}}}, Tuple{+v, Tuple{+k, Tuple{+hv, +c}}}}}}}}}}}}}:
      (y, (v, (hy, (hv, other.if(U32.is_eq(y, v), y, v, {==}, e => other.no(n, js, gs, b, i, xs, m, w, y, h, v, k, n1, fr, h1, h2, a, c, e))))))

def given(+vs: Vs(), -A: Type, t: Tells(vs) & A) -> Pw.Past(vs) & A:
  (t, a) = t
  (past(vs, t), a)

# LAW
def lent(turn: Turn.law()) -> Fk.Lent.law():
  +h => +x => +u => +a => +i => +w => ri => +le => +o => +m => +e => +lt => +j => +hj => +nj => +hc => +z => +hz => +nz => given(C.St.vs(m), Fk.Ri(h, a), turn(h)(x)(u)(a)(i)(w)(ri)(le)(o)(m)(e)(lt)(j)(hj)(nj)(hc)(z)(hz)(nz))

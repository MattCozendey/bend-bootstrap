# The way from the input to the first call of a turn: First.law
# =============================================================
#
# First.law of ./lanes_done_parts.bend, whole, from four parts. Each one is a way of its own (Legs of ./lanes_part_join.bend), for a way that ends at the first call of a turn:
#
#   Blank.law   with no bytes the host is not asked again: from the length to the place of an input of no bytes, or there is no memory. The run of Rt.alloc is that of Takes.law
#   Calls.law   the two instructions of Turn.out that call Rt.run
#   Runs.law    the run of Rt.run up to the first function of the program; or Flow is stuck there, and the run is before its return with "none"
#   None.law    from this return to the status 6
#
# LEMMA first: First.law.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_begin.bend as Tb
import ../../../../Compiler/Select/proofs/own/deep.bend as Dd
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../Link/impl.bend as Lk
import ../../Link/proofs/block.bend as Lb
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/ins.bend as I
import ../../Model/shared/memory.bend as Mm
import ./lane_done_way.bend as Dl
import ./lanes_block.bend as Bl
import ./lanes_boots.bend as B
import ./lanes_done_parts.bend as Dp
import ./lanes_done_steps.bend as Dn
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_part_way.bend as Pw
import ./lanes_says.bend as Sy
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

# a way that ends at the first call of a turn. An answer of the host may wait at its start
def Pa(+z: X.Fixed) -> Dw.Part:
  Dw.Part.of(z, True{}, True{})

# the turns of one run of the runtime, with an input of n bytes
def Runs.turns(+x: Ss.Fix, +n: Nat) -> Nat:
  +fs = Bl.Lane.fs(x)
  Wy.Most.of(Wy.Marked.most(fs), Nat.add(4n, Nat.add(n, Gc.Steps(Dn.Max()))), fs)

def env(+z: X.Fixed, +ds: List<&2, Nat>) -> I.Env:
  Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)

# The places between the parts
# ----------------------------

# the place in Turn.out behind the call of Rt.run
def Behind() -> Nat:
  9n

# a run of the runtime at the depth 1 comes back behind i instructions of Turn.out, with the locals vs
def Saved(+ev: I.Env, +i: Nat, +vs: Words(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, pc => Hp.Ex(Bool, bank => Hp.Ex(U32, kc => Gc.And(Fr.Calls([Fr.Saved{pc, bank, vs}], I.Env.n(I.Env.at(ev, Lk.Fn.turn())), I.Env.top(ev), v), Lb.Block(Dp.Turn.code(i), I.Env.n(I.Env.at(ev, Lk.Fn.turn())), v, pc, kc)))))

# what each place says of the buffers
def Held(+z: X.Fixed, +v: Mm.Buffers) -> Data:
  Gc.And(N.Scan.none(v, N.Prog.two(X.Fixed.g(z))), Gc.And(Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v), Gc.And(Dp.Both(v), B.Regs.there(v))))

# THE LANE BEGINS Rt.run, and the input x is in the memory at a
def Begun(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ss.T(Op.Next.is_good(f)), Held(z, v)), Hp.Ex(List<&2, Nat>, ds => Hp.Ex(Ls.Lane(), l => Hp.Ex(Nat, w => Hp.Ex(Words(), us => Hp.Ex(Words(), m => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, pg => Hp.Ex(List<&2, Gc.Spot>, new => Hp.Ex(List<&2, Gc.Spot>, old => Hp.Ex(Nat, a =>
    Gc.And(Gc.And(Wy.Begins(env(z, ds), I.St{m, Dl.Regs(r, us), pg}, Nt.Fn.rt{Rt.Rt.run()}, Tb.Run.locals(a, Dp.Len(x)), d, v), Saved(env(z, ds), Behind(), [Nt.Wd.num{Dp.Len(x)}, Nt.Wd.adr{a}], v)), Gc.And(Dp.Room(z, env(z, ds), l, w, us, m, r, pg, new, old, v),
      Dd.Input.is(Ls.at(l, r, pg), N.Prog.layout(X.Fixed.g(z)), Gc.Lim.none{}, Dn.Max(), Op.Next.tree(f), x, a, Hp.Turned.goes{[Nt.Wd.adr{a}], m, r, Dp.Eng(pg), new, old}))))))))))))))

# THE RUN IS OVER, and it gives "none": the next turn is its return
def Nothing(+z: X.Fixed, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Held(z, v), Hp.Ex(List<&2, Nat>, ds => Hp.Ex(I.St, st => Hp.Ex(Words(), vs => Gc.And(Wy.Returns(env(z, ds), st, Nt.Status.none(), d, v), Saved(env(z, ds), Behind(), vs, v))))))

def Blank.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +y: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.Alt(Dp.Short(z, u), Gc.And({y == False{} : Bool}, Dp.Has(z, f, Nil{}, e, u)))

def Calls.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +y: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And({y == False{} : Bool}, Begun(z, f, x, e, u))

# the lane at the first call
def Called(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And({N.Enters(X.Fixed.g(z), e) == True{} : Bool}, Gc.And(N.Counted(u), B.Regs.there(u))) & B.Arrives(X.Fixed.g(z), X.Fixed.x(z), X.Start(f, x), e, u)

def Runs.goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +y: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Either<Gc.And(Gc.And({y == False{} : Bool}, N.Stuck(X.Fixed.g(z), X.Start(f, x))), Nothing(z, e, u)), Called(z, f, x, e, u)>

# THE PARTS
# ---------

# LAW, open. PARTS: up to the address this is the way of Takes.law
def Blank.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+xs: X.Bs() -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, Nil{}), xs) -> Dp.Told(z, f, Nil{}, d, v) ->
    Pj.Legs(+y => +e => +u => Blank.goal(z, f, y, e, u), Pa(z), True{}, Nat.add(8n, Runs.turns(X.Fixed.x(z), 0n)), d, v)

# LAW, open. b: an answer of the host waits
def Calls.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+b: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Dp.Has(z, f, x, d, v) ->
    Pj.Legs(+y => +e => +u => Calls.goal(z, f, x, y, e, u), Pa(z), b, 2n, d, v)

# LAW, open
def Runs.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, x), xs) -> Begun(z, f, x, d, v) ->
    Pj.Legs(+y => +e => +u => Runs.goal(z, f, x, y, e, u), Pa(z), False{}, Runs.turns(X.Fixed.x(z), Dp.Len(x)), d, v)

# LAW, open
def None.law() -> Type:
  @+z: X.Fixed -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Nothing(z, d, v) -> Pj.Legs(_ => _ => +u => S.Control.is(u, 0, 6), Pa(z), False{}, 12n, d, v)

# One behind the other
# --------------------

def Goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes()) -> Bool -> S.Cpu -> Mm.Buffers -> Type:
  _ => +e => +u => Dp.First.goal(z, f, x, e, u)

def le.trans(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(a, b), g: Gc.Le(b, c)) -> Gc.Le(a, c):
  K.le.trans(a, b, c, h, g)

# more turns are allowed
def gone.wide(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +k: Nat, +le: Gc.Le(n, k), +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, h: Pj.Gone(P, p, waits, n, group, as, d, v, zh, vh)) -> Pj.Gone(P, p, waits, k, group, as, d, v, zh, vh):
  (+bs, h1) = h
  (+e, h2) = h1
  (+u, h3) = h2
  (+b, h4) = h3
  (((al, (+lt, +ce)), +ran), x) = h4
  (bs, (e, (u, (b, (((al, (le.trans(Wy.Turns(bs), n, k, lt, le), ce)), ran), x)))))

def wide(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +k: Nat, +le: Gc.Le(n, k), +d: S.Cpu, +v: Mm.Buffers, h: Pj.Legs(P, p, waits, n, d, v)) -> Pj.Legs(P, p, waits, k, d, v):
  +group => +as => +last => +zh => +vh => +ca => +sg => gone.wide(P, p, waits, n, k, le, group, as, d, v, zh, vh, h(group)(as)(last)(zh)(vh)(ca)(sg))

def six(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +u: Mm.Buffers, +e: S.Cpu, +sk: N.Stuck(X.Fixed.g(z), X.Start(f, x)), h: S.Control.is(u, 0, 6)) -> Dp.First.goal(z, f, x, e, u):
  Inl{Inr{(h, sk)}}

def ended(none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +fi: X.Fixed.fine(z), +y: Bool, +e: S.Cpu, +u: Mm.Buffers, h: Runs.goal(z, f, x, y, e, u)) -> Pj.Legs(Goal(z, f, x), Pa(z), y, 12n, e, u):
  match h:
    case Inl{Tuple{Tuple{+ey, +sk}, +no}}:
      %Equal.sym(Bool, y, False{}, ey) : Pj.Legs(Goal(z, f, x), Pa(z), _, 12n, e, u)
      Pj.join(_ => _ => +u1 => S.Control.is(u1, 0, 6), Goal(z, f, x), Pa(z), False{}, 12n, 0n, e, u, none(z)(e)(u)(fi)(no), +b1 => +e1 => +u1 => k => Pj.stay(Goal(z, f, x), Pa(z), b1, 0n, e1, u1, six(z, f, x, u1, e1, sk, k)))
    case Inr{c}:
      Pj.stay(Goal(z, f, x), Pa(z), y, 12n, e, u, Inr{c})

def ran(runs: Runs.law(), none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +t: L.Turn.at(z, X.Start(f, x), xs), +fi: X.Fixed.fine(z), +y: Bool, +e: S.Cpu, +u: Mm.Buffers, h: Calls.goal(z, f, x, y, e, u)) -> Pj.Legs(Goal(z, f, x), Pa(z), y, Nat.add(Runs.turns(X.Fixed.x(z), Dp.Len(x)), 12n), e, u):
  match h:
    case Tuple{+ey, +b}:
      %Equal.sym(Bool, y, False{}, ey) : Pj.Legs(Goal(z, f, x), Pa(z), _, Nat.add(Runs.turns(X.Fixed.x(z), Dp.Len(x)), 12n), e, u)
      Pj.join(+y1 => +e1 => +u1 => Runs.goal(z, f, x, y1, e1, u1), Goal(z, f, x), Pa(z), False{}, Runs.turns(X.Fixed.x(z), Dp.Len(x)), 12n, e, u, runs(z)(f)(x)(xs)(e)(u)(t)(b), +y1 => +e1 => +u1 => k => ended(none, z, f, x, fi, y1, e1, u1, k))

# from the input in the memory
def Has.turns(+z: X.Fixed, +x: Dp.Bytes()) -> Nat:
  Nat.add(2n, Nat.add(Runs.turns(X.Fixed.x(z), Dp.Len(x)), 12n))

def has(calls: Calls.law(), runs: Runs.law(), none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +t: L.Turn.at(z, X.Start(f, x), xs), +fi: X.Fixed.fine(z), +b: Bool, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Has(z, f, x, d, v)) -> Pj.Legs(Goal(z, f, x), Pa(z), b, Has.turns(z, x), d, v):
  Pj.join(+y => +e => +u => Calls.goal(z, f, x, y, e, u), Goal(z, f, x), Pa(z), b, 2n, Nat.add(Runs.turns(X.Fixed.x(z), Dp.Len(x)), 12n), d, v, calls(z)(f)(x)(b)(d)(v)(fi)(h), +y => +e => +u => k => ran(runs, none, z, f, x, xs, t, fi, y, e, u, k))

# The number of turns
# -------------------

def le.has(+r: Nat) -> Gc.Le(Nat.add(2n, Nat.add(r, 12n)), Nat.add(Nu.n35(), Nat.add(r, r))):
  Li.le([r], Nil{}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{12n}}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})

def le.told(+r: Nat) -> Gc.Le(Nat.add(Nat.add(8n, r), Nat.add(2n, Nat.add(r, 12n))), Nat.add(Nu.n35(), Nat.add(r, r))):
  Li.le([r], Nil{}, Li.E.a{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{12n}}}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})

# From the input
# --------------

def fine.of(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), t: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (fi, _) = t
  fi

def blank(calls: Calls.law(), runs: Runs.law(), none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +t: L.Turn.at(z, X.Start(f, Nil{}), xs), +y: Bool, +e: S.Cpu, +u: Mm.Buffers, h: Blank.goal(z, f, y, e, u)) -> Pj.Legs(Goal(z, f, Nil{}), Pa(z), y, Has.turns(z, Nil{}), e, u):
  match h:
    case Inl{+s}:
      Pj.stay(Goal(z, f, Nil{}), Pa(z), y, Has.turns(z, Nil{}), e, u, Inl{Inl{s}})
    case Inr{Tuple{_, +k}}:
      has(calls, runs, none, z, f, Nil{}, xs, t, fine.of(z, X.Start(f, Nil{}), xs, t), y, e, u, k)

def told(blanks: Blank.law(), calls: Calls.law(), runs: Runs.law(), none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +t: L.Turn.at(z, X.Start(f, Nil{}), xs), +d: S.Cpu, +v: Mm.Buffers, +h: Dp.Told(z, f, Nil{}, d, v)) -> Pj.Legs(Goal(z, f, Nil{}), Pa(z), True{}, Dn.Takes.turns(X.Fixed.x(z), 0n), d, v):
  wide(Goal(z, f, Nil{}), Pa(z), True{}, Nat.add(Nat.add(8n, Runs.turns(X.Fixed.x(z), 0n)), Has.turns(z, Nil{})), Dn.Takes.turns(X.Fixed.x(z), 0n), le.told(Runs.turns(X.Fixed.x(z), 0n)), d, v,
    Pj.join(+y => +e => +u => Blank.goal(z, f, y, e, u), Goal(z, f, Nil{}), Pa(z), True{}, Nat.add(8n, Runs.turns(X.Fixed.x(z), 0n)), Has.turns(z, Nil{}), d, v, blanks(z)(f)(xs)(d)(v)(t)(h),
      +y => +e => +u => k => blank(calls, runs, none, z, f, xs, t, y, e, u, k)))

def legs(blanks: Blank.law(), calls: Calls.law(), runs: Runs.law(), none: None.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +t: L.Turn.at(z, X.Start(f, x), xs), h: Dp.Ready(z, f, x, d, v)) -> Pj.Legs(Goal(z, f, x), Pa(z), True{}, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v):
  match h:
    case Inl{+k}:
      wide(Goal(z, f, x), Pa(z), True{}, Has.turns(z, x), Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), le.has(Runs.turns(X.Fixed.x(z), Dp.Len(x))), d, v, has(calls, runs, none, z, f, x, xs, t, fine.of(z, X.Start(f, x), xs, t), True{}, d, v, k))
    case Inr{Tuple{+e, +k}}:
      %Equal.sym(Dp.Bytes(), x, Nil{}, e) : Pj.Legs(Goal(z, f, _), Pa(z), True{}, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(_)), d, v)
      told(blanks, calls, runs, none, z, f, xs, (%e : L.Turn.at(z, X.Start(f, _), xs); t), d, v, (%e : Dp.Told(z, f, _, d, v); k))

# LEMMA
def first(blanks: Blank.law(), calls: Calls.law(), runs: Runs.law(), none: None.law()) -> Dp.First.law():
  +z => +f => +x => +xs => +d => +v => +t => h => Pw.way(e => u => Dp.First.goal(z, f, x, e, u), True{}, True{}, z, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v, legs(blanks, calls, runs, none, z, f, x, xs, d, v, t, h))

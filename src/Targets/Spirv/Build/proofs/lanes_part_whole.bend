# The three open laws of Turn.out, whole
# ======================================
#
# Of ./lanes_done_parts.bend: LAW Said.law, LAW Takes.law and LAW First.law, each from parts that are named here and OPEN. A part is Legs of ./lanes_part_join.bend: a way with a bound for its turns.
#
#   Said    Done.law: from Call.done the run of Rt.done ends, and the lane is behind the call of Rt.run in Turn.out (Left).   Ends.law: from there to what the turn gives
#   Takes   Gets.law: Rt.alloc gets a place for the input (Got), or there is no memory.   Puts.law: from there to the question for the bytes
#   First   Gets.law, for no bytes.   Skip.law: with no bytes there is no question.   Runs.law: Rt.run up to the first call of the turn
#
# The bounds: one run of Native takes Fb turns at most, and the code of Turn.out around it a few.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/done_spec.bend as Dsp
import ../../../../Compiler/Select/proofs/own/last.bend as Lst
import ../../../../Compiler/Select/proofs/own/last_alloc.bend as Las
import ../../../../Compiler/Select/proofs/run_open.bend as Op
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Link/proofs/ins.bend as I
import ../../Model/shared/memory.bend as Mm
import ./lane_done_way.bend as Dl
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_steps.bend as Dn
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_part_way.bend as Pw
import ./lanes_solo_call.bend as Ca
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# The bounds
# ----------

def Fb(+x: Ss.Fix, +fuel: Nat) -> Nat:
  +fs = Bl.Lane.fs(x)
  Wy.Most.of(Wy.Marked.most(fs), Nat.add(4n, fuel), fs)

def Done.fb(+z: X.Fixed, +r: Fl.Val) -> Nat:
  Fb(X.Fixed.x(z), Dsp.Done.steps(Dn.Max(), r))

def Takes.fb(+z: X.Fixed, +x: Dp.Bytes()) -> Nat:
  Fb(X.Fixed.x(z), Nat.add(Dp.Len(x), Gc.Steps(Dn.Max())))

# The places
# ----------

def env(+z: X.Fixed, +ds: List<&2, Nat>) -> I.Env:
  Dp.Env(X.Fixed.g(z), X.Fixed.x(z), ds)

# the first instruction behind the call of Rt.run, and the first one behind the test of what Rt.alloc gave
def Behind() -> Nat:
  9n

def Tested() -> Nat:
  4n

# no answer waits
def Rests(-P: (S.Cpu -> Mm.Buffers -> Data), +b: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And({b == False{} : Bool}, P(e)(u))

# the lane goes on in Turn.out behind i instructions, and asks nothing
def Goes.on(+z: X.Fixed, +ds: List<&2, Nat>, +i: Nat, +ws: Dp.Words(), +st: I.St, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Dp.Code.at(env(z, ds), i, ws, st, d, v), Gc.And(N.Scan.none(v, N.Prog.two(X.Fixed.g(z))), Gc.And(Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v), Gc.And(Dp.Both(v), S.Control.is(v, 0, 0)))))

# the first word of the memory names these bytes. They are none, or they are behind the base of the first lane
def Reads(+st: I.St, +x: Dp.Bytes()) -> Data:
  match st:
    case I.St{+m, _, +pg}:
      Gc.And({Nt.Mem.read(m, pg, Nt.Mem.get(m, 0n)) == Some{x} : Maybe<&2, Dp.Bytes()>}, Hp.Ex(Nat, a => Hp.Ex(Nat, n => Gc.And({Nt.Mem.get(m, 0n) == Nt.Wd.slot{a, n} : Nt.Wd}, Dp.Past(U32.from_nat(a), U32.from_nat(n))))))

# the function k of the next turn is in the memory, and the heap is as between two turns
def Kept(+z: X.Fixed, +ds: List<&2, Nat>, +k: Fl.Val, +st: I.St, +v: Mm.Buffers) -> Data:
  Gc.And(Ss.T(Op.Next.is_good(Some{k})), Hp.Ex(Lst.Lane(), l => Hp.Ex(Nat, w => Hp.Ex(Dp.Words(), us => Hp.Ex(Dp.Words(), m => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, pg => Hp.Ex(List<&2, Gc.Spot>, new => Hp.Ex(List<&2, Gc.Spot>, old =>
    Gc.And({st == I.St{m, Dl.Regs(r, us), pg} : I.St}, Gc.And(Dp.Room(z, env(z, ds), l, w, us, m, r, pg, new, old, v), Ow.Holds(Lst.own(l), Op.Next.tree(Some{k}), m, new, old, Gc.Regs.next(r)))))))))))))

def Left.turn(t: Fs.Turn, +z: X.Fixed, +ds: List<&2, Nat>, +w: Nt.Wd, +st: I.St, +v: Mm.Buffers) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Gc.And({w == Nt.Status.ok() : Nt.Wd}, Reads(st, out))
    case Fs.Turn.ask{+req, +k}:
      Gc.And({w == Nt.Status.more() : Nt.Wd}, Gc.And(Reads(st, req), Kept(z, ds, k, st, v)))
    case Fs.Turn.none{}:
      {w == Nt.Status.none() : Nt.Wd}
    case _:
      Empty

# THE TURN IS OVER: w is the status of its run, in the local 2
def Left(+z: X.Fixed, +r: Fl.Val, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Nat>, ds => Hp.Ex(Nt.Wd, a => Hp.Ex(Nt.Wd, b => Hp.Ex(Nt.Wd, w => Hp.Ex(I.St, st =>
    Gc.And(Goes.on(z, ds, Behind(), [a, b, w], st, d, v), Gc.Alt(Gc.And({w == Nt.Status.memory() : Nt.Wd}, {Dp.Free(z) == False{} : Bool}), Left.turn(Fs.Val.turn(r), z, ds, w, st, v))))))))

# THERE IS A PLACE a FOR THE INPUT x, in the memory m0, behind the base of the first lane. m: this memory with the bytes of x in it
def Got(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Ss.T(Op.Next.is_good(f)), Hp.Ex(List<&2, Nat>, ds => Hp.Ex(Lst.Lane(), l => Hp.Ex(Nat, w => Hp.Ex(Dp.Words(), us => Hp.Ex(Dp.Words(), m0 => Hp.Ex(Dp.Words(), m => Hp.Ex(Gc.Regs, r => Hp.Ex(Nat, pg => Hp.Ex(Nat, pg0 => Hp.Ex(List<&2, Gc.Spot>, old => Hp.Ex(Nat, a => Gc.And(Dp.Past(U32.from_nat(a), U32.from_nat(Dp.Len(x))),
    Gc.And(Goes.on(z, ds, Tested(), [Nt.Wd.num{Dp.Len(x)}, Nt.Wd.adr{a}], I.St{m0, Dl.Regs(r, us), pg}, d, v), Gc.And(Dp.Room(z, env(z, ds), l, w, us, m0, r, pg, Nil{}, old, v),
      Las.Goes(Gc.Lim.none{}, l, N.Prog.layout(X.Fixed.g(z)), Dp.Max(), us, Dp.Eng(pg0), Op.Next.tree(f), x, a, Lm.St(m0, r, Dp.Eng(pg), us), m, r, Dp.Eng(pg), old))))))))))))))))

# THE PARTS, open
# ---------------

def Part(+z: X.Fixed, +call: Bool, +waits: Bool) -> Dw.Part:
  Dw.Part.of(z, call, waits)

# LAW, open. As Said.law, up to the end of the run of Rt.done
def Done.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+xs: X.Bs() -> @+r: Fl.Val -> @+m: Dp.Words() -> @+x: S.Space -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, s, xs) -> Ca.Home(X.Fixed.g(z), X.Fixed.x(z), v) -> Ca.At(X.Fixed.g(z), X.Fixed.x(z), s, Ss.Call.done{r}, m, x, d, v) ->
    Pj.Legs(+b => +e => +u => Rests(y => w => Left(z, r, y, w), b, e, u), Part(z, False{}, False{}), False{}, Nat.add(Done.fb(z, r), Done.fb(z, r)), d, v)

# LAW, open
def Ends.law() -> Type:
  @+z: X.Fixed -> @+r: Fl.Val -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Left(z, r, d, v) -> Pj.Legs(_ => e => u => Dp.Said.goal(z, r, e, u), Part(z, False{}, False{}), False{}, Nu.n35(), d, v)

# LAW, open. From the length of an input to a place for it. The first turn reads the answer of the host
def Gets.law() -> Type:
  @+z: X.Fixed -> @+call: Bool -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, x), xs) -> Dp.Told(z, f, x, d, v) ->
    Pj.Legs(+b => +e => +u => Gc.Alt(Dp.Short(z, u), Rests(y => w => Got(z, f, x, y, w), b, e, u)), Part(z, call, True{}), True{}, Nat.add(10n, Takes.fb(z, x)), d, v)

# LAW, open. The question for the bytes
def Puts.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Gc.Le(1n, Dp.Len(x)) -> Got(z, f, x, d, v) ->
    Pj.Legs(_ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), False{}, 10n, d, v)

# LAW, open. For no bytes the code goes on to the call of Rt.run
def Skip.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+d: S.Cpu -> @+v: Mm.Buffers -> X.Fixed.fine(z) -> Got(z, f, Nil{}, d, v) ->
    Pj.Legs(+b => +e => +u => Rests(y => w => Dp.Has(z, f, Nil{}, y, w), b, e, u), Part(z, True{}, True{}), False{}, 10n, d, v)

# LAW, open. waits: behind the question for the bytes the answer of the host waits
def Runs.law() -> Type:
  @+z: X.Fixed -> @+f: Maybe<&2, Fl.Val> -> @+x: Dp.Bytes() -> @+xs: X.Bs() -> @+waits: Bool -> @+d: S.Cpu -> @+v: Mm.Buffers -> L.Turn.at(z, X.Start(f, x), xs) -> Dp.Has(z, f, x, d, v) ->
    Pj.Legs(_ => e => u => Dp.First.goal(z, f, x, e, u), Part(z, True{}, True{}), waits, Nat.add(10n, Takes.fb(z, x)), d, v)

# The laws
# --------

# more turns are allowed
def more.of(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +m: Nat, +le: Gc.Le(n, m), +group: Bool, +as: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, h: Pj.Gone(P, p, waits, n, group, as, d, v, zh, vh)) -> Pj.Gone(P, p, waits, m, group, as, d, v, zh, vh):
  (+bs, h1) = h
  (+e, h2) = h1
  (+u, h3) = h2
  (+b, h4) = h3
  (((al, (+l, ce)), ra), x) = h4
  (bs, (e, (u, (b, (((al, (K.le.trans(Wy.Turns(bs), n, m, l, le), ce)), ra), x)))))

def more(-P: (Bool -> S.Cpu -> Mm.Buffers -> Type), +p: Dw.Part, +waits: Bool, +n: Nat, +m: Nat, +le: Gc.Le(n, m), +d: S.Cpu, +v: Mm.Buffers, h: Pj.Legs(P, p, waits, n, d, v)) -> Pj.Legs(P, p, waits, m, d, v):
  +group => +as => +last => +zh => +vh => ca => sg => more.of(P, p, waits, n, m, le, group, as, d, v, zh, vh, h(group)(as)(last)(zh)(vh)(ca)(sg))

def fine(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), h: L.Turn.at(z, s, xs)) -> X.Fixed.fine(z):
  (a, _) = h
  a

# Said
# ----

def ends(all: Ends.law(), +z: X.Fixed, +r: Fl.Val, +b: Bool, +e: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), h: Rests(y => w => Left(z, r, y, w), b, e, u)) -> Pj.Legs(_ => e => u => Dp.Said.goal(z, r, e, u), Part(z, False{}, False{}), b, Nu.n35(), e, u):
  (+q, l) = h
  %Equal.sym(Bool, b, False{}, q) : Pj.Legs(_ => e => u => Dp.Said.goal(z, r, e, u), Part(z, False{}, False{}), _, Nu.n35(), e, u)
  all(z)(r)(e)(u)(fi)(l)

def said.turns(+z: X.Fixed, +r: Fl.Val) -> {Nat.add(Nat.add(Done.fb(z, r), Done.fb(z, r)), Nu.n35()) == Dn.Said.turns(X.Fixed.x(z), r) : Nat}:
  K.add.comm(Nat.add(Done.fb(z, r), Done.fb(z, r)), Nu.n35())

# LAW
def said.law(one: Done.law(), two: Ends.law()) -> Dp.Said.law():
  +z => +s => +xs => +r => +m => +x => +d => +v => +tu => ho => at =>
    Pw.way(e => u => Dp.Said.goal(z, r, e, u), False{}, False{}, z, Dn.Said.turns(X.Fixed.x(z), r), d, v,
      %said.turns(z, r) : Pj.Legs(_ => e => u => Dp.Said.goal(z, r, e, u), Part(z, False{}, False{}), False{}, _, d, v)
      Pj.join(+b => +e => +u => Rests(y => w => Left(z, r, y, w), b, e, u), _ => e => u => Dp.Said.goal(z, r, e, u), Part(z, False{}, False{}), False{}, Nat.add(Done.fb(z, r), Done.fb(z, r)), Nu.n35(), d, v, one(z)(s)(xs)(r)(m)(x)(d)(v)(tu)(ho)(at),
        +b => +e => +u => h => ends(two, z, r, b, e, u, fine(z, s, xs, tu), h)))

# Takes
# -----

def takes.le(+a: Nat) -> Gc.Le(Nat.add(Nat.add(10n, a), 10n), Nat.add(Nu.n35(), Nat.add(a, a))):
  Li.le([a], Nil{}, Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.v{0n}}, Li.E.k{10n}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})

def puts(all: Puts.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +b: Bool, +e: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +le: Gc.Le(1n, Dp.Len(x)), h: Gc.Alt(Dp.Short(z, u), Rests(y => w => Got(z, f, x, y, w), b, e, u))) ->
  Pj.Legs(_ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), b, 10n, e, u):
  match h:
    case Inl{+s}:
      Pj.stay(_ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), b, 10n, e, u, Inl{s})
    case Inr{Tuple{+q, +g}}:
      %Equal.sym(Bool, b, False{}, q) : Pj.Legs(_ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), _, 10n, e, u)
      all(z)(f)(x)(e)(u)(fi)(le)(g)

# LAW
def takes.law(one: Gets.law(), two: Puts.law()) -> Dp.Takes.law():
  +z => +f => +x => +xs => +d => +v => +tu => +le => to =>
    Pw.way(e => u => Dp.Takes.goal(z, f, x, e, u), False{}, True{}, z, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v,
      more(_ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), True{}, Nat.add(Nat.add(10n, Takes.fb(z, x)), 10n), Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), takes.le(Takes.fb(z, x)), d, v,
        Pj.join(+b => +e => +u => Gc.Alt(Dp.Short(z, u), Rests(y => w => Got(z, f, x, y, w), b, e, u)), _ => e => u => Dp.Takes.goal(z, f, x, e, u), Part(z, False{}, True{}), True{}, Nat.add(10n, Takes.fb(z, x)), 10n, d, v,
          one(z)(False{})(f)(x)(xs)(d)(v)(tu)(to), +b => +e => +u => h => puts(two, z, f, x, b, e, u, fine(z, X.Start(f, x), xs, tu), le, h))))

# First
# -----

def First.end(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes()) -> Bool -> S.Cpu -> Mm.Buffers -> Type:
  _ => e => u => Dp.First.goal(z, f, x, e, u)

def has.le(+a: Nat) -> Gc.Le(Nat.add(10n, a), Nat.add(Nu.n35(), Nat.add(a, a))):
  Li.le([a], Nil{}, Li.E.a{Li.E.k{10n}, Li.E.v{0n}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})

def told.le(+a: Nat) -> Gc.Le(Nat.add(Nat.add(10n, a), Nat.add(10n, Nat.add(10n, a))), Nat.add(Nu.n35(), Nat.add(a, a))):
  Li.le([a], Nil{}, Li.E.a{Li.E.a{Li.E.k{10n}, Li.E.v{0n}}, Li.E.a{Li.E.k{10n}, Li.E.a{Li.E.k{10n}, Li.E.v{0n}}}}, Li.E.a{Li.E.k{Nu.n35()}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}, Unit{}, {==})

def runs(all: Runs.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +b: Bool, +e: S.Cpu, +u: Mm.Buffers, +tu: L.Turn.at(z, X.Start(f, Nil{}), xs), h: Rests(y => w => Dp.Has(z, f, Nil{}, y, w), b, e, u)) ->
  Pj.Legs(First.end(z, f, Nil{}), Part(z, True{}, True{}), b, Nat.add(10n, Takes.fb(z, Nil{})), e, u):
  (_, g) = h
  all(z)(f)(Nil{})(xs)(b)(e)(u)(tu)(g)

# no bytes, and there is a place for them
def skips(one: Skip.law(), two: Runs.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +xs: X.Bs(), +b: Bool, +e: S.Cpu, +u: Mm.Buffers, +tu: L.Turn.at(z, X.Start(f, Nil{}), xs), h: Gc.Alt(Dp.Short(z, u), Rests(y => w => Got(z, f, Nil{}, y, w), b, e, u))) ->
  Pj.Legs(First.end(z, f, Nil{}), Part(z, True{}, True{}), b, Nat.add(10n, Nat.add(10n, Takes.fb(z, Nil{}))), e, u):
  match h:
    case Inl{+s}:
      Pj.stay(First.end(z, f, Nil{}), Part(z, True{}, True{}), b, Nat.add(10n, Nat.add(10n, Takes.fb(z, Nil{}))), e, u, Inl{Inl{s}})
    case Inr{Tuple{+q, +g}}:
      %Equal.sym(Bool, b, False{}, q) : Pj.Legs(First.end(z, f, Nil{}), Part(z, True{}, True{}), _, Nat.add(10n, Nat.add(10n, Takes.fb(z, Nil{}))), e, u)
      Pj.join(+b => +e => +u => Rests(y => w => Dp.Has(z, f, Nil{}, y, w), b, e, u), First.end(z, f, Nil{}), Part(z, True{}, True{}), False{}, 10n, Nat.add(10n, Takes.fb(z, Nil{})), e, u,
        one(z)(f)(e)(u)(fine(z, X.Start(f, Nil{}), xs, tu))(g), +b2 => +e2 => +u2 => h2 => runs(two, z, f, xs, b2, e2, u2, tu, h2))

def told(all: Gets.law(), one: Skip.law(), two: Runs.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +e: {x == Nil{} : Dp.Bytes()}, +tu: L.Turn.at(z, X.Start(f, x), xs), +to: Dp.Told(z, f, x, d, v)) ->
  Pj.Legs(First.end(z, f, x), Part(z, True{}, True{}), True{}, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v):
  +tu0 = {(%e : L.Turn.at(z, X.Start(f, _), xs); tu) : L.Turn.at(z, X.Start(f, Nil{}), xs)}
  +to0 = {(%e : Dp.Told(z, f, _, d, v); to) : Dp.Told(z, f, Nil{}, d, v)}
  +a = Takes.fb(z, Nil{})
  %Equal.sym(Dp.Bytes(), x, Nil{}, e) : Pj.Legs(First.end(z, f, _), Part(z, True{}, True{}), True{}, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(_)), d, v)
  more(First.end(z, f, Nil{}), Part(z, True{}, True{}), True{}, Nat.add(Nat.add(10n, a), Nat.add(10n, Nat.add(10n, a))), Dn.Takes.turns(X.Fixed.x(z), Dp.Len(Nil{})), told.le(a), d, v,
    Pj.join(+b => +e => +u => Gc.Alt(Dp.Short(z, u), Rests(y => w => Got(z, f, Nil{}, y, w), b, e, u)), First.end(z, f, Nil{}), Part(z, True{}, True{}), True{}, Nat.add(10n, a), Nat.add(10n, Nat.add(10n, a)), d, v,
      all(z)(True{})(f)(Nil{})(xs)(d)(v)(tu0)(to0), +b => +e => +u => h => skips(one, two, z, f, xs, b, e, u, tu0, h)))

def ready(all: Gets.law(), one: Skip.law(), two: Runs.law(), +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +d: S.Cpu, +v: Mm.Buffers, +tu: L.Turn.at(z, X.Start(f, x), xs), h: Dp.Ready(z, f, x, d, v)) ->
  Pj.Legs(First.end(z, f, x), Part(z, True{}, True{}), True{}, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v):
  match h:
    case Inl{+ha}:
      more(First.end(z, f, x), Part(z, True{}, True{}), True{}, Nat.add(10n, Takes.fb(z, x)), Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), has.le(Takes.fb(z, x)), d, v, two(z)(f)(x)(xs)(True{})(d)(v)(tu)(ha))
    case Inr{Tuple{+e, +to}}:
      told(all, one, two, z, f, x, xs, d, v, e, tu, to)

# LAW
def first.law(all: Gets.law(), one: Skip.law(), two: Runs.law()) -> Dp.First.law():
  +z => +f => +x => +xs => +d => +v => +tu => re => Pw.way(e => u => Dp.First.goal(z, f, x, e, u), True{}, True{}, z, Dn.Takes.turns(X.Fixed.x(z), Dp.Len(x)), d, v, ready(all, one, two, z, f, x, xs, d, v, tu, re))

# LAW Asks.law
# ============
#
# Of ./lanes_done_parts.bend: the way up to the question for an input. At the start of Turn.out the next turn is that question. Behind the question 3, and at the end of the start of a program, there is a jump to that start before it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/proofs/turn.bend as Tn
import ./lanes_done_parts.bend as Dp
import ./lanes_done_steps.bend as Dn
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_part_asks.bend as Pq
import ./lanes_part_asks_goes.bend as Ag
import ./lanes_part_back.bend as Pk
import ./lanes_part_calm.bend as Cm
import ./lanes_part_grow.bend as Pg
import ./lanes_part_join.bend as Pj
import ./lanes_part_step.bend as Ps
import ./lanes_part_way.bend as Pw
import ./lanes_state.bend as S
import ./lanes_turn_reads.bend as Re
import ./lanes_x2.bend as X

def Parts(+z: X.Fixed) -> Dw.Part:
  Dw.Part.of(z, False{}, False{})

def two.fits(+two: Nat, +v: Mm.Buffers, s: Pq.Still(two, v)) -> Re.Fits(two):
  ((o, _), _) = s
  Ag.two.fits(two, v, o)

def zero.of(+two: Nat, +v: Mm.Buffers, s: Pq.Still(two, v)) -> S.Control.is(v, 0, 0):
  (_, ((a, _), _)) = s
  a

def both.of(+two: Nat, +v: Mm.Buffers, s: Pq.Still(two, v)) -> Ps.Exact(v):
  (_, (_, b)) = s
  b

# what the host did before the turn
def here(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +r: Dp.Rests(z, f, i, d, v), h: Ps.Here(Parts(z), False{}, v, w)) -> Dp.Rests(z, f, i, d, w):
  match h:
    case Inl{e}:
      %Equal.sym(Mm.Buffers, w, v, e) : Dp.Rests(z, f, i, d, _)
      r
    case Inr{Tuple{_, g}}:
      Cm.rests(z, f, i, d, v, w, Pg.move(N.Prog.two(X.Fixed.g(z)), v, w, g), r)

# At the start
# ------------

def start(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, 0n, d, v)) -> Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, 1n, d, v):
  Ps.one(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, d, v, zero.of(N.Prog.two(X.Fixed.g(z)), v, Pq.rests.still(z, f, 0n, d, v, r)), Unit{}, +w => h => Ag.goes(z, f, d, w, here(z, f, 0n, d, v, w, r, h)))

# Before a jump to the start
# --------------------------

def Started(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +b: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Gc.And({b == False{} : Bool}, Dp.Rests(z, f, 0n, e, u))

def jumped.of(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +b: Ps.Exact(v), h: Hp.Ex(S.Cpu, e => Gc.And(Gc.And(Ps.Turn(Parts(z), False{}, d, v, e, v), Ps.Bare.at(d, v)), Dp.Rests(z, f, 0n, e, v)))) -> Ps.Goes(+y => +e => +u => Started(z, f, y, e, u), Parts(z), False{}, d, v):
  (+e, ((t, ba), r)) = h
  (e, (v, ((t, (b, ba)), ({==}, r))))

def jumped(+i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Pk.Back(), rest} : List<&2, Cd.Instr>}, +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, i, d, v)) -> Ps.Goes(+y => +e => +u => Started(z, f, y, e, u), Parts(z), False{}, d, v):
  +s = {Pq.rests.still(z, f, i, d, v, r) : Pq.Still(N.Prog.two(X.Fixed.g(z)), v)}
  jumped.of(z, f, d, v, both.of(N.Prog.two(X.Fixed.g(z)), v, s), Pk.back(Parts(z), False{}, i, rest, ei, z, f, d, v, two.fits(N.Prog.two(X.Fixed.g(z)), v, s), Unit{}, r, Unit{}))

def jump(+i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Pk.Back(), rest} : List<&2, Cd.Instr>}, +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, i, d, v)) -> Pj.Legs(+y => +e => +u => Started(z, f, y, e, u), Parts(z), False{}, 1n, d, v):
  Ps.one(+y => +e => +u => Started(z, f, y, e, u), Parts(z), False{}, d, v, zero.of(N.Prog.two(X.Fixed.g(z)), v, Pq.rests.still(z, f, i, d, v, r)), Unit{}, +w => h => jumped(i, rest, ei, z, f, d, w, here(z, f, i, d, v, w, r, h)))

def start.b(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, h: Started(z, f, b, d, v)) -> Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), b, 1n, d, v):
  (e, +r) = h
  %Equal.sym(Bool, b, False{}, e) : Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), _, 1n, d, v)
  start(z, f, d, v, r)

def again(+i: Nat, +rest: List<&2, Cd.Instr>, +ei: {Dp.Turn.code(i) == Con{Pk.Back(), rest} : List<&2, Cd.Instr>}, +z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, i, d, v)) -> Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, 2n, d, v):
  Pj.join(+y => +e => +u => Started(z, f, y, e, u), +y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, 1n, 1n, d, v, jump(i, rest, ei, z, f, d, v, r), +b => +e => +u => x => start.b(z, f, b, e, u, x))

# more turns are allowed
def wide(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +n: Nat, +m: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, n, d, v)) -> Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, Nat.add(n, m), d, v):
  Pj.join(+y => +e => +u => Ag.Goal(z, f, y, e, u), +y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, n, m, d, v, h, +b => +e => +u => x => Pj.stay(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), b, m, e, u, x))

def turns.at(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Wants(z, f, d, v)) -> Pj.Legs(+y => +e => +u => Ag.Goal(z, f, y, e, u), Parts(z), False{}, Dn.Asks.turns(X.Fixed.x(z)), d, v):
  match h:
    case Inl{+r}:
      wide(z, f, 1n, Nat.sub(Dn.Asks.turns(X.Fixed.x(z)), 1n), d, v, start(z, f, d, v, r))
    case Inr{Inl{+r}}:
      wide(z, f, 2n, Nat.sub(Dn.Asks.turns(X.Fixed.x(z)), 2n), d, v, again(Dp.Again(), Dp.Turn.code(16n), {==}, z, f, d, v, r))
    case Inr{Inr{+r}}:
      wide(z, f, 2n, Nat.sub(Dn.Asks.turns(X.Fixed.x(z)), 2n), d, v, again(Dp.Enter(), Tn.Out.xs(Lk.Stop(5, Lk.End())), {==}, z, f, d, v, r))

# LAW
def asks.law() -> Dp.Asks.law():
  +z => +f => +d => +v => _ => h => Pw.way(e => u => Dp.Asks.goal(z, f, e, u), False{}, False{}, z, Dn.Asks.turns(X.Fixed.x(z)), d, v, turns.at(z, f, d, v, h))

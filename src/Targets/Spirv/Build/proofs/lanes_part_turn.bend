# One turn of a way
# =================
#
# For the laws of ./lanes_done_parts.bend, in the form Legs of ./lanes_part_join.bend. Sure: all that is known of a turn whose instruction pushes no fork and is no mark.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/step.bend as Ms
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/together.bend as To
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_loose.bend as Lo
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/other.bend as Ot
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_over_run.bend as Ov
import ./lanes_pushes.bend as Pu
import ./lanes_sprung.bend as Sp
import ./lanes_solo_turn.bend as St
import ./lanes_ticks.bend as Tk
import ./lanes_track.bend as Tr
import ./lanes_turn_reads.bend as Re
import ./lanes_walk_reads.bend as Wr
import ./lanes_says.bend as Sy

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# No fork
# -------

# the instruction at pc is n
def Op(+v: Mm.Buffers, +pc: U32, +n: U32) -> Data:
  Hp.Ex(U32, c => Gc.And({Me.Read(v, 3, pc) == Some{c} : Mu()}, {U32.and(c, 255) == n : U32}))

def op.of(+two: U32, +v: Mm.Buffers, +pc: U32, -fp: U32, +n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, h: Ms.Ins(two, v, pc, fp, n, e, d, xl, xh, yl, yh)) -> Op(v, pc, n):
  match h:
    case Tuple{+c, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{r, _}, Tuple{Tuple{+o, _}, _}}}}}}}:
      (c, (r, o))

def byte(+c: U32, +k: U32, +n: U32, x: Mu(), +r: {x == Some{c} : Mu()}, +s: {x == Some{k} : Mu()}, o: {U32.and(c, 255) == n : U32}) -> {U32.and(k, 255) == n : U32}:
  %K.some.inj(U32, c, k, Equal.trans(Mu(), Some{c}, x, Some{k}, Equal.sym(Mu(), x, Some{c}, r), s)) : {U32.and(_, 255) == n : U32}
  o

def half.at(+ws: St.Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +pc: U32, +n: U32, +ne: {U32.is_eq(n, 49) == False{} : Bool}, o: Op(v, pc, n), h: Sp.Headed(v, pc, ws)) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()}:
  match o h:
    case Tuple{+c, Tuple{+r, +e}} Tuple{+k, Tuple{+s, +a}}:
      Pu.half.no(ws, u, (%Equal.sym(Mu(), Me.At(U32, ws, Ma.Code(), 0), Some{U32.and(k, 255)}, a) : {Ot.Not(_) == True{} : Bool};
        (%Equal.sym(U32, U32.and(k, 255), n, byte(c, k, n, Me.Read(v, 3, pc), r, s, e)) : {Bool.not(U32.is_eq(_, 49)) == True{} : Bool}; (%Equal.sym(Bool, U32.is_eq(n, 49), False{}, ne) : {Bool.not(_) == True{} : Bool}; {==}))))

def half(+two: Nat, +d: S.Cpu, +pc: U32, +v: Mm.Buffers, +vs: St.Vs(), +ws: St.Vs(), +u: Mm.Buffers, +n: U32, +ne: {U32.is_eq(n, 49) == False{} : Bool}, +o: Op(v, pc, n), f: Tr.From(two, vs, d), +hp: S.Vars.has(vs, Ma.Pc(), pc), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()}:
  (+f, _) = f
  half.at(ws, v, u, pc, n, ne, o, Sp.turned(vs, v, pc, ws, u, Ov.fits.full(vs, f), hp, run))

def no.mark(+v: Mm.Buffers, +pc: U32, +n: U32, +ne: Mk.Is.other(n), o: Op(v, pc, n)) -> {Mk.At(v, pc) == False{} : Bool}:
  (+c, (+r, +e)) = o
  %Equal.sym(Mu(), Me.Read(v, 3, pc), Some{c}, r) : {Mk.Is.mark(_, Me.Read(v, 3, U32.add(pc, 1))) == False{} : Bool}
  Mk.word.no(U32.is_eq(c, 189), c, Me.Read(v, 3, U32.add(pc, 1)), {==}, (%Equal.sym(U32, U32.and(c, 255), n, e) : Mk.Is.other(_); ne))

# No rule
# -------

def or.right(a: Bool, +b: Bool, h: Yes(b)) -> Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def all.in(+x: Nat) -> Yes(Ck.Ok(Ck.Rule.all(), x)):
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : Yes(Bool.or(Bool.and(_, True{}), False{}))
  {==}

def all.out(+x: Nat) -> Yes(Ck.Put.ok(Ck.Rule.all(), x)):
  %Equal.sym(Bool, Nat.is_le(0n, x), True{}, K.le.of_zero(x)) : Yes(Bool.and(_, True{}))
  {==}

def any.one(t: To.Touch) -> Yes(Mo.Touch.may(Ck.Rule.all(), t)):
  match t:
    case To.Touch{False{}, +b, +i}:
      or.right(Bool.not(U32.is_eq(b, 1)), Ck.Ok(Ck.Rule.all(), Mo.Word.of(i)), all.in(Mo.Word.of(i)))
    case To.Touch{True{}, +b, +i}:
      or.right(Bool.not(U32.is_eq(b, 1)), Ck.Put.ok(Ck.Rule.all(), Mo.Word.of(i)), all.out(Mo.Word.of(i)))

def any(ts: To.Touches()) -> Yes(Mo.Touches.may(Ck.Rule.all(), ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Mo.Touch.may(Ck.Rule.all(), t), Mo.Touches.may(Ck.Rule.all(), rest), any.one(t), any(rest))

# The turn
# --------

def Sure(+two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, Nil{}), Gc.And(Hp.Ex(Tr.Vs(), vs => Gc.And(Tr.From(two, vs, d), Gc.And(Sy.May(Gr.U(two), d, St.T0(vs, v)), Gc.And(Yes(Mo.Touches.may(Ck.Rule.all(), St.T0(vs, v))), Yes(Wr.Reads.own(St.T0(vs, v), two, waits)))))), S.Control.is(v, 0, 0)))

def sure.of(+two: Nat, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +r: U32, +l: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc), +ne: {U32.is_eq(n, 49) == False{} : Bool}, +o: Op(v, pc, n),
  +lo: Yes(Lo.Touches.may(Gr.U(two), St.T0(S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v))), +ow: Yes(Wr.Reads.own(St.T0(S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), two, waits)),
  h: Tk.Left(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w})) -> Sure(two, waits, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  (+ws, (+run, +seen)) = h
  +us = {S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)) : St.Vs()}
  +cu = {Tk.cpu(us, S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two), v, Tk.start(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two), v)) : S.Vars.cpu(us, S.Cpu{pc, fp, alt, sp, acc})}
  +fr = {({==}, (cu, {==})) : Tr.From(two, us, S.Cpu{pc, fp, alt, sp, acc})}
  +e = {half(two, S.Cpu{pc, fp, alt, sp, acc}, pc, v, us, ws, w, n, ne, o, fr, {==}, run) : {N.Turn.half(ws, w) == Nil{} : N.Halfs()}}
  ((us, (ws, (fr, (((z0, Inl{Tk.unmarked(us, pc, fp, alt, sp, acc, Gr.U(two), v, cu, pn)}), run), (Tk.cpu(ws, S.Cpu{pc2, fp2, alt2, sp2, acc2}, Gr.U(two), w, (r, (l, seen))), Equal.sym(N.Halfs(), N.Turn.half(ws, w), Nil{}, e)))))),
    ((us, (fr, (Inl{lo}, (any(St.T0(us, v)), ow)))), z0))

def sure.two(+two: Nat, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +r: U32, +l: U32, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +f: Re.Fits(two), +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc), +ne: {U32.is_eq(n, 49) == False{} : Bool}, +o: Op(v, pc, n),
  h: K.P2(T.Is(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w}), My.Fine(Gr.U(two), Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v))) -> Sure(two, waits, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  (i, +may) = h
  +ts = St.T0(S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v)
  +p = {My.pages(ts, Gr.U(two), may) : Yes(Pg.Touches.may(Gr.U(two), ts))}
  sure.of(two, waits, n, pc, fp, alt, sp, acc, v, r, l, pc2, fp2, alt2, sp2, acc2, w, z0, pn, ne, o, Pg.loose(ts, Gr.U(two), p), Re.pages(ts, two, waits, f, p), Tk.left(R.Run(Ma.Turn(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two)), v), T.Kept{r, l, pc2, fp2, alt2, sp2, Gr.U(two), acc2, w}, i))

# LEMMA. An instruction that reads no answer
def sure(+two: Nat, +waits: Bool, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +w: Mm.Buffers, +f: Re.Fits(two), +z0: S.Control.is(v, 0, 0), +pn: Tk.Plain(v, pc), +ne: {U32.is_eq(n, 49) == False{} : Bool}, +o: Op(v, pc, n),
  t: Ms.Turns(Gr.U(two), pc, fp, alt, sp, acc, v, stop, pc2, fp2, alt2, sp2, acc2, w)) -> Sure(two, waits, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cpu{pc2, fp2, alt2, sp2, acc2}, w):
  sure.two(two, waits, n, pc, fp, alt, sp, acc, v, T.Go.run(0, Bool.pick(U32, stop, 0, 0)), T.Go.left(0), pc2, fp2, alt2, sp2, acc2, w, f, z0, pn, ne, o, t(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0))

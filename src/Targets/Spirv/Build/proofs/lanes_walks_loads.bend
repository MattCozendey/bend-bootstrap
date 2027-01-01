# One turn on the way back to a call
# ==================================
#
# The machine loads the words of a call (THE WAY BACK of ./lanes_now.bend). Each turn is one of four instructions, which the state names: a move into the local 2, one argument, two arguments, or the goto into the function of the call. It writes
# slots of the frames only. So one turn leads to the next place, or to the call.
#
# LEMMA turned: one turn from 1 + p turns before the call leads to p turns before it (Came of ./lanes_inside_ahead.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/step.bend as Sp
import ../../Machine/proofs/tail.bend as Tl
import ../../Machine/proofs/fetch.bend as Fe
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_ticks.bend as Ti
import ./lanes_loads.bend as Lo
import ./lanes_loads_turns.bend as Lt
import ./lanes_loads_proof.bend as Lp
import ./lanes_placed.bend as Pd
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_links.bend as Il
import ./lanes_inside_save.bend as Sv
import ./lanes_inside_ahead.bend as Ah
import ./lanes_mark_chosen.bend as Mc
import ./lanes_boots_act.bend as Ba
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_jumps.bend as J
import ./lanes_frame.bend as Le
import ./lanes_walks_head.bend as Hd
import ./lanes_walks_puts.bend as Pu
import ./lanes_walks_view.bend as Vw

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# What is known of the two buffers
# --------------------------------

# u: what the lane left; v: what it has
def Base(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Loads.same(S.Cells.mem(cs), u, v, N.Prog.two(g)), Gc.And(N.Scan.same(u, v, N.Prog.two(g)), S.Control.is(u, 0, 0))), Gc.And(N.Calls.in(u, N.Prog.two(g)), S.Control.is(v, 0, 0)))

# the slice has its size, and the memory its pages
def Room(+two: Nat, +v: Mm.Buffers, +q: Nat) -> Data:
  Gc.And(Gc.And({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, Gc.And({Nm.fits(Nu.n30(), Sl.Slice.size(two)) == True{} : Bool}, Pu.Fits(Nat.add(Sl.Slice.links(two), 128n)))), Gc.And(Wa.Fits16(q), Wa.Pages(v, q)))

def Lane(+g: N.Prog, +vs: Vs(), +x: S.Cpu, +v: Mm.Buffers) -> Data:
  Ti.Row(vs, x, Gr.U(N.Prog.two(g)), v)

# the way, in a program
def Way(g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +y: S.Cpu, +u: Mm.Buffers, +cs: S.Cells, +s: S.Space) -> Data:
  match g:
    case N.Prog{_, +n, _, +top, +two, +ms}:
      N.Loads.way(p, n, ms, top, two, c, k, y, u, cs, s)

# the instruction at pc is no jump, or its frame has flags
def Ins(+g: N.Prog, +pc: U32, +fp: U32, +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, e => Hp.Ex(U32, d => Hp.Ex(U32, x1 => Hp.Ex(U32, x2 => Hp.Ex(U32, y1 => Hp.Ex(U32, y2 => Gc.And(Sp.Ins(Gr.U(N.Prog.two(g)), v, pc, fp, n, e, d, x1, x2, y1, y2), Hd.Sees(Hd.K127(n), y1, y2, v)))))))))

def and.in(-a: Data, -b: Data, -c: Data, h: Gc.And(a, b), z: c) -> Gc.And(a, Gc.And(b, c)):
  (x, y) = h
  (x, (y, z))

# One turn that writes slots
# --------------------------

def came.at(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +u2: Mm.Buffers, +v2: Mm.Buffers, +st: St.Stores(), +y: S.Cpu, +ws: Vs(), +f: Pu.Fits(Nat.add(Sl.Slice.links(N.Prog.two(g)), 128n)), +h: Pu.Slots(st, N.Prog.two(g)), +ru: Pu.Ran(st, u, u2), +rv: Pu.Ran(st, v, v2), b: Base(g, cs, u, v),
  +run: Gt.Runs(Ma.Turn(), 0, 0, vs, v, ws, v2), +cy: S.Vars.cpu(ws, y), +lk: Ah.Looks(vs, more, v), +pl: S.Placed(y), +on: Ah.Comes.on(g, c, k, cs, s, p, y, u2, ws, v2)) -> Ah.Came(1n+p, g, c, k, cs, s, x, u, vs, more, v):
  match b:
    case Tuple{_, Tuple{_, +cv}}:
      +two = N.Prog.two(g)
      +d = {Pu.did(st, v, v2, g, cs, two, {==}, f, h, rv) : Gc.And(Gc.And(Sv.Writes(g, 0n, cs, v, v2), Il.Links(two, v, v2)), Is.Steady(0n, two, v, v2))}
      (ws, (v2, (y, (((((Inl{(run, lk)}, Pu.status(st, v, v2, two, f, h, rv, cv)), (K.p2.fst(Gc.And(Sv.Writes(g, 0n, cs, v, v2), Il.Links(two, v, v2)), Is.Steady(0n, two, v, v2), d), (K.p2.snd(Gc.And(Sv.Writes(g, 0n, cs, v, v2), Il.Links(two, v, v2)), Is.Steady(0n, two, v, v2), d), Unit{}))),
        (u2, on))), Pu.rises(st, v, v2, two, f, h, rv)))))

def on.at(g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +u: Mm.Buffers, +v: Mm.Buffers, +u2: Mm.Buffers, +v2: Mm.Buffers, +st: St.Stores(), +y: S.Cpu, +ws: Vs(), +f: Pu.Fits(Nat.add(Sl.Slice.links(N.Prog.two(g)), 128n)), +h: Pu.Slots(st, N.Prog.two(g)), +ru: Pu.Ran(st, u, u2), +rv: Pu.Ran(st, v, v2), b: Base(g, cs, u, v),
  +cy: S.Vars.cpu(ws, y), +pl: S.Placed(y), way: Way(g, p, c, k, y, u2, cs, s)) -> Ah.Comes.on(g, c, k, cs, s, p, y, u2, ws, v2):
  match g f h b way:
    case N.Prog{_, +n, _, +top, +two, +ms} +f +h Tuple{Tuple{+l, Tuple{+sc, +cu}}, Tuple{+ci, _}} way:
      (((cy, pl), and.in(N.Loads.same(S.Cells.mem(cs), u2, v2, two), N.Scan.same(u2, v2, two), S.Control.is(u2, 0, 0), Pu.same(st, S.Cells.mem(cs), u, v, u2, v2, two, h, ru, rv, l, sc), Pu.status(st, u, u2, two, f, h, ru, cu))), (Pu.calls(st, u, u2, two, f, h, ru, ci), way))

def turn.at(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +u2: Mm.Buffers, +v2: Mm.Buffers, +st: St.Stores(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: Ins(g, pc, fp, v), +ro: Lane(g, vs, S.Cpu{pc, fp, alt, sp, acc}, v), +f: Pu.Fits(Nat.add(Sl.Slice.links(N.Prog.two(g)), 128n)), +h: Pu.Slots(st, N.Prog.two(g)), +ru: Pu.Ran(st, u, u2), +rv: Pu.Ran(st, v, v2), +b: Base(g, cs, u, v),
  +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, t: Ti.Turn(vs, v, Gr.U(N.Prog.two(g)), pc2, fp2, alt2, sp2, acc2, v2), +pl: S.Placed(S.Cpu{pc2, fp2, alt2, sp2, acc2}), way: Way(g, p, c, k, S.Cpu{pc2, fp2, alt2, sp2, acc2}, u2, cs, s)) -> Ah.Came(1n+p, g, c, k, cs, s, x, u, vs, more, v):
  match i t:
    case Tuple{+n, Tuple{+e, Tuple{+d, Tuple{+x1, Tuple{+x2, Tuple{+y1, Tuple{+y2, Tuple{+ins, +ok}}}}}}}} Tuple{+r, Tuple{+l, Tuple{+ws, Tuple{+run, +sn}}}}:
      +two = Gr.U(N.Prog.two(g))
      +y = {S.Cpu{pc2, fp2, alt2, sp2, acc2} : S.Cpu}
      +cy = {Ti.cpu(ws, y, two, v2, (r, (l, sn))) : S.Vars.cpu(ws, y)}
      came.at(g, p, c, k, cs, s, x, vs, more, u, v, u2, v2, st, y, ws, f, h, ru, rv, b, run, cy, Hd.looks(n, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, v, vs, more, Me.St{ws, v2}, ins, ro, run, ok), pl, on.at(g, p, c, k, cs, s, u, v, u2, v2, st, y, ws, f, h, ru, rv, b, cy, pl, way))

# LEMMA
def came(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x: S.Cpu, +vs: Vs(), +more: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +u2: Mm.Buffers, +v2: Mm.Buffers, +st: St.Stores(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: Ins(g, pc, fp, v), +ro: Lane(g, vs, S.Cpu{pc, fp, alt, sp, acc}, v), +f: Pu.Fits(Nat.add(Sl.Slice.links(N.Prog.two(g)), 128n)), +h: Pu.Slots(st, N.Prog.two(g)), +ru: Pu.Ran(st, u, u2), +rv: Pu.Ran(st, v, v2), +b: Base(g, cs, u, v),
  +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, t: Sp.Turns(Gr.U(N.Prog.two(g)), pc, fp, alt, sp, acc, v, False{}, pc2, fp2, alt2, sp2, acc2, v2), +pl: S.Placed(S.Cpu{pc2, fp2, alt2, sp2, acc2}), way: Way(g, p, c, k, S.Cpu{pc2, fp2, alt2, sp2, acc2}, u2, cs, s)) -> Ah.Came(1n+p, g, c, k, cs, s, x, u, vs, more, v):
  turn.at(g, p, c, k, cs, s, x, vs, more, u, v, u2, v2, st, pc, fp, alt, sp, acc, i, ro, f, h, ru, rv, b, pc2, fp2, alt2, sp2, acc2, Ti.turn.row(vs, pc, fp, alt, sp, Gr.U(N.Prog.two(g)), acc, v, pc2, fp2, alt2, sp2, acc2, v2, t, ro), pl, way)

# What the turns have
# -------------------

# of the call
def Stat(+nn: Lr.Nums, +tp: Nat, +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +s: S.Space, +a: Nat, +fw: U32, +ar: U32) -> Data:
  Gc.And(Gc.And({w == N.Call.word(c, Lo.Words(m, a, ar)) : Nt.Wd}, Lr.Place.at(nn, Ss.Call.fn(c), fw)), Gc.And(Gc.And(Lt.Frames(tp), Gc.And(Gc.Le(U32.to_nat(ar), tp), Gc.And(Gc.Le(U32.to_nat(ar), 41n), Lt.Fit(a)))),
    Gc.And(S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), Lo.Words(m, a, ar)), Gc.And(S.Space.is_tight(s), Ah2.Flats(m, N.Pages.most())))))

# of the buffers
def Hold(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat) -> Data:
  Gc.And(Gc.And(Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, u), Gc.And(Vw.Ctl(Nat.double(tp), u, v), Gc.And(Vw.Same1(m, u, v), Sc.Buffer.same(u, v, 3)))), Room(Nat.double(tp), v, q))

def Known(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32) -> Data:
  Gc.And(Gc.And(Stat(nn, tp, c, w, m, shown, s, a, fw, ar), Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)), Gc.And(Base(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, S.Cells{m, shown, ns, ss}, u, v), Lane(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, vs, S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, v)))

def same3(+u: Mm.Buffers, +v: Mm.Buffers, +b3: Sc.Buffer.same(u, v, 3)) -> Bl.Same3(u, v):
  Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(v, 3), b3)

def code(+tp: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b3: Sc.Buffer.same(u, v, 3), h: Fr.Room(u, tp)) -> Fe.At(v, 3, 4, U32.from_nat(Nat.double(tp))):
  (_, e) = h
  Equal.trans(Mu(), Me.Read(v, 3, 4), Me.Read(u, 3, 4), Some{U32.from_nat(Nat.double(tp))}, Bl.same3.read(u, v, 4, same3(u, v, b3)), e)

# LEMMA. The frames are in the slice
def room(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, h: Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)) -> Fr.Room(v, tp):
  match h:
    case Tuple{Tuple{+kp, Tuple{_, Tuple{_, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, _}}, _}}:
      ((Sl.Slice.size(Nat.double(tp)), (sz, (f30, (%Equal.sym(Nat, Nat.double(Fr.Frame.end(tp)), Sl.Slice.links(Nat.double(tp)), Mc.links(tp)) : Gc.Le(_, Sl.Slice.size(Nat.double(tp))); Ba.link.all(Nat.double(tp)))))),
        code(tp, u, v, b3, Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)))

# a place of the two frames is none at 0
def placed(+tp: Nat, +bank: Bool, +v: Mm.Buffers, +h: Gc.Le(1n, tp), +ro: Fr.Room(v, tp)) -> {U32.is_eq(U32.from_nat(Fr.Fp(1n, tp, bank)), 0) == False{} : Bool}:
  +n = Fr.Fp(1n, tp, bank)
  +f = {Fn.small(Nu.n31(), n, {==}, Fr.room.fits(v, tp, n, ro, (%K.add.zero(n) : Gc.Le(1n+_, Fr.Frame.end(tp)); Lt.f.end(tp, bank, 0n, h)))) : Fn.Fits(n)}
  %Equal.sym(U32, U32.from_nat(n), Gr.U(n), Nm.u32.from(n)) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(n), 0), Nat.is_eq(n, 0n), False{}, Fn.eq(n, 0n, f, {==}), Pd.above(n, Fr.fp.ge64(1n, tp, bank)))

def one(+tp: Nat, +t3: Lt.Frames(tp)) -> Gc.Le(1n, tp):
  K.le.trans(1n, 3n, tp, {==}, t3)

# The way after the turn
# ----------------------

def at.of(+p: Nat, +nn: Lr.Nums, +tp: Nat, +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +s: S.Space, +a: Nat, +fw: U32, +ar: U32, +ms: Lw.Marks(), +hf: U32, +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: Nat, +i: Nat, +pc: U32, +xs: List<&2, Cd.Instr>, +u: Mm.Buffers, st: Stat(nn, tp, c, w, m, shown, s, a, fw, ar), +kp: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, u), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), b: Lp.Blk(xs, nn, u, pc), +pl: N.Loads.place(p, k, i, ar, xs, nn, m, tp, a, u)) ->
  N.Loads.at(p, nn, ms, tp, Nat.double(tp), c, w, S.Cpu{pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, u, S.Cells{m, shown, ns, ss}, s):
  match st b:
    case Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, +tf}}} Tuple{+kc, +b}:
      (a, (fw, (hf, (ar, (k, (i, (pc, (xs, (kc, (({==}, (ew, pa)), (({==}, (t3, (tl, (l41, (ei, fa))))), ((ho, tf), (kp, (wd, (b, pl)))))))))))))))

# there is a turn more
def far(p: Nat, +z: Nat, +bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, e: {p == 1n+z : Nat}, h: N.Loads.at(p, nn, ms, tp, Nat.double(tp), c, w, x, u, S.Cells{m, shown, ns, ss}, s)) -> Way(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, p, c, w, x, u, S.Cells{m, shown, ns, ss}, s):
  match p e h:
    case 0n e _:
      K.ft(Way(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, 0n, c, w, x, u, S.Cells{m, shown, ns, ss}, s), Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 0n, 1n+z, e))
    case 1n+_ _ h:
      h

# The instruction
# ---------------

# the operation n is no jump and reads no array
def Off(+n: U32) -> Data:
  Gc.And(Gc.And({U32.is_eq(Hd.K127(n), Ma.Op.number(Ma.Op.jump_one{})) == False{} : Bool}, {U32.is_eq(Hd.K127(n), Ma.Op.number(Ma.Op.jump_two{})) == False{} : Bool}), Gc.And({U32.is_eq(Hd.K127(n), Ma.Op.number(Ma.Op.flat_get{})) == False{} : Bool}, {U32.is_eq(Hd.K127(n), Ma.Op.number(Ma.Op.goto_one{})) == False{} : Bool}))

def sees(+n: U32, +yl: U32, +yh: U32, +v: Mm.Buffers, o: Off(n)) -> Hd.Sees(Hd.K127(n), yl, yh, v):
  match o:
    case Tuple{+a, Tuple{+b, +c}}:
      (a, (b, Vw.no(Gt.Only(J.Jump.is_frame(yh), Le.Flags.read(v, yl)), U32.is_eq(Hd.K127(n), Ma.Op.number(Ma.Op.goto_one{})), c)))

def ins.any(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +pc: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, ok: Hd.Sees(Hd.K127(n), yl, yh, v), h: Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh)) -> Ins(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, pc, U32.from_nat(Lo.F(tp)), v):
  (n, (e, (d, (xl, (xh, (yl, (yh, ((%Nm.u32.from(Nat.double(tp)) : Sp.Ins(_, v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh); h), ok))))))))

def ins.y(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +pc: U32, +n: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, o: Off(n), h: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh)>>) -> Ins(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, pc, U32.from_nat(Lo.F(tp)), v):
  match h:
    case Tuple{+yl, Tuple{+yh, h}}:
      ins.any(bs, nn, y, tp, ms, v, pc, n, e, d, xl, xh, yl, yh, sees(n, yl, yh, v, o), h)

def ins.e(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +pc: U32, +n: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, o: Off(n), h: Sigma<&2, &2, U32, e => Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), n, e, d, xl, xh, yl, yh)>) -> Ins(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, pc, U32.from_nat(Lo.F(tp)), v):
  match h:
    case Tuple{+e, h}:
      ins.any(bs, nn, y, tp, ms, v, pc, n, e, d, xl, xh, yl, yh, sees(n, yl, yh, v, o), h)

# A move
# ------

def Two(+v: Mm.Buffers, +q: Nat, +lo: U32, +hi: U32) -> Data:
  W.Can.two(v, 0, Ls.At(q), lo, hi)

def word.u(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +h: Nat, +lt: Gc.Le(1n+h, U32.to_nat(ar)), kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc)) -> Ls.Has(nn, Nt.Mem.get(m, Nat.add(h, a)), u, 1, Nat.add(h, a)):
  match kn:
    case Tuple{Tuple{_, Tuple{Tuple{+kp, _}, _}}, _}:
      Lp.of.word(nn, ms, m, s, tp, a, fw, hf, ar, u, h, lt, kp)

def move.put(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+h, U32.to_nat(ar)), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 1n+k : Nat}, +ec: {Con{Lo.Moves(h), rest} == Lo.Code(k, i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Lo.Moves(h), rest}, nn, u, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(h, a)), lo, hi), +hv: W.Holds(v, 1, Ls.At(Nat.add(h, a)), lo, hi), cu: Two(u, Nat.add(Lo.F(tp), 2n), lo, hi), cv: Two(v, Nat.add(Lo.F(tp), 2n), lo, hi)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn cu cv:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+u2, +pu} Tuple{+v2, +pv}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      +mi = {Lt.move.ins(nn, tp, a, h, pc, kc, 4294967295, rest, v, lo, hi, rv, t3, fa, Lp.f20(h, ar, lt, l41), Vw.first(tp, u, v, Lo.F(tp), Cd.Low8(a), Fr.fp.ge64(1n, tp, False{}), K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Fr.Frame.end(tp), K.le.right(1n, 1n+Lo.F(tp)), Lp.f1(tp, t3)), ct, Lp.of.adr(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), hv, Bl.block.same3(Con{Lo.Moves(h), rest}, nn, u, v, pc, kc, same3(u, v, b3), hb)) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 6, U32.or(0, U32.from_nat(h)), 2, lo, hi, yl, yh)>>}
      came(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, p, c, w, S.Cells{m, shown, ns, ss}, s, x, vs, more, u, v, u2, v2, Pu.Two(Nat.add(Lo.F(tp), 2n), lo, hi), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, ins.y(bs, nn, y, tp, ms, v, pc, 6, U32.or(0, U32.from_nat(h)), 2, lo, hi, (({==}, {==}), ({==}, {==})), mi), ro, f32, Pu.two.slots(tp, Nat.double(tp), {==}, Nat.add(Lo.F(tp), 2n), lo, hi, Lp.six(tp, False{}, 2n), Lt.f.end(tp, False{}, 2n, t3)), Pu.two.ran(u, Nat.add(Lo.F(tp), 2n), lo, hi, u2, pu), Pu.two.ran(v, Nat.add(Lo.F(tp), 2n), lo, hi, v2, pv), ba, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, Lp.two.is(tp, 4294967295, pc, v, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), v2, Lt.move.turn(tp, h, pc, 4294967295, v, lo, hi, v2, rv, t3, pv, mi)), placed(tp, False{}, v, one(tp, t3), rv), far(p, k, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, S.Cpu{U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, u2, ep, at.of(p, nn, tp, c, w, m, shown, s, a, fw, ar, ms, hf, ns, ss, k, i, U32.add(pc, 4), rest, u2, st, Lp.keep.local(nn, ms, m, s, tp, a, fw, hf, ar, u, lo, hi, u2, t3, pu, kp), ei, Lp.args.stay(nn, ms, m, s, tp, a, fw, hf, ar, i, u, lo, hi, u2, t3, h1, kp, pu, wd), Lp.blk.put(rest, nn, u, U32.add(pc, 4), Nat.add(Lo.F(tp), 2n), lo, hi, u2, pu, Lp.blk.tail(Lo.Moves(h), rest, nn, u, pc, (kc, hb))),
        Inr{(ep, (h, (ec, (lo, (hi, (ir, Lp.local.is(nn, ms, m, s, tp, a, fw, hf, ar, u, lo, hi, u2, t3, kp, pu)))))))})))

def move.has(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+h, U32.to_nat(ar)), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 1n+k : Nat}, +ec: {Con{Lo.Moves(h), rest} == Lo.Code(k, i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Lo.Moves(h), rest}, nn, u, pc, kc), x0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(h, a)), u, 1, Nat.add(h, a))) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn x0:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+lo, Tuple{+hi, Tuple{+ir, +hu}}}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      move.put(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, h, kc, rest, ((st, hd), (ba, ro)), lt, ei, h1, ep, ec, wd, hb, lo, hi, ir, Vw.word(m, u, v, Nat.add(h, a), lo, hi, Vw.there(U32.to_nat(ar), Ss.Call.trees(c), h, m, a, S.Space.lay(s), shown, lt, ho), me, hu), Fr.room.can(u, tp, Nat.add(Lo.F(tp), 2n), lo, hi, ru, Lt.f.end(tp, False{}, 2n, t3)), Fr.room.can(v, tp, Nat.add(Lo.F(tp), 2n), lo, hi, rv, Lt.f.end(tp, False{}, 2n, t3)))

# LEMMA
def move(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+h, U32.to_nat(ar)), +ei: {Nat.add(k, 1n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 1n+k : Nat}, +ec: {Con{Lo.Moves(h), rest} == Lo.Code(k, i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Lo.Moves(h), rest}, nn, u, pc, kc)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  move.has(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, h, kc, rest, kn, lt, ei, h1, ep, ec, wd, hb, word.u(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, h, lt, kn))

# One argument
# ------------

def arg.put(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {2n+i == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 2n : Nat}, +ec: {rest == Lo.Code(0n, 1n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +hv: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), cu: Two(u, Nat.add(Lo.A(tp), i), lo, hi), cv: Two(v, Nat.add(Lo.A(tp), i), lo, hi)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn cu cv:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+u2, +pu} Tuple{+v2, +pv}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      +mi = {Lt.arg.ins(nn, tp, a, i, pc, kc, 4294967295, rest, v, lo, hi, rv, t3, fa, Lp.f20(i, ar, lt, l41), Vw.first(tp, u, v, Lo.F(tp), Cd.Low8(a), Fr.fp.ge64(1n, tp, False{}), K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Fr.Frame.end(tp), K.le.right(1n, 1n+Lo.F(tp)), Lp.f1(tp, t3)), ct, Lp.of.adr(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), hv, Bl.block.same3(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, v, pc, kc, same3(u, v, b3), hb)) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 51, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, yl, yh)>>}
      came(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, p, c, w, S.Cells{m, shown, ns, ss}, s, x, vs, more, u, v, u2, v2, Pu.Two(Nat.add(Lo.A(tp), i), lo, hi), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, ins.y(bs, nn, y, tp, ms, v, pc, 51, U32.or(0, U32.from_nat(i)), U32.from_nat(i), lo, hi, (({==}, {==}), ({==}, {==})), mi), ro, f32, Pu.two.slots(tp, Nat.double(tp), {==}, Nat.add(Lo.A(tp), i), lo, hi, Lp.six(tp, True{}, i), Lt.f.end(tp, True{}, i, h1)), Pu.two.ran(u, Nat.add(Lo.A(tp), i), lo, hi, u2, pu), Pu.two.ran(v, Nat.add(Lo.A(tp), i), lo, hi, v2, pv), ba, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, Lp.two.is(tp, 4294967295, pc, v, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), v2, Lt.arg.turn(tp, i, pc, 4294967295, v, lo, hi, v2, rv, h1, pv, mi)), placed(tp, False{}, v, one(tp, t3), rv), far(p, 1n, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, S.Cpu{U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, u2, ep, at.of(p, nn, tp, c, w, m, shown, s, a, fw, ar, ms, hf, ns, ss, 0n, 1n+i, U32.add(pc, 4), rest, u2, st, Lp.keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, u, lo, hi, u2, t3, h1, pu, kp), ei, Lp.placed(nn, m, a, tp, i, u, lo, hi, u2, ru, h1, pu, ir, wd), Lp.blk.put(rest, nn, u, U32.add(pc, 4), Nat.add(Lo.A(tp), i), lo, hi, u2, pu, Lp.blk.tail(Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest, nn, u, pc, (kc, hb))),
        Inl{(ep, ec)})))

def arg.has(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {2n+i == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 2n : Nat}, +ec: {rest == Lo.Code(0n, 1n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc), x0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), u, 1, Nat.add(i, a))) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn x0:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+lo, Tuple{+hi, Tuple{+ir, +hu}}}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      arg.put(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, h, kc, rest, ((st, hd), (ba, ro)), lt, ei, h1, ep, ec, wd, hb, lo, hi, ir, Vw.word(m, u, v, Nat.add(i, a), lo, hi, Vw.there(U32.to_nat(ar), Ss.Call.trees(c), i, m, a, S.Space.lay(s), shown, lt, ho), me, hu), Fr.room.can(u, tp, Nat.add(Lo.A(tp), i), lo, hi, ru, Lt.f.end(tp, True{}, i, h1)), Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), lo, hi, rv, Lt.f.end(tp, True{}, i, h1)))

# LEMMA
def arg(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +h: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {2n+i == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +ep: {p == 2n : Nat}, +ec: {rest == Lo.Code(0n, 1n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg{}, Cd.Ref.cell{0n, i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  arg.has(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, h, kc, rest, kn, lt, ei, h1, ep, ec, wd, hb, word.u(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, i, lt, kn))

# Two arguments
# -------------

# two lists of writes, one after the other
def ran.app(+as: St.Stores(), +bs: St.Stores(), +v: Mm.Buffers, +w: Mm.Buffers, +z: Mm.Buffers, r: Pu.Ran(as, v, w), t: Pu.Ran(bs, w, z)) -> Pu.Ran(List.append(&2, St.Store, bs, as), v, z):
  (+e, +h) = r
  (+f, +g) = t
  +f2 = {(%e : {z == St.After(bs, _) : Mm.Buffers}; f) : {z == St.After(bs, St.After(as, v)) : Mm.Buffers}}
  (Equal.trans(Mm.Buffers, z, St.After(bs, St.After(as, v)), St.After(List.append(&2, St.Store, bs, as), v), f2, Equal.sym(Mm.Buffers, St.After(List.append(&2, St.Store, bs, as), v), St.After(bs, St.After(as, v)), T.after.app(bs, as, v))), T.there.app(bs, as, v, (%e : St.There(bs, _); g), h))

def slots.app(as: St.Stores(), +bs: St.Stores(), +two: Nat, h: Pu.Slots(as, two), +g: Pu.Slots(bs, two)) -> Pu.Slots(List.append(&2, St.Store, as, bs), two):
  match as h:
    case Nil{} _:
      g
    case Con{St.Store{_, _, _}, rest} Tuple{x, more}:
      (x, slots.app(rest, bs, two, more, g))

def two.put2(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +lt1: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {Nat.add(k, 3n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +h2: Gc.Le(2n+i, tp), +ep: {p == 2n+k : Nat}, +ec: {rest == Lo.Code(k, 2n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +hv: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), +yl: U32, +yh: U32, +jr: Lr.Is(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), yl, yh), +gv: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), +u2: Mm.Buffers, +v2: Mm.Buffers, +pu: W.Put(u, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, u2), +pv: W.Put(v, 0, Ls.At(Nat.add(Lo.A(tp), i)), lo, hi, v2), cu: Two(u2, Nat.add(Lo.A(tp), 1n+i), yl, yh), cv: Two(v2, Nat.add(Lo.A(tp), 1n+i), yl, yh)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn cu cv:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+u3, +qu} Tuple{+v3, +qv}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      +k2 = {Lp.keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, u, lo, hi, u2, t3, h1, pu, kp) : Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, u2)}
      +mi = {Lt.two.ins(nn, tp, a, i, pc, kc, 4294967295, rest, v, lo, hi, rv, t3, fa, Lp.f20(i, ar, lt1, l41), Vw.first(tp, u, v, Lo.F(tp), Cd.Low8(a), Fr.fp.ge64(1n, tp, False{}), K.le.trans(1n+Lo.F(tp), 2n+Lo.F(tp), Fr.Frame.end(tp), K.le.right(1n, 1n+Lo.F(tp)), Lp.f1(tp, t3)), ct, Lp.of.adr(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), hv, yl, yh, gv, Bl.block.same3(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, v, pc, kc, same3(u, v, b3), hb)) : Sigma<&2, &2, U32, ee => Sp.Ins(U32.from_nat(Nat.double(tp)), v, pc, U32.from_nat(Lo.F(tp)), 52, ee, U32.from_nat(i), lo, hi, yl, yh)>}
      came(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, p, c, w, S.Cells{m, shown, ns, ss}, s, x, vs, more, u, v, u3, v3, List.append(&2, St.Store, Pu.Two(Nat.add(Lo.A(tp), 1n+i), yl, yh), Pu.Two(Nat.add(Lo.A(tp), i), lo, hi)), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, ins.e(bs, nn, y, tp, ms, v, pc, 52, U32.from_nat(i), lo, hi, yl, yh, (({==}, {==}), ({==}, {==})), mi), ro, f32, slots.app(Pu.Two(Nat.add(Lo.A(tp), 1n+i), yl, yh), Pu.Two(Nat.add(Lo.A(tp), i), lo, hi), Nat.double(tp), Pu.two.slots(tp, Nat.double(tp), {==}, Nat.add(Lo.A(tp), 1n+i), yl, yh, Lp.six(tp, True{}, 1n+i), Lt.f.end(tp, True{}, 1n+i, h2)), Pu.two.slots(tp, Nat.double(tp), {==}, Nat.add(Lo.A(tp), i), lo, hi, Lp.six(tp, True{}, i), Lt.f.end(tp, True{}, i, h1))), ran.app(Pu.Two(Nat.add(Lo.A(tp), i), lo, hi), Pu.Two(Nat.add(Lo.A(tp), 1n+i), yl, yh), u, u2, u3, Pu.two.ran(u, Nat.add(Lo.A(tp), i), lo, hi, u2, pu), Pu.two.ran(u2, Nat.add(Lo.A(tp), 1n+i), yl, yh, u3, qu)), ran.app(Pu.Two(Nat.add(Lo.A(tp), i), lo, hi), Pu.Two(Nat.add(Lo.A(tp), 1n+i), yl, yh), v, v2, v3, Pu.two.ran(v, Nat.add(Lo.A(tp), i), lo, hi, v2, pv), Pu.two.ran(v2, Nat.add(Lo.A(tp), 1n+i), yl, yh, v3, qv)), ba, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, Lp.two.is(tp, 4294967295, pc, v, U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), v3, Lt.two.turn(tp, i, pc, 4294967295, v, lo, hi, yl, yh, v2, v3, rv, h2, pv, qv, mi)), placed(tp, False{}, v, one(tp, t3), rv), far(p, 1n+k, bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, S.Cpu{U32.add(pc, 4), U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295}, u3, ep, at.of(p, nn, tp, c, w, m, shown, s, a, fw, ar, ms, hf, ns, ss, k, 2n+i, U32.add(pc, 4), rest, u3, st, Lp.keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, 1n+i, u2, yl, yh, u3, t3, h2, qu, k2), ei, Lp.placed(nn, m, a, tp, 1n+i, u2, yl, yh, u3, Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u2, k2), h2, qu, jr, Lp.placed(nn, m, a, tp, i, u, lo, hi, u2, ru, h1, pu, ir, wd)), Lp.blk.put(rest, nn, u2, U32.add(pc, 4), Nat.add(Lo.A(tp), 1n+i), yl, yh, u3, qu, Lp.blk.put(rest, nn, u, U32.add(pc, 4), Nat.add(Lo.A(tp), i), lo, hi, u2, pu, Lp.blk.tail(Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest, nn, u, pc, (kc, hb)))),
        Inl{(ep, ec)})))

def room.put(+tp: Nat, +v: Mm.Buffers, +j: Nat, +lo: U32, +hi: U32, +v2: Mm.Buffers, +ro: Fr.Room(v, tp), +p: W.Put(v, 0, Ls.At(j), lo, hi, v2)) -> Fr.Room(v2, tp):
  Fr.room.move(v, v2, tp, Pu.size(Pu.Two(j, lo, hi), v, v2, 0, Pu.two.ran(v, j, lo, hi, v2, p)), Bl.same3.read(v, v2, 4, Bl.same3.put(v, 0, Ls.At(j), lo, hi, v2, p, {==})), ro)

def two.put(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +lt1: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {Nat.add(k, 3n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +h2: Gc.Le(2n+i, tp), +ep: {p == 2n+k : Nat}, +ec: {rest == Lo.Code(k, 2n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc), +lo: U32, +hi: U32, +ir: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), lo, hi), +hv: W.Holds(v, 1, Ls.At(Nat.add(i, a)), lo, hi), +yl: U32, +yh: U32, +jr: Lr.Is(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), yl, yh), +gv: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), cu: Two(u, Nat.add(Lo.A(tp), i), lo, hi), cv: Two(v, Nat.add(Lo.A(tp), i), lo, hi)) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn cu cv:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+u2, +pu} Tuple{+v2, +pv}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      two.put2(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, kc, rest, ((st, hd), (ba, ro)), lt, lt1, ei, h1, h2, ep, ec, wd, hb, lo, hi, ir, hv, yl, yh, jr, gv, u2, v2, pu, pv, Fr.room.can(u2, tp, Nat.add(Lo.A(tp), 1n+i), yl, yh, room.put(tp, u, Nat.add(Lo.A(tp), i), lo, hi, u2, ru, pu), Lt.f.end(tp, True{}, 1n+i, h2)), Fr.room.can(v2, tp, Nat.add(Lo.A(tp), 1n+i), yl, yh, room.put(tp, v, Nat.add(Lo.A(tp), i), lo, hi, v2, rv, pv), Lt.f.end(tp, True{}, 1n+i, h2)))

def two.has(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +p: Nat, +k: Nat, +i: Nat, +kc: U32, +rest: List<&2, Cd.Instr>, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(2n+i, U32.to_nat(ar)), +lt1: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {Nat.add(k, 3n+i) == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +h2: Gc.Le(2n+i, tp), +ep: {p == 2n+k : Nat}, +ec: {rest == Lo.Code(k, 2n+i, ar) : List<&2, Cd.Instr>}, +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block(Con{Cd.Instr{Ma.Op.arg_two{}, Cd.Ref.cell{0n, i}, Cd.Ref.local{2n}, 0, Cd.Word32.k{U32.from_nat(i)}}, rest}, nn, u, pc, kc), x0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), u, 1, Nat.add(i, a)), y0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(1n+i, a)), u, 0, 2n+Lo.F(tp))) -> Ah.Came(1n+p, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn x0 y0:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+lo, Tuple{+hi, Tuple{+ir, +hu}}} Tuple{+yl, Tuple{+yh, Tuple{+jr, +gu}}}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      two.put(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, p, k, i, kc, rest, ((st, hd), (ba, ro)), lt, lt1, ei, h1, h2, ep, ec, wd, hb, lo, hi, ir, Vw.word(m, u, v, Nat.add(i, a), lo, hi, Vw.there(U32.to_nat(ar), Ss.Call.trees(c), i, m, a, S.Space.lay(s), shown, lt1, ho), me, hu), yl, yh, jr, Vw.holds(tp, u, v, 2n+Lo.F(tp), yl, yh, K.le.trans(64n, Lo.F(tp), 2n+Lo.F(tp), Fr.fp.ge64(1n, tp, False{}), K.le.right(2n, Lo.F(tp))), (%K.add.comm(Lo.F(tp), 2n) : Gc.Le(1n+_, Fr.Frame.end(tp)); Lt.f.end(tp, False{}, 2n, t3)), ct, gu), Fr.room.can(u, tp, Nat.add(Lo.A(tp), i), lo, hi, ru, Lt.f.end(tp, True{}, i, h1)), Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), lo, hi, rv, Lt.f.end(tp, True{}, i, h1)))

# The goto
# --------

# the machine is at the start of the call
def called(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, st: Stat(nn, tp, c, w, m, shown, s, a, fw, ar), ws: Ls.Words(Lo.Words(m, a, ar), nn, u, 0, Lo.A(tp)), k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, u)) -> Way(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, 0n, c, w, S.Cpu{U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295}, u, S.Cells{m, shown, ns, ss}, s):
  match st k:
    case Tuple{Tuple{+ew, +pf}, Tuple{_, Tuple{+ho, Tuple{+ti, +fl}}}} Tuple{_, Tuple{ca, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{sp, Tuple{hi, Tuple{gf, Tuple{ar0, me}}}}}}}}}}:
      (True{}, (fw, (Lo.Words(m, a, ar), (({==}, (Nm.u32.from(Lo.A(tp)), Nm.u32.from(Lo.F(tp)))), (pf, (Oi.u32.inc_eq(fw), (ws, ((ew, ho), (me, (sp, ((ti, hi), (ar0, (fl, ({==}, (ca, (gf, Unit{}))))))))))))))))

# the memory that the turns keep
def memory(+nn: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +s: S.Space, +tp: Nat, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +u: Mm.Buffers, k: Lo.Keep(nn, ms, m, s, tp, a, fw, hf, ar, u)) -> Lw.Words(m, nn, ms, u, 1, 0n):
  match k:
    case (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, me)))))))))):
      me

# the last word is a frame whose flags are there, or none
def goes(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +i: Nat, +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {1n+i == U32.to_nat(ar) : Nat}, +yl: U32, +yh: U32, +jr: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), yl, yh), kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc)) -> Hd.Sees(Hd.K127(66), yl, yh, v):
  match kn:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}}:
      (({==}, {==}), ({==}, Vw.flags(m, nn, ms, v, q, yl, yh, fq, pg, Vw.all(m, Lw.Marked(nn, ms), u, v, me, memory(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), Nt.Mem.get(m, Nat.add(i, a)),
        Vw.last(i, Ss.Call.trees(c), m, a, S.Space.lay(s), shown, Vw.call(c), (%Equal.sym(Nat, 1n+i, U32.to_nat(ar), ei) : S.Holds.all(m, S.Space.lay(s), shown, Ss.Call.trees(c), Hp.Mem.words(_, m, a)); ho)), jr)))

def goto.put(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +i: Nat, +kc: U32, kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {1n+i == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, u, pc, kc), +yl: U32, +yh: U32, +jr: Lr.Is(nn, Nt.Mem.get(m, Nat.add(i, a)), yl, yh), +gv: W.Holds(v, 0, Ls.At(2n+Lo.F(tp)), yl, yh), cu: Two(u, Nat.add(Lo.A(tp), i), yl, yh), cv: Two(v, Nat.add(Lo.A(tp), i), yl, yh)) -> Ah.Came(1n, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn cu cv:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+u2, +pu} Tuple{+v2, +pv}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      came(N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, 0n, c, w, S.Cells{m, shown, ns, ss}, s, x, vs, more, u, v, u2, v2, Pu.Two(Nat.add(Lo.A(tp), i), yl, yh), pc, U32.from_nat(Lo.F(tp)), U32.from_nat(Lo.A(tp)), 1, 4294967295, ins.any(bs, nn, y, tp, ms, v, pc, 66, U32.from_nat(i), ar, fw, hf, yl, yh, goes(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, i, lt, ei, yl, yh, jr, ((st, hd), (ba, ro))), Lt.goto.ins(nn, tp, i, fw, hf, ar, pc, kc, Nil{}, v, yl, yh, rv, t3, Lp.f20(i, ar, lt, l41), Vw.holds(tp, u, v, 1n+Lo.F(tp), fw, hf, K.le.trans(64n, Lo.F(tp), 1n+Lo.F(tp), Fr.fp.ge64(1n, tp, False{}), K.le.right(1n, Lo.F(tp))), Lp.f1(tp, t3), ct, Lp.of.fun(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), gv, Bl.block.same3([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, u, v, pc, kc, same3(u, v, b3), hb))), ro, f32, Pu.two.slots(tp, Nat.double(tp), {==}, Nat.add(Lo.A(tp), i), yl, yh, Lp.six(tp, True{}, i), Lt.f.end(tp, True{}, i, h1)), Pu.two.ran(u, Nat.add(Lo.A(tp), i), yl, yh, u2, pu), Pu.two.ran(v, Nat.add(Lo.A(tp), i), yl, yh, v2, pv), ba, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), 1, 4294967295, Lp.two.is(tp, 4294967295, pc, v, U32.add(fw, 1), U32.from_nat(Lo.A(tp)), U32.from_nat(Lo.F(tp)), v2, Lt.goto.turn(nn, tp, i, fw, hf, ar, pc, kc, 4294967295, Nil{}, v, yl, yh, v2, rv, t3, Lp.f20(i, ar, lt, l41), h1, Vw.holds(tp, u, v, 1n+Lo.F(tp), fw, hf, K.le.trans(64n, Lo.F(tp), 1n+Lo.F(tp), Fr.fp.ge64(1n, tp, False{}), K.le.right(1n, Lo.F(tp))), Lp.f1(tp, t3), ct, Lp.of.fun(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), gv, Equal.trans(Mu(), Me.Read(v, 3, fw), Me.Read(u, 3, fw), Some{ar}, Bl.same3.read(u, v, fw, same3(u, v, b3)), Lp.of.count(nn, ms, m, s, tp, a, fw, hf, ar, u, kp)), pv, Bl.block.same3([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, u, v, pc, kc, same3(u, v, b3), hb))), placed(tp, True{}, v, one(tp, t3), rv), called(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u2, st, (%ei : Ls.Words(Hp.Mem.words(_, m, a), nn, u2, 0, Lo.A(tp)); Lp.placed(nn, m, a, tp, i, u, yl, yh, u2, ru, h1, pu, jr, wd)), Lp.keep.arg(nn, ms, m, s, tp, a, fw, hf, ar, i, u, yl, yh, u2, t3, h1, pu, kp)))

def goto.has(+bs: S.Blocks(), +nn: Lr.Nums, +y: Rt.Layout, +tp: Nat, +ms: Lw.Marks(), +c: Ss.Call, +w: Nt.Wd, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +a: Nat, +fw: U32, +hf: U32, +ar: U32, +vs: Vs(), +u: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +pc: U32, +more: Vs(), +x: S.Cpu, +i: Nat, +kc: U32, +kn: Known(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc), +lt: Gc.Le(1n+i, U32.to_nat(ar)), +ei: {1n+i == U32.to_nat(ar) : Nat}, +h1: Gc.Le(1n+i, tp), +wd: Ls.Words(Hp.Mem.words(i, m, a), nn, u, 0, Lo.A(tp)), +hb: Bl.Block([Cd.Instr{Ma.Op.goto_one{}, Cd.Ref.local{1n}, Cd.Ref.local{2n}, U32.from_nat(i), Cd.Word32.k{ar}}], nn, u, pc, kc), y0: Ls.Has(nn, Nt.Mem.get(m, Nat.add(i, a)), u, 0, 2n+Lo.F(tp))) -> Ah.Came(1n, N.Prog{bs, nn, y, tp, Nat.double(tp), ms}, c, w, S.Cells{m, shown, ns, ss}, s, x, u, vs, more, v):
  match kn y0:
    case Tuple{Tuple{Tuple{Tuple{+ew, +pa}, Tuple{Tuple{+t3, Tuple{+tl, Tuple{+l41, +fa}}}, Tuple{+ho, Tuple{+ti, +fl}}}}, Tuple{Tuple{+kp, Tuple{+ct, Tuple{+me, +b3}}}, Tuple{Tuple{+sz, Tuple{+f30, +f32}}, Tuple{+fq, +pg}}}}, Tuple{+ba, +ro}} Tuple{+yl, Tuple{+yh, Tuple{+jr, +gu}}}:
      +st = {((ew, pa), ((t3, (tl, (l41, fa))), (ho, (ti, fl)))) : Stat(nn, tp, c, w, m, shown, s, a, fw, ar)}
      +hd = {((kp, (ct, (me, b3))), ((sz, (f30, f32)), (fq, pg))) : Hold(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q)}
      +rv = {room(nn, ms, m, s, tp, a, fw, hf, ar, u, v, q, hd) : Fr.Room(v, tp)}
      +ru = {Lp.of.room(nn, ms, m, s, tp, a, fw, hf, ar, u, kp) : Fr.Room(u, tp)}
      goto.put(bs, nn, y, tp, ms, c, w, m, shown, ns, ss, s, a, fw, hf, ar, vs, u, v, q, pc, more, x, i, kc, ((st, hd), (ba, ro)), lt, ei, h1, wd, hb, yl, yh, jr, Vw.holds(tp, u, v, 2n+Lo.F(tp), yl, yh, K.le.trans(64n, Lo.F(tp), 2n+Lo.F(tp), Fr.fp.ge64(1n, tp, False{}), K.le.right(2n, Lo.F(tp))), (%K.add.comm(Lo.F(tp), 2n) : Gc.Le(1n+_, Fr.Frame.end(tp)); Lt.f.end(tp, False{}, 2n, t3)), ct, gu), Fr.room.can(u, tp, Nat.add(Lo.A(tp), i), yl, yh, ru, Lt.f.end(tp, True{}, i, h1)), Fr.room.can(v, tp, Nat.add(Lo.A(tp), i), yl, yh, rv, Lt.f.end(tp, True{}, i, h1)))

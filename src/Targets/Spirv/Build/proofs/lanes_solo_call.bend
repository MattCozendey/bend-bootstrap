# The first module behind the first call of a turn
# ================================================
#
# lanes_solo_first.bend goes until the first lane is at a call (Arrives of lanes_boots.bend). From there on the state is Stands: some turns ago the machine was at the call c of the program, and the walk since then stays in it (N.Since).
# That is what lanes_first.bend asks for, to begin with all lanes. LEMMA enter: at a call it holds, with no turn behind it. Next.law, OPEN: what one more turn does, in the call or at the next one. It speaks of the simulation of a block
# and of nothing about lanes. LEMMA step: from it, one more turn keeps Stands, and behind it no answer waits (Fresh); or the turn is over (Over): then the machine is at Call.done, and Next.law says nothing of what comes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together_marks.bend as Mz
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_bound.bend as Bo
import ./lanes_sees.bend as Se
import ./lanes_offer_real.bend as Of
import ./lanes_boots.bend as B
import ./lanes_walk_more.bend as Wm
import ./lanes_since.bend as Si
import ./lanes_track.bend as Tk
import ./lanes_boots_act.bend as Ac
import ./lanes_unasked.bend as Qu
import ./lanes_rides.bend as Ri
import ./lanes_solo_turns.bend as Tn
import ./lanes_still_loaded.bend as Ld
import ../../Machine/proofs/code_kept.bend as Ckd
import ./lanes_main.bend as Mn
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ./lanes_boots_loop.bend as Blo

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

# The state
# ---------

# the turn from vs and v touches none of the words that only the host has. ys: some variables of the same machine, for a turn looks only at those of the machine
def Unseen(+two: Nat, +vs: B.Vars(), +v: Mm.Buffers) -> Data:
  Hp.Ex(B.Vars(), ys => Hp.Ex(S.Cpu, d => Hp.Ex(U32, i => Gc.And(S.Vars.cpu(vs, d), Gc.And(B.Runs(ys, two, d, i), Ri.Blind(ys, v))))))

# N.Within.go of ./lanes_now.bend for the first lane, without a turn in bulk, and each turn is Unseen
def Goes.go(j: Nat, +waits: Bool, +last: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match j:
    case 0n:
      Gc.And({hs == Nil{} : N.Halfs()}, Gc.And({w == v : Mm.Buffers}, Gc.And(S.Vars.cpu(vs, d), {last == waits : Bool})))
    case 1n+k:
      Gc.Alt(Hp.Ex(B.Vars(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(Unseen(N.Prog.two(g), vs, v), Gc.And(N.Turned(N.Prog.two(g), vs, v, ws, u), N.Inside(0n, g, ws, u))),
        Gc.And({hs == List.append(&2, N.Half, N.Turn.half(ws, u), gs) : N.Halfs()}, Goes.go(k, False{}, last, g, ws, u, d, w, gs)))))),
        Hp.Ex(Mm.Buffers, u => Hp.Ex(Bool, b => Gc.And(Gc.And(N.Break.puts(v, u, N.Prog.two(g)), Gc.And(N.Break.next(waits, v, u, b), N.Served(0n, v, u))), Goes.go(k, b, last, g, vs, u, d, w, hs)))))

# LEMMA
def goes.within(j: Nat, +a: Bool, +la: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Goes.go(j, a, la, g, vs, v, d, w, hs)) -> N.Within.go(j, a, la, 0n, g, vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{_, r}, Tuple{e, rest}}}}}}:
      Inl{(ws, (u, (gs, (r, (e, goes.within(k, False{}, la, g, ws, u, d, w, gs, rest))))))}
    case 1n+(+k) Inr{Tuple{+u, Tuple{+b, Tuple{r, rest}}}}:
      Inr{Inr{(u, (b, (r, goes.within(k, b, la, g, vs, u, d, w, hs, rest))))}}

# the host puts words at the end of it
def goes.host(j: Nat, +a: Bool, +la: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +u: Mm.Buffers, +next: Bool, +p: N.Break.puts(w, u, N.Prog.two(g)), +q: N.Break.next(la, w, u, next), +sv: N.Served(0n, w, u), h: Goes.go(j, a, la, g, vs, v, d, w, hs)) -> Goes.go(1n+j, a, next, g, vs, v, d, u, hs):
  match j h:
    case 0n Tuple{e, Tuple{+e2, Tuple{c, +e3}}}:
      Inr{(u, (next, (((%e2 : N.Break.puts(_, u, N.Prog.two(g)); p), ((%e3 : N.Break.next(_, v, u, next); (%e2 : N.Break.next(la, _, u, next); q)), (%e2 : N.Served(0n, _, u); sv))), (e, ({==}, (c, {==}))))))}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u1, Tuple{+gs, Tuple{r, Tuple{e, rest}}}}}}:
      Inl{(ws, (u1, (gs, (r, (e, goes.host(k, False{}, la, g, ws, u1, d, w, gs, u, next, p, q, sv, rest))))))}
    case 1n+(+k) Inr{Tuple{+u1, Tuple{+b, Tuple{r, rest}}}}:
      Inr{(u1, (b, (r, goes.host(k, b, la, g, vs, u1, d, w, hs, u, next, p, q, sv, rest))))}

def goes.last(+a: Bool, +g: N.Prog, +vs: B.Vars(), +v: Mm.Buffers, +n: Unseen(N.Prog.two(g), vs, v), +q: Gc.And(S.Control.is(v, 0, 0), N.Turn.may(N.Prog.two(g), vs, v)), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +o: N.Rests(g, d2, w2),
  h: Hp.Ex(B.Vars(), ws => Gc.And(Wm.Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), Gc.And({N.Turn.half(ws, w2) == gs : N.Halfs()}, N.Poor(0n, ws, w2)))))) -> Goes.go(1n, a, False{}, g, vs, v, d2, w2, gs):
  (+ws, h1) = h
  (r, h2) = h1
  (+c, h3) = h2
  (+e, po) = h3
  Inl{(ws, (w2, (Nil{}, ((n, ((q, r), (po, (d2, (c, o))))), (Equal.trans(N.Halfs(), gs, N.Turn.half(ws, w2), List.append(&2, N.Half, N.Turn.half(ws, w2), Nil{}), Equal.sym(N.Halfs(), N.Turn.half(ws, w2), gs, e), Wm.app.nil(N.Turn.half(ws, w2))), ({==}, ({==}, (c, {==}))))))))}

# one turn more, as more.within of ./lanes_since.bend. ys, i: the variables of the turn
def goes.more(j: Nat, +a: Bool, +la: Bool, +g: N.Prog, +two: U32, +vs: B.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +ys: B.Vars(), +i: U32, +rn: B.Runs(ys, N.Prog.two(g), d, i), +bl: Ri.Blind(ys, w), +full: Gt.Full(vs), +t: Wm.Two.is(vs, two),
  +o: N.Rests(g, d2, w2), +q: S.Control.is(w, 0, 0), h: Goes.go(j, a, la, g, vs, v, d, w, hs), +pl: Wm.May(N.Prog.two(g), d, w), f: Si.More.some(0n, two, d, w, d2, w2, gs)) -> Goes.go(1n+j, a, False{}, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, Tuple{+c, _}}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : Goes.go(1n, a, False{}, g, vs, v, d2, w2, List.append(&2, N.Half, _, gs))
      %e2 : Goes.go(1n, a, False{}, g, vs, _, d2, w2, gs)
      goes.last(a, g, vs, w, (ys, (d, (i, (c, (rn, bl))))), (q, Wm.may(N.Prog.two(g), vs, d, w, c, pl)), d2, w2, gs, o, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+ps, Tuple{Tuple{n, Tuple{Tuple{y, +r}, i1}}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (u, (List.append(&2, N.Half, ps, gs), ((n, ((y, r), i1)), ((%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, N.Turn.half(ws, u), ps), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, N.Turn.half(ws, u), List.append(&2, N.Half, ps, gs)) : N.Halfs()}; Wm.app.app(N.Turn.half(ws, u), ps, gs)),
        goes.more(k, False{}, la, g, two, ws, u, d, w, ps, d2, w2, gs, ys, i, rn, bl, Gt.turn.full(vs, v, ws, u, full, r), Wm.two.turn(vs, v, ws, u, two, t, r), o, q, rest, pl, f))))))}
    case 1n+(+k) Inr{Tuple{+u, Tuple{+a2, Tuple{b, rest}}}}:
      Inr{(u, (a2, (b, goes.more(k, a2, la, g, two, vs, u, d, w, hs, d2, w2, gs, ys, i, rn, bl, full, t, o, q, rest, pl, f))))}

# the walk of j steps, in the call
def Goes(+j: Nat, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +z: S.Cpu, +v: Mm.Buffers, +la: Bool, +hs: N.Halfs()) -> Data:
  Goes.go(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs)

# the machine was at the call c, in the memory m and x, and is at z and v now. It came to no function of the program since then: when it comes to one, this is a call. hs: the forks since then. la: whether an answer of the host waits for the
# next turn. No scan is open: the first module runs the code of a scan as any other, and makes no turn in bulk
def Walk(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(N.Scan.none(v, N.Prog.two(g)), Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Hp.Ex(Bool, la => Gc.And(Gc.And(N.Calls.in(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), Goes(j, g, x0, u, z, v, la, hs))))))))

# as the state says it of a lane
def Walked(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Hp.Ex(Bool, la => Gc.And(Gc.And(N.Calls.in(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), N.Since(j, 0n, g, x0, u, z, v, la, hs)))))))

# LEMMA
def walk.since(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, h: Walk(g, c, m, x, hs, z, v)) -> Walked(g, c, m, x, hs, z, v):
  (_, (+x0, (+u, (+w, (+j, (+la, (a, k))))))) = h
  (x0, (u, (w, (j, (la, (a, Si.of.within(j, False{}, la, 0n, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, goes.within(j, False{}, la, g, S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, k))))))))

# the memory of the lane at the call: it has its places in the memory that there is now, and this has the bottom frame
def Places(g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, +y, _, _, +ms}:
      Gc.And(N.Cells.real(y, v, B.One(m, x)), Se.Cells.told(n, ms, v, B.One(m, x)))

def Space(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, _, +y, _, +two, _}:
      Gc.And(S.Cells.fine(y, B.One(m, x)), Gc.And(Gc.And(N.Spaces.order([S.Lane{0n, x}], y), Gc.And(N.Room.now(m, x, 0n), B.Spare.at(y, two, m, x, v))), Gc.And(N.Spaces.pages([S.Lane{0n, x}], y), Gc.And(N.Root.limits([S.Lane{0n, x}], y, fx, None{}), N.Rested(y, None{}, 0n, 0, x)))))

# the turn is not over at c. At Call.done the machine asks the host, and behind the input it comes to the first call of the next turn: that is no way in the call, and no way to a call of this turn
def Live(c: Ss.Call) -> Data:
  match c:
    case Ss.Call.done{_}:
      Empty
    case _:
      Unit

# the call is one of the turn that starts at s, and this is not over there
def Calls(+g: N.Prog, +s: Fl.Step, +c: Ss.Call) -> Data:
  Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(c), None{}, N.Prog.blocks(g), s), Gc.And(S.Call.suits(N.Prog.blocks(g), c), Live(c))))

def Stand(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Calls(g, s, c), Gc.And(Space(g, fx, m, x, v), Gc.And(Places(g, m, x, v), Walk(g, c, m, x, hs, z, v))))

# The buffers: control is the slice of the lane, and the memory and the arrays have whole pages, fewer than 2^16, as B.Memory of lanes_boots.bend says of the memory
def Sized(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, Gc.And(B.Memory(v), Mn.Whole(v, 2)))

# WHAT IS THERE IN EACH TURN: the program, and the buffers
def Home(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers) -> Data:
  Gc.And(B.Code.there(g, fx, v), Sized(N.Prog.two(g), v))

# e: where the walk ends. The host may have written words since then that no turn reads
def Stands.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(S.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Hp.Ex(Mm.Buffers, e => Gc.And(Stand(g, fx, s, c, m, x, hs, z, e), Qu.Rides(N.Prog.two(g), e, v))))))))

# and Home
def Stands(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Home(g, fx, v), Stands.walk(g, fx, s, z, v))

# The same, and no answer of the host waits: so it is at a call, and behind each turn
def Walk.read(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(N.Scan.none(v, N.Prog.two(g)), Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Gc.And(Gc.And(N.Calls.in(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), Goes(j, g, x0, u, z, v, False{}, hs)))))))

def Fresh.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(S.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Hp.Ex(Mm.Buffers, e => Gc.And(Gc.And(Calls(g, s, c), Gc.And(Space(g, fx, m, x, e), Gc.And(Places(g, m, x, e), Walk.read(g, c, m, x, hs, z, e)))), Qu.Rides(N.Prog.two(g), e, v))))))))

def Fresh(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Home(g, fx, v), Fresh.walk(g, fx, s, z, v))

def fresh.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Fresh.walk(g, fx, s, z, v)) -> Stands.walk(g, fx, s, z, v):
  (pl, (+c, (+m, (+x, (+hs, (+e, ((a, (b, (p, (sc, (+x0, (+u, (+w, (+j, k)))))))), r))))))) = h
  (pl, (c, (m, (x, (hs, (e, ((a, (b, (p, (sc, (x0, (u, (w, (j, (False{}, k))))))))), r)))))))

def fresh(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Fresh(g, fx, s, z, v)) -> Stands(g, fx, s, z, v):
  (co, w) = h
  (co, fresh.walk(g, fx, s, z, v, w))

# the program is in w too, when nobody wrote the buffer 3
def there(g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: B.Code.there(g, fx, v)) -> B.Code.there(g, fx, w):
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{pr, Tuple{Tuple{tb, r4}, r}}:
      (Ld.program(fx, ps, n, y, top, two, ms, v, w, e, pr), ((Ld.table(n, v, w, e, tb), Ld.read3(v, w, 4, Gr.U(two), e, r4)), r))

# a turn does not write it
def kept(+vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, e: {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()}) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  Ckd.code(Ma.Turn(), 0, 0, 0, vs, v, 3, Me.St{ws, w}, {==}, e)

def size.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Mz.Sizes(w) == Mz.Sizes(v) : Tr.Tree<U32>}) -> {W.Size(w, b) == W.Size(v, b) : Mu()}:
  Equal.trans(Mu(), W.Size(w, b), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(v, b), Equal.sym(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), b), W.Size(w, b), Mz.size.at(w, b)),
    Equal.trans(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), b), Tr.Tree.get(U32, Mz.Sizes(v), b), W.Size(v, b), Equal.cong(Tr.Tree<U32>, Mu(), t => Tr.Tree.get(U32, t, b), Mz.Sizes(w), Mz.Sizes(v), e), Mz.size.at(v, b)))

def whole.as(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {W.Size(w, b) == W.Size(v, b) : Mu()}, h: Mn.Whole(v, b)) -> Mn.Whole(w, b):
  (+n, (s, p)) = h
  (n, (Equal.trans(Mu(), W.Size(w, b), W.Size(v, b), Some{n}, e, s), p))

# LEMMA: a turn keeps them
def home.turn(+g: N.Prog, +fx: Ss.Fix, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers, +e: {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()}, h: Home(g, fx, v)) -> Home(g, fx, w):
  (co, (z, (m1, m2))) = h
  +t = {Tt.sizes(Ma.Turn(), 0, 0, 0, vs, v, Mz.Sizes(v), Me.St{ws, w}, e, {==}) : {Mz.Sizes(w) == Mz.Sizes(v) : Tr.Tree<U32>}}
  (there(g, fx, v, w, kept(vs, v, ws, w, e), co), (Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))}, size.of(v, w, 0, t), z), (whole.as(v, w, 1, size.of(v, w, 1, t), m1), whole.as(v, w, 2, size.of(v, w, 2, t), m2))))

# the host does not write the program
def host.code(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  ((_, (_, (_, (_, (_, (_, (_, (_, (_, (_, e)))))))))), _) = h
  e

def third.of(+e: Mm.Buffers, +v: Mm.Buffers, h: Sc.Shared.same(e, v)) -> {Mm.Buffers.at(e, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  (_, (_, c)) = h
  c

def on.size(ms: Bl.Marks(), +m: Mm.Buffers) -> {W.Size(Bx.On(ms, m), 0) == W.Size(m, 0) : Mu()}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bl.Mark{+i, +x}, +rest}:
      +m1 = Tw.Put(m, 0, i, Me.Word.of(x))
      Equal.trans(Mu(), W.Size(Bx.On(rest, m1), 0), W.Size(m1, 0), W.Size(m, 0), on.size(rest, m1), Ri.size.of(Mm.Buffers.at(m, 0), m, i, Me.Word.of(x), {==}))

# control is as long where the walk ends
def rides.size(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, rd: Qu.Rides(two, e, v), h: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}) -> {W.Size(e, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  match rd:
    case Inl{a}:
      (%a : {W.Size(_, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}; h)
    case Inr{Tuple{+ms, Tuple{_, Tuple{_, Tuple{s, _}}}}}:
      Equal.trans(Mu(), W.Size(e, 0), W.Size(Bx.On(ms, e), 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(Bx.On(ms, e), 0), W.Size(e, 0), on.size(ms, e)), s)

def buffer.size(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32, h: {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : Maybe<&2, Mm.Buffer>}) -> {W.Size(e, b) == W.Size(v, b) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), a => W.Size.of(a), Mm.Buffers.at(e, b), Mm.Buffers.at(v, b), h)

# LEMMA
def home.at(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, +v: Mm.Buffers, +rd: Qu.Rides(N.Prog.two(g), e, v), h: Home(g, fx, v), a: Sc.Shared.same(e, v)) -> Home(g, fx, e):
  (co, (z, (m1, m2))) = h
  (+a1, (+a2, +a3)) = a
  (there(g, fx, v, e, a3, co), (rides.size(N.Prog.two(g), e, v, rd, z), (whole.as(v, e, 1, buffer.size(e, v, 1, a1), m1), whole.as(v, e, 2, buffer.size(e, v, 2, a2), m2))))

def home.walk(+g: N.Prog, +fx: Ss.Fix, +e: Mm.Buffers, +v: Mm.Buffers, +rd: Qu.Rides(N.Prog.two(g), e, v), h: Home(g, fx, v)) -> Home(g, fx, e):
  home.at(g, fx, e, v, rd, h, Ri.at(N.Prog.two(g), e, v, rd))

# The turn is over
# ----------------

# as Arrives of lanes_boots.bend, with its parts named: the machine z is at the call c
def At(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(c), None{}, N.Prog.blocks(g), s), S.Call.suits(N.Prog.blocks(g), c))),
    Gc.And(Gc.And(Space(g, fx, m, x, v), Places(g, m, x, v)), Gc.And(S.Control.is(v, 0, 0), Gc.And(N.Calls.in(v, N.Prog.two(g)), Hp.Ex(Nt.Wd, w => N.Prog.calls(g, 0n, c, w, z, v, B.One(m, x), x))))))

# e: where the machine came to it. The host may have written words since then that no turn reads, as in Stands
def Over.walk(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(S.Placed(z), Hp.Ex(Fl.Val, r => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(Mm.Buffers, e => Gc.And(At(g, fx, s, Ss.Call.done{r}, m, x, z, e), Qu.Rides(N.Prog.two(g), e, v)))))))

# the turn that came there left the status 0
def Over(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Home(g, fx, v), Gc.And(S.Control.is(v, 0, 0), Over.walk(g, fx, s, z, v)))

def over.zero(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Over.walk(g, fx, s, z, v)) -> S.Control.is(v, 0, 0):
  (_, (_, (_, (_, (+e, ((_, (_, (st, _))), +rd)))))) = h
  Ri.low(N.Prog.two(g), e, v, 0n, 0, {==}, {==}, rd, st)

# LEMMA: that is Arrives. So with the c of Over.walk the machine is at the end of the turn, where the road says it
def at.arrives(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, h: At(g, fx, s, c, m, x, z, v)) -> B.Arrives(g, fx, s, z, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{Tuple{+k, +comes}, Tuple{held, +good}}, Tuple{Tuple{Tuple{fine, Tuple{order, rest}}, places}, Tuple{+zero, Tuple{Tuple{scan, _}, Tuple{+w, calls}}}}}:
      (c, ((k, comes), (held, (good, (zero, (scan, (m, (x, (w, (calls, ((fine, places), (order, rest))))))))))))

# At a call
# ---------

def cpu.self(c: S.Cpu, +two: U32) -> S.Vars.cpu(S.Cpu.vars(c, two), c):
  match c:
    case S.Cpu{_, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

# At a call, or behind one, whether the turn is over there or not: what Stands and Over have in common
def Called(+g: N.Prog, +s: Fl.Step, +c: Ss.Call) -> Data:
  Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(c), None{}, N.Prog.blocks(g), s), S.Call.suits(N.Prog.blocks(g), c)))

def Stood(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(S.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Hp.Ex(Mm.Buffers, e => Gc.And(Gc.And(Called(g, s, c), Gc.And(Space(g, fx, m, x, e), Gc.And(Places(g, m, x, e), Walk(g, c, m, x, hs, z, e)))), Qu.Rides(N.Prog.two(g), e, v))))))))

# LEMMA
def stood(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Gc.Alt(Stands(g, fx, s, z, v), Over(g, fx, s, z, v))) -> Stood(g, fx, s, z, v):
  match h:
    case Inl{Tuple{_, Tuple{p, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{Tuple{Tuple{a, Tuple{b, Tuple{d, _}}}, r}, rd}}}}}}}}}:
      (p, (c, (m, (x, (hs, (e, (((a, (b, d)), r), rd)))))))
    case Inr{Tuple{_, Tuple{_, Tuple{p, Tuple{+r, Tuple{+m, Tuple{+x, Tuple{+e, Tuple{Tuple{a, Tuple{Tuple{sp, pl}, Tuple{_, Tuple{Tuple{+scan, +size}, Tuple{+w, calls}}}}}, rd}}}}}}}}}:
      (p, (Ss.Call.done{r}, (m, (x, (Nil{}, (e, ((a, (sp, (pl, (scan, (z, (e, (w, (0n, (False{}, (((scan, size), calls), ({==}, ({==}, (cpu.self(z, Gr.U(N.Prog.two(g))), {==}))))))))))))), rd)))))))

# the turn is over at c, or not
def over(c: Ss.Call) -> Gc.Alt(Hp.Ex(Fl.Val, r => {c == Ss.Call.done{r} : Ss.Call}), Live(c)):
  match c:
    case Ss.Call.done{+r}:
      Inl{(r, {==})}
    case Ss.Call.block{_, _, _, _}:
      Inr{Unit{}}
    case Ss.Call.eval{_, _}:
      Inr{Unit{}}
    case Ss.Call.apply{_, _, _, _}:
      Inr{Unit{}}
    case Ss.Call.call{_, _, _, _, _}:
      Inr{Unit{}}

def entered.at(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +z: S.Cpu, +v: Mm.Buffers, p: S.Placed(z), h: At(g, fx, s, c, m, x, z, v), o: Gc.Alt(Hp.Ex(Fl.Val, r => {c == Ss.Call.done{r} : Ss.Call}), Live(c))) -> Gc.Alt(Fresh.walk(g, fx, s, z, v), Over.walk(g, fx, s, z, v)):
  match h o:
    case h Inl{Tuple{+r, +e}}:
      Inr{(p, (r, (m, (x, (v, ((%e : At(g, fx, s, _, m, x, z, v); h), Inl{{==}}))))))}
    case Tuple{Tuple{comes, Tuple{held, good}}, Tuple{Tuple{sp, pl}, Tuple{_, Tuple{Tuple{+scan, +size}, Tuple{+w, calls}}}}} Inr{live}:
      Inl{(p, (c, (m, (x, (Nil{}, (v, (((comes, (held, (good, live))), (sp, (pl, (scan, (z, (v, (w, (0n, (((scan, size), calls), ({==}, ({==}, (cpu.self(z, Gr.U(N.Prog.two(g))), {==})))))))))))), Inl{{==}})))))))}

def home.size(+g: N.Prog, +fx: Ss.Fix, +v: Mm.Buffers, h: Home(g, fx, v)) -> {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}:
  (_, (z, _)) = h
  z

# at a call the turn goes on, or it is over
def entered(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, p: S.Placed(z), sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(N.Prog.two(g)))} : Mu()}, h: B.Arrives(g, fx, s, z, v)) -> Gc.Alt(Fresh.walk(g, fx, s, z, v), Over.walk(g, fx, s, z, v)):
  match g p sz h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} p sz Tuple{+c, Tuple{Tuple{+k, comes}, Tuple{held, Tuple{good, Tuple{zero, Tuple{scan, Tuple{+m, Tuple{+x, Tuple{+w, Tuple{calls, Tuple{Tuple{fine, places}, Tuple{order, rest}}}}}}}}}}}}:
      entered.at(N.Prog{bs, n, y, top, two, ms}, fx, s, c, m, x, z, v, p, (((k, comes), (held, good)), (((fine, (order, rest)), places), (zero, ((scan, sz), (w, calls))))), over(c))

# behind a turn, or at the first call: the turn goes on, or it is over
def Behind(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.Alt(Fresh(g, fx, s, z, v), Over(g, fx, s, z, v))

def behind(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, co: Home(g, fx, v), h: Gc.Alt(Fresh.walk(g, fx, s, z, v), Over.walk(g, fx, s, z, v))) -> Behind(g, fx, s, z, v):
  match h:
    case Inl{h}:
      Inl{(co, h)}
    case Inr{+h}:
      Inr{(co, (over.zero(g, fx, s, z, v, h), h))}

# LEMMA
def enter(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +co: Home(g, fx, v), p: S.Placed(z), h: B.Arrives(g, fx, s, z, v)) -> Behind(g, fx, s, z, v):
  behind(g, fx, s, z, v, co, entered(g, fx, s, z, v, p, home.size(g, fx, v, co), h))

# One more turn
# -------------

# the turn went from v to ws, y and w. It stays in the call: the bottom frame and the word of the cap are as they were, and the machine comes to no function of the program
def Stays(+g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), Gc.And({Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, N.Rests(g, y, w)))

# when the turn asks for pages (4), it is for the memory or for the arrays, and the high half of the answer is 0
def Grows(+q: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt({U32.is_eq(q, 4) == False{} : Bool}, Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, b => Gc.And(S.Control.is(w, 3, b), Gc.Alt({b == 1 : U32}, {b == 2 : U32})))))

# THE STATUS of a turn that began at a call which is not the end: it goes on (0), or it asks for pages (4), or there is no memory (5), or the program stops (6). Only the end of a turn and the start of a program leave 1, 2 or 3
def Status(+q: U32) -> Data:
  Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.Alt({q == 5 : U32}, {q == 6 : U32})))

def Pages(+q: U32, +w: Mm.Buffers) -> Data:
  Gc.And(Status(q), Grows(q, w))

# what each turn does besides, as in Turned of lanes_boots.bend: the words behind the machine are not written, and the frame register is not 0
# the word of control that says that the host gave control for all lanes stays: only the start of a program writes it. So does the high half of an answer of the host: the first module never writes it
def Wide(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({Me.Read(w, 0, 52) == Me.Read(v, 0, 52) : Mu()}, {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Mu()})

def wide.then(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Wide(u, v), b: Wide(v, w)) -> Wide(u, w):
  (a1, a2) = a
  (b1, b2) = b
  (Equal.trans(Mu(), Me.Read(w, 0, 52), Me.Read(v, 0, 52), Me.Read(u, 0, 52), b1, a1), Equal.trans(Mu(), Me.Read(w, 0, 5), Me.Read(v, 0, 5), Me.Read(u, 0, 5), b2, a2))

def wide.back(+v: Mm.Buffers, +w: Mm.Buffers, h: Wide(v, w)) -> Wide(w, v):
  (a, b) = h
  (Equal.sym(Mu(), Me.Read(w, 0, 52), Me.Read(v, 0, 52), a), Equal.sym(Mu(), Me.Read(w, 0, 5), Me.Read(v, 0, 5), b))

def Turns(+two: Nat, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32) -> Data:
  Gc.And({Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()}, Gc.And(B.Ran(ws, two, y, i, q), Gc.And(S.Control.is(w, 0, q), Gc.And(S.Words.both(128n, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), Gc.And(S.Placed(y), Gc.And(Pages(q, w), Wide(v, w)))))))

# what a walk needs of a turn: it touches none of the words that the host writes when nobody asked, and it is at no mark, or no cell is half moved
def Alone(+two: Nat, +z: S.Cpu, +vs: B.Vars(), +v: Mm.Buffers) -> Data:
  Gc.And(Ri.Blind(vs, v), Wm.May(two, z, v))

# with the status 6 the turn that starts at s is stuck, and so is Flow
def Six(+g: N.Prog, +s: Fl.Step, +q: U32) -> Data:
  Gc.Alt({U32.is_eq(q, 6) == False{} : Bool}, N.Stuck(g, s))

# OPEN. ONE TURN BEHIND A CALL, with the program and the buffers there (Home) and no question open: it means something, and the machine stays in the call or is at the next one. V.Never: the program does not go wrong. Bo.Bound: it stays in its limit
def Next.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+c: Ss.Call -> @+m: Words() -> @+x: S.Space -> @+hs: N.Halfs() -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+vs: B.Vars() -> @+i: U32 ->
    V.Never(N.Prog.blocks(g), s) -> Bo.Bound(g, fx, s) -> Ac.Fits(N.Prog.two(g)) -> Home(g, fx, v) -> S.Placed(z) -> Stand(g, fx, s, c, m, x, hs, z, v) -> S.Control.is(v, 0, 0) -> B.Runs(vs, N.Prog.two(g), z, i) ->
      Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And(Gc.And(Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), Alone(N.Prog.two(g), z, vs, v)), Six(g, s, q)) & Either<Stays(g, m, x, v, y, w), B.Arrives(g, fx, s, y, w)>>>>>

def Stepped(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And(Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), Six(g, s, q)) & Behind(g, fx, s, y, w)>>>>

# from any variables with the machine at z the turn does the same
def more.of(+us: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +c: S.Vars.cpu(ws, y), h: Ts.Same(Tk.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, w})) ->
  Hp.Ex(B.Vars(), xs => Gc.And(Wm.Turns.to(us, v, xs, w), Gc.And(S.Vars.cpu(xs, y), {N.Turn.half(xs, w) == N.Turn.half(ws, w) : N.Halfs()}))):
  (+xs, h1) = h
  (r, h2) = h1
  (+e, _) = h2
  (xs, (r, (Tk.cpu.move(ws, xs, y, w, e, c), Equal.sym(N.Halfs(), N.Turn.half(ws, w), N.Turn.half(xs, w), Tk.half.same(ws, xs, w, e)))))

def more(+two: U32, +vs: B.Vars(), +z: S.Cpu, +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +fv: Gt.Full(vs), +a: S.Vars.cpu(vs, z), +t: Wm.Two.is(vs, two), +c: S.Vars.cpu(ws, y), +e: Wm.Turns.to(vs, v, ws, w)) -> Wm.More(two, z, v, y, w, N.Turn.half(ws, w)):
  +us => +fu => b => +tu => more.of(us, v, ws, y, w, c, Tk.turn.all(vs, us, v, Me.St{ws, w}, Wm.agree(vs, us, z, two, fv, fu, a, b, t, tu), fv, fu, e))

def full(+vs: B.Vars(), e: B.Full(vs, Ma.Vars.count())) -> Gt.Full(vs):
  Wm.full.len(vs, Gt.First(), e)

def two.vars(c: S.Cpu, +two: U32) -> Wm.Two.is(S.Cpu.vars(c, two), two):
  match c:
    case S.Cpu{_, _, _, _, _}:
      {==}

def full.vars(c: S.Cpu, +two: U32) -> Gt.Full(S.Cpu.vars(c, two)):
  match c:
    case S.Cpu{_, _, _, _, _}:
      {==}

def some.of(+ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +us: B.Vars(), +v: Mm.Buffers, h: Hp.Ex(B.Vars(), xs => Gc.And(Wm.Turns.to(us, v, xs, w), Gc.And(S.Vars.cpu(xs, y), {N.Turn.half(xs, w) == gs : N.Halfs()})))) ->
  Hp.Ex(B.Vars(), xs => Gc.And(Wm.Turns.to(us, v, xs, w), Gc.And(S.Vars.cpu(xs, y), Gc.And({N.Turn.half(xs, w) == gs : N.Halfs()}, N.Poor(0n, xs, w))))):
  (+xs, (a, (b, c))) = h
  (xs, (a, (b, (c, Unit{}))))

# the first lane gives up nowhere
def some(+two: U32, +z: S.Cpu, +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), f: Wm.More(two, z, v, y, w, gs)) -> Si.More.some(0n, two, z, v, y, w, gs):
  +us => +fu => b => +tu => some.of(ws, y, w, gs, us, v, f(us)(fu)(b)(tu))

# the walk gets one turn longer
def since(+j: Nat, +la: Bool, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +vs: B.Vars(), +ws: B.Vars(), +st: S.Control.is(v, 0, 0), h: Goes(j, g, x0, u, z, v, la, hs), +pl: Wm.May(N.Prog.two(g), z, v), +i: U32, +rn: B.Runs(vs, N.Prog.two(g), z, i), +bl: Ri.Blind(vs, v),
  +fv: Gt.Full(vs), +a: S.Vars.cpu(vs, z), +t: Wm.Two.is(vs, Gr.U(N.Prog.two(g))), +c: S.Vars.cpu(ws, y), +e: Wm.Turns.to(vs, v, ws, w), +o: N.Rests(g, y, w)) -> Goes(1n+j, g, x0, u, y, w, False{}, List.append(&2, N.Half, hs, N.Turn.half(ws, w))):
  goes.more(j, False{}, la, g, Gr.U(N.Prog.two(g)), S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, y, w, N.Turn.half(ws, w), vs, i, rn, bl, full.vars(x0, Gr.U(N.Prog.two(g))), two.vars(x0, Gr.U(N.Prog.two(g))), o, st, h, pl, some(Gr.U(N.Prog.two(g)), z, v, ws, y, w, N.Turn.half(ws, w), more(Gr.U(N.Prog.two(g)), vs, z, v, ws, y, w, fv, a, t, c, e)))

# a turn opens no scan when the words of the link are as they were
def scan(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +b: S.Words.both(128n, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), h: N.Scan.none(v, two)) -> N.Scan.none(w, two):
  (c, d) = h
  (Blo.link(two, v, w, 96n, 128n, 0, {==}, b, c), Blo.link(two, v, w, 97n, 128n, 0, {==}, b, d))

def size.same(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Tn.Same(two, v, w)) -> {W.Size(w, 1) == W.Size(v, 1) : Mu()}:
  (_, (e, _)) = h
  size.of(v, w, 1, e)

def real(+y: Rt.Layout, +c: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: N.Cells.real(y, v, c)) -> N.Cells.real(y, w, c):
  match c h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+n, Tuple{b, d}}}:
      (a, (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{n}, e, b), d)))

def places(g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: Places(g, m, x, v), t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x))) -> Places(g, m, x, w):
  match g h t:
    case N.Prog{_, _, +y, _, _, _} Tuple{r, _} t:
      (real(y, B.One(m, x), v, w, e, r), t)

# the word of the cap and the mode stay
def space.to(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, md: Se.Mode.goes(0n, v, w, N.Prog.two(g)), h: Space(g, fx, m, x, v)) -> Space(g, fx, m, x, w):
  match g md h:
    case N.Prog{_, _, _, _, _, _} md Tuple{fine, Tuple{Tuple{order, Tuple{room, Tuple{+o, Tuple{a, Tuple{k, b}}}}}, rest}}:
      (fine, ((order, (room, (o, (md(o)(a), (k, (%e : {_ == Some{U32.from_nat(Se.Cap.of(o))} : Mu()}; b)))))), rest))

# the words of the link stay
def space.link(+g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, +b: S.Words.both(128n, v, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), h: Space(g, fx, m, x, v)) -> Space(g, fx, m, x, w):
  space.to(g, fx, m, x, v, w, e, +o => +a => Blo.link(N.Prog.two(g), v, w, 49n, 128n, o, {==}, b, a), h)

def ran.cpu(+ws: B.Vars(), +two: Nat, +y: S.Cpu, +i: U32, +q: U32, h: B.Ran(ws, two, y, i, q)) -> S.Vars.cpu(ws, y):
  (_, (c, _)) = h
  c

def fits.run(+w: Mm.Buffers, +v2: Mm.Buffers, +two: Nat, +q: U32, +h: Qu.Rides(two, w, v2), p: Pages(q, w)) -> Pages(q, v2):
  match p:
    case Tuple{s, Inl{a}}:
      (s, Inl{a})
    case Tuple{s, Inr{Tuple{a, Tuple{+b, Tuple{c, t}}}}}:
      (s, Inr{(Ri.low(two, w, v2, 5n, 0, {==}, {==}, h, a), (b, (Ri.low(two, w, v2, 3n, b, {==}, {==}, h, c), t)))})

def wide(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +h: Qu.Rides(two, e, v), +g: Qu.Rides(two, w, u), a: Wide(e, w)) -> Wide(v, u):
  (a1, a2) = a
  +l1 : {Nat.is_lt(52n, Sl.Slice.size(two)) == True{} : Bool} = K.lt.le.lt(52n, 53n, Sl.Slice.size(two), {==}, {==})
  +l2 : {Nat.is_lt(5n, Sl.Slice.size(two)) == True{} : Bool} = K.lt.le.lt(5n, 6n, Sl.Slice.size(two), {==}, {==})
  (Equal.trans(Mu(), Me.Read(u, 0, 52), Me.Read(w, 0, 52), Me.Read(v, 0, 52), Equal.sym(Mu(), Me.Read(w, 0, 52), Me.Read(u, 0, 52), Ri.read(two, w, u, 52n, l1, {==}, g)),
    Equal.trans(Mu(), Me.Read(w, 0, 52), Me.Read(e, 0, 52), Me.Read(v, 0, 52), a1, Ri.read(two, e, v, 52n, l1, {==}, h))),
    Equal.trans(Mu(), Me.Read(u, 0, 5), Me.Read(w, 0, 5), Me.Read(v, 0, 5), Equal.sym(Mu(), Me.Read(w, 0, 5), Me.Read(u, 0, 5), Ri.read(two, w, u, 5n, l2, {==}, g)),
      Equal.trans(Mu(), Me.Read(w, 0, 5), Me.Read(e, 0, 5), Me.Read(v, 0, 5), a2, Ri.read(two, e, v, 5n, l2, {==}, h))))

# what the turn from e does, that from v does too
def turns(+two: Nat, +i: U32, +vs: B.Vars(), +e: Mm.Buffers, +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +v2: Mm.Buffers, +q: U32, +fw: Ac.Fits(two), +h: Qu.Rides(two, e, v), +r: {Tn.Turn(vs, v) == Some{Me.St{ws, v2}} : Tn.Mst()}, +h2: Qu.Rides(two, w, v2), t: Turns(two, i, vs, e, ws, y, w, q)) -> Turns(two, i, vs, v, ws, y, v2, q):
  (_, (ran, (st, (b, (pl, (pg, wi)))))) = t
  (r, (ran, (Ri.low(two, w, v2, 0n, q, {==}, {==}, h2, st), (Ri.links(two, e, v, w, v2, fw, h, h2, b), (pl, (fits.run(w, v2, two, q, h2, pg), wide(two, e, v, w, v2, h, h2, wi)))))))

def stay(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +v2: Mm.Buffers, +vs: B.Vars(), +ws: B.Vars(), h: Stand(g, fx, s, c, m, x, hs, z, v), +st: S.Control.is(v, 0, 0), +ap: Wm.May(N.Prog.two(g), z, v), +i: U32, +rn: B.Runs(vs, N.Prog.two(g), z, i), +bl: Ri.Blind(vs, v),
  +fv: Gt.Full(vs), +a: S.Vars.cpu(vs, z), +t: Wm.Two.is(vs, Gr.U(N.Prog.two(g))), +cp: S.Vars.cpu(ws, y), +e: Wm.Turns.to(vs, v, ws, w), +sz: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), +cw: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, o: N.Rests(g, y, w), pl: S.Placed(y),
  +b0: S.Words.both(128n, v, 0, Sl.Slice.links(N.Prog.two(g)), w, 0, Sl.Slice.links(N.Prog.two(g))), rd: Qu.Rides(N.Prog.two(g), w, v2)) -> Fresh.walk(g, fx, s, y, v2):
  (ca, (b, (p, (sc, (+x0, (+u, (+k, (+j, (+la, (r, n)))))))))) = h
  (pl, (c, (m, (x, (List.append(&2, N.Half, hs, N.Turn.half(ws, w)), (w, ((ca, (space.link(g, fx, m, x, v, w, cw, b0, b), (places(g, m, x, v, w, sz, p, told), (scan(N.Prog.two(g), v, w, b0, sc), (x0, (u, (k, (1n+j, (r, since(j, la, g, x0, u, hs, z, v, y, w, vs, ws, st, n, ap, i, rn, bl, fv, a, t, cp, e, o)))))))))), rd)))))))

def turns.placed(+two: Nat, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, t: Turns(two, i, vs, v, ws, y, w, q)) -> S.Placed(y):
  (_, (_, (_, (_, (pl, _))))) = t
  pl

def turns.run(+two: Nat, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, t: Turns(two, i, vs, v, ws, y, w, q)) -> {Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()}:
  (e, _) = t
  e

# v: where the walk ends, u: where the lane is
def stays.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +vs: B.Vars(), +i: U32, +h: Stand(g, fx, s, c, m, x, hs, z, v), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), +bl: Ri.Blind(vs, v),
  +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +tn: Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), +ap: Wm.May(N.Prog.two(g), z, v), told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), +cw: {Me.Read(v, 1, Se.Cap.at(x)) == Me.Read(w, 1, Se.Cap.at(x)) : Mu()}, o: N.Rests(g, y, w),
  co: Home(g, fx, u), +v2: Mm.Buffers, +tu: Turns(N.Prog.two(g), i, vs, u, ws, y, v2, q), sx: Six(g, s, q), rd: Qu.Rides(N.Prog.two(g), w, v2)) -> Stepped(g, fx, s, i, vs, u):
  (f, (a, (t2, _))) = rn
  (+e, (+ran, (_, (+b, (+pl, _))))) = tn
  (ws, (y, (v2, (q, ((tu, sx), Inl{(home.turn(g, fx, vs, u, ws, v2, turns.run(N.Prog.two(g), i, vs, u, ws, y, v2, q, tu), co), stay(g, fx, s, c, m, x, hs, z, v, y, w, v2, vs, ws, h, st, ap, i, rn, bl, full(vs, f), a, t2, ran.cpu(ws, N.Prog.two(g), y, i, q, ran), e, size.same(N.Prog.two(g), v, w, Tn.same.turn(N.Prog.two(g), vs, v, ws, w, e, b)), told, cw, o, pl, b, rd))})))))

def over.on(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +y: S.Cpu, +w: Mm.Buffers, +v2: Mm.Buffers, +fw: Ac.Fits(N.Prog.two(g)), rd: Qu.Rides(N.Prog.two(g), w, v2), h: Gc.Alt(Fresh.walk(g, fx, s, y, w), Over.walk(g, fx, s, y, w))) -> Gc.Alt(Fresh.walk(g, fx, s, y, v2), Over.walk(g, fx, s, y, v2)):
  match h:
    case Inl{Tuple{pl, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+hs, Tuple{+e, Tuple{b, r}}}}}}}}:
      Inl{(pl, (c, (m, (x, (hs, (e, (b, Ri.then(N.Prog.two(g), e, w, v2, fw, r, rd))))))))}
    case Inr{Tuple{pl, Tuple{+c, Tuple{+m, Tuple{+x, Tuple{+e, Tuple{b, r}}}}}}}:
      Inr{(pl, (c, (m, (x, (e, (b, Ri.then(N.Prog.two(g), e, w, v2, fw, r, rd)))))))}

def next.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +vs: B.Vars(), +i: U32, +u: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +v2: Mm.Buffers, +tu: Turns(N.Prog.two(g), i, vs, u, ws, y, v2, q), sx: Six(g, s, q), co: Home(g, fx, u), a: Gc.Alt(Fresh.walk(g, fx, s, y, w), Over.walk(g, fx, s, y, w)), rd: Qu.Rides(N.Prog.two(g), w, v2), +fw: Ac.Fits(N.Prog.two(g))) -> Stepped(g, fx, s, i, vs, u):
  (ws, (y, (v2, (q, ((tu, sx), behind(g, fx, s, y, v2, home.turn(g, fx, vs, u, ws, v2, turns.run(N.Prog.two(g), i, vs, u, ws, y, v2, q, tu), co), over.on(g, fx, s, y, w, v2, fw, rd, a)))))))

def step.on(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, +co: Home(g, fx, u), +vs: B.Vars(), +i: U32, +fw: Ac.Fits(N.Prog.two(g)), +h: Stand(g, fx, s, c, m, x, hs, z, v), +rd: Qu.Rides(N.Prog.two(g), v, u), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i), +bl: Ri.Blind(vs, v),
  +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, +tn: Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), +ap: Wm.May(N.Prog.two(g), z, v), sx: Six(g, s, q), o: Either<Stays(g, m, x, v, y, w), B.Arrives(g, fx, s, y, w)>, mv: Ri.Moved(N.Prog.two(g), vs, u, ws, w)) -> Stepped(g, fx, s, i, vs, u):
  match o mv:
    case Inr{a} Tuple{+v2, Tuple{+r, +rd2}}:
      next.of(g, fx, s, vs, i, u, ws, y, w, q, v2, turns(N.Prog.two(g), i, vs, v, u, ws, y, w, v2, q, fw, rd, r, rd2, tn), sx, co, entered(g, fx, s, y, w, turns.placed(N.Prog.two(g), i, vs, v, ws, y, w, q, tn), rides.size(N.Prog.two(g), w, v2, rd2, home.size(g, fx, v2, home.turn(g, fx, vs, u, ws, v2, r, co))), a), rd2, fw)
    case Inl{Tuple{told, Tuple{+cw, o1}}} Tuple{+v2, Tuple{+r, +rd2}}:
      stays.of(g, fx, s, c, m, x, hs, z, v, u, vs, i, h, st, rn, bl, ws, y, w, q, tn, ap, told, cw, o1, co, v2, turns(N.Prog.two(g), i, vs, v, u, ws, y, w, v2, q, fw, rd, r, rd2, tn), sx, rd2)

def step.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +u: Mm.Buffers, co: Home(g, fx, u), +vs: B.Vars(), +i: U32, +fw: Ac.Fits(N.Prog.two(g)), +h: Stand(g, fx, s, c, m, x, hs, z, v), +rd: Qu.Rides(N.Prog.two(g), v, u), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i),
  t: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Gc.And(Gc.And(Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), Alone(N.Prog.two(g), z, vs, v)), Six(g, s, q)) & Either<Stays(g, m, x, v, y, w), B.Arrives(g, fx, s, y, w)>>>>>) -> Stepped(g, fx, s, i, vs, u):
  (+ws, (+y, (+w, (+q, (((+tn, (+bl, +ap)), sx), o))))) = t
  step.on(g, fx, s, c, m, x, hs, z, v, u, co, vs, i, fw, h, rd, st, rn, bl, ws, y, w, q, tn, ap, sx, o, Ri.turn(N.Prog.two(g), vs, v, u, ws, w, fw, turns.run(N.Prog.two(g), i, vs, v, ws, y, w, q, tn), bl, rd))

def step.at(n: Next.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +e: Mm.Buffers, +v: Mm.Buffers, +co: Home(g, fx, v), pl: S.Placed(z), +vs: B.Vars(), +i: U32, +fw: Ac.Fits(N.Prog.two(g)), right: V.Never(N.Prog.blocks(g), s), +bd: Bo.Bound(g, fx, s), +a: Stand(g, fx, s, c, m, x, hs, z, e), +rd: Qu.Rides(N.Prog.two(g), e, v), +st: S.Control.is(e, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i)) -> Stepped(g, fx, s, i, vs, v):
  step.of(g, fx, s, c, m, x, hs, z, e, v, co, vs, i, fw, a, rd, st, rn, n(g)(fx)(s)(c)(m)(x)(hs)(z)(e)(vs)(i)(right)(bd)(fw)(home.walk(g, fx, e, v, rd, co))(pl)(a)(st)(rn))

# LEMMA. n: one use of Next.law
def step(n: Next.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +fw: Ac.Fits(N.Prog.two(g)), right: V.Never(N.Prog.blocks(g), s), +bd: Bo.Bound(g, fx, s), h: Stands(g, fx, s, z, v), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i)) -> Stepped(g, fx, s, i, vs, v):
  (co, (pl, (+c, (+m, (+x, (+hs, (+e, (+a, +rd)))))))) = h
  step.at(n, g, fx, s, c, m, x, hs, z, e, v, co, pl, vs, i, fw, right, bd, a, rd, Ri.high(N.Prog.two(g), e, v, 0n, 0, {==}, {==}, rd, st), rn)

# what m turns use: the law of a turn, and that the program does not go wrong and stays in its limit
def Uses(m: Nat, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> Type:
  match m:
    case 0n:
      Unit
    case 1n+p:
      (Next.law() & (V.Never(N.Prog.blocks(g), s) & Bo.Bound(g, fx, s))) & Uses(p, g, fx, s)

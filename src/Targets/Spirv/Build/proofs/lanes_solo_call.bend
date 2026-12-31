# The first module behind the first call of a turn
# ================================================
#
# lanes_solo_first.bend goes until the first lane is at a call (Arrives of lanes_boots.bend). From there on the state is Stands: some turns ago the machine was at the call c of the program, and the walk since then stays in it (N.Since).
# That is what lanes_first.bend asks for, to begin with all lanes. LEMMA enter: at a call it holds, with no turn behind it. Next.law, OPEN: what one more turn does, in the call or at the next one. It speaks of the simulation of a block
# and of nothing about lanes. LEMMA step: from it, one more turn keeps Stands, and behind it no answer waits (Fresh).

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
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together_marks.bend as Mz
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_sees.bend as Se
import ./lanes_offer_real.bend as Of
import ./lanes_boots.bend as B
import ./lanes_walk_more.bend as Wm
import ./lanes_since.bend as Si
import ./lanes_track.bend as Tk
import ./lanes_solo_turns.bend as Tn

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

# The state
# ---------

# the machine was at the call c, in the memory m and x, and is at z and v now. hs: the forks since then. la: whether an answer of the host waits for the next turn
def Walk(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Hp.Ex(Bool, la => Gc.And(Gc.And(N.Scan.none(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), N.Since(j, g, x0, u, z, v, la, hs)))))))

# the memory of the lane at the call: it has its places in the memory that there is now, and this has the bottom frame
def Places(g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers) -> Data:
  match g:
    case N.Prog{_, +n, +y, _, _, +ms}:
      Gc.And(N.Cells.real(y, v, B.One(m, x)), Se.Cells.told(n, ms, v, B.One(m, x)))

def Space(g: N.Prog, +fx: Ss.Fix, +m: Words(), +x: S.Space) -> Data:
  match g:
    case N.Prog{_, _, +y, _, _, _}:
      Gc.And(S.Cells.fine(y, B.One(m, x)), Gc.And(Gc.And(N.Spaces.order([S.Lane{0n, x}], y), N.Room.now(m, x, 0n)), Gc.And(N.Spaces.pages([S.Lane{0n, x}], y), Gc.And(N.Root.limits([S.Lane{0n, x}], y, fx, None{}), N.Rested(y, None{}, 0n, 0, x)))))

# the call is one of the turn that starts at s
def Calls(+g: N.Prog, +s: Fl.Step, +c: Ss.Call) -> Data:
  Gc.And(Hp.Ex(Nat, n => {Fl.State.run(n, N.Prog.blocks(g), s) == Ss.Call.step(N.Prog.blocks(g), c) : Fl.Step}), Gc.And(Of.Held(S.Call.frames(c), None{}, N.Prog.blocks(g), s), {Ss.Call.is_good(c) == True{} : Bool}))

def Stand(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Calls(g, s, c), Gc.And(Space(g, fx, m, x), Gc.And(Places(g, m, x, v), Walk(g, c, m, x, hs, z, v))))

def Stands(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(B.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Stand(g, fx, s, c, m, x, hs, z, v))))))

# The same, and no answer of the host waits: so it is at a call, and behind each turn
def Walk.read(+g: N.Prog, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, x0 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, w => Hp.Ex(Nat, j => Gc.And(Gc.And(N.Scan.none(u, N.Prog.two(g)), N.Prog.calls(g, 0n, c, w, x0, u, B.One(m, x), x)), N.Since(j, g, x0, u, z, v, False{}, hs))))))

def Fresh(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(B.Placed(z), Hp.Ex(Ss.Call, c => Hp.Ex(Words(), m => Hp.Ex(S.Space, x => Hp.Ex(N.Halfs(), hs => Gc.And(Calls(g, s, c), Gc.And(Space(g, fx, m, x), Gc.And(Places(g, m, x, v), Walk.read(g, c, m, x, hs, z, v)))))))))

def fresh(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, h: Fresh(g, fx, s, z, v)) -> Stands(g, fx, s, z, v):
  (pl, (+c, (+m, (+x, (+hs, (a, (b, (e, (+x0, (+u, (+w, (+j, k)))))))))))) = h
  (pl, (c, (m, (x, (hs, (a, (b, (e, (x0, (u, (w, (j, (False{}, k)))))))))))))

# At a call
# ---------

def cpu.self(c: S.Cpu, +two: U32) -> S.Vars.cpu(S.Cpu.vars(c, two), c):
  match c:
    case S.Cpu{_, _, _, _, _}:
      ({==}, ({==}, ({==}, ({==}, {==}))))

def entered(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, p: B.Placed(z), h: B.Arrives(g, fx, s, z, v)) -> Fresh(g, fx, s, z, v):
  match g p h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} p Tuple{+c, Tuple{Tuple{+k, comes}, Tuple{held, Tuple{good, Tuple{_, Tuple{scan, Tuple{+m, Tuple{+x, Tuple{+w, Tuple{calls, Tuple{Tuple{fine, places}, Tuple{order, rest}}}}}}}}}}}}:
      (p, (c, (m, (x, (Nil{}, (((k, comes), (held, good)), ((fine, (order, rest)), (places, (z, (v, (w, (0n, ((scan, calls), Si.start(N.Prog{bs, n, y, top, two, ms}, z, v, cpu.self(z, Gr.U(two))))))))))))))))

# LEMMA
def enter(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, p: B.Placed(z), h: B.Arrives(g, fx, s, z, v)) -> Stands(g, fx, s, z, v):
  fresh(g, fx, s, z, v, entered(g, fx, s, z, v, p, h))

# One more turn
# -------------

# the turn went from v to ws, y and w. It stays in the call: the bottom frame is as it was, and once there is a fork the machine comes to no function of the program
def Stays(+g: N.Prog, +m: Words(), +x: S.Space, +hs: N.Halfs(), +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers) -> Data:
  Gc.And(Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), Gc.Alt(Gc.And({hs == Nil{} : N.Halfs()}, {N.Turn.half(ws, w) == Nil{} : N.Halfs()}), {N.Enters(g, y) == False{} : Bool}))

# when the turn asks for pages (4), it is for the memory or for the arrays, and the high half of the answer is 0
def Pages(+q: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt({U32.is_eq(q, 4) == False{} : Bool}, Gc.And(S.Control.is(w, 5, 0), Hp.Ex(U32, b => Gc.And(S.Control.is(w, 3, b), Gc.Alt({b == 1 : U32}, {b == 2 : U32})))))

# what each turn does besides, as in Turned of lanes_boots.bend: the words behind the machine are not written, and the frame register is not 0
def Turns(+two: Nat, +i: U32, +vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32) -> Data:
  Gc.And({Tn.Turn(vs, v) == Some{Me.St{ws, w}} : Tn.Mst()}, Gc.And(B.Ran(ws, two, y, i, q), Gc.And(S.Control.is(w, 0, q), Gc.And(S.Words.both(128n, v, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), Gc.And(B.Placed(y), Pages(q, w))))))

# OPEN. ONE TURN BEHIND A CALL, with no question open: it means something, and the machine stays in the call or is at the next one. V.Never: the program does not go wrong
def Next.law() -> Type:
  @+g: N.Prog -> @+fx: Ss.Fix -> @+s: Fl.Step -> @+c: Ss.Call -> @+m: Words() -> @+x: S.Space -> @+hs: N.Halfs() -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+vs: B.Vars() -> @+i: U32 ->
    V.Never(N.Prog.blocks(g), s) -> Stand(g, fx, s, c, m, x, hs, z, v) -> S.Control.is(v, 0, 0) -> B.Runs(vs, N.Prog.two(g), z, i) ->
      Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Turns(N.Prog.two(g), i, vs, v, ws, y, w, q) & Either<Stays(g, m, x, hs, ws, y, w), B.Arrives(g, fx, s, y, w)>>>>>

def Stepped(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +i: U32, +vs: B.Vars(), +v: Mm.Buffers) -> Type:
  Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Turns(N.Prog.two(g), i, vs, v, ws, y, w, q) & Fresh(g, fx, s, y, w)>>>>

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

# the walk gets one turn longer
def since(+j: Nat, +la: Bool, +g: N.Prog, +x0: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), +st: S.Control.is(v, 0, 0), h: N.Since(j, g, x0, u, z, v, la, hs), f: Wm.More(Gr.U(N.Prog.two(g)), z, v, y, w, gs),
  o: Gc.Alt(Gc.And({hs == Nil{} : N.Halfs()}, {gs == Nil{} : N.Halfs()}), {N.Enters(g, y) == False{} : Bool})) -> N.Since(1n+j, g, x0, u, y, w, False{}, List.append(&2, N.Half, hs, gs)):
  match o:
    case Inl{Tuple{+a, +b}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, a) : N.Since(1n+j, g, x0, u, y, w, False{}, List.append(&2, N.Half, _, gs))
      %Equal.sym(N.Halfs(), gs, Nil{}, b) : N.Since(1n+j, g, x0, u, y, w, False{}, List.append(&2, N.Half, Nil{}, _))
      Si.none(j, False{}, la, g, Gr.U(N.Prog.two(g)), S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, y, w, full.vars(x0, Gr.U(N.Prog.two(g))), two.vars(x0, Gr.U(N.Prog.two(g))), st, (%a : N.Since(j, g, x0, u, z, v, la, _); h), (%b : Wm.More(Gr.U(N.Prog.two(g)), z, v, y, w, _); f))
    case Inr{+c}:
      Si.more(j, False{}, la, g, Gr.U(N.Prog.two(g)), S.Cpu.vars(x0, Gr.U(N.Prog.two(g))), u, z, v, hs, y, w, gs, full.vars(x0, Gr.U(N.Prog.two(g))), two.vars(x0, Gr.U(N.Prog.two(g))), c, st, h, f)

def size(+v: Mm.Buffers, +w: Mm.Buffers, +e: {Mz.Sizes(w) == Mz.Sizes(v) : Tr.Tree<U32>}) -> {W.Size(w, 1) == W.Size(v, 1) : Mu()}:
  Equal.trans(Mu(), W.Size(w, 1), Tr.Tree.get(U32, Mz.Sizes(w), 1), W.Size(v, 1), Equal.sym(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), 1), W.Size(w, 1), Mz.size.at(w, 1)),
    Equal.trans(Mu(), Tr.Tree.get(U32, Mz.Sizes(w), 1), Tr.Tree.get(U32, Mz.Sizes(v), 1), W.Size(v, 1), Equal.cong(Tr.Tree<U32>, Mu(), t => Tr.Tree.get(U32, t, 1), Mz.Sizes(w), Mz.Sizes(v), e), Mz.size.at(v, 1)))

def size.same(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Tn.Same(two, v, w)) -> {W.Size(w, 1) == W.Size(v, 1) : Mu()}:
  (_, e) = h
  size(v, w, e)

def real(+y: Rt.Layout, +c: S.Cells, +v: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: N.Cells.real(y, v, c)) -> N.Cells.real(y, w, c):
  match c h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+n, Tuple{b, d}}}:
      (a, (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{n}, e, b), d)))

def places(g: N.Prog, +m: Words(), +x: S.Space, +v: Mm.Buffers, +w: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: Places(g, m, x, v), t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x))) -> Places(g, m, x, w):
  match g h t:
    case N.Prog{_, _, +y, _, _, _} Tuple{r, _} t:
      (real(y, B.One(m, x), v, w, e, r), t)

def ran.cpu(+ws: B.Vars(), +two: Nat, +y: S.Cpu, +i: U32, +q: U32, h: B.Ran(ws, two, y, i, q)) -> S.Vars.cpu(ws, y):
  (_, (c, _)) = h
  c

def stay(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +y: S.Cpu, +w: Mm.Buffers, +gs: N.Halfs(), h: Stand(g, fx, s, c, m, x, hs, z, v), +st: S.Control.is(v, 0, 0), f: Wm.More(Gr.U(N.Prog.two(g)), z, v, y, w, gs),
  +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, t: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), o: Gc.Alt(Gc.And({hs == Nil{} : N.Halfs()}, {gs == Nil{} : N.Halfs()}), {N.Enters(g, y) == False{} : Bool}), pl: B.Placed(y)) -> Fresh(g, fx, s, y, w):
  (a, (b, (p, (+x0, (+u, (+k, (+j, (+la, (r, n))))))))) = h
  (pl, (c, (m, (x, (List.append(&2, N.Half, hs, gs), (a, (b, (places(g, m, x, v, w, e, p, t), (x0, (u, (k, (1n+j, (r, since(j, la, g, x0, u, hs, z, v, y, w, gs, st, n, f, o))))))))))))))

def stays.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +h: Stand(g, fx, s, c, m, x, hs, z, v), +st: S.Control.is(v, 0, 0), rn: B.Runs(vs, N.Prog.two(g), z, i),
  +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, tn: Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), told: Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, B.One(m, x)), o: Gc.Alt(Gc.And({hs == Nil{} : N.Halfs()}, {N.Turn.half(ws, w) == Nil{} : N.Halfs()}), {N.Enters(g, y) == False{} : Bool})) -> Stepped(g, fx, s, i, vs, v):
  (f, (a, (t2, _))) = rn
  (+e, (+ran, (+st2, (+b, (+pl, pg))))) = tn
  (ws, (y, (w, (q, ((e, (ran, (st2, (b, (pl, pg))))), stay(g, fx, s, c, m, x, hs, z, v, y, w, N.Turn.half(ws, w), h, st, more(Gr.U(N.Prog.two(g)), vs, z, v, ws, y, w, full(vs, f), a, t2, ran.cpu(ws, N.Prog.two(g), y, i, q, ran), e), size.same(N.Prog.two(g), v, w, Tn.same.turn(N.Prog.two(g), vs, v, ws, w, e, b)), told, o, pl))))))

def next.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +vs: B.Vars(), +i: U32, +v: Mm.Buffers, +ws: B.Vars(), +y: S.Cpu, +w: Mm.Buffers, +q: U32, tn: Turns(N.Prog.two(g), i, vs, v, ws, y, w, q), a: B.Arrives(g, fx, s, y, w)) -> Stepped(g, fx, s, i, vs, v):
  (e, (ran, (st, (b, (+pl, pg))))) = tn
  (ws, (y, (w, (q, ((e, (ran, (st, (b, (pl, pg))))), entered(g, fx, s, y, w, pl, a))))))

def step.of(+g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +c: Ss.Call, +m: Words(), +x: S.Space, +hs: N.Halfs(), +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, +h: Stand(g, fx, s, c, m, x, hs, z, v), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i),
  t: Sigma<B.Vars(), ws => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<U32, q => Turns(N.Prog.two(g), i, vs, v, ws, y, w, q) & Either<Stays(g, m, x, hs, ws, y, w), B.Arrives(g, fx, s, y, w)>>>>>) -> Stepped(g, fx, s, i, vs, v):
  (+ws, (+y, (+w, (+q, (tn, e))))) = t
  match e:
    case Inr{a}:
      next.of(g, fx, s, vs, i, v, ws, y, w, q, tn, a)
    case Inl{Tuple{told, o}}:
      stays.of(g, fx, s, c, m, x, hs, z, v, vs, i, h, st, rn, ws, y, w, q, tn, told, o)

# LEMMA. n: one use of Next.law
def step(n: Next.law(), +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +vs: B.Vars(), +i: U32, right: V.Never(N.Prog.blocks(g), s), h: Stands(g, fx, s, z, v), +st: S.Control.is(v, 0, 0), +rn: B.Runs(vs, N.Prog.two(g), z, i)) -> Stepped(g, fx, s, i, vs, v):
  (_, (+c, (+m, (+x, (+hs, +a))))) = h
  step.of(g, fx, s, c, m, x, hs, z, v, vs, i, a, st, rn, n(g)(fx)(s)(c)(m)(x)(hs)(z)(v)(vs)(i)(right)(a)(st)(rn))

# what m turns use: the law of a turn, and that the program does not go wrong
def Uses(m: Nat, +g: N.Prog, +s: Fl.Step) -> Type:
  match m:
    case 0n:
      Unit
    case 1n+p:
      (Next.law() & V.Never(N.Prog.blocks(g), s)) & Uses(p, g, s)

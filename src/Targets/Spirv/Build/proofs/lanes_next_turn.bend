# The next turn of a lane behind a call
# =====================================
#
# A lane made the steps as since its call c, as the state says it (On of ./lanes_hosted.bend), and no question is open. Road.law of ./lanes_road.bend says where the way goes from a call; here it is followed to the last call d on the way,
# and then to the place where the lane is, zh and vh. There is one of these, or a run of c is wrong:
#
#   Step      the machine makes a turn from there: what it touches and leaves, and where it comes to
#   Bulk      a turn with a mark
#   Ret       the machine is before the return at the depth 1: the run has its end
#   Exits     it is behind this return, on its way to say the status to the host (Exits of ./lanes_now.bend)
#   Gave      a helper gives up there, in its call
#
# LEMMA next.
import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_quits.bend as Qt
import ./lanes_meets.bend as Mt
import ./lanes_over_run.bend as Ov
import ./lane_named.bend as Nm
import ./lanes_big.bend as Bg
import ./lanes_road.bend as Rl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/together.bend as Tg
import ../../Machine/proofs/may_memory.bend as Mo
import ../../Machine/proofs/ks.bend as Ks
import ./lanes_walk_reads.bend as Wr

def T() -> Tr.Act:
  Tr.Act.turn{}

def Mu() -> Data:
  Maybe<&2, U32>

# The answer that waits
# ---------------------

# waits, last: whether an answer of the host waits before the way as and behind it
def Flag(as: Tr.Acts(), +waits: Bool, +last: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      {last == waits : Bool}
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(Bool, b => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Sy.Waits(a, waits, v, u, b), Flag(rest, b, last, two, d1, u)))))))

# The place
# ---------

# behind the turn from zh and vh, which the way bs of the call d makes: to the machine z1 and the buffers u1. more: the way goes on there
def Ahead(more: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  match more:
    case True{}:
      Gc.And(Tu.Alone(g, zh, vh, z1), N.Above(z1))
    case False{}:
      Gc.Alt(Gc.Alt(Hp.Ex(Mt.Pose, e => Hp.Ex(N.Halfs(), hs => Gc.And(Tu.Clear.last(Some{Mt.Pose.call(e)}, g, zh, vh, z1), Mt.Next(1n, g, x, l, d, cs, e, z1, u1, hs)))), Mt.Return.at(T(), g, zh, vh)),
        Hp.Ex(Maybe<&2, Nt.Res>, r => Gc.And(Gc.And(Tu.Alone(g, zh, vh, z1), Rl.Why(l, x, Mt.Pose.call(d), r)), Tu.Stops(g, l, z1, u1, r))))

def Step(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Bool, more => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(T(), N.Prog.two(g), zh, vh, z1, u1, gs), Gc.And(Sy.Step.says(T(), False{}, more, last, q, N.Prog.two(g), zh, vh, z1, u1), Ahead(more, g, x, l, d, cs, zh, vh, z1, u1)))))))

def Bulk(+g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(S.Cpu, d3 => Hp.Ex(Mm.Buffers, w => Hp.Ex(S.Cpu, z1 => Hp.Ex(Mm.Buffers, u1 => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.bulk{d3, w}, N.Prog.two(g), zh, vh, z1, u1, gs), Sy.Step.cells(N.Prog.two(g), zh, vh)))))))

# a helper that gave up does no whole turn: its head runs to its end, and it does only what q allows, and reads only what is its own
def Gave.head(+q: Ck.Rule, +last: Bool, +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  +ts = Tg.Code.touches(Ks.Turn.head(), 0, 0, 0, S.Cpu.vars(zh, Gr.U(N.Prog.two(g))), vh)
  Gc.And(Tu.Gives.up(N.Prog.two(g), zh, vh), Gc.And(Mo.Yes(Mo.Touches.may(q, ts)), {Wr.Reads.own(ts, N.Prog.two(g), last) == True{} : Bool}))

# a helper gave up at z2 and u, and the host put something since then
def Gave(+q0: Ck.Rule, +last: Bool, +l: Nat, +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.And(Gc.Lt(0n, l), Gc.And(Gave.head(q0, last, g, zh, vh), Hp.Ex(Tr.Acts(), q => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), ks => Gc.And(Tu.Hosts(q), Gc.And(Tr.Track(q, N.Prog.two(g), z2, u, zh, vh, ks), Gc.And(Tu.Gives.up(N.Prog.two(g), z2, u), N.Above(z2))))))))))

# the machine is before the return at the depth 1, or behind it
def Over(+zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Ov.Ret(zh, vh), N.Exits(zh, vh))

# the run from d has its end w there, or had it at z2 and u, and the lane made the steps q since then. The memory of the first lane has a page there
def Past(+g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Nt.Res, w => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(Tr.Acts(), q => Gc.And(Gc.And(Gc.And(Rl.Why(l, x, Mt.Pose.call(d), Some{w}), Bg.Root(l, u)), Qt.Quits(g, l, z2, u, w)), Gc.And(Ov.Ups(q, N.Prog.two(g), z2, u, zh, vh), Over(zh, vh)))))))

def There(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Alt(Step(q, last, g, x, l, d, cs, zh, vh), Bulk(g, zh, vh)), Gc.Alt(Past(g, x, l, d, zh, vh), Gave(q, last, l, g, zh, vh)))

def Pose.space(d: Mt.Pose) -> S.Space:
  match d:
    case Mt.Pose{_, _, _, s, _}:
      s

# the lane is at zh and vh since the call d, where it had zd and vd and the places p
def From(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hq: N.Halfs()) -> Data:
  Hp.Ex(S.Cpu, zd => Hp.Ex(Mm.Buffers, vd => Hp.Ex(Tr.Acts(), q => Hp.Ex(Bl.Where, p => Gc.And(Gc.And(Mt.Here(g, x, l, d, zd, vd, cs), Bl.Where.is(l, N.Prog.layout(g), cs, Pose.space(d), p)), Gc.And(Ho.On(q, False{}, l, g, zd, vd, zh, vh, hq), There(Kr.Rule(n9, x, p), last, g, x, l, d, cs, zh, vh)))))))

# THE RESULT: a run of c is wrong, or this is so of the last call d, n blocks behind c. It gave no value to a frame, and the memory of the others is as at c
def Last(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(Mt.Pose, d => Gc.And(Gc.And(Mt.Blocks(n, N.Prog.blocks(g), c, d), Gc.Alt({n == 0n : Nat}, {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool})), Gc.And(N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), Mt.Pose.mem(d), S.Cells.mem(cs)), From(n9, last, g, x, l, d, S.Cells.with(cs, Mt.Pose.mem(d)), zh, vh, hh)))))

def Found(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.Alt(Mt.Near(x, c), Last(n9, last, g, x, l, c, cs, zh, vh, hh))

# LEMMA, its text
def Next.law() -> Type:
  @+n9: Nat -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Mt.Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Mt.Here(g, x, l, c, z, v, cs) -> Ho.On(as, False{}, l, g, z, v, zh, vh, hh) -> Flag(as, False{}, last, N.Prog.two(g), z, v) -> S.Control.is(vh, 0, 0) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh)

# Steps
# -----

def says.at(+as: Tr.Acts(), +old: Nat, +b: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Sy.Says(as, old, b, q, Nil{}, two, d, u)) -> Sy.Says(as, old, b, q, Nil{}, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b0, _}}:
      %a : Sy.Says(as, old, b, q, Nil{}, two, _, u2)
      %b0 : Sy.Says(as, old, b, q, Nil{}, two, d, _)
      h

def track.at(+as: Tr.Acts(), +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), +ze: S.Cpu, +ue: Mm.Buffers, +ks: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tr.Track(as, two, d, u, ze, ue, ks)) -> Tr.Track(as, two, d2, u2, ze, ue, ks):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tr.Track(as, two, _, u2, ze, ue, ks)
      %b : Tr.Track(as, two, d, _, ze, ue, ks)
      h

def clear.cut(as: Tr.Acts(), +r: Tr.Acts(), +f: Rl.Mc(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), h: Tu.Clear(Tr.Join(as, r), f, g, z, v)) -> Tu.Clear(r, f, g, zh, vh):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      %Equal.sym(S.Cpu, zh, z, a) : Tu.Clear(r, f, g, _, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : Tu.Clear(r, f, g, z, _)
      h
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{s1, Tuple{_, h}}}}}:
      clear.cut(rest, r, f, g, d1, y, zh, vh, ks, t, Rl.alone.one(Tr.Join(rest, r), f, g, e1, y1, gs1, d1, y, gs, Tr.step.one(a, N.Prog.two(g), z, v, e1, y1, gs1, d1, y, gs, s1, s), h))

def track.cut(as: Tr.Acts(), +r: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +ze: S.Cpu, +ue: Mm.Buffers, +hs: N.Halfs(), t: Tr.Track(as, two, z, v, zh, vh, hh), h: Tr.Track(Tr.Join(as, r), two, z, v, ze, ue, hs)) -> Hp.Ex(N.Halfs(), ks => Tr.Track(r, two, zh, vh, ze, ue, ks)):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      (hs, (%Equal.sym(S.Cpu, zh, z, a) : Tr.Track(r, two, _, vh, ze, ue, hs); (%Equal.sym(Mm.Buffers, vh, v, b) : Tr.Track(r, two, z, _, ze, ue, hs); h)))
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{+ks1, Tuple{s1, Tuple{_, h}}}}}}:
      track.cut(rest, r, two, d1, y, zh, vh, ks, ze, ue, ks1, t, track.at(Tr.Join(rest, r), two, e1, y1, gs1, d1, y, gs, ze, ue, ks1, Tr.step.one(a, two, z, v, e1, y1, gs1, d1, y, gs, s1, s), h))

# the flag is one
def four.not(-X: Type, +v: Mm.Buffers, +a: S.Control.is(v, 0, 4), +b: S.Control.is(v, 0, 0)) -> X:
  K.ft(X, (%Tr.at.one(4, 0, Me.Read(v, 0, 0), a, b) : {U32.is_eq(0, _) == False{} : Bool}; {==}))

def waits.host(+waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +b2: Bool, h: N.Break.next(waits, v, u, b), k: N.Break.next(waits, v, u, b2)) -> {b == b2 : Bool}:
  match h k:
    case Inl{Tuple{_, +e}} Inl{Tuple{_, +f}}:
      Equal.trans(Bool, b, True{}, b2, e, Equal.sym(Bool, b2, True{}, f))
    case Inr{Tuple{_, Tuple{_, +e}}} Inr{Tuple{_, Tuple{_, +f}}}:
      Equal.trans(Bool, b, False{}, b2, e, Equal.sym(Bool, b2, False{}, f))
    case Inl{Tuple{+a, _}} Inr{Tuple{Tuple{+z, _}, _}}:
      four.not({b == b2 : Bool}, v, a, z)
    case Inr{Tuple{Tuple{+z, _}, _}} Inl{Tuple{+a, _}}:
      four.not({b == b2 : Bool}, v, a, z)

def waits.one(a: Tr.Act, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +b2: Bool, h: Sy.Waits(a, waits, v, u, b), k: Sy.Waits(a, waits, v, u, b2)) -> {b == b2 : Bool}:
  match a h k:
    case Tr.Act.turn{} +h +k:
      Equal.trans(Bool, b, False{}, b2, h, Equal.sym(Bool, b2, False{}, k))
    case Tr.Act.bulk{_, _} +h +k:
      Equal.trans(Bool, b, False{}, b2, h, Equal.sym(Bool, b2, False{}, k))
    case Tr.Act.host{_} h k:
      waits.host(waits, v, u, b, b2, h, k)

def waits.at(+a: Tr.Act, +waits: Bool, +v: Mm.Buffers, +b: Bool, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Sy.Waits(a, waits, v, u, b)) -> Sy.Waits(a, waits, v, u2, b):
  match o:
    case Tuple{_, Tuple{+b0, _}}:
      %b0 : Sy.Waits(a, waits, v, _, b)
      h

def flag.at(+as: Tr.Acts(), +b: Bool, +b2: Bool, +last: Bool, +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), +e: {b == b2 : Bool}, o: Tr.One(d, u, gs, d2, u2, gs2), h: Flag(as, b, last, two, d, u)) -> Flag(as, b2, last, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b0, _}}:
      %e : Flag(as, _, last, two, d2, u2)
      %a : Flag(as, b, last, two, _, u2)
      %b0 : Flag(as, b, last, two, d, _)
      h

def says.cut(as: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +last: Bool, +q: Ck.Rule, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), t: Tr.Track(as, two, z, v, zh, vh, hh), f: Flag(as, waits, last, two, z, v), h: Sy.Says(Tr.Join(as, r), List.length(&2, Tr.Act, as), waits, q, Nil{}, two, z, v)) -> Sy.Says(r, 0n, last, q, Nil{}, two, zh, vh):
  match as t f h:
    case Nil{} Tuple{+a, Tuple{+b, _}} +f h:
      %Equal.sym(S.Cpu, zh, z, a) : Sy.Says(r, 0n, last, q, Nil{}, two, _, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : Sy.Says(r, 0n, last, q, Nil{}, two, z, _)
      %Equal.sym(Bool, last, waits, f) : Sy.Says(r, 0n, _, q, Nil{}, two, z, v)
      h
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{+b1, Tuple{+s1, Tuple{+w1, f}}}}}} Tuple{+e2, Tuple{+y2, Tuple{+gs2, Tuple{+s2, Tuple{_, Tuple{_, Tuple{+b2, Tuple{+w2, h}}}}}}}}:
      +o1 = {Tr.step.one(a, two, z, v, e1, y1, gs1, d1, y, gs, s1, s) : Tr.One(e1, y1, gs1, d1, y, gs)}
      +o2 = {Tr.step.one(a, two, z, v, e2, y2, gs2, d1, y, gs, s2, s) : Tr.One(e2, y2, gs2, d1, y, gs)}
      says.cut(rest, r, b2, last, q, two, d1, y, zh, vh, ks, t,
        flag.at(rest, b1, b2, last, two, e1, y1, gs1, d1, y, gs, waits.one(a, waits, v, y, b1, b2, waits.at(a, waits, v, b1, e1, y1, gs1, d1, y, gs, o1, w1), waits.at(a, waits, v, b2, e2, y2, gs2, d1, y, gs, o2, w2)), o1, f),
        says.at(Tr.Join(rest, r), List.length(&2, Tr.Act, rest), b2, q, two, e2, y2, gs2, d1, y, gs, o2, (%K.sub.zero(List.length(&2, Tr.Act, rest)) : Sy.Says(Tr.Join(rest, r), _, b2, q, Nil{}, two, e2, y2); h)))

# no return from a collection is on the way, so it comes behind it
def returned.cut(as: Tr.Acts(), +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), on: Tr.On(as, g, z, v, zh, vh, hh), h: Mt.Returned(Tr.Join(as, r), g, z, v)) -> Mt.Returned(r, g, zh, vh):
  match as on h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      %Equal.sym(S.Cpu, zh, z, a) : Mt.Returned(r, g, _, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : Mt.Returned(r, g, z, _)
      h
    case Con{+a, +rest} Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, o}, Tuple{_, i}}}}}}} Inl{k}:
      Mt.back.at(a, Mt.Returned(r, g, zh, vh), g, z, v, d1, u, gs, s, k, Mt.out.calm(a, g, z, v, d1, u, o))
    case Con{+a, +rest} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, o}, i}}}} Inl{k}:
      Mt.back.at(a, Mt.Returned(r, g, zh, vh), g, z, v, d1, u, Nil{}, s, k, o)
    case Con{+a, +rest} Inl{Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{+s, _}, Tuple{_, i}}}}}}} Inr{Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}}:
      returned.cut(rest, r, g, d1, u, zh, vh, ks, Tr.in.on(rest, g, d1, u, zh, vh, ks, i), Mt.returned.at(Tr.Join(rest, r), g, d2, u2, gs2, d1, u, gs, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, gs, s2, s), k))
    case Con{+a, +rest} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{+s, _}, i}}}} Inr{Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{s2, k}}}}}:
      returned.cut(rest, r, g, d1, u, zh, vh, hh, i, Mt.returned.at(Tr.Join(rest, r), g, d2, u2, gs2, d1, u, Nil{}, Tr.step.one(a, N.Prog.two(g), z, v, d2, u2, gs2, d1, u, Nil{}, s2, s), k))

# The turn from there
# -------------------

def asks.not(-X: Type, +v: Mm.Buffers, +o: S.Control.is(v, 0, 0), h: Sy.Asks(v)) -> X:
  match h:
    case Tuple{+q, Tuple{+a, +n}}:
      K.ft(X, (%Tr.at.one(q, 0, Me.Read(v, 0, 0), a, o) : {U32.is_eq(_, 0) == False{} : Bool}; n))

# what is behind the whole way: f is its next call, or its end
def Fin(f: Maybe<&2, Mt.Pose>, +r: Tr.Acts(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers) -> Data:
  match f:
    case Some{+e}:
      Hp.Ex(N.Halfs(), hs => Gc.Alt(Mt.Next(1n, g, x, l, d, cs, e, z1, u1, hs), Mt.Returned(r, g, zh, vh)))
    case None{}:
      Hp.Ex(Maybe<&2, Nt.Res>, w => Gc.And(Rl.Why(l, x, Mt.Pose.call(d), w), Tu.Stops(g, l, z1, u1, w)))

def Call.of(f: Maybe<&2, Mt.Pose>) -> Rl.Mc():
  match f:
    case Some{e}:
      Some{Mt.Pose.call(e)}
    case None{}:
      None{}

def return.of(+g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers, h: Mt.Returned([T()], g, zh, vh)) -> Mt.Return.at(T(), g, zh, vh):
  match h:
    case Inl{h}:
      h
    case Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, h}}}}}:
      Empty.absurd(Mt.Return.at(T(), g, zh, vh), h)

def ahead.last(f: Maybe<&2, Mt.Pose>, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, c: Tu.Clear.last(Call.of(f), g, zh, vh, z1), h: Fin(f, [T()], g, x, l, d, cs, zh, vh, z1, u1)) -> Ahead(False{}, g, x, l, d, cs, zh, vh, z1, u1):
  match f c h:
    case Some{+e} c Tuple{+hs, Inl{n}}:
      Inl{Inl{(e, (hs, (c, n)))}}
    case Some{+e} _ Tuple{+hs, Inr{k}}:
      Inl{Inr{return.of(g, zh, vh, k)}}
    case None{} c Tuple{+w, Tuple{y, k}}:
      Inr{(w, ((c, y), k))}

def ahead(r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z1: S.Cpu, +u1: Mm.Buffers, +z2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), t: Tr.Track(r, N.Prog.two(g), z1, u1, z2, u2, ks), c: Tu.Clear.at(T(), r, Call.of(f), g, zh, vh, z1), h: Fin(f, Con{T(), r}, g, x, l, d, cs, zh, vh, z2, u2)) ->
  Ahead(Sy.Is.more(r), g, x, l, d, cs, zh, vh, z1, u1):
  match r t c h:
    case Nil{} Tuple{+a, Tuple{+b, _}} c h:
      ahead.last(f, g, x, l, d, cs, zh, vh, z1, u1, c, (%a : Fin(f, [T()], g, x, l, d, cs, zh, vh, _, u1); (%b : Fin(f, [T()], g, x, l, d, cs, zh, vh, z2, _); h)))
    case Con{_, _} _ c _:
      c

def clear.at(+r: Tr.Acts(), +f: Rl.Mc(), +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tu.Clear.at(T(), r, f, g, zh, vh, d)) -> Tu.Clear.at(T(), r, f, g, zh, vh, d2):
  match o:
    case Tuple{+a, _}:
      %a : Tu.Clear.at(T(), r, f, g, zh, vh, _)
      h

def step.says.at(+more: Bool, +last: Bool, +q: Ck.Rule, +two: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Sy.Step.says(T(), False{}, more, last, q, two, zh, vh, d, u)) -> Sy.Step.says(T(), False{}, more, last, q, two, zh, vh, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Sy.Step.says(T(), False{}, more, last, q, two, zh, vh, _, u2)
      %b : Sy.Step.says(T(), False{}, more, last, q, two, zh, vh, d, _)
      h

# the way goes on behind zh and vh with a
def onward(a: Tr.Act, +r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u2: Mm.Buffers, +ks: N.Halfs(), +o: S.Control.is(vh, 0, 0), t: Tr.Track(Con{a, r}, N.Prog.two(g), zh, vh, z2, u2, ks), c: Tu.Clear(Con{a, r}, Call.of(f), g, zh, vh),
  s: Sy.Says(Con{a, r}, 0n, last, q, Nil{}, N.Prog.two(g), zh, vh), h: Fin(f, Con{a, r}, g, x, l, d, cs, zh, vh, z2, u2)) -> There(q, last, g, x, l, d, cs, zh, vh):
  match a t c s h:
    case Tr.Act.turn{} Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+ks1, Tuple{+s1, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{+s2, Tuple{c, _}}}}} Tuple{+e2, Tuple{+y2, Tuple{+gs2, Tuple{+s3, Tuple{k, _}}}}} h:
      Inl{Inl{(Sy.Is.more(r), (z1, (u1, (gs, (s1, (step.says.at(Sy.Is.more(r), last, q, N.Prog.two(g), zh, vh, e2, y2, gs2, z1, u1, gs, Tr.step.one(T(), N.Prog.two(g), zh, vh, e2, y2, gs2, z1, u1, gs, s3, s1), k),
        ahead(r, f, g, x, l, d, cs, zh, vh, z1, u1, z2, u2, ks1, t, clear.at(r, Call.of(f), g, zh, vh, e1, y1, gs1, z1, u1, gs, Tr.step.one(T(), N.Prog.two(g), zh, vh, e1, y1, gs1, z1, u1, gs, s2, s1), c), h)))))))}}
    case Tr.Act.bulk{+d3, +w} Tuple{+z1, Tuple{+u1, Tuple{+gs, Tuple{+ks1, Tuple{s1, _}}}}} _ Tuple{+e2, Tuple{+y2, Tuple{+gs2, Tuple{_, Tuple{k, _}}}}} _:
      Inl{Inr{(d3, (w, (z1, (u1, (gs, (s1, k))))))}}
    case Tr.Act.host{+w} _ _ Tuple{+e2, Tuple{+y2, Tuple{+gs2, Tuple{_, Tuple{k, _}}}}} _:
      asks.not(There(q, last, g, x, l, d, cs, zh, vh), vh, o, k)

# The end is behind the lane
# --------------------------

def exit.on(q: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, x: N.Exits(d, v), h: Ov.Ups(q, N.Prog.two(g), d, v, zh, vh)) -> N.Exits(zh, vh):
  match q h:
    case Nil{} Tuple{+a, +b}:
      %Equal.sym(S.Cpu, zh, d, a) : N.Exits(_, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : N.Exits(d, _)
      x
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, Tuple{Inl{o}, _}}}}}:
      Ov.below.not(N.Exits(zh, vh), d1, Ov.exit.turn(N.Prog.two(g), d, v, d1, y, gs, x, s), o)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{_, Tuple{Inr{o}, h}}}}}:
      exit.on(rest, g, d1, y, zh, vh, o, h)
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      Ov.exit.bulk(N.Exits(zh, vh), N.Prog.two(g), d, v, d1, y, gs, d3, w, x, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{Tuple{+a, _}, +s}, Tuple{_, h}}}}}:
      exit.on(rest, g, d1, y, zh, vh, Ov.exit.host(d1, v, y, Ov.host.code(v, y, N.Prog.two(g), s), Ov.host.open(v, y, N.Prog.two(g), s), (%Equal.sym(S.Cpu, d1, d, a) : N.Exits(_, v); x)), h)

def ret.on(q: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, r: Ov.Ret(d, v), h: Ov.Ups(q, N.Prog.two(g), d, v, zh, vh)) -> Over(zh, vh):
  match q h:
    case Nil{} Tuple{+a, +b}:
      %Equal.sym(S.Cpu, zh, d, a) : Over(_, vh)
      %Equal.sym(Mm.Buffers, vh, v, b) : Over(d, _)
      Inl{r}
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, Tuple{Inl{o}, _}}}}}:
      Ov.below.not(Over(zh, vh), d1, Ov.ret.turn(N.Prog.two(g), d, v, d1, y, gs, r, s), o)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{_, Tuple{Inr{o}, h}}}}}:
      Inr{exit.on(rest, g, d1, y, zh, vh, o, h)}
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      Ov.ret.bulk(Over(zh, vh), N.Prog.two(g), d, v, d1, y, gs, d3, w, r, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{Tuple{+a, _}, s}, Tuple{_, h}}}}}:
      ret.on(rest, g, d1, y, zh, vh, Ov.ret.host(d1, v, y, Ov.host.code(v, y, N.Prog.two(g), s), (%Equal.sym(S.Cpu, d1, d, a) : Ov.Ret(_, v); r)), h)

def trap.on(q: Tr.Acts(), -X: Type, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +r: {Me.Read(v, 0, 0) == Some{6} : Mu()}, +o: S.Control.is(vh, 0, 0), h: Ov.Ups(q, N.Prog.two(g), d, v, zh, vh)) -> X:
  match q h:
    case Nil{} Tuple{_, +b}:
      Ov.six.not(X, v, 0, {==}, r, (%b : S.Control.is(_, 0, 0); o))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      Ov.six.turn(X, N.Prog.two(g), d, v, d1, y, gs, r, s)
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      Ov.six.bulk(X, N.Prog.two(g), d, v, d1, y, gs, d3, w, r, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{_, s}, _}}}}:
      Ov.six.open(X, v, r, Ov.host.open(v, y, N.Prog.two(g), s))

def past(+r: Nt.Res, +q: Tr.Acts(), +k: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z2: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +o: S.Control.is(vh, 0, 0), +y: Rl.Why(l, x, Mt.Pose.call(d), Some{r}), e: Qt.Quits(g, l, z2, u, r), +b: Bg.Root(l, u), +h: Ov.Ups(q, N.Prog.two(g), z2, u, zh, vh)) -> There(k, last, g, x, l, d, cs, zh, vh):
  match r y e:
    case Nt.Res.ret{+w, +t} +y +e:
      Inr{Inl{(Nt.Res.ret{w, t}, (z2, (u, (q, (((y, b), e), (h, ret.on(q, g, z2, u, zh, vh, Ov.of.returns(g, l, z2, u, w, t, e), h)))))))}}
    case Nt.Res.trap{} _ +e:
      trap.on(q, There(k, last, g, x, l, d, cs, zh, vh), g, z2, u, zh, vh, e, o, h)
    case Nt.Res.wrong{} _ e:
      Empty.absurd(There(k, last, g, x, l, d, cs, zh, vh), e)
    case Nt.Res.more{} _ e:
      Empty.absurd(There(k, last, g, x, l, d, cs, zh, vh), e)

# The last call
# -------------

def flag.cut(bs: Tr.Acts(), +r: Tr.Acts(), +waits: Bool, +last: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, t: Tr.Track(bs, two, z, v, zb, ub, hb), h: Flag(Tr.Join(bs, r), waits, last, two, z, v)) -> Flag(r, False{}, last, two, zb, ub):
  match bs lt t h:
    case Nil{} lt _ _:
      K.ff(Flag(r, False{}, last, two, zb, ub), lt)
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, Tuple{+a, Tuple{+b, _}}}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{+b1, Tuple{+s1, Tuple{+w1, f}}}}}}:
      %Equal.sym(S.Cpu, zb, d1, a) : Flag(r, False{}, last, two, _, ub)
      %Equal.sym(Mm.Buffers, ub, y, b) : Flag(r, False{}, last, two, d1, _)
      flag.at(r, b1, False{}, last, two, e1, y1, gs1, d1, y, gs, w1, Tr.step.one(T(), two, z, v, e1, y1, gs1, d1, y, gs, s1, s), f)
    case Con{Tr.Act.bulk{_, _}, Nil{}} lt _ _:
      K.ff(Flag(r, False{}, last, two, zb, ub), lt)
    case Con{Tr.Act.host{_}, Nil{}} lt _ _:
      K.ff(Flag(r, False{}, last, two, zb, ub), lt)
    case Con{+a, Con{+c, +q}} +lt Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{+b1, Tuple{+s1, Tuple{_, f}}}}}}:
      flag.cut(Con{c, q}, r, b1, last, two, d1, y, zb, ub, ks, Mt.ends.rest(a, c, q, lt), t, flag.at(Tr.Join(Con{c, q}, r), b1, b1, last, two, e1, y1, gs1, d1, y, gs, {==}, Tr.step.one(a, two, z, v, e1, y1, gs1, d1, y, gs, s1, s), f))

# the call c itself is the last one
def self.at(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +s: S.Space, +zs: Gc.Tree, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +p: Bl.Where, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +em: {S.Cells.mem(cs) == m : Bl.Words()}, +he: Mt.Here(g, x, l, Mt.Pose{d, w, m, s, zs}, z, v, cs), +wh: Bl.Where.is(l, N.Prog.layout(g), cs, s, p),
  +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), h: There(Kr.Rule(n9, x, p), last, g, x, l, Mt.Pose{d, w, m, s, zs}, cs, zh, vh)) -> Last(n9, last, g, x, l, Mt.Pose{d, w, m, s, zs}, cs, zh, vh, hh):
  +c = {Mt.Pose{d, w, m, s, zs} : Mt.Pose}
  +e = {(%em : {cs == S.Cells.with(cs, _) : S.Cells}; Equal.sym(S.Cells, S.Cells.with(cs, S.Cells.mem(cs)), cs, Mt.with.mem(cs))) : {cs == S.Cells.with(cs, m) : S.Cells}}
  (0n, (c, (({==}, Inl{{==}}), ((%em : N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), _, S.Cells.mem(cs)); Mt.stay.refl(N.Lane.others(l, N.Prog.layout(g), cs), S.Cells.mem(cs))), (%e : From(n9, last, g, x, l, c, _, zh, vh, hh); (z, (v, (as, (p, ((he, wh), (on, h)))))))))))

def last.con(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, cs: S.Cells, +m: Bl.Words(), +d: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +no: {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}, +b: Mt.Blocks(1n, N.Prog.blocks(g), c, d), st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), h: Last(n9, last, g, x, l, d, S.Cells.with(cs, m), zh, vh, hh)) -> Last(n9, last, g, x, l, c, cs, zh, vh, hh):
  match cs st h:
    case S.Cells{+m0, +shown, +notes, +ss} st Tuple{+n, Tuple{+e, Tuple{Tuple{+k, Inl{+q}}, Tuple{t, f}}}}:
      +k0 = {(%q : Mt.Blocks(_, N.Prog.blocks(g), d, e); k) : Mt.Blocks(0n, N.Prog.blocks(g), d, e)}
      (1n+n, (e, ((Mt.blocks.con(n, N.Prog.blocks(g), c, d, e, no, b, k), Inr{(%k0 : {Mt.Takes(Mt.Pose.call(_)) == False{} : Bool}; no)}), (Mt.stay.trans(N.Lane.others(l, N.Prog.layout(g), S.Cells{m0, shown, notes, ss}), Mt.Pose.mem(e), m, m0, t, st), f))))
    case S.Cells{+m0, +shown, +notes, +ss} st Tuple{+n, Tuple{+e, Tuple{Tuple{+k, Inr{+q}}, Tuple{t, f}}}}:
      (1n+n, (e, ((Mt.blocks.con(n, N.Prog.blocks(g), c, d, e, no, b, k), Inr{q}), (Mt.stay.trans(N.Lane.others(l, N.Prog.layout(g), S.Cells{m0, shown, notes, ss}), Mt.Pose.mem(e), m, m0, t, st), f))))

def found.con(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +m: Bl.Words(), +d: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +no: {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}, +b: Mt.Blocks(1n, N.Prog.blocks(g), c, d), st: N.Stay(N.Lane.others(l, N.Prog.layout(g), cs), m, S.Cells.mem(cs)), h: Found(n9, last, g, x, l, d, S.Cells.with(cs, m), zh, vh, hh)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match h:
    case Inl{w}:
      Inl{Mt.near.lift(x, c, d, no, (%e : Mt.Blocks(1n, _, c, d); b), w)}
    case Inr{k}:
      Inr{last.con(n9, last, g, x, l, c, cs, m, d, zh, vh, hh, no, b, st, k)}

def Loop(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Type:
  @+c: Mt.Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> Gc.Le(1n+Mt.Len(as), p) -> Mt.Here(g, x, l, c, z, v, cs) -> Ho.On(as, False{}, l, g, z, v, zh, vh, hh) -> Flag(as, False{}, last, N.Prog.two(g), z, v) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh)

# the lane came to the next call d
def onto(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +q: Tr.Acts(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, le: Gc.Le(1n+Mt.Len(q), p), on: Ho.On(q, False{}, l, g, zb, ub, zh, vh, hh), fl: Flag(q, False{}, last, N.Prog.two(g), zb, ub),
  +no: {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}, nx: Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), f: Loop(n9, p, last, g, x, l, zh, vh, hh)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match d no nx:
    case Mt.Pose{+d0, +w, +m, +s, +zs} no Tuple{+b, Tuple{_, Tuple{_, Tuple{_, Tuple{+st, he}}}}}:
      found.con(n9, last, g, x, l, c, cs, m, Mt.Pose{d0, w, m, s, zs}, zh, vh, hh, e, no, b, st, f(Mt.Pose{d0, w, m, s, zs})(zb)(ub)(S.Cells.with(cs, m))(q)(le)(he)(on)(fl))

def came.at(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +bs: Tr.Acts(), +q: Tr.Acts(), +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +le: Gc.Le(1n+Mt.Len(Tr.Join(bs, q)), 1n+p), +on: Tr.On(Tr.Join(bs, q), g, z, v, zh, vh, hh), +ho: Sy.Hosted(Tr.Join(bs, q), False{}, l, N.Prog.two(g), z, v),
  +fl: Flag(Tr.Join(bs, q), False{}, last, N.Prog.two(g), z, v), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +nx: Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), f: Loop(n9, p, last, g, x, l, zh, vh, hh), h: Gc.Alt({N.Enters(g, zb) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step})) ->
  Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match h:
    case Inl{+en}:
      onto(n9, p, last, g, x, l, c, cs, d, zb, ub, hb, zh, vh, hh, q, e, Mt.shorter(bs, q, p, lt, le), (Mt.cut(bs, q, g, z, v, zb, ub, hb, zh, vh, hh, en, tr, Tr.cut(bs, q, g, z, v, zh, vh, hh, lt, on)), Ho.cut(bs, q, False{}, l, N.Prog.two(g), z, v, zb, ub, hb, lt, tr, ho)), flag.cut(bs, q, False{}, last, N.Prog.two(g), z, v, zb, ub, hb, lt, tr, fl),
        Mt.free.of(bs, g, z, v, zb, ub, hb, Mt.Takes(Mt.Pose.call(d)), tr, en, Rl.ended(bs, Mt.Pose.call(d), Rl.good.of(g, x, l, c, cs, d, zb, ub, hb, nx), g, z, v, lt, al), Mt.calmed(bs, q, g, z, v, zh, vh, hh, lt, on)), nx, f)
    case Inr{+w}:
      Inl{Mt.near.one(x, N.Prog.blocks(g), c, d, e, K.p2.fst(Mt.Blocks(1n, N.Prog.blocks(g), c, d), Hp.Ex(Nat, k => Gc.And(Mt.Deep(1n, N.Prog.blocks(g), c, k), Mt.At(g, x, l, cs, d, zb, ub, hb, k))), nx), w)}

def came(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +bs: Tr.Acts(), +q: Tr.Acts(), +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +le: Gc.Le(1n+Mt.Len(Tr.Join(bs, q)), 1n+p), +on: Tr.On(Tr.Join(bs, q), g, z, v, zh, vh, hh), +ho: Sy.Hosted(Tr.Join(bs, q), False{}, l, N.Prog.two(g), z, v),
  +fl: Flag(Tr.Join(bs, q), False{}, last, N.Prog.two(g), z, v), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), f: Loop(n9, p, last, g, x, l, zh, vh, hh), h: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), Mt.Returned(bs, g, z, v))) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match h:
    case Inl{+nx}:
      came.at(n9, p, last, g, x, l, c, z, v, cs, bs, q, d, zb, ub, hb, zh, vh, hh, e, le, on, ho, fl, lt, tr, al, nx, f, Rl.next.enters(g, x, l, c, cs, d, zb, ub, hb, nx))
    case Inr{k}:
      Empty.absurd(Found(n9, last, g, x, l, c, cs, zh, vh, hh), returned.cut(Tr.Join(bs, q), Nil{}, g, z, v, zh, vh, hh, on, (%Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(bs, q), Nil{}), Tr.Join(bs, q), Mt.join.nil(Tr.Join(bs, q))) : Mt.Returned(_, g, z, v); Rl.returned.more(bs, q, g, z, v, k))))

# The cases of Road.law
# ---------------------

# the way of the call goes on with a and r behind the lane, and comes to f
def before.at(+a: Tr.Act, +r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u2: Mm.Buffers, +o: S.Control.is(vh, 0, 0), +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), fl: Flag(as, False{}, last, N.Prog.two(g), z, v),
  c: Tu.Clear(Tr.Join(as, Con{a, r}), Call.of(f), g, z, v), s: Sy.Says(Tr.Join(as, Con{a, r}), List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), fi: Fin(f, Con{a, r}, g, x, l, d, cs, zh, vh, z2, u2), h: Hp.Ex(N.Halfs(), ks => Tr.Track(Con{a, r}, N.Prog.two(g), zh, vh, z2, u2, ks))) -> There(q, last, g, x, l, d, cs, zh, vh):
  match h:
    case Tuple{+ks, tc}:
      onward(a, r, f, q, last, g, x, l, d, cs, zh, vh, z2, u2, ks, o, tc, clear.cut(as, Con{a, r}, Call.of(f), g, z, v, zh, vh, hh, t, c), says.cut(as, Con{a, r}, False{}, last, q, N.Prog.two(g), z, v, zh, vh, hh, t, fl, s), fi)

def before(+a: Tr.Act, +r: Tr.Acts(), +f: Maybe<&2, Mt.Pose>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Mt.Pose, +cs: S.Cells, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +bs: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u2: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, Con{a, r}) : Tr.Acts()}, +o: S.Control.is(vh, 0, 0), +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), fl: Flag(as, False{}, last, N.Prog.two(g), z, v),
  tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u2, hs), c: Tu.Clear(bs, Call.of(f), g, z, v), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), fi: Fin(f, Con{a, r}, g, x, l, d, cs, zh, vh, z2, u2)) -> There(q, last, g, x, l, d, cs, zh, vh):
  before.at(a, r, f, q, last, g, x, l, d, cs, z, v, as, zh, vh, hh, z2, u2, o, t, fl, (%j : Tu.Clear(_, Call.of(f), g, z, v); c), (%j : Sy.Says(_, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v); s), fi,
    track.cut(as, Con{a, r}, N.Prog.two(g), z, v, zh, vh, hh, z2, u2, hs, t, (%j : Tr.Track(_, N.Prog.two(g), z, v, z2, u2, hs); tr)))

def nil.is(+as: Tr.Acts(), +bs: Tr.Acts(), +j: {bs == Tr.Join(as, Nil{}) : Tr.Acts()}) -> {as == Tr.Join(bs, Nil{}) : Tr.Acts()}:
  Equal.sym(Tr.Acts(), Tr.Join(bs, Nil{}), as, Equal.trans(Tr.Acts(), Tr.Join(bs, Nil{}), bs, as, Mt.join.nil(bs), Equal.trans(Tr.Acts(), bs, Tr.Join(as, Nil{}), as, j, Mt.join.nil(as))))

# the premises at a call, which the cases share
def Know(+last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.And(Gc.And(Gc.And({N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, Bg.Root(l, v)), S.Control.is(vh, 0, 0)), Gc.And(Ho.On(as, False{}, l, g, z, v, zh, vh, hh), Flag(as, False{}, last, N.Prog.two(g), z, v)))

def call.past(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +le: Gc.Le(1n+Mt.Len(as), 1n+p), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), f: Loop(n9, p, last, g, x, l, zh, vh, hh), kn: Know(last, g, x, l, z, v, as, zh, vh, hh)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match kn:
    case Tuple{Tuple{Tuple{+e, _}, _}, Tuple{Tuple{+on, +ho}, +fl}}:
      came(n9, p, last, g, x, l, c, z, v, cs, bs, r, d, z2, u, hs, zh, vh, hh, e, (%j : Gc.Le(1n+Mt.Len(_), 1n+p); le), (%j : Tr.On(_, g, z, v, zh, vh, hh); on), (%j : Sy.Hosted(_, False{}, l, N.Prog.two(g), z, v); ho), (%j : Flag(_, False{}, last, N.Prog.two(g), z, v); fl), lt, tr, al, f, nx)

def next.fin(+as: Tr.Acts(), +r: Tr.Acts(), +bs: Tr.Acts(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +d: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, r) : Tr.Acts()}, on: Tr.On(as, g, z, v, zh, vh, hh), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v))) ->
  Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(r, g, zh, vh)):
  match nx:
    case Inl{n}:
      Inl{n}
    case Inr{k}:
      Inr{returned.cut(as, r, g, z, v, zh, vh, hh, on, (%j : Mt.Returned(_, g, z, v); k))}

# the lane is at c still: so c is the last call
def Place(+n9: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Type:
  There(q, last, g, x, l, c, cs, zh, vh) -> Last(n9, last, g, x, l, c, cs, zh, vh, hh)

def call.more(+n9: Nat, r: Tr.Acts(), +p: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, r) : Tr.Acts()}, +le: Gc.Le(1n+Mt.Len(as), 1n+p), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), f: Loop(n9, p, last, g, x, l, zh, vh, hh), pl: Place(n9, q, last, g, x, l, c, cs, zh, vh, hh), kn: Know(last, g, x, l, z, v, as, zh, vh, hh)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match r j kn:
    case Nil{} +j kn:
      call.past(n9, p, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, Nil{}, d, z2, u, hs, nil.is(as, bs, j), le, lt, tr, al, nx, f, kn)
    case Con{+a, +r} +j Tuple{Tuple{_, +o}, Tuple{Tuple{+on, _}, +fl}}:
      Inr{pl(before(a, r, Some{d}, q, last, g, x, l, c, cs, z, v, as, bs, zh, vh, hh, z2, u, hs, j, o, Tr.on.track(as, g, z, v, zh, vh, hh, on), fl, tr, al, s, (hs, next.fin(as, Con{a, r}, bs, g, x, l, c, cs, d, z, v, zh, vh, hh, z2, u, hs, j, on, nx))))}

# The end of the run
# ------------------

def end.past(+w: Nt.Res, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +y: Rl.Why(l, x, Mt.Pose.call(c), Some{w}), e: Qt.Quits(g, l, z2, u, w), kn: Know(last, g, x, l, z, v, as, zh, vh, hh)) ->
  There(q, last, g, x, l, c, cs, zh, vh):
  match kn:
    case Tuple{Tuple{Tuple{_, +b}, +o}, Tuple{Tuple{+on, _}, _}}:
      past(w, r, q, last, g, x, l, c, cs, z2, u, zh, vh, o, y, e, Bg.root(l, bs, N.Prog.two(g), z, v, z2, u, hs, tr, b), Ov.ups.cut(bs, r, N.Prog.two(g), z, v, z2, u, hs, zh, vh, tr, (%j : Ov.Ups(_, N.Prog.two(g), z, v, zh, vh); Ov.ups.on(as, g, z, v, zh, vh, hh, on))))

# PREMISE, which the package of the turns proves: the head of the turn of a helper that gave up, behind the steps r of the host, does only what the rule of its call allows
def Stuck(+q: Ck.Rule, +last: Bool, +l: Nat, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Type:
  @+bs: Tr.Acts() -> @+r: Tr.Acts() -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+hs: N.Halfs() -> Gc.Lt(0n, l) -> {as == Tr.Join(bs, r) : Tr.Acts()} -> Tu.Hosts(r) -> Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs) -> Gc.And(Tu.Gives.up(N.Prog.two(g), z2, u), N.Above(z2)) -> Gave.head(q, last, g, zh, vh)

def Stuck.law() -> Type:
  @+n9: Nat -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Flag(as, False{}, last, N.Prog.two(g), z, v) -> S.Control.is(vh, 0, 0) -> Stuck(Kr.Rule(n9, x, p), last, l, g, z, v, as, zh, vh)

def gave.of(+q0: Ck.Rule, +last: Bool, +l: Nat, +g: N.Prog, +q: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, l1: Gc.Lt(0n, l), ho: Tu.Hosts(q), y: Gc.And(Tu.Gives.up(N.Prog.two(g), z2, u), N.Above(z2)), h: Hp.Ex(N.Halfs(), ks => Tr.Track(q, N.Prog.two(g), z2, u, zh, vh, ks)), hd: Gave.head(q0, last, g, zh, vh)) -> Gave(q0, last, l, g, zh, vh):
  match h:
    case Tuple{+ks, t}:
      (l1, (hd, (q, (z2, (u, (ks, (ho, (t, y))))))))

def end.gave(+q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +l1: Gc.Lt(0n, l), +ho: Tu.Hosts(r), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +e: Gc.And(Tu.Gives.up(N.Prog.two(g), z2, u), N.Above(z2)), kn: Know(last, g, x, l, z, v, as, zh, vh, hh), sk: Stuck(q, last, l, g, z, v, as, zh, vh)) ->
  There(q, last, g, x, l, c, cs, zh, vh):
  match kn:
    case Tuple{_, Tuple{Tuple{+on, _}, _}}:
      Inr{Inr{gave.of(q, last, l, g, r, z2, u, zh, vh, l1, ho, e, track.cut(bs, r, N.Prog.two(g), z, v, z2, u, hs, zh, vh, hh, tr, (%j : Tr.Track(_, N.Prog.two(g), z, v, zh, vh, hh); Tr.on.track(as, g, z, v, zh, vh, hh, on))), sk(bs)(r)(z2)(u)(hs)(l1)(j)(ho)(tr)(e))}}

def end.more(r: Tr.Acts(), +w: Maybe<&2, Nt.Res>, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, r) : Tr.Acts()}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +e: Tu.Stops(g, l, z2, u, w),
  +al: Tu.Clear(bs, None{}, g, z, v), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), +wy: Rl.Why(l, x, Mt.Pose.call(c), w), kn: Know(last, g, x, l, z, v, as, zh, vh, hh), sk: Stuck(q, last, l, g, z, v, as, zh, vh)) -> There(q, last, g, x, l, c, cs, zh, vh):
  match r w j e wy kn:
    case Nil{} Some{+w0} +j e +wy kn:
      end.past(w0, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, Nil{}, z2, u, hs, nil.is(as, bs, j), tr, wy, e, kn)
    case Nil{} None{} +j e +wy kn:
      end.gave(q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, Nil{}, z2, u, hs, nil.is(as, bs, j), wy, Unit{}, tr, e, kn, sk)
    case Con{+a, +r} +w +j e +wy Tuple{Tuple{_, +o}, Tuple{Tuple{+on, _}, +fl}}:
      before(a, r, None{}, q, last, g, x, l, c, cs, z, v, as, bs, zh, vh, hh, z2, u, hs, j, o, Tr.on.track(as, g, z, v, zh, vh, hh, on), fl, tr, al, s, (w, (wy, e)))

def end(w: Maybe<&2, Nt.Res>, +r: Tr.Acts(), +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), e: Tu.Stops(g, l, z2, u, w),
  +al: Tu.Clear(bs, None{}, g, z, v), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), +wy: Rl.Why(l, x, Mt.Pose.call(c), w), kn: Know(last, g, x, l, z, v, as, zh, vh, hh), a: Gc.Alt({as == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(as, r) : Tr.Acts()}), b: Tu.Behind(w, as, bs), sk: Stuck(q, last, l, g, z, v, as, zh, vh)) -> There(q, last, g, x, l, c, cs, zh, vh):
  match w e wy a b:
    case Some{+w0} e +wy Inl{+j} _:
      end.past(w0, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, r, z2, u, hs, j, tr, wy, e, kn)
    case Some{+w0} e +wy Inr{+j} _:
      end.more(r, Some{w0}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, hs, j, tr, e, al, s, wy, kn, sk)
    case None{} e +wy _ Tuple{+p, Inl{+j}}:
      end.more(p, None{}, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, hs, j, tr, e, al, s, wy, kn, sk)
    case None{} e +wy _ Tuple{+p, Inr{Tuple{+j, ho}}}:
      end.gave(q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, p, z2, u, hs, j, wy, ho, tr, e, kn, sk)

# The walk
# --------

def cases(+n9: Nat, +p: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +le: Gc.Le(1n+Mt.Len(as), 1n+p), f: Loop(n9, p, last, g, x, l, zh, vh, hh), pl: Place(n9, q, last, g, x, l, c, cs, zh, vh, hh), +kn: Know(last, g, x, l, z, v, as, zh, vh, hh), sk: Stuck(q, last, l, g, z, v, as, zh, vh), h: Rl.Road(q, Nil{}, g, x, l, c, z, v, cs, as)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inl{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, _}}}}}}}}}}}:
      call.past(n9, p, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, r, d, z2, u, hs, j, le, lt, tr, al, nx, f, kn)
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inr{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, s}}}}}}}}}}}:
      call.more(n9, r, p, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, d, z2, u, hs, j, le, lt, tr, al, nx, s, f, pl, kn)
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+w, Tuple{Tuple{Tuple{+r, a}, Tuple{_, b}}, Tuple{+tr, Tuple{y, Tuple{Tuple{+al, Tuple{_, +wy}}, s}}}}}}}}}}}:
      Inr{pl(end(w, r, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, hs, tr, y, al, s, wy, kn, a, b, sk))}

def where.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> Bl.Where.is(l, N.Prog.layout(g), cs, s, p):
  (+w, (_, (_, (b, _)))) = h
  b

def at(+n9: Nat, +p: Nat, road: Rl.Road.law(), stuck: Stuck.law(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +st: S.Control.is(vh, 0, 0), +le: Gc.Le(1n+Mt.Len(as), 1n+p), f: Loop(n9, p, last, g, x, l, zh, vh, hh), +he: Mt.Here(g, x, l, c, z, v, cs), +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), +fl: Flag(as, False{}, last, N.Prog.two(g), z, v)) -> Found(n9, last, g, x, l, c, cs, zh, vh, hh):
  match c he:
    case Mt.Pose{+d, +w, +m, +s, +zs} +he:
      (+em, (+hw, (((+fi, +la), (+fr, +gd)), (+p0, (+e, (+ws, (+o, ((+cl, (+ew, +wf)), +sd)))))))) = he
      +bl = {Rl.same.of(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, sd) : {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}}
      cases(n9, p, Kr.Rule(n9, x, p0), last, g, x, l, Mt.Pose{d, w, m, s, zs}, z, v, cs, as, zh, vh, hh, le, f, self.at(n9, last, g, x, l, d, w, m, s, zs, z, v, cs, as, p0, zh, vh, hh, em, he, where.of(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, sd), on), (((bl, Bg.start(l, g, x, d, z, v, cs, s, p0, e, zs, ws, o, sd)), st), (on, fl)),
        stuck(n9)(last)(g)(x)(l)(d)(z)(v)(cs)(s)(p0)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(((sd, (fr, hw)), (Tr.on.track(as, g, z, v, zh, vh, hh, K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on)), K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on))))(fl)(st),
        (%Equal.sym(Nt.Wd, w, N.Call.word(d, ws), ew) : Rl.Road(Kr.Rule(n9, x, p0), Nil{}, g, x, l, Mt.Pose{d, _, m, s, zs}, z, v, cs, as);
          (%em : Rl.Road(Kr.Rule(n9, x, p0), Nil{}, g, x, l, Mt.Pose{d, N.Call.word(d, ws), _, s, zs}, z, v, cs, as);
            road(n9)(Nil{})(g)(x)(l)(d)(z)(v)(cs)(s)(p0)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)({==})(((sd, (fr, hw)), (Tr.on.track(as, g, z, v, zh, vh, hh, K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on)), K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on)))))))

# a function can be used once, and the way may go through more calls than one
def Roads(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      (Rl.Road.law() & Stuck.law()) & Roads(p)

def loop(+n9: Nat, p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +st: S.Control.is(vh, 0, 0), rs: Roads(p)) -> Loop(n9, p, last, g, x, l, zh, vh, hh):
  match p rs:
    case 0n _:
      +c => +z => +v => +cs => +as => le => he => on => fl => K.ff(Found(n9, last, g, x, l, c, cs, zh, vh, hh), le)
    case 1n+(+q) Tuple{Tuple{road, stuck}, more}:
      +c => +z => +v => +cs => +as => +le => +he => +on => +fl => at(n9, q, road, stuck, last, g, x, l, c, z, v, cs, as, zh, vh, hh, st, le, loop(n9, q, last, g, x, l, zh, vh, hh, st, more), he, on, fl)

# LEMMA
def next(rs: @+k: Nat -> Roads(k)) -> Next.law():
  +n9 => +last => +g => +x => +l => +c => +z => +v => +cs => +as => +zh => +vh => +hh => +he => +on => +fl => +st =>
    loop(n9, 1n+Mt.Len(as), last, g, x, l, zh, vh, hh, st, rs(1n+Mt.Len(as)))(c)(z)(v)(cs)(as)(K.le.refl(1n+Mt.Len(as)))(he)(on)(fl)

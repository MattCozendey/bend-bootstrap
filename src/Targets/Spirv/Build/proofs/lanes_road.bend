# The way of a lane from a call to the next one, or to the end of the run
# =======================================================================
#
# Block.law of ./lanes_block.bend says where the run of Native goes from a call, and Turns.law of ./lanes_turns.bend that the machine goes there too. Road.law says both of the lane at once. LEMMA first: First.law of ./lanes_meets.bend
# follows. When a lane comes to the start of a function, this is the next call: between two calls a lane comes to the start of its own function alone, and only back from a collection (Alone). Behind the end of a run no turn comes
# to the start of a function (./lanes_over_run.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lane_named.bend as Nm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_kept_rule.bend as Kr
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_quits.bend as Qt
import ./lanes_call_enters.bend as Ce
import ./lanes_meets.bend as Mt
import ./lanes_over_run.bend as Ov

def T() -> Tr.Act:
  Tr.Act.turn{}

# No other start of a function on the way
# ---------------------------------------

def Alone.at(a: Tr.Act, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.Alt({N.Enters(g, d1) == False{} : Bool}, Tr.Backs(True{}, N.Prog.two(g), d, v))
    case Tr.Act.bulk{_, _}:
      Unit
    case Tr.Act.host{_}:
      Unit

def Is.more(as: Tr.Acts(), all: Bool) -> Bool:
  match as:
    case Nil{}:
      all
    case Con{_, _}:
      True{}

# After each turn of the way the machine is at no start of a function, or the turn was a return from a collection. Without all, nothing is said of the last turn: there is the next call
def Alone(as: Tr.Acts(), +all: Bool, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), Gc.And(Bool.pick(Data, Is.more(rest, all), Alone.at(a, g, d, v, d1), Unit), Alone(rest, all, g, d1, u))))))

# The law
# -------

# along the steps as, or longer, the lane comes to the next call d. To give a value to a frame, the last turn was a jump that is sure. Says: what each step touches
def Call(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(Mt.Pose, d => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), {Tr.Ends.turn(bs) == True{} : Bool}), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Gc.And(Alone(bs, False{}, g, z, v), Gc.Alt(Mt.Ended(bs, True{}, N.Prog.two(g), z, v), {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool})), Gc.And(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v))))))))))

# or to the end r of the run
def End(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Hp.Ex(Nt.Res, r => Gc.And(Sy.Along(as, bs), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, r), Gc.And(Alone(bs, True{}, g, z, v), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v))))))))))

def Road(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Mt.Pose.call(c))), Gc.Alt(Call(q, ps, g, x, l, c, z, v, cs, as), End(q, ps, g, z, v, as)))

# PREMISE. n9, ps: as in ./lanes_kept_rule.bend and Turns.law
def Road.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> {Sy.Shut(ps, Kr.Rule(n9, x, p)) == True{} : Bool} ->
      Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Road(Kr.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# A start of a function on the way
# --------------------------------

def alone.one(+r: Tr.Acts(), +all: Bool, +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Alone(r, all, g, d, u)) -> Alone(r, all, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Alone(r, all, g, _, u2)
      %b : Alone(r, all, g, d, _)
      h

def here.back(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d1: S.Cpu, +u1: Mm.Buffers, +gs1: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), z, v, z2, u, gs), +s1: Tr.Step(T(), N.Prog.two(g), z, v, d1, u1, gs1), +en: {N.Enters(g, z2) == True{} : Bool}, h: Alone.at(T(), g, z, v, d1)) -> Mt.Returned([T()], g, z, v):
  match h:
    case Inl{+o}:
      Mt.clash(Mt.Returned([T()], g, z, v), g, d1, z2, Mt.one.cpu(d1, u1, gs1, z2, u, gs, Tr.step.one(T(), N.Prog.two(g), z, v, d1, u1, gs1, z2, u, gs, s1, st)), en, o)
    case Inr{k}:
      Inl{(z2, (u, (gs, (st, (en, k)))))}

def here.at(+r: Tr.Acts(), +all: Bool, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +m: {Is.more(r, all) == True{} : Bool}, +st: Tr.Step(T(), N.Prog.two(g), z, v, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}, h: Alone(Con{T(), r}, all, g, z, v)) -> Mt.Returned([T()], g, z, v):
  match h:
    case Tuple{+d1, Tuple{+u1, Tuple{+gs1, Tuple{+s1, Tuple{+c, _}}}}}:
      here.back(g, z, v, z2, u, Nil{}, d1, u1, gs1, st, s1, en, (%m : Bool.pick(Data, _, Alone.at(T(), g, z, v, d1), Unit); c))

# LEMMA: the turn behind as comes to the start of a function, and the way goes on behind it (r), or nothing is beside it: then it was a return from a collection
def returned(as: Tr.Acts(), +r: Tr.Acts(), +all: Bool, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +m: {Is.more(r, all) == True{} : Bool}, t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool},
  h: Alone(Tr.Join(Tr.Join(as, [T()]), r), all, g, z, v)) -> Mt.Returned(Tr.Join(as, [T()]), g, z, v):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      here.at(r, all, g, z, v, z2, u, m, (%a : Tr.Step(T(), N.Prog.two(g), _, v, z2, u, Nil{}); (%b : Tr.Step(T(), N.Prog.two(g), zh, _, z2, u, Nil{}); st)), en, h)
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{s1, Tuple{_, h}}}}}:
      Inr{(d1, (y, (gs, (s, returned(rest, r, all, g, d1, y, zh, vh, ks, z2, u, m, t, st, en, alone.one(Tr.Join(Tr.Join(rest, [T()]), r), all, g, e1, y1, gs1, d1, y, gs, Tr.step.one(a, N.Prog.two(g), z, v, e1, y1, gs1, d1, y, gs, s1, s), h))))))}

# First.law
# ---------

def Meet(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), Mt.Pose.call(c))), Gc.Alt(Mt.Returned(as, g, z, v), Mt.Arrived(g, x, l, c, z, v, cs, as)))

def nil.join(r: Tr.Acts(), +as: Tr.Acts()) -> Gc.Alt({Tr.Join(as, r) == as : Tr.Acts()}, {Is.more(r, False{}) == True{} : Bool}):
  match r:
    case Nil{}:
      Inl{Mt.join.nil(as)}
    case Con{_, _}:
      Inr{{==}}

def wrong.at(+x: Ss.Fix, +bs: S.Blocks(), +d: Ss.Call, +e: {bs == Ss.Fix.bs(x) : S.Blocks()}, +w: {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), d)):
  (0n, (%e : {Ss.Call.step(_, d) == Fl.Step.wrong{} : Fl.Step}; w))

def arrives(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +tk: Gc.Alt(Mt.Ended(bs, True{}, N.Prog.two(g), z, v), {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), h: Gc.Alt({N.Enters(g, z2) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step})) -> Meet(g, x, l, c, z, v, cs, as):
  match h:
    case Inl{+en}:
      Inr{Inr{(bs, (r, (d, (z2, (u, (hs, (j, (lt, (tr, (en, (tk, nx)))))))))))}}
    case Inr{+w}:
      Inl{Mt.wrong.lift(x, c, d, (%e : Mt.Blocks(1n, _, c, d); K.p2.fst(Mt.Blocks(1n, N.Prog.blocks(g), c, d), Hp.Ex(Nat, k => Gc.And(Mt.Deep(1n, N.Prog.blocks(g), c, k), Mt.At(g, x, l, cs, d, z2, u, hs, k))), nx)), wrong.at(x, N.Prog.blocks(g), Mt.Pose.call(d), e, w))}

def next.enters(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs)) -> Gc.Alt({N.Enters(g, z2) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}):
  match d h:
    case Mt.Pose{+d0, +w, +m, +s, +zs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{k, _}, _}}}}}}}}}}}}}:
      Ce.enters(g, l, d0, w, z2, u, S.Cells.with(cs, m), s, k)

# the way goes on behind the turn, or it is the turn to the next call
def call.in(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  +j: {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +al: Alone(bs, False{}, g, z, v), +tk: Gc.Alt(Mt.Ended(bs, True{}, N.Prog.two(g), z, v), {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(Tr.Join(as, [T()]), r) == Tr.Join(as, [T()]) : Tr.Acts()}, {Is.more(r, False{}) == True{} : Bool})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+q}:
      arrives(g, x, l, c, z, v, cs, Tr.Join(as, [T()]), bs, Nil{}, d, z2, u, hs, e, Equal.sym(Tr.Acts(), Tr.Join(bs, Nil{}), Tr.Join(as, [T()]), Equal.trans(Tr.Acts(), Tr.Join(bs, Nil{}), bs, Tr.Join(as, [T()]), Mt.join.nil(bs), Equal.trans(Tr.Acts(), bs, Tr.Join(Tr.Join(as, [T()]), r), Tr.Join(as, [T()]), j, q))), lt, tr, tk, nx, next.enters(g, x, l, c, cs, d, z2, u, hs, nx))
    case Inr{+m}:
      Inr{Inl{returned(as, r, False{}, g, z, v, zh, vh, hh, zn, un, m, t, st, en, (%j : Alone(_, False{}, g, z, v); al))}}

def call(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +al: Alone(bs, False{}, g, z, v), +tk: Gc.Alt(Mt.Ended(bs, True{}, N.Prog.two(g), z, v), {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+j}:
      arrives(g, x, l, c, z, v, cs, Tr.Join(as, [T()]), bs, r, d, z2, u, hs, e, j, lt, tr, tk, nx, next.enters(g, x, l, c, cs, d, z2, u, hs, nx))
    case Inr{+j}:
      call.in(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, d, z2, u, hs, e, j, lt, tr, al, tk, nx, t, st, en, nil.join(r, Tr.Join(as, [T()])))

def all.more(r: Tr.Acts()) -> {Is.more(r, True{}) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the walk goes on behind the end of the run: it does not
def end.past(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +w: Nt.Res, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +q: Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, w), +al: Alone(bs, True{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Mt.Snoc(as, bs, r)) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{Tuple{_, +j}}:
      Inr{Inl{returned(as, Nil{}, True{}, g, z, v, zh, vh, hh, zn, un, {==}, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(as, [T()]), Nil{}), Tr.Join(as, [T()]), Mt.join.nil(Tr.Join(as, [T()]))) : Alone(_, True{}, g, z, v); (%j : Alone(_, True{}, g, z, v); al)))}}
    case Inr{Tuple{+p, Tuple{_, +j}}}:
      Ov.over(p, Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])), g, z2, u, w, q, zh, vh, zn, un, Ov.ups.cut(bs, p, N.Prog.two(g), z, v, z2, u, hs, zh, vh, tr, (%j : Ov.Ups(_, N.Prog.two(g), z, v, zh, vh); Ov.ups.on(as, g, z, v, zh, vh, hh, t))), st, en)

def end(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +w: Nt.Res, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +q: Qt.Quits(N.Prog.nums(g), N.Prog.two(g), z2, u, w), +al: Alone(bs, True{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+j}:
      end.past(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, z2, u, hs, w, tr, q, al, t, st, en, Mt.snoc(as, bs, r, j))
    case Inr{+j}:
      Inr{Inl{returned(as, r, True{}, g, z, v, zh, vh, hh, zn, un, all.more(r), Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%j : Alone(_, True{}, g, z, v); al))}}

def meet(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool},
  h: Road(q, ps, g, x, l, c, z, v, cs, Tr.Join(as, [T()]))) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, a}, +lt}, Tuple{+tr, Tuple{Tuple{+al, +tk}, Tuple{+nx, _}}}}}}}}}}}:
      call(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, d, z2, u, hs, e, lt, tr, al, tk, nx, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, a)
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+w, Tuple{Tuple{+r, a}, Tuple{+tr, Tuple{+y, Tuple{+al, _}}}}}}}}}}}:
      end(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, z2, u, hs, w, tr, y, al, t, st, en, a)

def same.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}:
  (+w, (b, _)) = h
  b

def first.at(road: Road.law(), +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +he: Mt.Here(g, x, l, c, z, v, cs), +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match c he:
    case Mt.Pose{+d, +w, +m, +s, +zs} Tuple{+em, Tuple{+hw, Tuple{Tuple{Tuple{+fi, +la}, Tuple{+fr, +gd}}, Tuple{+p, Tuple{+e, Tuple{+ws, Tuple{+o, Tuple{Tuple{+cl, Tuple{+ew, +wf}}, +sd}}}}}}}}:
      +bl = {same.of(g, x, l, d, z, v, cs, s, p, e, zs, ws, o, sd) : {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}}
      +t = {K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Tr.On(as, g, z, v, zh, vh, hh)}
      +ho = {K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)}
      +tr = {Tr.on.track(as, g, z, v, zh, vh, hh, t) : Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh)}
      %Equal.sym(Nt.Wd, w, N.Call.word(d, ws), ew) : Meet(g, x, l, Mt.Pose{d, _, m, s, zs}, z, v, cs, Tr.Join(as, [T()]))
      %em : Meet(g, x, l, Mt.Pose{d, N.Call.word(d, ws), _, s, zs}, z, v, cs, Tr.Join(as, [T()]))
      meet(Kr.Rule(0n, x, p), Nil{}, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as, zh, vh, hh, z2, u, bl, t, st, en,
        road(0n)(Nil{})(g)(x)(l)(d)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(Tr.Join(as, [T()]))(z2)(u)(hh)(fi)(la)(wf)(gd)({==})(((sd, (fr, hw)), (Mt.track.snoc(as, N.Prog.two(g), z, v, zh, vh, hh, z2, u, tr, st), Ho.snoc(as, False{}, l, N.Prog.two(g), z, v, zh, vh, hh, z2, u, Nil{}, tr, st, ho)))))

# LEMMA
def first(road: Road.law()) -> Mt.First.law():
  +g => +x => +l => +c => +z => +v => +cs => +as => +zh => +vh => +hh => +z2 => +u => +he => +on => +st => +en =>
    first.at(road, g, x, l, c, z, v, cs, as, zh, vh, hh, z2, u, he, on, st, en)

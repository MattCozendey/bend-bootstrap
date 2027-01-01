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
import ../../../../Compiler/Select/proofs/rel.bend as Re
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
import ./lanes_ways.bend as Wy
import ./lanes_hosted.bend as Ho
import ./lanes_quits.bend as Qt
import ./lanes_call_enters.bend as Ce
import ./lanes_meets.bend as Mt
import ./lanes_over_run.bend as Ov

def T() -> Tr.Act:
  Tr.Act.turn{}

# The law
# -------

# the collections on the way bs: none, or one, and how the lane stood behind it
def Ways(+g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +bs: Tr.Acts()) -> Data:
  match c:
    case Mt.Pose{+d, _, _, +s, +zs}:
      Hp.Ex(Bl.Where, p => Hp.Ex(Nat, i => Hp.Ex(Ss.Go, o => Tu.Whole(g, x, l, d, z, v, cs, s, p, zs, i, o, bs))))

# Why the run ends with w before the next call: Flow is stuck there, or there is no memory. At the last call of a turn it just ends
def Why.end(+x: Ss.Fix, c: Ss.Call, +w: Nt.Res) -> Data:
  match c:
    case Ss.Call.done{_}:
      Unit
    case +d:
      Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), d), w), Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), d), w))

# Only a helper gives up, so the first lane has an r
def Why(+l: Nat, +x: Ss.Fix, +c: Ss.Call, r: Maybe<&2, Nt.Res>) -> Data:
  match r:
    case None{}:
      Gc.Lt(0n, l)
    case Some{+w}:
      Why.end(x, c, w)

# along the steps as, or longer, the lane comes to the next call d. Clear: no start of a function is on the way, and to give a value to a frame, the last turn is a jump that is sure. Says: what each step touches.
# Or a collection was on the way: then the lane may have fewer watched frames at d (Kept of ./lanes_block.bend), and a walk of the state has none (N.Since)
def Call(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(Mt.Pose, d => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), {Tr.Ends.turn(bs) == True{} : Bool}), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), Gc.And(Gc.And(Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), Ways(g, x, l, c, z, v, cs, bs)), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v))))))))))

# or to the end r of the run, or to the place where a helper gives up (r is None), in no more turns than the run of Native takes at most
def End(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Hp.Ex(Maybe<&2, Nt.Res>, r => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Bound(x, Nat.add(3n, Gc.Steps(Ss.Fix.max(x))))), Tu.Behind(r, as, bs))), Gc.And(Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
    Gc.And(Tu.Stops(g, l, z2, u, r), Gc.And(Gc.And(Tu.Clear(bs, None{}, g, z, v), Gc.And(Ways(g, x, l, c, z, v, cs, bs), Why(l, x, Mt.Pose.call(c), r))), Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, N.Prog.two(g), z, v))))))))))

def Road(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Gc.Alt(Mt.Near(x, c), Gc.Alt(Call(q, ps, g, x, l, c, z, v, cs, as), End(q, ps, g, x, l, c, z, v, cs, as)))

# PREMISE. n9, ps: as in ./lanes_kept_rule.bend and Turns.law
def Road.law() -> Type:
  @+n9: Nat -> @+ps: Bl.Spots() -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go ->
    @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() -> Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> {Sy.Shut(ps, Kr.Rule(n9, x, p)) == True{} : Bool} ->
      Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Road(Kr.Rule(n9, x, p), ps, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as)

# A start of a function on the way
# --------------------------------

def Mc() -> Data:
  Maybe<&2, Ss.Call>

# the way goes on with r, or its end is no call
def Is.more(as: Tr.Acts(), f: Mc()) -> Bool:
  match as f:
    case Nil{} None{}:
      True{}
    case Nil{} Some{_}:
      False{}
    case Con{_, _} _:
      True{}

def clear.alone(r: Tr.Acts(), f: Mc(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +m: {Is.more(r, f) == True{} : Bool}, h: Tu.Clear.at(T(), r, f, g, z, v, d1)) -> Tu.Alone(g, z, v, d1):
  match r f m h:
    case Nil{} None{} _ h:
      h
    case Nil{} Some{+c} m _:
      K.ff(Tu.Alone(g, z, v, d1), m)
    case Con{_, _} _ _ Tuple{h, _}:
      h

def alone.one(+r: Tr.Acts(), +f: Mc(), +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Tu.Clear(r, f, g, d, u)) -> Tu.Clear(r, f, g, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Tu.Clear(r, f, g, _, u2)
      %b : Tu.Clear(r, f, g, d, _)
      h

def here.back(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d1: S.Cpu, +u1: Mm.Buffers, +gs1: N.Halfs(), +st: Tr.Step(T(), N.Prog.two(g), z, v, z2, u, gs), +s1: Tr.Step(T(), N.Prog.two(g), z, v, d1, u1, gs1), +en: {N.Enters(g, z2) == True{} : Bool}, h: Tu.Alone(g, z, v, d1)) -> Mt.Returned([T()], g, z, v):
  match h:
    case Inl{Tuple{+o, _}}:
      Mt.clash(Mt.Returned([T()], g, z, v), g, d1, z2, Mt.one.cpu(d1, u1, gs1, z2, u, gs, Tr.step.one(T(), N.Prog.two(g), z, v, d1, u1, gs1, z2, u, gs, s1, st)), en, o)
    case Inr{k}:
      Inl{(z2, (u, (gs, (st, (en, k)))))}

def here.at(+r: Tr.Acts(), +f: Mc(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +m: {Is.more(r, f) == True{} : Bool}, +st: Tr.Step(T(), N.Prog.two(g), z, v, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}, h: Tu.Clear(Con{T(), r}, f, g, z, v)) -> Mt.Returned([T()], g, z, v):
  match h:
    case Tuple{+d1, Tuple{+u1, Tuple{+gs1, Tuple{+s1, Tuple{+c, _}}}}}:
      here.back(g, z, v, z2, u, Nil{}, d1, u1, gs1, st, s1, en, clear.alone(r, f, g, z, v, d1, m, c))

# LEMMA: the turn behind as comes to the start of a function, and the way goes on behind it (r), or nothing is beside it: then it was a return from a collection
def returned(as: Tr.Acts(), +r: Tr.Acts(), +f: Mc(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +m: {Is.more(r, f) == True{} : Bool}, t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool},
  h: Tu.Clear(Tr.Join(Tr.Join(as, [T()]), r), f, g, z, v)) -> Mt.Returned(Tr.Join(as, [T()]), g, z, v):
  match as t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      here.at(r, f, g, z, v, z2, u, m, (%a : Tr.Step(T(), N.Prog.two(g), _, v, z2, u, Nil{}); (%b : Tr.Step(T(), N.Prog.two(g), zh, _, z2, u, Nil{}); st)), en, h)
    case Con{+a, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+e1, Tuple{+y1, Tuple{+gs1, Tuple{s1, Tuple{_, h}}}}}:
      Inr{(d1, (y, (gs, (s, returned(rest, r, f, g, d1, y, zh, vh, ks, z2, u, m, t, st, en, alone.one(Tr.Join(Tr.Join(rest, [T()]), r), f, g, e1, y1, gs1, d1, y, gs, Tr.step.one(a, N.Prog.two(g), z, v, e1, y1, gs1, d1, y, gs, s1, s), h))))))}

# First.law
# ---------

def Meet(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts()) -> Data:
  Gc.Alt(Mt.Near(x, c), Gc.Alt(Mt.Returned(as, g, z, v), Mt.Arrived(g, x, l, c, z, v, cs, as)))

def nil.join(r: Tr.Acts(), +d: Ss.Call, +as: Tr.Acts()) -> Gc.Alt({Tr.Join(as, r) == as : Tr.Acts()}, {Is.more(r, Some{d}) == True{} : Bool}):
  match r:
    case Nil{}:
      Inl{Mt.join.nil(as)}
    case Con{_, _}:
      Inr{{==}}

def wrong.at(+x: Ss.Fix, +bs: S.Blocks(), +d: Mt.Pose, +e: {bs == Ss.Fix.bs(x) : S.Blocks()}, +w: {Ss.Call.step(bs, Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}) -> Mt.Near(x, d):
  (0n, (d, ({==}, (Inl{{==}}, Inl{(%e : {Ss.Call.step(_, Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}; w)}))))

def arrives(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +tk: Mt.Last(bs, d, g, z, v), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), h: Gc.Alt({N.Enters(g, z2) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step})) -> Meet(g, x, l, c, z, v, cs, as):
  match h:
    case Inl{+en}:
      Inr{Inr{(bs, (r, (d, (z2, (u, (hs, (j, (lt, (tr, (en, (tk, nx)))))))))))}}
    case Inr{+w}:
      Inl{Mt.near.one(x, N.Prog.blocks(g), c, d, e, K.p2.fst(Mt.Blocks(1n, N.Prog.blocks(g), c, d), Hp.Ex(Nat, k => Gc.And(Mt.Deep(1n, N.Prog.blocks(g), c, k), Mt.At(g, x, l, cs, d, z2, u, hs, k))), nx), w)}

def next.enters(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs)) -> Gc.Alt({N.Enters(g, z2) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step}):
  match d h:
    case Mt.Pose{+d0, +w, +m, +s, +zs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{k, _}, _}}}}}}}}}}}}}:
      Ce.enters(g, l, d0, w, z2, u, S.Cells.with(cs, m), s, k)

# the way goes on behind the turn, or it is the turn to the next call
def call.in(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  +j: {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}, +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +tk: Mt.Last(bs, d, g, z, v), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(Tr.Join(as, [T()]), r) == Tr.Join(as, [T()]) : Tr.Acts()}, {Is.more(r, Some{Mt.Pose.call(d)}) == True{} : Bool})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+q}:
      arrives(g, x, l, c, z, v, cs, Tr.Join(as, [T()]), bs, Nil{}, d, z2, u, hs, e, Equal.sym(Tr.Acts(), Tr.Join(bs, Nil{}), Tr.Join(as, [T()]), Equal.trans(Tr.Acts(), Tr.Join(bs, Nil{}), bs, Tr.Join(as, [T()]), Mt.join.nil(bs), Equal.trans(Tr.Acts(), bs, Tr.Join(Tr.Join(as, [T()]), r), Tr.Join(as, [T()]), j, q))), lt, tr, tk, nx, next.enters(g, x, l, c, cs, d, z2, u, hs, nx))
    case Inr{+m}:
      Inr{Inl{returned(as, r, Some{Mt.Pose.call(d)}, g, z, v, zh, vh, hh, zn, un, m, t, st, en, (%j : Tu.Clear(_, Some{Mt.Pose.call(d)}, g, z, v); al))}}

def call(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()},
  +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +tk: Mt.Last(bs, d, g, z, v), +nx: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+j}:
      arrives(g, x, l, c, z, v, cs, Tr.Join(as, [T()]), bs, r, d, z2, u, hs, e, j, lt, tr, tk, nx, next.enters(g, x, l, c, cs, d, z2, u, hs, nx))
    case Inr{+j}:
      call.in(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, d, z2, u, hs, e, j, lt, tr, al, tk, nx, t, st, en, nil.join(r, Mt.Pose.call(d), Tr.Join(as, [T()])))

def all.more(r: Tr.Acts()) -> {Is.more(r, None{}) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the walk goes on behind the end of the run: it does not
def end.past(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +w: Nt.Res, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +q: Qt.Quits(g, l, z2, u, w), +al: Tu.Clear(bs, None{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Mt.Snoc(as, bs, r)) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{Tuple{_, +j}}:
      Inr{Inl{returned(as, Nil{}, None{}, g, z, v, zh, vh, hh, zn, un, {==}, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(as, [T()]), Nil{}), Tr.Join(as, [T()]), Mt.join.nil(Tr.Join(as, [T()]))) : Tu.Clear(_, None{}, g, z, v); (%j : Tu.Clear(_, None{}, g, z, v); al)))}}
    case Inr{Tuple{+p, Tuple{_, +j}}}:
      Ov.over(p, Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])), g, l, z2, u, w, q, zh, vh, zn, un, Ov.ups.cut(bs, p, N.Prog.two(g), z, v, z2, u, hs, zh, vh, tr, (%j : Ov.Ups(_, N.Prog.two(g), z, v, zh, vh); Ov.ups.on(as, g, z, v, zh, vh, hh, t))), st, en)

# the steps r behind the place where a helper gives up are no turn
def hosts.not(q: Tr.Acts(), -X: Type, h: Tu.Hosts(Tr.Join(q, [T()]))) -> X:
  match q h:
    case Nil{} h:
      Empty.absurd(X, h)
    case Con{Tr.Act.host{_}, +r} h:
      hosts.not(r, X, h)
    case Con{Tr.Act.turn{}, _} h:
      Empty.absurd(X, h)
    case Con{Tr.Act.bulk{_, _}, _} h:
      Empty.absurd(X, h)

# a helper gave up: the walk does not go on there
def gives(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +ho: Tu.Hosts(r), +al: Tu.Clear(bs, None{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Mt.Snoc(as, bs, r)) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{Tuple{_, +j}}:
      Inr{Inl{returned(as, Nil{}, None{}, g, z, v, zh, vh, hh, zn, un, {==}, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(as, [T()]), Nil{}), Tr.Join(as, [T()]), Mt.join.nil(Tr.Join(as, [T()]))) : Tu.Clear(_, None{}, g, z, v); (%j : Tu.Clear(_, None{}, g, z, v); al)))}}
    case Inr{Tuple{+p, Tuple{+e, _}}}:
      hosts.not(p, Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])), (%e : Tu.Hosts(_); ho))

def end(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +w: Nt.Res, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), +q: Qt.Quits(g, l, z2, u, w), +al: Tu.Clear(bs, None{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{+j}:
      end.past(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, z2, u, hs, w, tr, q, al, t, st, en, Mt.snoc(as, bs, r, j))
    case Inr{+j}:
      Inr{Inl{returned(as, r, None{}, g, z, v, zh, vh, hh, zn, un, all.more(r), Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%j : Tu.Clear(_, None{}, g, z, v); al))}}

def longer(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +al: Tu.Clear(bs, None{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, +j: {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  Inr{Inl{returned(as, r, None{}, g, z, v, zh, vh, hh, zn, un, all.more(r), Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, (%j : Tu.Clear(_, None{}, g, z, v); al))}}

def ends(w: Maybe<&2, Nt.Res>, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs), q: Tu.Stops(g, l, z2, u, w), +al: Tu.Clear(bs, None{}, g, z, v),
  +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, a: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}), b: Tu.Behind(w, Tr.Join(as, [T()]), bs)) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match w q a b:
    case Some{+w0} +q a _:
      end(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, z2, u, hs, w0, tr, q, al, t, st, en, a)
    case None{} _ _ Tuple{+p, Inl{+j}}:
      longer(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, p, al, t, st, en, j)
    case None{} _ _ Tuple{+p, Inr{Tuple{+j, +ho}}}:
      gives(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, p, ho, al, t, st, en, Mt.snoc(as, bs, p, j))

def takes.con(+f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>, +h: {Ss.Val.is_con(vs) == True{} : Bool}, +n: {Tu.Gives(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}) == False{} : Bool}) -> {Mt.Takes(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}) == False{} : Bool}:
  match vs h n:
    case Fl.Val.con{_, _} _ n:
      n
    case Fl.Val.lab{_} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.rfl{} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.opq{} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.tup{_, _, _} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.ctor{_, _} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.nat{_} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.u32{_} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.word{_, _} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.odd{_} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.fun{_, _} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.exp{_, _} h _:
      K.ff({True{} == False{} : Bool}, h)
    case Fl.Val.nil{} h _:
      K.ff({True{} == False{} : Bool}, h)

# the last turn of a way to a call that gives a value to a frame
def takes(d: Ss.Call, +g: {Ss.Call.is_good(d) == True{} : Bool}, +n: {Tu.Gives(d) == False{} : Bool}) -> {Mt.Takes(d) == False{} : Bool}:
  match d g n:
    case Ss.Call.done{_} _ _:
      {==}
    case Ss.Call.eval{_, _} _ _:
      {==}
    case Ss.Call.apply{_, _, _, _} _ _:
      {==}
    case Ss.Call.call{_, _, _, _, _} _ _:
      {==}
    case Ss.Call.block{_, Fl.Way.run{}, _, _} _ _:
      {==}
    case Ss.Call.block{_, Fl.Way.exp{}, _, _} _ _:
      {==}
    case Ss.Call.block{_, Fl.Way.fun{_}, _, _} _ _:
      {==}
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs} +g +n:
      takes.con(f, vs, fs, K.and.l(Ss.Val.is_con(vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Val.is_con(vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g)), n)

def ended.con(+a: Tr.Act, +c: Tr.Act, +q: Tr.Acts(), +d: Ss.Call, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), s: Tr.Step(a, N.Prog.two(g), z, v, d1, u, gs), h: Gc.Alt(Mt.Ended(Con{c, q}, True{}, N.Prog.two(g), d1, u), {Mt.Takes(d) == False{} : Bool})) -> Gc.Alt(Mt.Ended(Con{a, Con{c, q}}, True{}, N.Prog.two(g), z, v), {Mt.Takes(d) == False{} : Bool}):
  match h:
    case Inl{h}:
      Inl{(d1, (u, (gs, (s, h))))}
    case Inr{h}:
      Inr{h}

def good.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), h: Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs)) -> {Ss.Call.is_good(Mt.Pose.call(d)) == True{} : Bool}:
  match d h:
    case Mt.Pose{_, _, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, e}}, _}}}}}}}}:
      e

def ended(as: Tr.Acts(), +d: Ss.Call, +good: {Ss.Call.is_good(d) == True{} : Bool}, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +lt: {Tr.Ends.turn(as) == True{} : Bool}, h: Tu.Clear(as, Some{d}, g, z, v)) -> Gc.Alt(Mt.Ended(as, True{}, N.Prog.two(g), z, v), {Mt.Takes(d) == False{} : Bool}):
  match as lt h:
    case Nil{} lt _:
      K.ff(Gc.Alt(Mt.Ended(Nil{}, True{}, N.Prog.two(g), z, v), {Mt.Takes(d) == False{} : Bool}), lt)
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Inl{+n}, _}}, _}}}}}:
      Inr{takes(d, good, n)}
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{Inr{+n}, _}}, _}}}}}:
      Inl{n}
    case Con{Tr.Act.bulk{+x, +y}, Nil{}} lt _:
      K.ff(Gc.Alt(Mt.Ended([Tr.Act.bulk{x, y}], True{}, N.Prog.two(g), z, v), {Mt.Takes(d) == False{} : Bool}), lt)
    case Con{Tr.Act.host{+x}, Nil{}} lt _:
      K.ff(Gc.Alt(Mt.Ended([Tr.Act.host{x}], True{}, N.Prog.two(g), z, v), {Mt.Takes(d) == False{} : Bool}), lt)
    case Con{+a, Con{+c, +q}} +lt Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{s, Tuple{_, h}}}}}:
      ended.con(a, c, q, d, g, z, v, d1, u, gs, s, ended(Con{c, q}, d, good, g, d1, u, Mt.ends.rest(a, c, q, lt), h))

# the last turn of a way to a call, when it is a jump that is sure, aims
def aimed(as: Tr.Acts(), +d: Ss.Call, +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +lt: {Tr.Ends.turn(as) == True{} : Bool}, h: Tu.Clear(as, Some{d}, g, z, v)) -> Mt.Aimed(as, g, z, v):
  match as lt h:
    case Nil{} lt _:
      K.ff(Mt.Aimed(Nil{}, g, z, v), lt)
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{n, _}}}, _}}}}}:
      n
    case Con{Tr.Act.bulk{+x, +y}, Nil{}} lt _:
      K.ff(Mt.Aimed([Tr.Act.bulk{x, y}], g, z, v), lt)
    case Con{Tr.Act.host{+x}, Nil{}} lt _:
      K.ff(Mt.Aimed([Tr.Act.host{x}], g, z, v), lt)
    case Con{+a, Con{+c, +q}} +lt Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{s, Tuple{_, h}}}}}:
      (d1, (u, (gs, (s, aimed(Con{c, q}, d, g, d1, u, Mt.ends.rest(a, c, q, lt), h)))))

# a collection on the first steps is one on all
def returned.more(bs: Tr.Acts(), +r: Tr.Acts(), +g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, h: Mt.Returned(bs, g, z, v)) -> Mt.Returned(Tr.Join(bs, r), g, z, v):
  match bs h:
    case Nil{} h:
      Empty.absurd(Mt.Returned(Tr.Join(Nil{}, r), g, z, v), h)
    case Con{_, _} Inl{h}:
      Inl{h}
    case Con{+a, +rest} Inr{Tuple{+d, Tuple{+u, Tuple{+gs, Tuple{s, h}}}}}:
      Inr{(d, (u, (gs, (s, returned.more(rest, r, g, d, u, h)))))}

def back.in(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Ss.Call, +j: {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()}, +al: Tu.Clear(bs, Some{d}, g, z, v), +k: Mt.Returned(bs, g, z, v),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(Tr.Join(as, [T()]), r) == Tr.Join(as, [T()]) : Tr.Acts()}, {Is.more(r, Some{d}) == True{} : Bool})) -> Mt.Returned(Tr.Join(as, [T()]), g, z, v):
  match h:
    case Inl{+q}:
      %q : Mt.Returned(_, g, z, v)
      %j : Mt.Returned(_, g, z, v)
      k
    case Inr{+m}:
      returned(as, r, Some{d}, g, z, v, zh, vh, hh, zn, un, m, t, st, en, (%j : Tu.Clear(_, Some{d}, g, z, v); al))

def back(+g: N.Prog, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +bs: Tr.Acts(), +r: Tr.Acts(), +d: Ss.Call, +al: Tu.Clear(bs, Some{d}, g, z, v), +k: Mt.Returned(bs, g, z, v),
  +t: Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool}, h: Gc.Alt({Tr.Join(as, [T()]) == Tr.Join(bs, r) : Tr.Acts()}, {bs == Tr.Join(Tr.Join(as, [T()]), r) : Tr.Acts()})) -> Mt.Returned(Tr.Join(as, [T()]), g, z, v):
  match h:
    case Inl{+j}:
      %Equal.sym(Tr.Acts(), Tr.Join(as, [T()]), Tr.Join(bs, r), j) : Mt.Returned(_, g, z, v)
      returned.more(bs, r, g, z, v, k)
    case Inr{+j}:
      back.in(g, z, v, as, zh, vh, hh, zn, un, bs, r, d, j, al, k, t, st, en, nil.join(r, d, Tr.Join(as, [T()])))

def meet(+q: Ck.Rule, +ps: Bl.Spots(), +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +zn: S.Cpu, +un: Mm.Buffers, +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +t: Tr.On(as, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, zn, un, Nil{}), +en: {N.Enters(g, zn) == True{} : Bool},
  h: Road(q, ps, g, x, l, c, z, v, cs, Tr.Join(as, [T()]))) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, a}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{Inl{+nx}, _}, _}}}}}}}}}}}:
      call(g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, d, z2, u, hs, e, lt, tr, al, (ended(bs, Mt.Pose.call(d), good.of(g, x, l, c, cs, d, z2, u, hs, nx), g, z, v, lt, al), aimed(bs, Mt.Pose.call(d), g, z, v, lt, al)), nx, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, a)
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, a}, _}, Tuple{_, Tuple{+al, Tuple{Tuple{Inr{+k}, _}, _}}}}}}}}}}}:
      Inr{Inl{back(g, z, v, as, zh, vh, hh, zn, un, bs, r, Mt.Pose.call(d), al, k, Tr.on.track(as, g, z, v, zh, vh, hh, t), st, en, a)}}
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+w, Tuple{Tuple{Tuple{+r, a}, Tuple{_, b}}, Tuple{+tr, Tuple{y, Tuple{Tuple{+al, _}, _}}}}}}}}}}}:
      ends(w, g, x, l, c, z, v, cs, as, zh, vh, hh, zn, un, bs, r, z2, u, hs, tr, y, al, t, st, en, a, b)

def same.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}:
  (+w, (b, _)) = h
  b

def first.at(road: Road.law(), +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u: Mm.Buffers, +he: Mt.Here(g, x, l, c, z, v, cs), +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), +st: Tr.Step(T(), N.Prog.two(g), zh, vh, z2, u, Nil{}), +po: Tr.Poor(l, N.Prog.two(g), zh, vh), +en: {N.Enters(g, z2) == True{} : Bool}) -> Meet(g, x, l, c, z, v, cs, Tr.Join(as, [T()])):
  match c he:
    case Mt.Pose{+d, +w, +m, +s, +zs} Tuple{+em, Tuple{+hw, Tuple{Tuple{Tuple{+fi, +la}, Tuple{+fr, +gd}}, Tuple{+p, Tuple{+e, Tuple{+ws, Tuple{+o, Tuple{Tuple{+cl, Tuple{+ew, +wf}}, +sd}}}}}}}}:
      +bl = {same.of(g, x, l, d, z, v, cs, s, p, e, zs, ws, o, sd) : {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}}
      +t = {K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Tr.On(as, g, z, v, zh, vh, hh)}
      +ho = {K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v)}
      +tr = {Tr.on.track(as, g, z, v, zh, vh, hh, t) : Tr.Track(as, N.Prog.two(g), z, v, zh, vh, hh)}
      %Equal.sym(Nt.Wd, w, N.Call.word(d, ws), ew) : Meet(g, x, l, Mt.Pose{d, _, m, s, zs}, z, v, cs, Tr.Join(as, [T()]))
      %em : Meet(g, x, l, Mt.Pose{d, N.Call.word(d, ws), _, s, zs}, z, v, cs, Tr.Join(as, [T()]))
      meet(Kr.Rule(0n, x, p), Nil{}, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as, zh, vh, hh, z2, u, bl, t, st, en,
        road(0n)(Nil{})(g)(x)(l)(d)(z)(v)(cs)(s)(p)(e)(zs)(ws)(o)(Tr.Join(as, [T()]))(z2)(u)(hh)(fi)(la)(wf)(gd)({==})(((sd, (fr, hw)), (Mt.track.snoc(as, N.Prog.two(g), z, v, zh, vh, hh, z2, u, tr, st), Ho.snoc(as, False{}, l, N.Prog.two(g), z, v, zh, vh, hh, z2, u, Nil{}, tr, st, po, ho)))))

# LEMMA
def first(road: Road.law()) -> Mt.First.law():
  +g => +x => +l => +c => +z => +v => +cs => +as => +zh => +vh => +hh => +z2 => +u => +he => +on => +st => +po => +en =>
    first.at(road, g, x, l, c, z, v, cs, as, zh, vh, hh, z2, u, he, on, st, po, en)

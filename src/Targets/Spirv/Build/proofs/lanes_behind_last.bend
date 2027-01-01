# The last call of a lane, with the rule behind its noted forks
# =============================================================
#
# The walk of ./lanes_next_turn.bend once more. Here the last call d on the way is taken with the rule of ./lanes_kept_behind.bend, by which no turn touches the 960 watched words (Road of ./lanes_behind_road.bend). That rule holds when d does not collect. A call that
# collects is the premise Asks.law: the lane noted no fork since then, or it is past the run of this call, or the run is wrong.
# LEMMA walk: a run of c is wrong, or the lane noted no fork, or it is at a place of the last call (There) with this rule.


import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr
import ./lanes_hosted.bend as Ho
import ./lanes_meets.bend as Mt
import ./lanes_big.bend as Bg
import ./lanes_road.bend as Rl
import ./lane_named.bend as Nm
import ./lanes_road_law.bend as Rw
import ./lanes_kept_behind.bend as Kb
import ./seen_law/behind.bend as Bh
import ./lanes_behind_road.bend as Br
import ./lanes_behind_jump.bend as Ju
import ./lanes_jump_rest.bend as Jr
import ./lanes_own_rule.bend as Os
import ./lanes_next_turn.bend as Nx
import ./lanes_behind_clean.bend as Cn

def T() -> Tr.Act:
  Tr.Act.turn{}

def Base(a: Mt.Pose) -> Nat:
  Jr.Base(Nx.Pose.space(a))

# the watched words of p are those before b
def Spot(+p: Bl.Where, +b: Nat) -> Data:
  Gc.And({Nat.add(Os.Where.list(p), S.Watch.words()) == b : Nat}, Cn.Clean(p))

# hh: the forks since c. b: the end of the watched words
def Res(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +b: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.Alt({hh == Nil{} : N.Halfs()}, Hp.Ex(Mt.Pose, d => Hp.Ex(S.Cells, cs => Hp.Ex(Bl.Where, p => Gc.And(Spot(p, b), Nx.There(Kb.Rule(n9, x, p), last, g, x, l, d, cs, zh, vh))))))

def Fd(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Data:
  Gc.Alt(Mt.Near(x, c), Res(n9, last, g, x, l, Base(c), zh, vh, hh))

def base.like(a: S.Space, b: S.Space, h: Tu.Space.like(a, b)) -> {Jr.Base(b) == Jr.Base(a) : Nat}:
  match a b h:
    case S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{+e, _}}}:
      e

def found.con(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +d: Mt.Pose, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +no: {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}, +b: Mt.Blocks(1n, N.Prog.blocks(g), c, d), h: Fd(n9, last, g, x, l, d, zh, vh, hh)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match h:
    case Inl{w}:
      Inl{Mt.near.lift(x, c, d, no, (%e : Mt.Blocks(1n, _, c, d); b), w)}
    case Inr{k}:
      Inr{(%base.like(Nx.Pose.space(c), Nx.Pose.space(d), Ju.like.far(1n, N.Prog.blocks(g), c, d, b)) : Res(n9, last, g, x, l, _, zh, vh, hh); k)}

def Loop(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Type:
  @+c: Mt.Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> Gc.Le(1n+Mt.Len(as), p) -> Mt.Here(g, x, l, c, z, v, cs) -> Ho.On(as, False{}, l, g, z, v, zh, vh, hh) -> Nx.Flag(as, False{}, last, N.Prog.two(g), z, v) -> Fd(n9, last, g, x, l, c, zh, vh, hh)

def onto(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +q: Tr.Acts(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, le: Gc.Le(1n+Mt.Len(q), p), on: Ho.On(q, False{}, l, g, zb, ub, zh, vh, hh), fl: Nx.Flag(q, False{}, last, N.Prog.two(g), zb, ub),
  +no: {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}, nx: Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), f: Loop(n9, p, last, g, x, l, zh, vh, hh)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match d no nx:
    case Mt.Pose{+d0, +w, +m, +s, +zs} no Tuple{+b, Tuple{_, Tuple{_, Tuple{_, Tuple{+st, he}}}}}:
      found.con(n9, last, g, x, l, c, Mt.Pose{d0, w, m, s, zs}, zh, vh, hh, e, no, b, f(Mt.Pose{d0, w, m, s, zs})(zb)(ub)(S.Cells.with(cs, m))(q)(le)(he)(on)(fl))

def came.at(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +bs: Tr.Acts(), +q: Tr.Acts(), +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +le: Gc.Le(1n+Mt.Len(Tr.Join(bs, q)), 1n+p), +on: Tr.On(Tr.Join(bs, q), g, z, v, zh, vh, hh), +ho: Sy.Hosted(Tr.Join(bs, q), False{}, l, N.Prog.two(g), z, v),
  +fl: Nx.Flag(Tr.Join(bs, q), False{}, last, N.Prog.two(g), z, v), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), +nx: Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), f: Loop(n9, p, last, g, x, l, zh, vh, hh), h: Gc.Alt({N.Enters(g, zb) == True{} : Bool}, {Ss.Call.step(N.Prog.blocks(g), Mt.Pose.call(d)) == Fl.Step.wrong{} : Fl.Step})) ->
  Fd(n9, last, g, x, l, c, zh, vh, hh):
  match h:
    case Inl{+en}:
      onto(n9, p, last, g, x, l, c, cs, d, zb, ub, hb, zh, vh, hh, q, e, Mt.shorter(bs, q, p, lt, le), (Mt.cut(bs, q, g, z, v, zb, ub, hb, zh, vh, hh, en, tr, Tr.cut(bs, q, g, z, v, zh, vh, hh, lt, on)), Ho.cut(bs, q, False{}, l, N.Prog.two(g), z, v, zb, ub, hb, lt, tr, ho)), Nx.flag.cut(bs, q, False{}, last, N.Prog.two(g), z, v, zb, ub, hb, lt, tr, fl),
        Mt.free.of(bs, g, z, v, zb, ub, hb, Mt.Takes(Mt.Pose.call(d)), tr, en, Rl.ended(bs, Mt.Pose.call(d), Rl.good.of(g, x, l, c, cs, d, zb, ub, hb, nx), g, z, v, lt, al), Mt.calmed(bs, q, g, z, v, zh, vh, hh, lt, on)), nx, f)
    case Inr{+w}:
      Inl{Mt.near.one(x, N.Prog.blocks(g), c, d, e, K.p2.fst(Mt.Blocks(1n, N.Prog.blocks(g), c, d), Hp.Ex(Nat, k => Gc.And(Mt.Deep(1n, N.Prog.blocks(g), c, k), Mt.At(g, x, l, cs, d, zb, ub, hb, k))), nx), w)}

def came(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +bs: Tr.Acts(), +q: Tr.Acts(), +d: Mt.Pose, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +e: {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}, +le: Gc.Le(1n+Mt.Len(Tr.Join(bs, q)), 1n+p), +on: Tr.On(Tr.Join(bs, q), g, z, v, zh, vh, hh), +ho: Sy.Hosted(Tr.Join(bs, q), False{}, l, N.Prog.two(g), z, v),
  +fl: Nx.Flag(Tr.Join(bs, q), False{}, last, N.Prog.two(g), z, v), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, zb, ub, hb), +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), f: Loop(n9, p, last, g, x, l, zh, vh, hh), h: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, zb, ub, hb), Mt.Returned(bs, g, z, v))) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match h:
    case Inl{+nx}:
      came.at(n9, p, last, g, x, l, c, z, v, cs, bs, q, d, zb, ub, hb, zh, vh, hh, e, le, on, ho, fl, lt, tr, al, nx, f, Rl.next.enters(g, x, l, c, cs, d, zb, ub, hb, nx))
    case Inr{k}:
      Empty.absurd(Fd(n9, last, g, x, l, c, zh, vh, hh), Nx.returned.cut(Tr.Join(bs, q), Nil{}, g, z, v, zh, vh, hh, on, (%Equal.sym(Tr.Acts(), Tr.Join(Tr.Join(bs, q), Nil{}), Tr.Join(bs, q), Mt.join.nil(Tr.Join(bs, q))) : Mt.Returned(_, g, z, v); Rl.returned.more(bs, q, g, z, v, k))))

def call.past(+n9: Nat, +p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +r: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {as == Tr.Join(bs, r) : Tr.Acts()}, +le: Gc.Le(1n+Mt.Len(as), 1n+p), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), f: Loop(n9, p, last, g, x, l, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match kn:
    case Tuple{Tuple{Tuple{+e, _}, _}, Tuple{Tuple{+on, +ho}, +fl}}:
      came(n9, p, last, g, x, l, c, z, v, cs, bs, r, d, z2, u, hs, zh, vh, hh, e, (%j : Gc.Le(1n+Mt.Len(_), 1n+p); le), (%j : Tr.On(_, g, z, v, zh, vh, hh); on), (%j : Sy.Hosted(_, False{}, l, N.Prog.two(g), z, v); ho), (%j : Nx.Flag(_, False{}, last, N.Prog.two(g), z, v); fl), lt, tr, al, f, nx)

def Place(+n9: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +cs: S.Cells, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs()) -> Type:
  Nx.There(q, last, g, x, l, c, cs, zh, vh) -> Res(n9, last, g, x, l, Base(c), zh, vh, hh)

def call.more(+n9: Nat, r: Tr.Acts(), +p: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +bs: Tr.Acts(), +d: Mt.Pose, +z2: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +j: {bs == Tr.Join(as, r) : Tr.Acts()}, +le: Gc.Le(1n+Mt.Len(as), 1n+p), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, +tr: Tr.Track(bs, N.Prog.two(g), z, v, z2, u, hs),
  +al: Tu.Clear(bs, Some{Mt.Pose.call(d)}, g, z, v), nx: Gc.Alt(Mt.Next(1n, g, x, l, c, cs, d, z2, u, hs), Mt.Returned(bs, g, z, v)), s: Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, Nil{}, N.Prog.two(g), z, v), f: Loop(n9, p, last, g, x, l, zh, vh, hh), pl: Place(n9, q, last, g, x, l, c, cs, zh, vh, hh), kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match r j kn:
    case Nil{} +j kn:
      call.past(n9, p, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, Nil{}, d, z2, u, hs, Nx.nil.is(as, bs, j), le, lt, tr, al, nx, f, kn)
    case Con{+a, +r} +j Tuple{Tuple{_, +o}, Tuple{Tuple{+on, _}, +fl}}:
      Inr{pl(Nx.before(a, r, Some{d}, q, last, g, x, l, c, cs, z, v, as, bs, zh, vh, hh, z2, u, hs, j, o, Tr.on.track(as, g, z, v, zh, vh, hh, on), fl, tr, al, s, (hs, Nx.next.fin(as, Con{a, r}, bs, g, x, l, c, cs, d, z, v, zh, vh, hh, z2, u, hs, j, on, nx))))}

def cases(+n9: Nat, +p: Nat, +q: Ck.Rule, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +le: Gc.Le(1n+Mt.Len(as), 1n+p), f: Loop(n9, p, last, g, x, l, zh, vh, hh), pl: Place(n9, q, last, g, x, l, c, cs, zh, vh, hh), +kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), sk: Nx.Stuck(q, last, l, g, z, v, as, zh, vh), h: Rl.Road(q, Nil{}, g, x, l, c, z, v, cs, as)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inl{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, _}}}}}}}}}}}:
      call.past(n9, p, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, r, d, z2, u, hs, j, le, lt, tr, al, nx, f, kn)
    case Inr{Inl{Tuple{+bs, Tuple{+d, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{Tuple{Tuple{+r, Inr{+j}}, +lt}, Tuple{+tr, Tuple{+al, Tuple{Tuple{nx, _}, s}}}}}}}}}}}:
      call.more(n9, r, p, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, d, z2, u, hs, j, le, lt, tr, al, nx, s, f, pl, kn)
    case Inr{Inr{Tuple{+bs, Tuple{+z2, Tuple{+u, Tuple{+hs, Tuple{+w, Tuple{Tuple{Tuple{+r, a}, Tuple{_, b}}, Tuple{+tr, Tuple{y, Tuple{Tuple{+al, Tuple{_, +wy}}, s}}}}}}}}}}}:
      Inr{pl(Nx.end(w, r, q, last, g, x, l, c, z, v, cs, as, zh, vh, hh, bs, z2, u, hs, tr, y, al, s, wy, kn, a, b, sk))}

# The premises at one call
# ------------------------

# PREMISE: the call c of a lane asks for more words than there are. So it goes to the collector and starts again. A lane that did so since c and noted a fork is past the run of c, or this run is wrong
def Asks.law() -> Type:
  @+n9: Nat -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> {Bh.Asks(Bh.Call.room(Ss.Fix.bs(x), c), Bh.Here.regs(Rw.Now(s, cs, e, Nil{}))) == True{} : Bool} -> Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Tr.On(as, g, z, v, zh, vh, hh) -> S.Control.is(vh, 0, 0) -> Nx.Know(last, g, x, l, z, v, as, zh, vh, hh) ->
      Gc.Alt(Mt.Near(x, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}), Gc.Alt({hh == Nil{} : N.Halfs()}, Nx.There(Kb.Rule(n9, x, p), last, g, x, l, Mt.Pose{c, N.Call.word(c, ws), S.Cells.mem(cs), s, zs}, cs, zh, vh)))

# PREMISE: Stuck.law of ./lanes_next_turn.bend with the rule of ./lanes_kept_behind.bend, for a call that does not collect
def Stuck.behind.law() -> Type:
  @+n9: Nat -> @+last: Bool -> @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Ss.Call -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+s: S.Space -> @+p: Bl.Where -> @+e: Hp.Eng -> @+zs: Gc.Tree -> @+ws: Bl.Words() -> @+o: Ss.Go -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    Nm.Fix.fine(x) -> Bl.Fix.lanes(x) -> Bl.Where.fine(p, zs) -> {Ss.Call.is_good(c) == True{} : Bool} -> {Bh.Asks(Bh.Call.room(Ss.Fix.bs(x), c), Bh.Here.regs(Rw.Now(s, cs, e, Nil{}))) == False{} : Bool} -> Tu.Given(g, x, l, c, z, v, cs, s, p, e, zs, ws, o, as, zh, vh, hh) -> Nx.Flag(as, False{}, last, N.Prog.two(g), z, v) -> S.Control.is(vh, 0, 0) ->
      Nx.Stuck(Kb.Rule(n9, x, p), last, l, g, z, v, as, zh, vh)

def Laws() -> Type:
  Tu.Turns.law() & (Br.Done.behind.law() & (Asks.law() & (Stuck.behind.law() & Rw.New.law())))

# a function can be used once, and the way may go through more calls than one
def All(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Laws() & All(p)

# The walk from there
# -------------------

def asked(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Mt.Pose, +cs: S.Cells, +p: Bl.Where, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +eb: Spot(p, Base(a)), h: Gc.Alt(Mt.Near(x, a), Gc.Alt({hh == Nil{} : N.Halfs()}, Nx.There(Kb.Rule(n9, x, p), last, g, x, l, a, cs, zh, vh)))) -> Fd(n9, last, g, x, l, a, zh, vh, hh):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{Inl{q}}:
      Inr{Inl{q}}
    case Inr{Inr{t}}:
      Inr{Inr{(a, (cs, (p, (eb, t))))}}

def place(+n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +a: Mt.Pose, +cs: S.Cells, +p: Bl.Where, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +eb: Spot(p, Base(a))) -> Place(n9, Kb.Rule(n9, x, p), last, g, x, l, a, cs, zh, vh, hh):
  t => Inr{(a, (cs, (p, (eb, t))))}

def at.if(b: Bool, +n9: Nat, +p: Nat, laws: Laws(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +d: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p0: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +le: Gc.Le(1n+Mt.Len(as), 1n+p), f: Loop(n9, p, last, g, x, l, zh, vh, hh),
  +fi: Nm.Fix.fine(x), +la: Bl.Fix.lanes(x), +wf: Bl.Where.fine(p0, zs), +gd: {Ss.Call.is_good(d) == True{} : Bool}, +gi: Tu.Given(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, as, zh, vh, hh), +kn: Nx.Know(last, g, x, l, z, v, as, zh, vh, hh), +on: Tr.On(as, g, z, v, zh, vh, hh), +st: S.Control.is(vh, 0, 0), +fl: Nx.Flag(as, False{}, last, N.Prog.two(g), z, v), +eb: Spot(p0, Jr.Base(s)),
  +q: {Bh.Asks(Bh.Call.room(Ss.Fix.bs(x), d), Bh.Here.regs(Rw.Now(s, cs, e, Nil{}))) == b : Bool}) -> Fd(n9, last, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, zh, vh, hh):
  match b laws q:
    case True{} Tuple{_, Tuple{_, Tuple{asks, _}}} q:
      asked(n9, last, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, cs, p0, zh, vh, hh, eb, asks(n9)(last)(g)(x)(l)(d)(z)(v)(cs)(s)(p0)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(q)(gi)(on)(st)(kn))
    case False{} Tuple{turns, Tuple{done, Tuple{_, Tuple{stuck, news}}}} +q:
      cases(n9, p, Kb.Rule(n9, x, p0), last, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, z, v, cs, as, zh, vh, hh, le, f, place(n9, last, g, x, l, Mt.Pose{d, N.Call.word(d, ws), S.Cells.mem(cs), s, zs}, cs, p0, zh, vh, hh, eb), kn, stuck(n9)(last)(g)(x)(l)(d)(z)(v)(cs)(s)(p0)(e)(zs)(ws)(o)(as)(zh)(vh)(hh)(fi)(la)(wf)(gd)(q)(gi)(fl)(st), Br.by.call(news, turns, done, n9, Nil{}, g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, as, zh, vh, hh, fi, la, wf, {==}, gd, q, gi))

def clean.of(+g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Ss.Call, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +s: S.Space, +p: Bl.Where, +e: Hp.Eng, +zs: Gc.Tree, +ws: Bl.Words(), +o: Ss.Go, h: Tu.Stands(g, x, l, c, z, v, cs, s, p, e, zs, ws, o)) -> Cn.Clean(p):
  (+w, (_, (_, (_, (ti, _))))) = h
  Cn.clean(x, p, Bl.Space.here(s, S.Cells.mem(cs), e), zs, ti)

def at(+n9: Nat, +p: Nat, laws: Laws(), +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +st: S.Control.is(vh, 0, 0), +le: Gc.Le(1n+Mt.Len(as), 1n+p), f: Loop(n9, p, last, g, x, l, zh, vh, hh), +he: Mt.Here(g, x, l, c, z, v, cs), +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), +fl: Nx.Flag(as, False{}, last, N.Prog.two(g), z, v)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  match c he:
    case Mt.Pose{+d, +w, +m, +s, +zs} +he:
      (+em, (+hw, (((+fi, +la), (+fr, +gd)), (+p0, (+e, (+ws, (+o, ((+cl, (+ew, +wf)), +sd)))))))) = he
      +bl = {Rl.same.of(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, sd) : {N.Prog.blocks(g) == Ss.Fix.bs(x) : S.Blocks()}}
      +to = {K.p2.fst(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on) : Tr.On(as, g, z, v, zh, vh, hh)}
      %Equal.sym(Nt.Wd, w, N.Call.word(d, ws), ew) : Fd(n9, last, g, x, l, Mt.Pose{d, _, m, s, zs}, zh, vh, hh)
      %em : Fd(n9, last, g, x, l, Mt.Pose{d, N.Call.word(d, ws), _, s, zs}, zh, vh, hh)
      at.if(Bh.Asks(Bh.Call.room(Ss.Fix.bs(x), d), Bh.Here.regs(Rw.Now(s, cs, e, Nil{}))), n9, p, laws, last, g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, as, zh, vh, hh, le, f, fi, la, wf, gd,
        ((sd, (fr, hw)), (Tr.on.track(as, g, z, v, zh, vh, hh, to), K.p2.snd(Tr.On(as, g, z, v, zh, vh, hh), Sy.Hosted(as, False{}, l, N.Prog.two(g), z, v), on))), (((bl, Bg.start(l, g, x, d, z, v, cs, s, p0, e, zs, ws, o, sd)), st), (on, fl)), to, st, fl,
        (Jr.base.of(l, N.Prog.layout(g), cs, s, p0, Nx.where.of(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, sd)), clean.of(g, x, l, d, z, v, cs, s, p0, e, zs, ws, o, sd)), {==})

def loop(+n9: Nat, p: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +st: S.Control.is(vh, 0, 0), rs: All(p)) -> Loop(n9, p, last, g, x, l, zh, vh, hh):
  match p rs:
    case 0n _:
      +c => +z => +v => +cs => +as => le => he => on => fl => K.ff(Fd(n9, last, g, x, l, c, zh, vh, hh), le)
    case 1n+(+q) Tuple{laws, more}:
      +c => +z => +v => +cs => +as => +le => +he => +on => +fl => at(n9, q, laws, last, g, x, l, c, z, v, cs, as, zh, vh, hh, st, le, loop(n9, q, last, g, x, l, zh, vh, hh, st, more), he, on, fl)

# LEMMA
def walk(rs: @+k: Nat -> All(k), +n9: Nat, +last: Bool, +g: N.Prog, +x: Ss.Fix, +l: Nat, +c: Mt.Pose, +z: S.Cpu, +v: Mm.Buffers, +cs: S.Cells, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +he: Mt.Here(g, x, l, c, z, v, cs), +on: Ho.On(as, False{}, l, g, z, v, zh, vh, hh), +fl: Nx.Flag(as, False{}, last, N.Prog.two(g), z, v), +st: S.Control.is(vh, 0, 0)) -> Fd(n9, last, g, x, l, c, zh, vh, hh):
  loop(n9, 1n+Mt.Len(as), last, g, x, l, zh, vh, hh, st, rs(1n+Mt.Len(as)))(c)(z)(v)(cs)(as)(K.le.refl(1n+Mt.Len(as)))(he)(on)(fl)

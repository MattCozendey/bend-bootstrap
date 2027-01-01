# A run that stays in one function is a part of a way
# ===================================================
#
# For the calls in Turn.out. Ways.quiet.law of ./lanes_part_laws.bend says of each step of its way a line in Says, in Hops, in Counted and in Arrays, each with an end of its own. LEMMA ran: when the function has no jump (Calm of ./lanes_part_stays.bend), the way has no fork, and the
# last turn did not trap, all of them together are the line of Ran of ./lanes_part_join.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/together.bend as To
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_done_gfresh.bend as Gh
import ./lanes_hops.bend as Hs
import ./lanes_now.bend as N
import ./lanes_part_hop.bend as Pp
import ./lanes_part_join.bend as Pj
import ./lanes_part_laws.bend as Pl
import ./lanes_part_stays.bend as Py
import ./lanes_part_turn.bend as Pt
import ./lanes_says.bend as Sy
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Acts() -> Data:
  Tr.Acts()

# The code of the function has no jump
def Quiet(x: Hs.Spot, +ev: I.Env) -> Data:
  match x:
    case Hs.Spot{_, +f, +us, _, _}:
      Hp.Ex(Nt.Ins, c => Gc.And({Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>}, {Py.Calm(c) == True{} : Bool}))

def plain.if(m: Bool, +x: Maybe<&2, Nt.Fun>, +n: Nat, +c: Nt.Ins, h: {Nt.Fun.code(Bool.pick(Maybe<&2, Nt.Fun>, m, None{}, x), n) == Some{c} : Maybe<&2, Nt.Ins>}) -> {Nt.Fun.code(x, n) == Some{c} : Maybe<&2, Nt.Ins>}:
  match m:
    case True{}:
      K.ff({Nt.Fun.code(x, n) == Some{c} : Maybe<&2, Nt.Ins>}, Equal.cong(Maybe<&2, Nt.Ins>, Bool, y => Maybe.is_some(&2, Nt.Ins, y), None{}, Some{c}, h))
    case False{}:
      h

def calm.at(+a: Maybe<&2, Nt.Ins>, +c: Nt.Ins, +h: {a == Some{c} : Maybe<&2, Nt.Ins>}, z: Hp.Ex(Nt.Ins, b => Gc.And({a == Some{b} : Maybe<&2, Nt.Ins>}, {Py.Calm(b) == True{} : Bool}))) -> {Py.Calm(c) == True{} : Bool}:
  (+b, (k, e)) = z
  %Equal.sym(Nt.Ins, c, b, Equal.cong(Maybe<&2, Nt.Ins>, Nt.Ins, y => Maybe.default(&2, Nt.Ins, y, Nt.Ins.trap{}), Some{c}, Some{b}, Equal.trans(Maybe<&2, Nt.Ins>, Some{c}, a, Some{b}, Equal.sym(Maybe<&2, Nt.Ins>, a, Some{c}, h), k))) : {Py.Calm(_) == True{} : Bool}
  e

def calm(x: Hs.Spot, +q: Ck.Rule, +ev: I.Env, +c: Nt.Ins, h: Hs.Spot.code(x, c, q, ev), z: Quiet(x, ev)) -> {Py.Calm(c) == True{} : Bool}:
  match x h z:
    case Hs.Spot{_, +f, +us, _, _} h1 z1:
      calm.at(Wk.Code(f, us, I.Env.fs(ev)), c, plain.if(Ck.Marked(q, f), Nt.Fun.find(I.Env.fs(ev), f), List.length(&2, Nt.Wd, us), c, h1), z1)

def still(x: Hs.Spot, +q: Ck.Rule, +ev: I.Env, +c: Nt.Ins, +h: {Py.Calm(c) == True{} : Bool}) -> Py.Still(Hs.Spot.tags(x, c, q, ev)):
  match x:
    case Hs.Spot{+nf, _, +us, +st, +oks}:
      Py.stays(q, nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), h)

def no.gone(how: Isq.How, y: Hs.Spot, +ev: I.Env, +r: Nt.Res, h: Hs.Gone(how, y, ev, r), +s: Py.Still(r)) -> Empty:
  match how y h:
    case Isq.How.jump{+f, _} Hs.Spot{+p, +g, +vs, +t, +oks} Tuple{_, +e}:
      (%e : Py.Still(_); s)
    case Isq.How.goto{+x, +some} Hs.Spot{+p, +g, +vs, +t, +oks} Tuple{_, +e}:
      (%e : Py.Still(_); s)

def no.jump(+x: Hs.Spot, +q: Ck.Rule, +ev: I.Env, +how: Isq.How, +y: Hs.Spot, +c: Nt.Ins, z: Quiet(x, ev), +k: Hs.Spot.code(x, c, q, ev), g: Hs.Gone(how, y, ev, Hs.Spot.tags(x, c, q, ev))) -> Empty:
  no.gone(how, y, ev, Hs.Spot.tags(x, c, q, ev), g, still(x, q, ev, c, calm(x, q, ev, c, k, z)))

# What each line says, at the end that the track has
# --------------------------------------------------

def Nops(a: Tr.Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.Alt(Dp.Plain(two, d, v), Tu.Traps(two, d, v))
    case _:
      Unit

def inside.step(+q: Ck.Rule, +ak: Mo.Asks, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Hs.Inside(q, ak, two, d, v, d1, u)) -> Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs)):
  match h:
    case Tuple{+us, Tuple{+m, Tuple{+ws, Tuple{Tuple{Tuple{+f, +w}, Tuple{Tuple{_, +t}, _}}, _}}}}:
      (N.Turn.half(ws, u), (us, (ws, (f, (t, (w, {==}))))))

def hops.turn(+rest: Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +t: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), s: Hp.Ex(N.Halfs(), js => Tr.Step(Tr.Act.turn{}, two, d, v, d2, w, js)), h: Hs.Hops(rest, a, q, ak, ev, two, x, d2, w)) -> Hs.Hops(rest, a, q, ak, ev, two, x, d1, u):
  (+js, s1) = s
  Dw.at(d0 => u0 => Hs.Hops(rest, a, q, ak, ev, two, x, d0, u0), d2, w, js, d1, u, gs, Tr.step.one(Tr.Act.turn{}, two, d, v, d2, w, js, d1, u, gs, s1, t), h)

def hops.to(a0: Tr.Act, +rest: Acts(), +a: Wk.Aim, +q: Ck.Rule, +ak: Mo.Asks, +ev: I.Env, +two: Nat, +x: Hs.Spot, +z: Quiet(x, ev), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), t: Tr.Step(a0, two, d, v, d1, u, gs), h: Hs.Hops(Con{a0, rest}, a, q, ak, ev, two, x, d, v)) -> Gc.And(Nops(a0, two, d, v), Hs.Hops(rest, a, q, ak, ev, two, x, d1, u)):
  match a0 t h:
    case Tr.Act.host{+w} Tuple{Tuple{+e, Tuple{+g, _}}, _} h0:
      (Unit{}, (%Equal.sym(S.Cpu, d1, d, e) : Hs.Hops(rest, a, q, ak, ev, two, x, _, u); (%Equal.sym(Mm.Buffers, u, w, g) : Hs.Hops(rest, a, q, ak, ev, two, x, d, _); h0)))
    case Tr.Act.bulk{+d3, +w} Tuple{Tuple{+e, Tuple{+g, _}}, _} h0:
      (Unit{}, (%Equal.sym(S.Cpu, d1, d3, e) : Hs.Hops(rest, a, q, ak, ev, two, x, _, u); (%Equal.sym(Mm.Buffers, u, w, g) : Hs.Hops(rest, a, q, ak, ev, two, x, d3, _); h0)))
    case Tr.Act.turn{} +t0 Tuple{+d2, Tuple{+w, Inl{Tuple{+i, k}}}}:
      (Pp.plain(q, ak, two, d, v, d2, w, i), hops.turn(rest, a, q, ak, ev, two, x, d, v, d1, u, gs, d2, w, t0, inside.step(q, ak, two, d, v, d2, w, i), k))
    case Tr.Act.turn{} _ Tuple{+d2, Tuple{+w, Inr{Tuple{+how, Tuple{+y, Tuple{+c, Tuple{Tuple{+k, g}, _}}}}}}}:
      Empty.absurd(Gc.And(Gc.Alt(Dp.Plain(two, d, v), Tu.Traps(two, d, v)), Hs.Hops(rest, a, q, ak, ev, two, x, d1, u)), no.jump(x, q, ev, how, y, c, z, k, g))

def SaysTo(+a: Tr.Act, +rest: Acts(), +old: Nat, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Sy.Step.says(a, Sy.Is.old(old), Sy.Is.more(rest), waits, q, two, d, v, d1, u), Gc.And(Sy.Places.same(ps, v, u), Hp.Ex(Bool, b => Gc.And(Sy.Waits(a, waits, v, u, b), Sy.Says(rest, Nat.sub(old, 1n), b, q, ps, two, d1, u)))))

def says.to(+a: Tr.Act, +rest: Acts(), +old: Nat, +waits: Bool, +q: Ck.Rule, +ps: Bl.Spots(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), t: Tr.Step(a, two, d, v, d1, u, gs), h: Sy.Says(Con{a, rest}, old, waits, q, ps, two, d, v)) -> SaysTo(a, rest, old, waits, q, ps, two, d, v, d1, u):
  (+d2, (+w, (+js, (s, k)))) = h
  Dw.at(d0 => u0 => SaysTo(a, rest, old, waits, q, ps, two, d, v, d0, u0), d2, w, js, d1, u, gs, Tr.step.one(a, two, d, v, d2, w, js, d1, u, gs, s, t), k)

def CountsTo(+a: Tr.Act, +rest: Acts(), +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(Bool, b => Gc.And(Sy.Waits(a, waits, v, u, b), Gc.And(Wy.Looks(a, two, d, v), Gc.And(Bool.pick(Data, b, Unit, N.Counted(u)), Wy.Counted(rest, b, two, d1, u)))))

def counts.to(+a: Tr.Act, +rest: Acts(), +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), t: Tr.Step(a, two, d, v, d1, u, gs), h: Wy.Counted(Con{a, rest}, waits, two, d, v)) -> CountsTo(a, rest, waits, two, d, v, d1, u):
  (+d2, (+w, (+js, (+b, ((s, g), k))))) = h
  Dw.at(d0 => u0 => CountsTo(a, rest, waits, two, d, v, d0, u0), d2, w, js, d1, u, gs, Tr.step.one(a, two, d, v, d2, w, js, d1, u, gs, s, t), (b, (g, k)))

def arrays.to(+a: Tr.Act, +rest: Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), t: Tr.Step(a, two, d, v, d1, u, gs), h: Pl.Arrays(Con{a, rest}, two, d, v)) -> Gc.And(Gc.And(Wy.Count.true(u, 38, 2), Pl.Flags(a, two, d, v)), Pl.Arrays(rest, two, d1, u)):
  (+d2, (+w, (+js, (s, k)))) = h
  Dw.at(d0 => u0 => Gc.And(Gc.And(Wy.Count.true(u0, 38, 2), Pl.Flags(a, two, d, v)), Pl.Arrays(rest, two, d0, u0)), d2, w, js, d1, u, gs, Tr.step.one(a, two, d, v, d2, w, js, d1, u, gs, s, t), k)

# One step
# --------

# the turn did not trap: the next one begins, or the end is calm
def six.not(+u: Mm.Buffers, +x: U32, h: {Me.Read(u, 0, 0) == Some{6} : Mu()}, k: {Me.Read(u, 0, 0) == Some{0} : Mu()}) -> Empty:
  K.ft(Empty, Equal.cong(Mu(), Bool, y => U32.is_eq(Maybe.default(&2, U32, y, 6), 6), Some{6}, Some{0}, Equal.trans(Mu(), Some{6}, Me.Read(u, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{6}, h), k)))

def six.status(+d1: S.Cpu, +u: Mm.Buffers, h: {Me.Read(u, 0, 0) == Some{6} : Mu()}, k: Sy.Status(d1, u, True{})) -> Empty:
  K.ff(Empty, (%h : {Sy.Status.of(_, True{}, Ru.Asks.of(_, Some{Sy.Cpu.fp(d1)}, Me.Read(u, 0, 3), Me.Read(u, 0, 5))) == True{} : Bool}; k))

def six(rest: Acts(), +old: Bool, +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), h: {Me.Read(u, 0, 0) == Some{6} : Mu()}, z: S.Control.is(y, 0, 0), t: Tr.Track(rest, two, d1, u, e, y, ks), s: Sy.Step.says(Tr.Act.turn{}, old, Sy.Is.more(rest), waits, q, two, d, v, d1, u)) -> Empty:
  match rest t s:
    case Nil{} Tuple{_, Tuple{+g, _}} _:
      six.not(u, 0, h, (%g : {Me.Read(_, 0, 0) == Some{0} : Mu()}; z))
    case Con{_, _} _ Tuple{k, _}:
      six.status(d1, u, h, k)

def traps.to(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), t: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), h: Tu.Traps(two, d, v)) -> {Me.Read(u, 0, 0) == Some{6} : Mu()}:
  (+d2, (+w, (+js, (s, k)))) = h
  Dw.at(d0 => u0 => {Me.Read(u0, 0, 0) == Some{6} : Mu()}, d2, w, js, d1, u, gs, Tr.step.one(Tr.Act.turn{}, two, d, v, d2, w, js, d1, u, gs, s, t), k)

def jump(a: Tr.Act, +rest: Acts(), +old: Bool, +waits: Bool, +q: Ck.Rule, +p: Dw.Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), +t: Tr.Step(a, Dw.Part.two(p), d, v, d1, u, gs), +ng: {gs == Nil{} : N.Halfs()}, z: S.Control.is(y, 0, 0), k: Tr.Track(rest, Dw.Part.two(p), d1, u, e, y, ks), s: Sy.Step.says(a, old, Sy.Is.more(rest), waits, q, Dw.Part.two(p), d, v, d1, u), fl: Pl.Flags(a, Dw.Part.two(p), d, v), n: Nops(a, Dw.Part.two(p), d, v)) ->
  Dp.Jump(a, Dw.call.of(p), Dw.Part.prog(p), d, v, d1):
  match a t s fl n:
    case Tr.Act.host{_} _ _ _ _:
      Unit{}
    case Tr.Act.bulk{_, _} _ _ _ _:
      Unit{}
    case Tr.Act.turn{} +t0 _ Tuple{fl0, fl1} Inl{h}:
      ((fl0, Gh.fresh(Dw.Part.two(p), d, v, d1, u, gs, ng, fl1, t0)), Inl{h})
    case Tr.Act.turn{} +t0 +s0 _ Inr{h}:
      Empty.absurd(Dp.Jump(Tr.Act.turn{}, Dw.call.of(p), Dw.Part.prog(p), d, v, d1), six(rest, old, waits, q, Dw.Part.two(p), d, v, d1, u, e, y, ks, traps.to(Dw.Part.two(p), d, v, d1, u, gs, t0, h), z, k, s0))

def jumps(+a: Tr.Act, +p: Dw.Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +f: {Dw.call.of(p) == False{} : Bool}, h: Dp.Jump(a, Dw.call.of(p), Dw.Part.prog(p), d, v, d1)) -> Dp.Jumps(a, Dw.call.of(p), Dw.Part.prog(p), d, v, d1):
  ((%Equal.sym(Bool, Dw.call.of(p), False{}, f) : Dp.Regs(_, v); Unit{}), h)

def says.all(a: Tr.Act, +old: Bool, +more: Bool, +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Sy.Step.says(a, old, more, waits, q, two, d, v, d1, u)) -> Sy.Step.says(a, old, more, waits, Ck.Rule.all(), two, d, v, d1, u):
  match a h:
    case Tr.Act.turn{} Tuple{s, Tuple{+vs, Tuple{f, Tuple{l, Tuple{_, r}}}}}:
      (s, (vs, (f, (l, (Pt.any(To.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)), r)))))
    case Tr.Act.bulk{_, _} h0:
      h0
    case Tr.Act.host{_} h0:
      h0

def gate(p: Dw.Part, +d: S.Cpu, e: {Dw.call.of(p) == False{} : Bool}) -> Dw.Gate(p, d):
  match p e:
    case Dw.Part{False{}, _, _, _, _} _:
      Unit{}
    case Dw.Part{True{}, +f, +m, +w, +g} e0:
      K.ft(Dw.Gate(Dw.Part{True{}, f, m, w, g}, d), e0)

def both(b: Bool, +u: Mm.Buffers, h: Bool.pick(Data, b, Unit, N.Counted(u)), k: Wy.Count.true(u, 38, 2)) -> Bool.pick(Data, b, Unit, Dp.Both(u)):
  match b h:
    case True{} _:
      Unit{}
    case False{} h0:
      (h0, k)

# No fork
# -------

def none(hs: N.Halfs(), h: {Hs.Forked.in(Nil{}, hs) == True{} : Bool}) -> {hs == Nil{} : N.Halfs()}:
  match hs h:
    case Nil{} _:
      {==}
    case Con{N.Half{+lo, +hi}, +r} h0:
      K.ff({Con{N.Half{lo, hi}, r} == Nil{} : N.Halfs()}, h0)

def cat.none(gs: N.Halfs(), +ks: N.Halfs(), h: {Nil{} == Tr.Cat(gs, ks) : N.Halfs()}) -> Gc.And({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}):
  match gs h:
    case Nil{} h0:
      ({==}, Equal.sym(N.Halfs(), Nil{}, ks, h0))
    case Con{+g, +r} h0:
      K.ft(Gc.And({Con{g, r} == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()}), Equal.cong(N.Halfs(), Bool, y => List.is_empty(&2, N.Half, y), Nil{}, Con{g, Tr.Cat(r, ks)}, h0))

# The way
# -------

def Goes(+as: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers) -> Data:
  Hp.Ex(Bool, last => Pj.Ran(as, old, p, waits, last, d, v, e, y))

def con(+a: Tr.Act, +rest: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, t: Pj.Told(a, Sy.Is.old(old), Sy.Is.more(rest), p, waits, b, d, v, d1, u), h: Goes(rest, Nat.sub(old, 1n), p, b, d1, u, e, y)) -> Goes(Con{a, rest}, old, p, waits, d, v, e, y):
  (+last, k) = h
  (last, (d1, (u, (b, (t, k)))))

def counted(+a: Tr.Act, +rest: Acts(), +waits: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, +w: Sy.Waits(a, waits, v, u, b), h: CountsTo(a, rest, waits, two, d, v, d1, u)) -> Gc.And(Wy.Looks(a, two, d, v), Gc.And(Bool.pick(Data, b, Unit, N.Counted(u)), Wy.Counted(rest, b, two, d1, u))):
  (+c, (g, k)) = h
  %Dw.flag.one(a, waits, v, u, c, b, g, w) : Gc.And(Wy.Looks(a, two, d, v), Gc.And(Bool.pick(Data, _, Unit, N.Counted(u)), Wy.Counted(rest, _, two, d1, u)))
  k

def told(+a: Tr.Act, +rest: Acts(), +old: Nat, +waits: Bool, +b: Bool, +q: Ck.Rule, +p: Dw.Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), +f: {Dw.call.of(p) == False{} : Bool}, +t: Tr.Step(a, Dw.Part.two(p), d, v, d1, u, gs), +n: {gs == Nil{} : N.Halfs()}, z: S.Control.is(y, 0, 0), k: Tr.Track(rest, Dw.Part.two(p), d1, u, e, y, ks),
  +s: Sy.Step.says(a, Sy.Is.old(old), Sy.Is.more(rest), waits, q, Dw.Part.two(p), d, v, d1, u), g: Sy.Places.same(Pj.Places(p), v, u), w: Sy.Waits(a, waits, v, u, b), l: Wy.Looks(a, Dw.Part.two(p), d, v), c: Bool.pick(Data, b, Unit, N.Counted(u)), m: Wy.Count.true(u, 38, 2), fl: Pl.Flags(a, Dw.Part.two(p), d, v), o: Nops(a, Dw.Part.two(p), d, v)) ->
  Pj.Told(a, Sy.Is.old(old), Sy.Is.more(rest), p, waits, b, d, v, d1, u):
  (((%n : Tr.Step(a, Dw.Part.two(p), d, v, d1, u, _); t), gate(p, d, f)), ((says.all(a, Sy.Is.old(old), Sy.Is.more(rest), waits, q, Dw.Part.two(p), d, v, d1, u, s), g), (w, ((l, jumps(a, p, d, v, d1, f, jump(a, rest, Sy.Is.old(old), waits, q, p, d, v, d1, u, gs, e, y, ks, t, n, z, k, s, fl, o))), both(b, u, c, m)))))

def last(+a0: Tr.Act, +rest: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +b: Bool, +q: Ck.Rule, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), -H: Data, +f: {Dw.call.of(p) == False{} : Bool}, +z: S.Control.is(y, 0, 0), +t: Tr.Step(a0, Dw.Part.two(p), d, v, d1, u, gs), +k: Tr.Track(rest, Dw.Part.two(p), d1, u, e, y, ks), +n: {gs == Nil{} : N.Halfs()},
  o: Nops(a0, Dw.Part.two(p), d, v), h: H, s1: Sy.Step.says(a0, Sy.Is.old(old), Sy.Is.more(rest), waits, q, Dw.Part.two(p), d, v, d1, u), g: Sy.Places.same(Pj.Places(p), v, u), w: Sy.Waits(a0, waits, v, u, b), s2: Sy.Says(rest, Nat.sub(old, 1n), b, q, Pj.Places(p), Dw.Part.two(p), d1, u),
  c: Gc.And(Wy.Looks(a0, Dw.Part.two(p), d, v), Gc.And(Bool.pick(Data, b, Unit, N.Counted(u)), Wy.Counted(rest, b, Dw.Part.two(p), d1, u))), m1: Gc.And(Wy.Count.true(u, 38, 2), Pl.Flags(a0, Dw.Part.two(p), d, v)), m2: Pl.Arrays(rest, Dw.Part.two(p), d1, u),
  ih: H -> Sy.Says(rest, Nat.sub(old, 1n), b, q, Pj.Places(p), Dw.Part.two(p), d1, u) -> Wy.Counted(rest, b, Dw.Part.two(p), d1, u) -> Pl.Arrays(rest, Dw.Part.two(p), d1, u) -> Goes(rest, Nat.sub(old, 1n), p, b, d1, u, e, y)) -> Goes(Con{a0, rest}, old, p, waits, d, v, e, y):
  (l, (c1, c2)) = c
  (m0, fl) = m1
  con(a0, rest, old, p, waits, b, d, v, d1, u, e, y, told(a0, rest, old, waits, b, q, p, d, v, d1, u, gs, e, y, ks, f, t, n, z, k, s1, g, w, l, c1, m0, fl, o), ih(h, s2, c2, m2))

def fst.none(+gs: N.Halfs(), +ks: N.Halfs(), h: Gc.And({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()})) -> {gs == Nil{} : N.Halfs()}:
  (a, _) = h
  a

def snd.none(+gs: N.Halfs(), +ks: N.Halfs(), h: Gc.And({gs == Nil{} : N.Halfs()}, {ks == Nil{} : N.Halfs()})) -> {ks == Nil{} : N.Halfs()}:
  (_, a) = h
  a

def step(+a0: Tr.Act, +rest: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +q: Ck.Rule, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, +ks: N.Halfs(), -H: Data, +f: {Dw.call.of(p) == False{} : Bool}, +z: S.Control.is(y, 0, 0), +t: Tr.Step(a0, Dw.Part.two(p), d, v, d1, u, gs), +k: Tr.Track(rest, Dw.Part.two(p), d1, u, e, y, ks),
  +n: {gs == Nil{} : N.Halfs()}, h: Gc.And(Nops(a0, Dw.Part.two(p), d, v), H), s: SaysTo(a0, rest, old, waits, q, Pj.Places(p), Dw.Part.two(p), d, v, d1, u), +c: CountsTo(a0, rest, waits, Dw.Part.two(p), d, v, d1, u), m: Gc.And(Gc.And(Wy.Count.true(u, 38, 2), Pl.Flags(a0, Dw.Part.two(p), d, v)), Pl.Arrays(rest, Dw.Part.two(p), d1, u)),
  ih: @+b: Bool -> H -> Sy.Says(rest, Nat.sub(old, 1n), b, q, Pj.Places(p), Dw.Part.two(p), d1, u) -> Wy.Counted(rest, b, Dw.Part.two(p), d1, u) -> Pl.Arrays(rest, Dw.Part.two(p), d1, u) -> Goes(rest, Nat.sub(old, 1n), p, b, d1, u, e, y)) -> Goes(Con{a0, rest}, old, p, waits, d, v, e, y):
  (o, h1) = h
  (+s1, (g, (+b, (+w, s2)))) = s
  (m1, m2) = m
  last(a0, rest, old, p, waits, b, q, d, v, d1, u, gs, e, y, ks, H, f, z, t, k, n, o, h1, s1, g, w, s2, counted(a0, rest, waits, Dw.Part.two(p), d, v, d1, u, b, w, c), m1, m2, ih(b))

# LEMMA. y: the end of the way, where the word 0 is 0
def ran(as: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +ev: I.Env, +x: Hs.Spot, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, +hs: N.Halfs(), +f: {Dw.call.of(p) == False{} : Bool}, +i: Quiet(x, ev), +z: S.Control.is(y, 0, 0), +n: {hs == Nil{} : N.Halfs()},
  t: Tr.Track(as, Dw.Part.two(p), d, v, e, y, hs), h: Hs.Hops(as, a, q, ak, ev, Dw.Part.two(p), x, d, v), s: Sy.Says(as, old, waits, q, Pj.Places(p), Dw.Part.two(p), d, v), c: Wy.Counted(as, waits, Dw.Part.two(p), d, v), m: Pl.Arrays(as, Dw.Part.two(p), d, v)) -> Goes(as, old, p, waits, d, v, e, y):
  match as t h s c m:
    case Nil{} Tuple{r, Tuple{g, _}} _ _ _ _:
      (waits, (r, (g, {==})))
    case Con{+a0, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+t0, Tuple{+j, +k}}}}}} h0 s0 c0 m0:
      step(a0, rest, old, p, waits, q, d, v, d1, u, gs, e, y, ks, Hs.Hops(rest, a, q, ak, ev, Dw.Part.two(p), x, d1, u), f, z, t0, k, fst.none(gs, ks, cat.none(gs, ks, Equal.trans(N.Halfs(), Nil{}, hs, Tr.Cat(gs, ks), Equal.sym(N.Halfs(), hs, Nil{}, n), j))), hops.to(a0, rest, a, q, ak, ev, Dw.Part.two(p), x, i, d, v, d1, u, gs, t0, h0),
        says.to(a0, rest, old, waits, q, Pj.Places(p), Dw.Part.two(p), d, v, d1, u, gs, t0, s0), counts.to(a0, rest, waits, Dw.Part.two(p), d, v, d1, u, gs, t0, c0), arrays.to(a0, rest, Dw.Part.two(p), d, v, d1, u, gs, t0, m0),
        +b => h1 => s1 => c1 => m1 => ran(rest, Nat.sub(old, 1n), p, b, q, ak, a, ev, x, d1, u, e, y, ks, f, i, z, snd.none(gs, ks, cat.none(gs, ks, Equal.trans(N.Halfs(), Nil{}, hs, Tr.Cat(gs, ks), Equal.sym(N.Halfs(), hs, Nil{}, n), j))), k, h1, s1, c1, m1))

# Whether an answer waits at its end
# ----------------------------------

def one.at(+rest: Acts(), +two: Nat, +d2: S.Cpu, +u2: Mm.Buffers, +c: Bool, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, o: Dw.One(d2, u2, c, d1, u, b), k: Pl.Heard(rest, c, two, d2, u2)) -> Pl.Heard(rest, b, two, d1, u):
  (+x, (+z, +y)) = o
  %x : Pl.Heard(rest, b, two, _, u)
  %z : Pl.Heard(rest, b, two, d2, _)
  %y : Pl.Heard(rest, _, two, d2, u2)
  k

def flag.at(+a: Tr.Act, +rest: Acts(), +two: Nat, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +b: Bool, s: Tr.Step(a, two, d, v, d1, u, Nil{}), w: Sy.Waits(a, waits, v, u, b), h: Pl.Heard(Con{a, rest}, waits, two, d, v)) -> Pl.Heard(rest, b, two, d1, u):
  (+d2, (+u2, (+js, (+c, ((t, g), k))))) = h
  one.at(rest, two, d2, u2, c, d1, u, b, Dw.one(a, two, waits, d, v, d2, u2, c, d1, u, b, (js, t), (Nil{}, s), g, w), k)

# LEMMA
def heard(as: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y), k: Pl.Heard(as, waits, Dw.Part.two(p), d, v)) -> Gc.And({last == False{} : Bool}, N.Scan.none(y, Dw.Part.two(p))):
  match as h k:
    case Nil{} Tuple{_, Tuple{+ey, g}} Tuple{k0, +no}:
      (Equal.trans(Bool, last, waits, False{}, g, k0), (%Equal.sym(Mm.Buffers, y, v, ey) : N.Scan.none(_, Dw.Part.two(p)); no))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, Tuple{_, Tuple{w, _}}}, more}}}} k0:
      heard(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, more, flag.at(a, rest, Dw.Part.two(p), waits, d, v, d1, u, b, s, w, k0))

# The frames of the depth 0
# -------------------------

def both.refl(n: Nat, +v: Mm.Buffers, +i: Nat) -> S.Words.both(n, v, 0, i, v, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      ({==}, both.refl(p, v, i))

def both.trans(n: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, h: S.Words.both(n, v, 0, i, u, 0, i), g: S.Words.both(n, u, 0, i, w, 0, i)) -> S.Words.both(n, v, 0, i, w, 0, i):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{a, h0} Tuple{b, g0}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(Nat.add(i, p))), Me.Read(u, 0, Gr.U(Nat.add(i, p))), Me.Read(w, 0, Gr.U(Nat.add(i, p))), a, b), both.trans(p, v, u, w, i, h0, g0))

def under.trans(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, h: Pl.Under(two, v, u), g: Pl.Under(two, u, w)) -> Pl.Under(two, v, w):
  (h1, h2) = h
  (g1, g2) = g
  (both.trans(2n, v, u, w, 64n, h1, g1), both.trans(Nat.double(two), v, u, w, 128n, h2, g2))

def under.ends(+a: Tr.Act, +rest: Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, s: Tr.Step(a, two, d, v, d1, u, Nil{}), h: Pl.Unders(Con{a, rest}, two, d, v)) -> Gc.And(Pl.Under(two, v, u), Pl.Unders(rest, two, d1, u)):
  (+d2, (+u2, (+js, (+t, (+g, +k))))) = h
  Dw.at(x => z => Gc.And(Pl.Under(two, v, z), Pl.Unders(rest, two, x, z)), d2, u2, js, d1, u, Nil{}, Tr.step.one(a, two, d, v, d2, u2, js, d1, u, Nil{}, t, s), (g, k))

def under.step(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +y: Mm.Buffers, -A: Data, h: Gc.And(Pl.Under(two, v, u), A), ih: A -> Pl.Under(two, u, y)) -> Pl.Under(two, v, y):
  (g, k) = h
  under.trans(two, v, u, y, g, ih(k))

# LEMMA
def under(as: Acts(), +old: Nat, +p: Dw.Part, +waits: Bool, +last: Bool, +d: S.Cpu, +v: Mm.Buffers, +e: S.Cpu, +y: Mm.Buffers, h: Pj.Ran(as, old, p, waits, last, d, v, e, y), k: Pl.Unders(as, Dw.Part.two(p), d, v)) -> Pl.Under(Dw.Part.two(p), v, y):
  match as h k:
    case Nil{} Tuple{_, Tuple{+ey, _}} _:
      %Equal.sym(Mm.Buffers, y, v, ey) : Pl.Under(Dw.Part.two(p), v, _)
      (both.refl(2n, v, 64n), both.refl(Nat.double(Dw.Part.two(p)), v, 128n))
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{Tuple{Tuple{s, _}, _}, more}}}} k0:
      under.step(Dw.Part.two(p), v, u, y, Pl.Unders(rest, Dw.Part.two(p), d1, u), under.ends(a, rest, Dw.Part.two(p), d, v, d1, u, s, k0), k1 => under(rest, Nat.sub(old, 1n), p, b, last, d1, u, e, y, more, k1))

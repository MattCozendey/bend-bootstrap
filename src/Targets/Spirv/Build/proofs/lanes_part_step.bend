# A part of one turn
# ==================
#
# For the laws of ./lanes_done_parts.bend. The lane waits at d for its next turn, and the host may put more memory before it. LEMMA one: when F holds at v, stays with more memory, and gives the turn to P, this is a way of one turn to P.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_boots_host.bend as Bh
import ./lanes_like_host.bend as Lh
import ./lanes_block.bend as Bl
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_follow.bend as Fo
import ./lanes_idle_law.bend as Id
import ./lanes_now.bend as N
import ./lanes_part_join.bend as Pj
import ./lanes_part_turn.bend as Pt
import ./lanes_scans.bend as Sc
import ./lanes_says.bend as Sy
import ./lanes_solo_past_law.bend as Sp
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Goal() -> Type:
  Bool -> S.Cpu -> Mm.Buffers -> Type

# What a turn of Turn.out leaves
# ------------------------------

# the memory and the arrays, and the two words that say how many pages they have
def Mild(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Mb()}, {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : Mb()}), Gc.And({Me.Read(u, 0, 34) == Me.Read(v, 0, 34) : Mu()}, {Me.Read(u, 0, 38) == Me.Read(v, 0, 38) : Mu()}))

def both.of(+v: Mm.Buffers, +u: Mm.Buffers, m: Mild(v, u), b: Dp.Both(v)) -> Dp.Both(u):
  match m b:
    case Tuple{Tuple{+e1, +e2}, Tuple{+a, +c}} Tuple{Tuple{+p, Tuple{+n, Tuple{+r, Tuple{+s, x}}}}, Tuple{+q, Tuple{+t, Tuple{l, +z}}}}:
      ((p, (n, (Equal.trans(Mu(), Me.Read(u, 0, 34), Me.Read(v, 0, 34), Some{p}, a, r), (Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{n}, Equal.cong(Mb(), Mu(), d => W.Size.of(d), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e1), s), x)))),
        (q, (Equal.trans(Mu(), Me.Read(u, 0, 38), Me.Read(v, 0, 38), Some{q}, c, t), (l, Equal.trans(Mu(), W.Size(u, 2), W.Size(v, 2), Some{U32.mul(q, 16384)}, Equal.cong(Mb(), Mu(), d => W.Size.of(d), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), e2), z)))))

# The lane stands between two instructions, so the two words are the numbers of the pages (Arrays.at of ./lanes_state.bend). That is more than Dp.Both says
def Exact(+v: Mm.Buffers) -> Data:
  Gc.And(Wy.Count.true(v, 34, 1), Wy.Count.true(v, 38, 2))

def first(+v: Mm.Buffers, c: Wy.Count.true(v, 34, 1)) -> N.Counted(v):
  (+p, (+r, (+l, +s))) = c
  (p, (U32.mul(p, 16384), (r, (s, (l, (p, ((l, {==}), Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p))))))))))

def exact(+v: Mm.Buffers, h: Exact(v)) -> Dp.Both(v):
  (a, b) = h
  (first(v, a), b)

# THE TURN. wait: no step follows it, as the host is asked; else the lane goes on
def Turn(+p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  Gc.And(Pt.Sure(Dw.Part.two(p), waits, d, v, d1, u), Gc.And(Gc.And(Mild(v, u), Sy.Status(d1, u, False{})), Gc.And(Dw.Gate(p, d), Gc.And(Dp.Jumps(Tr.Act.turn{}, Dw.call.of(p), Dw.Part.prog(p), d, v, d1), {Mk.At(v, Sy.Cpu.pc(d)) == False{} : Bool}))))

def told(+p: Dw.Part, +old: Bool, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Turn(p, waits, d, v, d1, u), +b: Exact(v)) -> Pj.Told(Tr.Act.turn{}, old, False{}, p, waits, False{}, d, v, d1, u):
  match h b:
    case Tuple{Tuple{s, Tuple{Tuple{+vs, Tuple{+f, Tuple{l, Tuple{m, r}}}}, _}}, Tuple{Tuple{Tuple{Tuple{+e1, +e2}, +k2}, t}, Tuple{g, Tuple{j, _}}}} Tuple{+b1, +b2}:
      ((s, g), (((t, (vs, (f, (l, (m, r))))), Sp.places.same(Pj.Places(p), v, u, e1)), ({==}, (((vs, (f, (Inr{b1}, Inr{b2}))), j), both.of(v, u, ((e1, e2), k2), (first(v, b1), b2))))))

# The host puts more memory
# -------------------------

def Grow(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Break.puts(v, w, two), N.Break.grown(v, w)), Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)))

def halves.at(b: Bool, +n: U32, +i: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +e: {Nat.is_lt(i, U32.to_nat(n)) == b : Bool}, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Gc.Alt(Sy.Lacks(W.Size(v, 1), i), {Me.Read(w, 1, Gr.U(i)) == Me.Read(v, 1, Gr.U(i)) : Mu()}):
  match b:
    case False{}:
      Inl{(%Equal.sym(Mu(), W.Size(v, 1), Some{n}, s) : Sy.Lacks(_, i); Id.not.less(i, U32.to_nat(n), e))}
    case True{}:
      Inr{Equal.sym(Mu(), Me.Read(v, 1, Gr.U(i)), Me.Read(w, 1, Gr.U(i)), Bh.both.at(U32.to_nat(n), i, v, 1, 0n, w, e, h))}

def halves(k: Nat, +n: U32, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Sy.Halves.same(k, v, w, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (halves.at(Nat.is_lt(Nat.add(i, p), U32.to_nat(n)), n, Nat.add(i, p), v, w, {==}, s, h), halves(p, n, v, w, i, s, h))

def places.of(ps: Bl.Spots(), +n: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: {W.Size(v, 1) == Some{n} : Mu()}, +h: S.Words.both(U32.to_nat(n), v, 1, 0n, w, 1, 0n)) -> Sy.Places.same(ps, v, w):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest}:
      (halves(Nat.add(k, k), n, v, w, Nat.add(a, a), s, h), places.of(rest, n, v, w, s, h))

def places(+ps: Bl.Spots(), +v: Mm.Buffers, +w: Mm.Buffers, l: N.Longer(v, w, 1)) -> Sy.Places.same(ps, v, w):
  (+n, (+s, +h)) = l
  places.of(ps, n, v, w, s, h)

def longer(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> N.Longer(v, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{l, _}}}}}}}}}, _}:
      l

def hosted(+p: Dw.Part, +more: Bool, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +g: Grow(Dw.Part.two(p), v, w), +no: {waits == False{} : Bool}, +ga: Dw.Gate(p, d), +b: Dp.Both(w), +rg: Dp.Regs(Dw.call.of(p), v)) -> Pj.Told(Tr.Act.host{w}, True{}, more, p, waits, False{}, d, v, d, w):
  ((+q, +gr), _) = g
  (((({==}, ({==}, {==})), q), ga), ((Unit{}, places(Pj.Places(p), v, w, longer(v, w, Dw.Part.two(p), q))), (Inr{(gr, (no, {==}))}, ((Unit{}, (rg, Unit{})), b))))

# No turn with a mark starts at d
# -------------------------------

def Bare.at(d: S.Cpu, +v: Mm.Buffers) -> Data:
  match d:
    case S.Cpu{+pc, _, _, _, _}:
      Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, {U32.is_eq(U32.and(k, 128), 128) == False{} : Bool}))

def no.bulk.at(-G: Type, +two: Nat, +vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +pc: U32, h: Hp.Ex(U32, k => Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, {U32.is_eq(U32.and(k, 128), 128) == False{} : Bool})), cp: S.Vars.has(vs, Ma.Pc(), pc), b: N.Bulk(two, vs, v, ws, u)) -> G:
  (+c, (+r, +m)) = h
  (_, (_, ((_, (+p2, (+k, (+h2, (+r2, (_, +m2)))))), _))) = b
  +same = Sc.at.one(p2, pc, Me.At(U32, vs, Ma.Pc(), 0), h2, cp)
  +kc = {Sc.at.one(k, c, Me.Read(v, 3, pc), (%same : {Me.Read(v, 3, _) == Some{k} : Mu()}; r2), r) : {k == c : U32}}
  Sc.no.mark(G, c, (%kc : {U32.and(_, 128) == 128 : U32}; m2), m)

def no.bulk(-G: Type, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Bare.at(d, v), t: Hp.Ex(N.Halfs(), gs => Tr.Step(Tr.Act.bulk{d2, w}, two, d, v, d1, u, gs))) -> G:
  match d h t:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} h0 Tuple{_, Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{Tuple{_, Tuple{Tuple{+hp, _}, _}}, Tuple{b, _}}}}}}:
      no.bulk.at(G, two, vs, v, ws, u, pc, h0, hp, b)

# The turn of the lane
# --------------------

def Goes(-P: Goal(), +p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers) -> Type:
  Sigma<S.Cpu, d1 => Sigma<Mm.Buffers, u => Gc.And(Turn(p, waits, d, v, d1, u), Gc.And(Exact(v), Bare.at(d, v))) & P(False{})(d1)(u)>>

def cells.nil(n: Nat, +group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Wy.Cells(n, Nil{}, group, two, z, v):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      Unit{}

def mark.at(group: Bool, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, h: {Mk.At(v, Sy.Cpu.pc(z)) == False{} : Bool}) -> Wy.Cells(0n, [Tr.Act.turn{}], group, two, z, v):
  match group:
    case True{}:
      h
    case False{}:
      Unit{}

def turn.mark(+p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, h: Turn(p, waits, d, v, d1, u)) -> {Mk.At(v, Sy.Cpu.pc(d)) == False{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, +m}}}}:
      m

def ran.one(+old: Nat, +p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +h: Turn(p, waits, d, v, d1, u), +b: Exact(v)) -> Pj.Ran([Tr.Act.turn{}], old, p, waits, False{}, d, v, d1, u):
  (d1, (u, (False{}, (told(p, Sy.Is.old(old), waits, d, v, d1, u, h, b), ({==}, ({==}, {==}))))))

def Fresh(as: Tr.Acts()) -> Data:
  match as:
    case Con{Tr.Act.host{_}, _}:
      Empty
    case _:
      Unit

def alone.at(as: Tr.Acts(), -P: Goal(), +p: Dw.Part, +waits: Bool, +last: Bool, +group: Bool, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +t: Turn(p, waits, d, v, d1, u), +b: Exact(v), +ba: Bare.at(d, v), fr: Fresh(as), ca: Pj.Came(as, p, waits, last, d, v, zh, vh), x: P(False{})(d1)(u)) -> Pj.Gone(P, p, waits, 1n, group, as, d, v, zh, vh):
  match as fr ca:
    case Nil{} _ Tuple{+e1, Tuple{+e2, _}}:
      ([Tr.Act.turn{}], (d1, (u, (False{}, (((([Tr.Act.turn{}], Inr{{==}}), ({==}, (%Equal.sym(S.Cpu, zh, d, e1) : Wy.Cells(0n, [Tr.Act.turn{}], group, Dw.Part.two(p), _, vh); (%Equal.sym(Mm.Buffers, vh, v, e2) : Wy.Cells(0n, [Tr.Act.turn{}], group, Dw.Part.two(p), d, _); mark.at(group, Dw.Part.two(p), d, v, turn.mark(p, waits, d, v, d1, u, t)))))), ran.one(0n, p, waits, d, v, d1, u, t, b)), x)))))
    case Con{Tr.Act.turn{}, +rest} _ _:
      ([Tr.Act.turn{}], (d1, (u, (False{}, ((((rest, Inl{{==}}), ({==}, cells.nil(Dw.len(rest), group, Dw.Part.two(p), zh, vh))), ran.one(1n+Dw.len(rest), p, waits, d, v, d1, u, t, b)), x)))))
    case Con{Tr.Act.bulk{+d2, +w}, +rest} _ Tuple{+e, Tuple{+y, Tuple{_, Tuple{Tuple{s, _}, _}}}}:
      no.bulk(Pj.Gone(P, p, waits, 1n, group, Con{Tr.Act.bulk{d2, w}, rest}, d, v, zh, vh), Dw.Part.two(p), d, v, d2, w, e, y, ba, s)
    case Con{Tr.Act.host{+w}, +rest} fr0 _:
      Empty.absurd(Pj.Gone(P, p, waits, 1n, group, Con{Tr.Act.host{w}, rest}, d, v, zh, vh), fr0)

def alone(+as: Tr.Acts(), -P: Goal(), +p: Dw.Part, +waits: Bool, +last: Bool, +group: Bool, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, fr: Fresh(as), ca: Pj.Came(as, p, waits, last, d, v, zh, vh), h: Goes(P, p, waits, d, v)) -> Pj.Gone(P, p, waits, 1n, group, as, d, v, zh, vh):
  (+d1, h1) = h
  (+u, h2) = h1
  ((+t, (+b, +ba)), x) = h2
  alone.at(as, P, p, waits, last, group, d, v, zh, vh, d1, u, t, b, ba, fr, ca, x)

# A host in front of it
# ---------------------

def Zero.is(x: Mu()) -> Bool:
  match x:
    case Some{0}:
      True{}
    case _:
      False{}

def extra.of(p: Dw.Part, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +w: Mm.Buffers, h: Dw.Extra(Tr.Act.host{w}, p, d, v, d1)) -> Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w)):
  match p h:
    case Dw.Part{_, _, _, _, _} Tuple{a, _}:
      a

def next.of(-G: Type, +waits: Bool, +v: Mm.Buffers, +w: Mm.Buffers, +b: Bool, +z: S.Control.is(v, 0, 0), h: N.Break.next(waits, v, w, b), k: N.Break.grown(v, w) -> {waits == False{} : Bool} -> {b == False{} : Bool} -> G) -> G:
  match h:
    case Inl{Tuple{+f, _}}:
      K.ft(G, Equal.cong(Mu(), Bool, x => Zero.is(x), Some{0}, Some{4}, Equal.trans(Mu(), Some{0}, Me.Read(v, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z), f)))
    case Inr{Tuple{g, Tuple{a, c}}}:
      k(g)(a)(c)

def Coming(+p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And({d1 == d : S.Cpu}, {u == w : Mm.Buffers}), Gc.And(Grow(Dw.Part.two(p), v, w), Gc.And({waits == False{} : Bool}, {b == False{} : Bool})))

def coming(+p: Dw.Part, +waits: Bool, +b: Bool, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Dw.Steps(Tr.Act.host{w}, p, waits, b, d, v, d1, u)) -> Coming(p, waits, b, d, v, d1, u, w):
  ((_, ((+e1, (+e2, _)), +q)), (+n, x)) = h
  +an = {extra.of(p, d, v, d1, w, x) : Gc.And(Fo.Answers(True{}, Gr.U(N.Pages.most()), v, w), N.Served.low(v, w))}
  next.of(Coming(p, waits, b, d, v, d1, u, w), waits, v, w, b, z, (%e2 : N.Break.next(waits, v, _, b); n), g => a => c => ((e1, e2), ((((%e2 : N.Break.puts(v, _, Dw.Part.two(p)); q), g), an), (a, c))))

def ahead.step(+p: Dw.Part, +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +g: Grow(Dw.Part.two(p), v, w), +rg: Dp.Regs(Dw.call.of(p), v), +b: Dp.Both(w), t: Turn(p, False{}, d, w, d1, u), +more: Bool) -> Pj.Told(Tr.Act.host{w}, True{}, more, p, False{}, False{}, d, v, d, w):
  match t:
    case Tuple{_, Tuple{_, Tuple{+ga, _}}}:
      hosted(p, more, False{}, d, v, w, g, {==}, ga, b, rg)

def ahead.on(-P: Goal(), +p: Dw.Part, +group: Bool, +rest: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, t: @+more: Bool -> Pj.Told(Tr.Act.host{w}, True{}, more, p, False{}, False{}, d, v, d, w), h: Pj.Gone(P, p, False{}, 1n, group, rest, d, w, zh, vh)) -> Pj.Gone(P, p, False{}, 1n, group, Con{Tr.Act.host{w}, rest}, d, v, zh, vh):
  (+bs, h1) = h
  (+e, h2) = h1
  (+u, h3) = h2
  (+b, h4) = h3
  (((al, (+le, +ce)), +ran), x) = h4
  (Con{Tr.Act.host{w}, bs}, (e, (u, (b, (((Pj.along.app([Tr.Act.host{w}], rest, bs, al), (le, ce)),
    (d, (w, (False{}, (t(Sy.Is.more(bs)), (%Equal.sym(Nat, Nat.sub(1n+Dw.len(rest), 1n), Dw.len(rest), K.sub.zero(Dw.len(rest))) : Pj.Ran(bs, _, p, False{}, b, d, w, e, u); ran)))))), x)))))

def fresh(rest: Tr.Acts(), +w: Mm.Buffers, h: Wy.Single(Con{Tr.Act.host{w}, rest})) -> Fresh(rest):
  match rest h:
    case Nil{} _:
      Unit{}
    case Con{Tr.Act.turn{}, _} _:
      Unit{}
    case Con{Tr.Act.bulk{_, _}, _} _:
      Unit{}
    case Con{Tr.Act.host{_}, _} h0:
      h0

def ahead.of(-P: Goal(), +p: Dw.Part, +last: Bool, +group: Bool, +rest: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +g: Grow(Dw.Part.two(p), v, w), +rg: Dp.Regs(Dw.call.of(p), v), +fr: Fresh(rest), +ca: Pj.Came(rest, p, False{}, last, d, w, zh, vh), h: Goes(P, p, False{}, d, w)) -> Pj.Gone(P, p, False{}, 1n, group, Con{Tr.Act.host{w}, rest}, d, v, zh, vh):
  (+d1, h1) = h
  (+u, h2) = h1
  ((+t, (+b, +ba)), x) = h2
  ahead.on(P, p, group, rest, d, v, w, zh, vh, +more => ahead.step(p, d, v, w, d1, u, g, rg, exact(w, b), t, more), alone.at(rest, P, p, False{}, last, group, d, w, zh, vh, d1, u, t, b, ba, fr, ca, x))

# what may be there when the lane takes its turn
def Here(+p: Dw.Part, +waits: Bool, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.Alt({w == v : Mm.Buffers}, Gc.And({waits == False{} : Bool}, Grow(Dw.Part.two(p), v, w)))

def ahead(-P: Goal(), +p: Dw.Part, +waits: Bool, +b: Bool, +last: Bool, +group: Bool, +rest: Tr.Acts(), +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +w: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, c: Coming(p, waits, b, d, v, d1, u, w), +rg: Dp.Regs(Dw.call.of(p), v), +fr: Fresh(rest), +ca: Pj.Came(rest, p, b, last, d1, u, zh, vh),
  h: @+w: Mm.Buffers -> Here(p, waits, v, w) -> Goes(P, p, waits, d, w)) -> Pj.Gone(P, p, waits, 1n, group, Con{Tr.Act.host{w}, rest}, d, v, zh, vh):
  ((+e1, +e2), (+g, (+a, +c0))) = c
  +ca1 = {(%e1 : Pj.Came(rest, p, False{}, last, _, w, zh, vh); (%e2 : Pj.Came(rest, p, False{}, last, d1, _, zh, vh); (%c0 : Pj.Came(rest, p, _, last, d1, u, zh, vh); ca))) : Pj.Came(rest, p, False{}, last, d, w, zh, vh)}
  %Equal.sym(Bool, waits, False{}, a) : Pj.Gone(P, p, _, 1n, group, Con{Tr.Act.host{w}, rest}, d, v, zh, vh)
  ahead.of(P, p, last, group, rest, d, v, w, zh, vh, g, rg, fr, ca1, (%a : Goes(P, p, _, d, w); h(w)(Inr{(a, g)})))

def one.of(as: Tr.Acts(), -P: Goal(), +p: Dw.Part, +waits: Bool, +last: Bool, +group: Bool, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +z: S.Control.is(v, 0, 0), +rg: Dp.Regs(Dw.call.of(p), v), ca: Pj.Came(as, p, waits, last, d, v, zh, vh), sg: Wy.Single(as),
  h: @+w: Mm.Buffers -> Here(p, waits, v, w) -> Goes(P, p, waits, d, w)) -> Pj.Gone(P, p, waits, 1n, group, as, d, v, zh, vh):
  match as ca sg:
    case Nil{} ca0 _:
      alone(Nil{}, P, p, waits, last, group, d, v, zh, vh, Unit{}, ca0, h(v)(Inl{{==}}))
    case Con{Tr.Act.turn{}, +rest} ca0 _:
      alone(Con{Tr.Act.turn{}, rest}, P, p, waits, last, group, d, v, zh, vh, Unit{}, ca0, h(v)(Inl{{==}}))
    case Con{Tr.Act.bulk{+d2, +w}, +rest} ca0 _:
      alone(Con{Tr.Act.bulk{d2, w}, rest}, P, p, waits, last, group, d, v, zh, vh, Unit{}, ca0, h(v)(Inl{{==}}))
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+u, Tuple{+b, Tuple{s, +more}}}} sg0:
      ahead(P, p, waits, b, last, group, rest, d, v, d1, u, w, zh, vh, coming(p, waits, b, d, v, d1, u, w, z, s), rg, fresh(rest, w, sg0), more, h)

# LEMMA
def one(-P: Goal(), +p: Dw.Part, +waits: Bool, +d: S.Cpu, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), +rg: Dp.Regs(Dw.call.of(p), v), h: @+w: Mm.Buffers -> Here(p, waits, v, w) -> Goes(P, p, waits, d, w)) -> Pj.Legs(P, p, waits, 1n, d, v):
  +group => +as => +last => +zh => +vh => +ca => +sg => one.of(as, P, p, waits, last, group, d, v, zh, vh, z, rg, ca, sg, h)

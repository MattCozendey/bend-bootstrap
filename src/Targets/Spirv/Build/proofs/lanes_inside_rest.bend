# What is said beside the tasks, over a turn that stays in its call
# =================================================================
#
# The rest of L.Open.far of ./lanes_lane.bend: what the host is asked, the epoch of the lane, and the program. The lane writes its zones, and places ps of the memory.
#
#   Zero    of the first lane: it works, so its status is 0, and behind the pass its pages are in the memory
#   rest    LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told.bend as Td
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_still_loaded.bend as Ld
import ./lanes_lane.bend as L
import ./lanes_joins_count.bend as Jc
import ./lanes_inside_slice.bend as Is

def Mu() -> Data:
  Maybe<&2, U32>

# What the lane wrote
# -------------------

def Zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots()) -> Zo.Zones():
  Re.Zones(g, l, cs, Nil{}, Nil{}, ps)

def Wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Sa.Keeps(Zones(g, l, cs, ps), u, w))

def Zero(l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(S.Control.is(u, 0, 0), Gc.And(N.Counted(w), {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}))
    case 1n+_:
      Unit

# only the zones of control have words of control
def no(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +j: U32, +h: Is.No(Zo.Zones.have(Sa.Control(Is.Start(l, N.Prog.two(g)), N.Prog.two(g)), Wo.At0(j)))) -> Is.No(Zo.Zones.have(Zones(g, l, cs, ps), Wo.At0(j))):
  +two = N.Prog.two(g)
  +last = {Sa.Spots(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g))) : Zo.Zones()}
  +z5 = {List.append(&2, Zo.Zone, Sa.Spots(ps), last) : Zo.Zones()}
  Wo.app(Sa.Control(Is.Start(l, two), two), List.append(&2, Zo.Zone, Sa.Arrays(l), z5), Wo.At0(j), h, Wo.app(Sa.Arrays(l), z5, Wo.At0(j), Wo.arrays.no(l, j), Wo.app(Sa.Spots(ps), last, Wo.At0(j), Wo.spots.no(ps, j), Wo.spots.no(Re.Own.all(N.Cells.lanes(cs), l, N.Prog.layout(g)), j))))

# The first lane itself
# ---------------------

def raw(+g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, +n: Is.No(Zo.Zones.have(Sa.Control(0n, N.Prog.two(g)), Wo.At0(j))), k: Wrote(g, 0n, cs, ps, u, w), h: {Me.Read(u, 0, j) == Some{x} : Mu()}) -> {Me.Read(w, 0, j) == Some{x} : Mu()}:
  (_, kp) = k
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, V.same.read(u, w, 0, j, Pl.keeps(Zones(g, 0n, cs, ps), u, w, 0, j, no(g, 0n, cs, ps, j, n), kp, {==})), h)

def link(+g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Is.No(Zo.Zones.have(Wo.Rel(), Wo.At0(i))), +k: Wrote(g, 0n, cs, ps, u, w), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  ((_, +ro), _) = k
  +two = N.Prog.two(g)
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  raw(g, cs, ps, u, w, j, x, Is.high.no(0n, two, i, j, Jc.place(two, i, hi, ro), n), k, h)

def zero.is(+u: Mm.Buffers, +s: U32, a: S.Control.is(u, 0, s), b: S.Control.is(u, 0, 0)) -> {s == 0 : U32}:
  K.some.inj(U32, s, 0, Equal.trans(Mu(), Some{s}, Me.Read(u, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{s}, a), b))

def size.one(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, cs, ps, u, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  (_, +kp) = k
  Rr.size.keeps(Zones(g, l, cs, ps), u, w, 1, kp, {==})

def open(+g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, 0n, cs, ps, u, w), z: S.Control.is(u, 0, 0), +e: {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}, h: L.Question.open(u, N.Prog.two(g))) -> L.Question.open(w, N.Prog.two(g)):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+c0, Tuple{c3, Tuple{la, Tuple{lp, lm}}}}, Tuple{q, Tuple{_, pg}}}}}}}}:
      +two = N.Prog.two(g)
      (s, (x, (a, (p, (m, ((raw(g, cs, ps, u, w, 0, s, Is.low.no(0n, two, 0n, 0, {==}, {==}), k, c0), (raw(g, cs, ps, u, w, 3, x, Is.low.no(0n, two, 3n, 3, {==}, {==}), k, c3), (link(g, cs, ps, u, w, G.At.asks(), a, {==}, {==}, k, la), (link(g, cs, ps, u, w, G.At.short(), p, {==}, {==}, k, lp), link(g, cs, ps, u, w, G.At.mode(), m, {==}, {==}, k, lm))))),
        (q, (Inl{zero.is(u, s, c0, z)}, Xw.first(u, w, p, m, j => b => Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), Some{j}, e, b), size.one(g, 0n, cs, ps, u, w, k), pg)))))))))

# A lane from 1 on
# ----------------

def word.far(+g: N.Prog, +i: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 66n), k: Wrote(g, 1n+i, cs, ps, u, w), h: {Me.Read(u, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(w, 0, Gr.U(p)) == Some{x} : Mu()}:
  ((_, ro), kp) = k
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Qu.word(g, 1n+i, Nil{}, Nil{}, ps, cs, u, w, p, Unit{}, ro, {==}, Is.small(N.Prog.two(g), p, K.le.trans(1n+p, 64n, 66n, hp, {==})), kp)), h)

def link.far(+g: N.Prog, +i: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), k: Wrote(g, 1n+i, cs, ps, u, w), h: S.Link.is(u, N.Prog.two(g), Gr.U(q), x)) -> S.Link.is(w, N.Prog.two(g), Gr.U(q), x):
  ((_, ro), kp) = k
  +two = N.Prog.two(g)
  Equal.trans(Mu(), S.Link(w, two, Gr.U(q)), S.Link(u, two, Gr.U(q)), Some{x}, Equal.sym(Mu(), S.Link(u, two, Gr.U(q)), S.Link(w, two, Gr.U(q)), Qu.link(g, 1n+i, Nil{}, Nil{}, ps, cs, u, w, q, Unit{}, ro, {==}, hq, kp)), h)

def Five(+s: U32, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, S.Control.is(bs, 5, 0))

def five(+g: N.Prog, +i: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +s: U32, +k: Wrote(g, 1n+i, cs, ps, u, w), h: Five(s, u)) -> Five(s, w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{word.far(g, i, cs, ps, u, w, 5n, 0, {==}, k, b)}

def Why(+s: U32, +m: U32, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0)))))

def why(+g: N.Prog, +i: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +s: U32, +m: U32, +k: Wrote(g, 1n+i, cs, ps, u, w), h: Why(s, m, N.Prog.two(g), u)) -> Why(s, m, N.Prog.two(g), w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Tuple{a, b}}}}:
      Inr{Inr{Inr{(a, link.far(g, i, cs, ps, u, w, 20n, 0, {==}, k, b))}}}

def now(+g: N.Prog, +i: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, 1n+i, cs, ps, u, w), h: N.Question.now(u, N.Prog.two(g))) -> N.Question.now(w, N.Prog.two(g)):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{c0, Tuple{c3, Tuple{la, Tuple{lp, lm}}}}, Tuple{q, Tuple{f, Tuple{y, pg}}}}}}}}}:
      (s, (x, (a, (p, (m, ((word.far(g, i, cs, ps, u, w, 0n, s, {==}, k, c0), (word.far(g, i, cs, ps, u, w, 3n, x, {==}, k, c3), (link.far(g, i, cs, ps, u, w, U32.to_nat(G.At.asks()), a, {==}, k, la), (link.far(g, i, cs, ps, u, w, U32.to_nat(G.At.short()), p, {==}, k, lp), link.far(g, i, cs, ps, u, w, U32.to_nat(G.At.mode()), m, {==}, k, lm))))),
        (q, (five(g, i, cs, ps, u, w, s, k, f), (why(g, i, cs, ps, u, w, s, m, k, y), Xw.move(u, w, 2, p, m, j => b => word.far(g, i, cs, ps, u, w, 34n, j, {==}, k, b), size.one(g, 1n+i, cs, ps, u, w, k), pg))))))))))

def question(l: Nat, +g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, ps, u, w), z: Zero(l, u, w), h: L.Either.lane(l, L.Question.open(u, N.Prog.two(g)), N.Question.now(u, N.Prog.two(g)))) -> L.Either.lane(l, L.Question.open(w, N.Prog.two(g)), N.Question.now(w, N.Prog.two(g))):
  match l k z h:
    case 0n +k Tuple{z, Tuple{_, +e}} h:
      open(g, cs, ps, u, w, k, z, e, h)
    case 1n++i +k _ h:
      now(g, i, cs, ps, u, w, k, h)

# The epoch of the lane
# ---------------------

def epoch(l: Nat, +g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, k: Wrote(g, l, cs, ps, u, w), h: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e))) -> L.Either.lane(l, Unit, N.Lane.link(w, N.Prog.two(g), l, G.At.epoch(), e)):
  match l k h:
    case 0n _ _:
      Unit{}
    case 1n++i Tuple{Tuple{+hl, +ro}, kp} h:
      Wo.lane.view(1n+i, N.Prog.two(g), G.At.epoch(), e, u, w, Td.small(N.Prog.two(g), ro), {==}, Wo.read.if(Nat.is_eq(1n+i, 1n+i), g, 1n+i, Nil{}, Nil{}, ps, cs, u, w, 1n+i, G.At.epoch(), {==}, {==}, Unit{}, Unit{}, ro, hl, kp), h)

# The program
# -----------

def counted(l: Nat, +g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, ps, u, w), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, z: Zero(l, u, w), h: N.Counted(u)) -> N.Counted(w):
  match l k z h:
    case 0n _ Tuple{_, Tuple{z, _}} _:
      z
    case 1n++i +k _ Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, c}}}}:
      (p, (n, (word.far(g, i, cs, ps, u, w, 34n, p, {==}, k, a), (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, sz, b), c))))

def keep(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, cs, ps, u, w)) -> Sa.Keeps(Zones(g, l, cs, ps), u, w):
  (_, a) = k
  a

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, ps, u, w), +z: Zero(l, u, w), h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> N.Loaded(N.Turn{g, q, s, r, e, wd}, w):
  match g k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +k Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      +g1 = {N.Prog{bs, n, y, top, two, ms} : N.Prog}
      +kp = {keep(g1, l, cs, ps, u, w, k) : Sa.Keeps(Zones(g1, l, cs, ps), u, w)}
      +e3 = V.program(g1, l, Nil{}, Nil{}, ps, cs, u, w, kp)
      (a, (Ld.program(q, bs, n, y, top, two, ms, u, w, e3, c), (counted(l, g1, cs, ps, u, w, k, Rr.size.keeps(Zones(g1, l, cs, ps), u, w, 1, kp, {==}), z, d), (Ld.table(n, u, w, e3, t), o))))

# LEMMA
# -----

def zeroth(l: Nat, +g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +x: U32, k: Wrote(g, l, cs, ps, u, w), h: S.Control.is(u, 0, x)) -> S.Control.is(w, 0, x):
  match l k:
    case 0n k:
      raw(g, cs, ps, u, w, 0, x, Is.low.no(0n, N.Prog.two(g), 0n, 0, {==}, {==}), k, h)
    case 1n++i k:
      word.far(g, i, cs, ps, u, w, 0n, x, {==}, k, h)

# the mode
def moded(l: Nat, +g: N.Prog, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +x: U32, k: Wrote(g, l, cs, ps, u, w), h: S.Link.is(u, N.Prog.two(g), G.At.mode(), x)) -> S.Link.is(w, N.Prog.two(g), G.At.mode(), x):
  match l k:
    case 0n k:
      link(g, cs, ps, u, w, G.At.mode(), x, {==}, {==}, k, h)
    case 1n++i k:
      link.far(g, i, cs, ps, u, w, U32.to_nat(G.At.mode()), x, {==}, k, h)

def fit(-p: Data, +g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Re.Spots(), +a: S.All, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, ps, u, w), h: N.Asks.fit(p, N.Prog.two(g), a, u)) -> N.Asks.fit(p, N.Prog.two(g), a, w):
  match h:
    case Inl{Tuple{+x, Tuple{b, c}}}:
      Inl{(x, (zeroth(l, g, cs, ps, u, w, x, k, b), c))}
    case Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (moded(l, g, cs, ps, u, w, y, k, d), e)))}

def Rest(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(L.Either.lane(l, L.Question.open(bs, N.Prog.two(g)), N.Question.now(bs, N.Prog.two(g))), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), Gc.And(L.Either.lane(l, Unit, N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, wd}, bs))))

def rest(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +b: S.All, +cs: S.Cells, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, ps, u, w), +z: Zero(l, u, w), h: Rest(N.Turn{g, q, s, r, e, wd}, l, w0, b, u)) -> Rest(N.Turn{g, q, s, r, e, wd}, l, w0, b, w):
  match h:
    case Tuple{Tuple{a, f}, Tuple{q1, Tuple{c, d}}}:
      ((question(l, g, cs, ps, u, w, k, z, a), fit(N.Stuck(g, s), g, l, cs, ps, b, u, w, k, f)), (epoch(l, g, cs, ps, u, w, e, k, q1), (c, loaded(g, q, s, r, e, wd, l, cs, ps, u, w, k, z, d))))

# What is said beside the tasks, over a write of full or short
# ===========================================================
#
# As ./lanes_inside_rest.bend, but the lane wrote one link more, which ./lanes_told_slice.bend names. The word short of the first lane is not 2 after it.
#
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
import ./lanes_told_slice.bend as Is
import ./lanes_told_lens.bend as Le
import ./lanes_told_on.bend as On
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_first_back.bend as Fb
import ./lanes_marks_shown.bend as Mr

def Mu() -> Data:
  Maybe<&2, U32>

# What the lane wrote
# -------------------

def Zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool) -> Zo.Zones():
  Is.Zones(g, l, cs, li)

def Wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Le.Wrote(g, l, cs, li, u, w)

def Zero(l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(Gc.And(S.Control.is(u, 0, 0), S.Link.is(u, two, G.At.mode(), G.Mode.many())), Gc.And(N.Counted(w), {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}))
    case 1n+_:
      Unit

# The first lane itself
# ---------------------

def raw(+g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, +n: Is.No(Zo.Zones.have(Sa.Control(0n, N.Prog.two(g)), Wo.At0(j))), +n2: Is.No(Zo.Zones.have(Is.One(0n, N.Prog.two(g), li), Wo.At0(j))), k: Wrote(g, 0n, cs, li, u, w), h: {Me.Read(u, 0, j) == Some{x} : Mu()}) -> {Me.Read(w, 0, j) == Some{x} : Mu()}:
  (_, (kp, _)) = k
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, V.same.read(u, w, 0, j, Pl.keeps(Zones(g, 0n, cs, li), u, w, 0, j, Is.rest.no(g, 0n, cs, li, j, n, n2), kp, {==})), h)

def link(+g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Is.Free(li, i), +k: Wrote(g, 0n, cs, li, u, w), h: S.Link.is(u, N.Prog.two(g), i, x)) -> S.Link.is(w, N.Prog.two(g), i, x):
  ((_, +ro), _) = k
  +two = N.Prog.two(g)
  +j = {U32.add(Gr.U(Sl.Slice.links(two)), i) : U32}
  raw(g, cs, li, u, w, j, x, Is.high.no(0n, two, i, j, Jc.place(two, i, hi, ro), Is.free.rel(li, i, n)), Is.one.high(0n, two, li, i, j, Jc.place(two, i, hi, ro), n), k, h)

def zero.is(+u: Mm.Buffers, +s: U32, a: S.Control.is(u, 0, s), b: S.Control.is(u, 0, 0)) -> {s == 0 : U32}:
  K.some.inj(U32, s, 0, Equal.trans(Mu(), Some{s}, Me.Read(u, 0, 0), Some{0}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{s}, a), b))

# the word short: it is 1 now, or it stays. So it is not 2
def first.short(+two: Nat, +bs: Mm.Buffers, sm: Sw.Small(two), h: N.Lane.link(bs, two, 0n, 89, 1)) -> S.Link.is(bs, two, G.At.short(), 1):
  match h:
    case Tuple{+v, Tuple{+vw, a}}:
      Fb.from.slot(bs, two, 89n, 89, 1, {==}, Mr.link.of(bs, 0n, two, v, 89n, 89, 1, sm, vw, {==}, a))

def Short(+two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Gc.And(S.Link.is(bs, two, G.At.short(), p), {U32.is_eq(p, 2) == False{} : Bool}))

def short(li: Bool, +g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, k: Wrote(g, 0n, cs, li, u, w), h: S.Link.is(u, N.Prog.two(g), G.At.short(), p), q: {U32.is_eq(p, 2) == False{} : Bool}) -> Short(N.Prog.two(g), w):
  match li k:
    case True{} Tuple{Tuple{_, ro}, Tuple{_, Tuple{_, t}}}:
      (1, (first.short(N.Prog.two(g), w, Td.small(N.Prog.two(g), ro), t), {==}))
    case False{} k:
      (p, (link(g, cs, False{}, u, w, G.At.short(), p, {==}, {==}, k, h), q))

def Asked(+s: U32, +x: U32, +a: U32, +m: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})),
    Gc.And({s == 4 : U32}, Gc.Alt(Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, {m == G.Mode.asked() : U32})), Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))))

def size.one(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, cs, li, u, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  (_, (+kp, _)) = k
  Rr.size.keeps(Zones(g, l, cs, li), u, w, 1, kp, {==})

def open.at(+g: N.Prog, +w: Mm.Buffers, +s: U32, +x: U32, +a: U32, +m: U32, p: Short(N.Prog.two(g), w), h: Gc.And(Gc.And(S.Control.is(w, 0, s), S.Control.is(w, 3, x)), Gc.And(S.Link.is(w, N.Prog.two(g), G.At.asks(), a), S.Link.is(w, N.Prog.two(g), G.At.mode(), m))), q: Asked(s, x, a, m), z: {s == 0 : U32}, pg: N.Pages.exact(w)) -> L.Question.open(w, N.Prog.two(g)):
  match p h:
    case Tuple{+p, Tuple{lp, n}} Tuple{Tuple{c0, c3}, Tuple{la, lm}}:
      (s, (x, (a, (p, (m, ((c0, (c3, (la, (lp, lm)))), ((n, q), (Inl{z}, Inr{pg}))))))))

def open(+g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, 0n, cs, li, u, w), z: Gc.And(S.Control.is(u, 0, 0), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many())), +e: {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}, h: L.Question.open(u, N.Prog.two(g))) -> L.Question.open(w, N.Prog.two(g)):
  match z h:
    case Tuple{z, +mo} Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{+c0, Tuple{c3, Tuple{la, Tuple{lp, +lm}}}}, Tuple{Tuple{q, q2}, Tuple{_, pg}}}}}}}}:
      +two = N.Prog.two(g)
      open.at(g, w, s, x, a, m, short(li, g, cs, u, w, p, k, lp, q), ((raw(g, cs, li, u, w, 0, s, Is.low.no(0n, two, 0n, 0, {==}, {==}), Is.one.low(0n, two, li, 0n, 0, {==}, {==}), k, c0), raw(g, cs, li, u, w, 3, x, Is.low.no(0n, two, 3n, 3, {==}, {==}), Is.one.low(0n, two, li, 3n, 3, {==}, {==}), k, c3)),
        (link(g, cs, li, u, w, G.At.asks(), a, {==}, Is.free(li, G.At.asks(), {==}, {==}), k, la), link(g, cs, li, u, w, G.At.mode(), m, {==}, Is.free(li, G.At.mode(), {==}, {==}), k, lm))), q2, zero.is(u, s, c0, z),
        Xw.exact(u, w, j => b => Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), Some{j}, e, b), size.one(g, 0n, cs, li, u, w, k),
          Xw.many(u, p, m, K.some.inj(U32, m, G.Mode.many(), Equal.trans(Mu(), Some{m}, S.Link(u, two, G.At.mode()), Some{G.Mode.many()}, Equal.sym(Mu(), S.Link(u, two, G.At.mode()), Some{m}, lm), mo)), pg)))

# A lane from 1 on
# ----------------

def fine(li: Bool) -> Re.Links.fine([Is.Li(li)]):
  match li:
    case True{}:
      (({==}, {==}), Unit{})
    case False{}:
      (({==}, {==}), Unit{})

def word.far(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +x: U32, +hp: Gc.Le(1n+p, 66n), k: Wrote(g, 1n+i, cs, li, u, w), h: {Me.Read(u, 0, Gr.U(p)) == Some{x} : Mu()}) -> {Me.Read(w, 0, Gr.U(p)) == Some{x} : Mu()}:
  ((_, ro), (kp, _)) = k
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Some{x}, Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Qu.word(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, p, fine(li), ro, {==}, Is.small(N.Prog.two(g), p, K.le.trans(1n+p, 64n, 66n, hp, {==})), kp)), h)

def link.far(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), k: Wrote(g, 1n+i, cs, li, u, w), h: S.Link.is(u, N.Prog.two(g), Gr.U(q), x)) -> S.Link.is(w, N.Prog.two(g), Gr.U(q), x):
  ((_, ro), (kp, _)) = k
  +two = N.Prog.two(g)
  Equal.trans(Mu(), S.Link(w, two, Gr.U(q)), S.Link(u, two, Gr.U(q)), Some{x}, Equal.sym(Mu(), S.Link(u, two, Gr.U(q)), S.Link(w, two, Gr.U(q)), Qu.link(g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, q, fine(li), ro, {==}, hq, kp)), h)

def Five(+s: U32, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, S.Control.is(bs, 5, 0))

def five(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +s: U32, +k: Wrote(g, 1n+i, cs, li, u, w), h: Five(s, u)) -> Five(s, w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{word.far(g, i, cs, li, u, w, 5n, 0, {==}, k, b)}

def Why(+s: U32, +m: U32, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0)))))

def why(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +s: U32, +m: U32, +k: Wrote(g, 1n+i, cs, li, u, w), h: Why(s, m, N.Prog.two(g), u)) -> Why(s, m, N.Prog.two(g), w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{Tuple{a, b}}}}:
      Inr{Inr{Inr{(a, link.far(g, i, cs, li, u, w, 20n, 0, {==}, k, b))}}}

def now(+g: N.Prog, +i: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, 1n+i, cs, li, u, w), h: N.Question.now(u, N.Prog.two(g))) -> N.Question.now(w, N.Prog.two(g)):
  match h:
    case Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{c0, Tuple{c3, Tuple{la, Tuple{lp, lm}}}}, Tuple{q, Tuple{f, Tuple{y, pg}}}}}}}}}:
      (s, (x, (a, (p, (m, ((word.far(g, i, cs, li, u, w, 0n, s, {==}, k, c0), (word.far(g, i, cs, li, u, w, 3n, x, {==}, k, c3), (link.far(g, i, cs, li, u, w, U32.to_nat(G.At.asks()), a, {==}, k, la), (link.far(g, i, cs, li, u, w, U32.to_nat(G.At.short()), p, {==}, k, lp), link.far(g, i, cs, li, u, w, U32.to_nat(G.At.mode()), m, {==}, k, lm))))),
        (q, (five(g, i, cs, li, u, w, s, k, f), (why(g, i, cs, li, u, w, s, m, k, y), Xw.move(u, w, 2, p, m, j => b => word.far(g, i, cs, li, u, w, 34n, j, {==}, k, b), size.one(g, 1n+i, cs, li, u, w, k), pg))))))))))

def question(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, li, u, w), z: Zero(l, N.Prog.two(g), u, w), h: L.Either.lane(l, L.Question.open(u, N.Prog.two(g)), N.Question.now(u, N.Prog.two(g)))) -> L.Either.lane(l, L.Question.open(w, N.Prog.two(g)), N.Question.now(w, N.Prog.two(g))):
  match l k z h:
    case 0n +k Tuple{z, Tuple{_, +e}} h:
      open(g, cs, li, u, w, k, z, e, h)
    case 1n++i +k _ h:
      now(g, i, cs, li, u, w, k, h)

# The epoch of the lane
# ---------------------

def epoch(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, k: Wrote(g, l, cs, li, u, w), h: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e))) -> L.Either.lane(l, Unit, N.Lane.link(w, N.Prog.two(g), l, G.At.epoch(), e)):
  match l k h:
    case 0n _ _:
      Unit{}
    case 1n++i Tuple{Tuple{+hl, +ro}, Tuple{kp, _}} h:
      Wo.lane.view(1n+i, N.Prog.two(g), G.At.epoch(), e, u, w, Td.small(N.Prog.two(g), ro), {==}, Wo.read.if(Nat.is_eq(1n+i, 1n+i), g, 1n+i, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, 1n+i, G.At.epoch(), {==}, {==}, On.miss(li), fine(li), ro, hl, kp), h)

# The program
# -----------

def counted(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, li, u, w), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, z: Zero(l, N.Prog.two(g), u, w), h: N.Counted(u)) -> N.Counted(w):
  match l k z h:
    case 0n _ Tuple{_, Tuple{z, _}} _:
      z
    case 1n++i +k _ Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, c}}}}:
      (p, (n, (word.far(g, i, cs, li, u, w, 34n, p, {==}, k, a), (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, sz, b), c))))

def keep(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(g, l, cs, li, u, w)) -> Sa.Keeps(Zones(g, l, cs, li), u, w):
  (_, (a, _)) = k
  a

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, li, u, w), +z: Zero(l, N.Prog.two(g), u, w), h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> N.Loaded(N.Turn{g, q, s, r, e, wd}, w):
  match g k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +k Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      +g1 = {N.Prog{bs, n, y, top, two, ms} : N.Prog}
      +kp = {keep(g1, l, cs, li, u, w, k) : Sa.Keeps(Zones(g1, l, cs, li), u, w)}
      +e3 = V.program(g1, l, Nil{}, [Is.Li(li)], Nil{}, cs, u, w, kp)
      (a, (Ld.program(q, bs, n, y, top, two, ms, u, w, e3, c), (counted(l, g1, cs, li, u, w, k, Rr.size.keeps(Zones(g1, l, cs, li), u, w, 1, kp, {==}), z, d), (Ld.table(n, u, w, e3, t), o))))

# LEMMA
# -----

def zeroth(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +x: U32, k: Wrote(g, l, cs, li, u, w), h: S.Control.is(u, 0, x)) -> S.Control.is(w, 0, x):
  match l k:
    case 0n k:
      raw(g, cs, li, u, w, 0, x, Is.low.no(0n, N.Prog.two(g), 0n, 0, {==}, {==}), Is.one.low(0n, N.Prog.two(g), li, 0n, 0, {==}, {==}), k, h)
    case 1n++i k:
      word.far(g, i, cs, li, u, w, 0n, x, {==}, k, h)

# the mode
def moded(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +x: U32, k: Wrote(g, l, cs, li, u, w), h: S.Link.is(u, N.Prog.two(g), G.At.mode(), x)) -> S.Link.is(w, N.Prog.two(g), G.At.mode(), x):
  match l k:
    case 0n k:
      link(g, cs, li, u, w, G.At.mode(), x, {==}, Is.free(li, G.At.mode(), {==}, {==}), k, h)
    case 1n++i k:
      link.far(g, i, cs, li, u, w, U32.to_nat(G.At.mode()), x, {==}, k, h)

def fit(-p: Data, +g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +a: S.All, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, li, u, w), h: N.Asks.fit(p, N.Prog.two(g), a, u)) -> N.Asks.fit(p, N.Prog.two(g), a, w):
  match h:
    case Inl{Tuple{+x, Tuple{b, c}}}:
      Inl{(x, (zeroth(l, g, cs, li, u, w, x, k, b), c))}
    case Inr{Tuple{x, Tuple{+y, Tuple{d, e}}}}:
      Inr{(x, (y, (moded(l, g, cs, li, u, w, y, k, d), e)))}

def Rest(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(L.Either.lane(l, L.Question.open(bs, N.Prog.two(g)), N.Question.now(bs, N.Prog.two(g))), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), Gc.And(L.Either.lane(l, Unit, N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, wd}, bs))))

def rest(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +b: S.All, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(g, l, cs, li, u, w), +z: Zero(l, N.Prog.two(g), u, w), h: Rest(N.Turn{g, q, s, r, e, wd}, l, w0, b, u)) -> Rest(N.Turn{g, q, s, r, e, wd}, l, w0, b, w):
  match h:
    case Tuple{Tuple{a, f}, Tuple{q1, Tuple{c, d}}}:
      ((question(l, g, cs, li, u, w, k, z, a), fit(N.Stuck(g, s), g, l, cs, li, b, u, w, k, f)), (epoch(l, g, cs, li, u, w, e, k, q1), (c, loaded(g, q, s, r, e, wd, l, cs, li, u, w, k, z, d))))

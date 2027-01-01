# What is said beside the tasks when a lane gave its offer back
# =============================================================
#
# The rest of L.Open.far of ./lanes_lane.bend: what the host is asked, the epoch of the lane, and the program. From the zones of the pass and the save alone.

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
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_exact_word.bend as Xw
import ./lanes_lane.bend as L
import ./lanes_saved.bend as Sa
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest.bend as Re
import ./lanes_rest_quiet.bend as Qu
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told.bend as Td
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_still_loaded.bend as Ld
import ./lanes_run_sizes.bend as Ra

def Mu() -> Data:
  Maybe<&2, U32>

def Wrote(+l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))), Gc.And(Sa.Keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w), Qs.Thin(l, N.Prog.two(g), ks, u, w)))

def small(+two: Nat, +p: Nat, +h: Gc.Le(1n+p, 64n)) -> Gc.Le(1n+p, Sl.Slice.size(two)):
  K.le.trans(1n+p, 128n, Sl.Slice.size(two), K.le.trans(1n+p, 64n, 128n, h, {==}), K.le.trans(128n, Sl.Slice.links(two), Sl.Slice.size(two), K.le.add(128n, Nat.mul(32n, two)), K.le.right(128n, Sl.Slice.links(two))))

# a word of control, and a link of the first lane
def Raw(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(w, 0, j) == Me.Read(u, 0, j) : Mu()}

def Lin(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32) -> Data:
  {S.Link(w, two, i) == S.Link(u, two, i) : Mu()}

def Kept(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Raw(u, w, 0), Gc.And(Raw(u, w, 3), Raw(u, w, 34))), Gc.And(Lin(two, u, w, G.At.asks()), Gc.And(Lin(two, u, w, G.At.short()), Lin(two, u, w, G.At.mode()))))

def far.raw(+i: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +u: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, 64n), +ro: Re.Room(N.Prog.two(g)), kp: Sa.Keeps(Re.Zones(g, 1n+i, cs, rs, Qz.Links(), Nil{}), u, w)) -> Raw(u, w, Gr.U(p)):
  Equal.sym(Mu(), Me.Read(u, 0, Gr.U(p)), Me.Read(w, 0, Gr.U(p)), Qu.word(g, 1n+i, rs, Qz.Links(), Nil{}, cs, u, w, p, Qz.fine(), ro, {==}, small(N.Prog.two(g), p, hp), kp))

def far.lin(+i: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +hq: Gc.Le(1n+q, 128n), +ro: Re.Room(N.Prog.two(g)), kp: Sa.Keeps(Re.Zones(g, 1n+i, cs, rs, Qz.Links(), Nil{}), u, w)) -> Lin(N.Prog.two(g), u, w, Gr.U(q)):
  Equal.sym(Mu(), S.Link(u, N.Prog.two(g), Gr.U(q)), S.Link(w, N.Prog.two(g), Gr.U(q)), Qu.link(g, 1n+i, rs, Qz.Links(), Nil{}, cs, u, w, q, Qz.fine(), ro, {==}, hq, kp))

def kept(l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, h: Wrote(l, g, cs, rs, ks, u, w)) -> Kept(N.Prog.two(g), u, w):
  match l h:
    case 0n Tuple{Tuple{_, +ro}, Tuple{_, +t}}:
      +two = N.Prog.two(g)
      ((Qh.word(two, ks, u, w, 0, {==}, {==}, t), (Qh.word(two, ks, u, w, 3, {==}, {==}, t), Qh.word(two, ks, u, w, 34, {==}, {==}, t))),
        (Qh.link(two, ks, u, w, G.At.asks(), ro, {==}, {==}, t), (Qh.link(two, ks, u, w, G.At.short(), ro, {==}, {==}, t), Qh.link(two, ks, u, w, G.At.mode(), ro, {==}, {==}, t))))
    case 1n+(+i) Tuple{Tuple{_, +ro}, Tuple{+k, _}}:
      ((far.raw(i, g, cs, rs, u, w, 0n, {==}, ro, k), (far.raw(i, g, cs, rs, u, w, 3n, {==}, ro, k), far.raw(i, g, cs, rs, u, w, 34n, {==}, ro, k))),
        (far.lin(i, g, cs, rs, u, w, U32.to_nat(G.At.asks()), {==}, ro, k), (far.lin(i, g, cs, rs, u, w, U32.to_nat(G.At.short()), {==}, ro, k), far.lin(i, g, cs, rs, u, w, U32.to_nat(G.At.mode()), {==}, ro, k))))

def raw(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, e: Raw(u, w, j), h: S.Control.is(u, j, x)) -> S.Control.is(w, j, x):
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Some{x}, e, h)

def lin(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, e: Lin(two, u, w, i), h: S.Link.is(u, two, i, x)) -> S.Link.is(w, two, i, x):
  Equal.trans(Mu(), S.Link(w, two, i), S.Link(u, two, i), Some{x}, e, h)

# What the host is asked
# ----------------------

def Late(+m: U32, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0))

def Why(+s: U32, +m: U32, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Late(m, two, bs))))

def why(+s: U32, +m: U32, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, f: @_: Late(m, two, u) -> Late(m, two, w), h: Why(s, m, two, u)) -> Why(s, m, two, w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{a}}}
    case Inr{Inr{Inr{a}}}:
      Inr{Inr{Inr{f(a)}}}

def Many(l: Nat, +two: Nat, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      S.Link.is(u, two, G.At.mode(), G.Mode.many())
    case 1n+_:
      Unit

def early.at(+m: U32, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: {G.Mode.many() == m : U32}, h: Late(m, two, u)) -> Late(m, two, w):
  match h:
    case Tuple{Inl{a}, _}:
      Empty.absurd(Late(m, two, w), K.ft(Empty, (%Equal.sym(U32, G.Mode.many(), G.Mode.none(), Equal.trans(U32, G.Mode.many(), m, G.Mode.none(), e, a)) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; {==})))
    case Tuple{Inr{a}, _}:
      Empty.absurd(Late(m, two, w), K.ft(Empty, (%Equal.sym(U32, G.Mode.many(), G.Mode.new(), Equal.trans(U32, G.Mode.many(), m, G.Mode.new(), e, a)) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}; {==})))

def early(+m: U32, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +z: S.Link.is(u, two, G.At.mode(), G.Mode.many()), +lm: S.Link.is(u, two, G.At.mode(), m), h: Late(m, two, u)) -> Late(m, two, w):
  early.at(m, two, u, w, K.some.inj(U32, G.Mode.many(), m, Equal.trans(Mu(), Some{G.Mode.many()}, S.Link(u, two, G.At.mode()), Some{m}, Equal.sym(Mu(), S.Link(u, two, G.At.mode()), Some{G.Mode.many()}, z), lm)), h)

def open(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, k: Kept(two, u, w), +z: S.Link.is(u, two, G.At.mode(), G.Mode.many()), h: L.Question.open(u, two)) -> L.Question.open(w, two):
  match k h:
    case Tuple{Tuple{k0, Tuple{k3, +k4}}, Tuple{ka, Tuple{ks, +km}}} Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{c0, Tuple{c3, Tuple{la, Tuple{lp, +lm}}}}, Tuple{q, Tuple{y, pg}}}}}}}}:
      (s, (x, (a, (p, (m, ((raw(u, w, 0, s, k0, c0), (raw(u, w, 3, x, k3, c3), (lin(two, u, w, G.At.asks(), a, ka, la), (lin(two, u, w, G.At.short(), p, ks, lp), lin(two, u, w, G.At.mode(), m, km, lm))))),
        (q, (why(s, m, two, u, w, b => early(m, two, u, w, z, lm, b), y), Xw.first(u, w, p, m, i => b => raw(u, w, 34, i, k4, b), sz, pg)))))))))

def Five(+s: U32, +bs: Mm.Buffers) -> Data:
  Gc.Alt({s == 0 : U32}, S.Control.is(bs, 5, 0))

def five(+u: Mm.Buffers, +w: Mm.Buffers, +s: U32, e: Raw(u, w, 5), h: Five(s, u)) -> Five(s, w):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{raw(u, w, 5, 0, e, b)}

def late(+m: U32, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, e: Lin(two, u, w, 20), h: Late(m, two, u)) -> Late(m, two, w):
  match h:
    case Tuple{a, b}:
      (a, lin(two, u, w, 20, 0, e, b))

def now(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, k: Kept(two, u, w), e5: Raw(u, w, 5), +e20: Lin(two, u, w, 20), h: N.Question.now(u, two)) -> N.Question.now(w, two):
  match k h:
    case Tuple{Tuple{k0, Tuple{k3, +k4}}, Tuple{ka, Tuple{ks, km}}} Tuple{+s, Tuple{+x, Tuple{+a, Tuple{+p, Tuple{+m, Tuple{Tuple{c0, Tuple{c3, Tuple{la, Tuple{lp, lm}}}}, Tuple{q, Tuple{f, Tuple{y, pg}}}}}}}}}:
      (s, (x, (a, (p, (m, ((raw(u, w, 0, s, k0, c0), (raw(u, w, 3, x, k3, c3), (lin(two, u, w, G.At.asks(), a, ka, la), (lin(two, u, w, G.At.short(), p, ks, lp), lin(two, u, w, G.At.mode(), m, km, lm))))),
        (q, (five(u, w, s, e5, f), (why(s, m, two, u, w, b => late(m, two, u, w, e20, b), y), Xw.move(u, w, 2, p, m, i => b => raw(u, w, 34, i, k4, b), sz, pg))))))))))

def size.one(+l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(l, g, cs, rs, ks, u, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  (_, (+kp, _)) = k
  Rr.size.keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w, 1, kp, {==})

def question(l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(l, g, cs, rs, ks, u, w), z: Many(l, N.Prog.two(g), u), h: L.Either.lane(l, L.Question.open(u, N.Prog.two(g)), N.Question.now(u, N.Prog.two(g)))) -> L.Either.lane(l, L.Question.open(w, N.Prog.two(g)), N.Question.now(w, N.Prog.two(g))):
  match l k z h:
    case 0n +k z h:
      open(N.Prog.two(g), u, w, size.one(0n, g, cs, rs, ks, u, w, k), kept(0n, g, cs, rs, ks, u, w, k), z, h)
    case 1n+(+i) Tuple{Tuple{+hl, +ro}, Tuple{+kp, +t}} _ h:
      now(N.Prog.two(g), u, w, size.one(1n+i, g, cs, rs, ks, u, w, ((hl, ro), (kp, t))), kept(1n+i, g, cs, rs, ks, u, w, ((hl, ro), (kp, t))), far.raw(i, g, cs, rs, u, w, 5n, {==}, ro, kp), far.lin(i, g, cs, rs, u, w, 20n, {==}, ro, kp), h)

# The epoch of the lane, and the program
# --------------------------------------

def epoch(l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +e: U32, k: Wrote(l, g, cs, rs, ks, u, w), h: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e))) -> L.Either.lane(l, Unit, N.Lane.link(w, N.Prog.two(g), l, G.At.epoch(), e)):
  match l k h:
    case 0n _ _:
      Unit{}
    case 1n+(+i) Tuple{Tuple{+hl, +ro}, Tuple{kp, _}} h:
      Wo.lane.view(1n+i, N.Prog.two(g), G.At.epoch(), e, u, w, Td.small(N.Prog.two(g), ro), {==}, Wo.read.if(True{}, g, 1n+i, rs, Qz.Links(), Nil{}, cs, u, w, 1n+i, G.At.epoch(), K.eq.refl(1n+i), {==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))), Qz.fine(), ro, hl, kp), h)

def counted(+u: Mm.Buffers, +w: Mm.Buffers, e: Raw(u, w, 34), +sz: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: N.Counted(u)) -> N.Counted(w):
  match h:
    case Tuple{+p, Tuple{+n, Tuple{a, Tuple{b, c}}}}:
      (p, (n, (raw(u, w, 34, p, e, a), (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, sz, b), c))))

def pages(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, k: Kept(two, u, w)) -> Raw(u, w, 34):
  match k:
    case Tuple{Tuple{_, Tuple{_, p}}, _}:
      p

def keep(+l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, k: Wrote(l, g, cs, rs, ks, u, w)) -> Sa.Keeps(Re.Zones(g, l, cs, rs, Qz.Links(), Nil{}), u, w):
  match k:
    case Tuple{_, Tuple{a, _}}:
      a

def loaded(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(l, g, cs, rs, ks, u, w), h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> N.Loaded(N.Turn{g, q, s, r, e, wd}, w):
  match g k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +k Tuple{a, Tuple{c, Tuple{d, Tuple{t, o}}}}:
      +g1 = {N.Prog{bs, n, y, top, two, ms} : N.Prog}
      +kp = {keep(l, g1, cs, rs, ks, u, w, k) : Sa.Keeps(Re.Zones(g1, l, cs, rs, Qz.Links(), Nil{}), u, w)}
      +e3 = V.program(g1, l, rs, Qz.Links(), Nil{}, cs, u, w, kp)
      (a, (Ld.program(q, bs, n, y, top, two, ms, u, w, e3, c), (counted(u, w, pages(two, u, w, kept(l, g1, cs, rs, ks, u, w, k)), Rr.size.keeps(Re.Zones(g1, l, cs, rs, Qz.Links(), Nil{}), u, w, 1, kp, {==}), d), (Ld.table(n, u, w, e3, t), o))))

# The question fits the program: it goes, as there is work for an offer
# ---------------------------------------------------------------------

def goes(-p: Data, +u: Mm.Buffers, +w: Mm.Buffers, e: Raw(u, w, 0), h: N.Goes(p, u)) -> N.Goes(p, w):
  match h:
    case Tuple{+q, Tuple{c, a}}:
      (q, (raw(u, w, 0, q, e, c), a))

def zero(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, k: Kept(two, u, w)) -> Raw(u, w, 0):
  match k:
    case Tuple{Tuple{p, _}, _}:
      p

# one task and no more
def One(ts: List<&2, S.Task>) -> Bool:
  match ts:
    case Con{_, Nil{}}:
      True{}
    case _:
      False{}

def more.two(t: S.Task, xs: List<&2, S.Task>, +w: S.Task, +ys: List<&2, S.Task>) -> {One(Con{t, List.append(&2, S.Task, xs, Con{w, ys})}) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def two.not(-P: Type, +t: S.Task, +w: S.Task, +xs: List<&2, S.Task>, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +c: Ss.Call, h: {S.All{Con{t, List.append(&2, S.Task, xs, Con{w, ys})}, ss, ck} == N.Alone(c, None{}) : S.All}) -> P:
  K.ft(P, Equal.trans(Bool, True{}, One(Con{t, List.append(&2, S.Task, xs, Con{w, ys})}), False{}, Equal.sym(Bool, One(Con{t, List.append(&2, S.Task, xs, Con{w, ys})}), True{}, Equal.cong(S.All, Bool, a => One(N.All.tasks(a)), S.All{Con{t, List.append(&2, S.Task, xs, Con{w, ys})}, ss, ck}, N.Alone(c, None{}), h)), more.two(t, xs, w, ys)))

# LEMMA
# -----

def Rest(t: N.Turn, +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(L.Either.lane(l, L.Question.open(bs, N.Prog.two(g)), N.Question.now(bs, N.Prog.two(g))), N.Goes(N.Stuck(g, s), bs)), Gc.And(L.Either.lane(l, Unit, N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, wd}, bs))))

def rest(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +k: Wrote(l, g, cs, rs, ks, u, w), +z: Many(l, N.Prog.two(g), u), h: Rest(N.Turn{g, q, s, r, e, wd}, l, w0, u)) -> Rest(N.Turn{g, q, s, r, e, wd}, l, w0, w):
  match h:
    case Tuple{Tuple{a, f}, Tuple{b, Tuple{c, d}}}:
      ((question(l, g, cs, rs, ks, u, w, k, z, a), goes(N.Stuck(g, s), u, w, zero(N.Prog.two(g), u, w, kept(l, g, cs, rs, ks, u, w, k)), f)), (epoch(l, g, cs, rs, ks, u, w, e, k, b), (c, loaded(g, q, s, r, e, wd, l, cs, rs, ks, u, w, k, d))))

# fit of the state before
def fit(-p: Data, +two: Nat, +t: S.Task, +xs: List<&2, S.Task>, +w: S.Task, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, h: N.Asks.fit(p, two, S.All{Con{t, List.append(&2, S.Task, xs, Con{w, ys})}, ss, ck}, u)) -> N.Goes(p, u):
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{Tuple{+v, e}, _}}:
      two.not(N.Goes(p, u), t, w, xs, ys, ss, ck, Ss.Call.done{v}, e)

# The sizes, the program and the turns
# ------------------------------------

def count(l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, h: Wrote(l, g, cs, rs, ks, u, w)) -> Raw(u, w, 2):
  match l h:
    case 0n Tuple{Tuple{_, +ro}, Tuple{_, +t}}:
      Qh.word(N.Prog.two(g), ks, u, w, 2, {==}, {==}, t)
    case 1n+(+i) Tuple{Tuple{_, +ro}, Tuple{+k, _}}:
      far.raw(i, g, cs, rs, u, w, 2n, {==}, ro, k)

def sized(+l: Nat, +g: N.Prog, +cs: S.Cells, +rs: Re.Recs(), +ks: List<&2, U32>, +u: Mm.Buffers, +w: Mm.Buffers, +h: Wrote(l, g, cs, rs, ks, u, w)) -> Ra.Kept(True{}, u, w):
  +zs = Re.Zones(g, l, cs, rs, Qz.Links(), Nil{})
  +kp = {keep(l, g, cs, rs, ks, u, w, h) : Sa.Keeps(zs, u, w)}
  ((Rr.size.keeps(zs, u, w, 0, kp, {==}), (Rr.size.keeps(zs, u, w, 1, kp, {==}), (Rr.size.keeps(zs, u, w, 2, kp, {==}), Rr.size.keeps(zs, u, w, 3, kp, {==})))), (V.program(g, l, rs, Qz.Links(), Nil{}, cs, u, w, kp), count(l, g, cs, rs, ks, u, w, h)))

# What the state says before the task is known: the question and its fit
def Asked(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(L.Either.lane(l, L.Question.open(bs, N.Prog.two(g)), N.Question.now(bs, N.Prog.two(g))), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, bs)), Gc.And(L.Either.lane(l, Unit, N.Lane.link(bs, N.Prog.two(g), l, G.At.epoch(), e)), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(N.Turn{g, q, s, r, e, wd}, bs))))

def asked(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: List<&2, S.Task>, +w: S.Task, +ys: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, h: Asked(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Con{t, List.append(&2, S.Task, xs, Con{w, ys})}, ss, ck}, u)) -> Rest(N.Turn{g, q, s, r, e, wd}, l, w0, u):
  match h:
    case Tuple{Tuple{a, f}, b}:
      ((a, fit(N.Stuck(g, s), N.Prog.two(g), t, xs, w, ys, ss, ck, u, f)), b)

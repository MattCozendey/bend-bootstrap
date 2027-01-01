# The walk of the state goes by a schedule of the host
# ====================================================
#
# N.Since says of each answer on the way whose host it is (N.Served). So the way has the steps as of ./lanes_track.bend, and the host puts on it what a host puts for this lane (Hosted of ./lanes_says.bend). Turns.law and First.law ask for both.
#
#   answers    what the host puts for the lane is an answer as ./lanes_follow.bend has them
#   of.since   LEMMA: the steps of the walk, with Hosted
#   cut        LEMMA: behind a turn the rest of the way is a way as well
#   snoc       LEMMA: one turn more

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/u32.bend as Ue
import ../../../shared/proofs/word.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as Fo
import ./lanes_says.bend as Sy
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Most() -> U32:
  Gr.U(N.Pages.most())

# The answer
# ----------

def cap.of(+m: U32, +q: U32, +e: {m == 65536 : U32}, +l: S.Yes(U32.is_lt(q, 65536))) -> {U32.is_le(q, Md.Cap(m)) == True{} : Bool}:
  %Equal.sym(U32, m, 65536, e) : {U32.is_le(q, Md.Cap(_)) == True{} : Bool}
  Wo.u32.lt.le(q, 65536, l)

def cap(+q: U32, +l: S.Yes(U32.is_lt(q, 65536))) -> {U32.is_le(q, Md.Cap(Most())) == True{} : Bool}:
  cap.of(Most(), q, Ue.back(65536), l)

def count.same(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, o: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), h: Gc.Alt(S.Control.is(w, N.Served.count(b), q), N.Word.stays(v, w, N.Served.count(b)))) -> Gc.Alt(S.Control.is(w, Fo.Count(b), q), Fo.Word.same(v, w, Fo.Count(b))):
  match o:
    case Inl{+e}:
      %Equal.sym(U32, b, 1, e) : Gc.Alt(S.Control.is(w, Fo.Count(_), q), Fo.Word.same(v, w, Fo.Count(_)))
      (%e : Gc.Alt(S.Control.is(w, N.Served.count(_), q), N.Word.stays(v, w, N.Served.count(_))); h)
    case Inr{+e}:
      %Equal.sym(U32, b, 2, e) : Gc.Alt(S.Control.is(w, Fo.Count(_), q), Fo.Word.same(v, w, Fo.Count(_)))
      (%e : Gc.Alt(S.Control.is(w, N.Served.count(_), q), N.Word.stays(v, w, N.Served.count(_))); h)

def granted(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Served.pages(v, w)) -> Fo.Granted(Most(), v, w):
  match h:
    case Tuple{+b, Tuple{+y, Tuple{+p, Tuple{+q, Tuple{Tuple{+o, a}, Tuple{Tuple{c, Tuple{+ql, qe}}, Tuple{Tuple{d, Tuple{e, f}}, g}}}}}}}:
      (b, (y, (p, (q, ((o, a), ((c, (ql, qe)), ((d, (e, count.same(v, w, b, q, o, f))), (cap(q, ql), g))))))))

def memory.same(+v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +l: S.Yes(U32.is_lt(q, 65536)), h: Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(N.Word.stays(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(w, 34, q), N.Pages.asked(v, w))))) ->
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Fo.Word.same(v, w, 34), S.Control.is(w, 34, q))), Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(Fo.Wants(v), Fo.Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(Most())) == True{} : Bool}))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, b}}:
      Inr{(b, (a, cap(q, l)))}

def memory(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Served.memory(v, w)) -> Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(Fo.Pages(v, 1, p), Fo.Pages(w, 1, q)), Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(Fo.Word.same(v, w, 34), S.Control.is(w, 34, q))),
    Gc.And(Gc.Alt(S.Control.is(w, 34, q), Gc.And(Fo.Wants(v), Fo.Word.same(v, w, 34))), Gc.And({U32.is_le(p, q) == True{} : Bool}, {U32.is_le(q, Md.Cap(Most())) == True{} : Bool})))))):
  match h:
    case Tuple{+p, Tuple{+q, Tuple{Tuple{a, Tuple{+ql, qe}}, b}}}:
      (p, (q, ((a, (ql, qe)), memory.same(v, w, p, q, ql, b))))

def pages(+v: Mm.Buffers, +w: Mm.Buffers, h: Gc.Alt(S.Control.is(v, 0, 0), N.Served.pages(v, w))) -> Gc.Alt(S.Control.is(v, 0, 0), Fo.Granted(Most(), v, w)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{granted(v, w, a)}

def first(+v: Mm.Buffers, +w: Mm.Buffers, h: N.Served.first(v, w)) -> Fo.Answers(True{}, Most(), v, w):
  match h:
    case Tuple{a, Tuple{b, c}}:
      (pages(v, w, a), (b, memory(v, w, c)))

# LEMMA
def answers(l: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Served(l, v, w)) -> Fo.Answers(Sy.Is.first(l), Most(), v, w):
  match l h:
    case 0n Tuple{_, h}:
      first(v, w, h)
    case 1n+_ Tuple{_, h}:
      h

# The steps
# ---------

# what the first step a needs, when the way behind it has Hosted. waits, b: whether an answer waits before it and after it
def Next(a: Tr.Act, +waits: Bool, +b: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      Gc.And({b == False{} : Bool}, Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), Tr.Poor(l, two, d, v))))
    case Tr.Act.bulk{+d3, +w}:
      Gc.And({b == False{} : Bool}, Gc.And(Gc.And({d3 == d1 : S.Cpu}, {w == u : Mm.Buffers}), Fo.Stays(v, d, d1)))
    case Tr.Act.host{+w}:
      Gc.And(Gc.And({d == d1 : S.Cpu}, {w == u : Mm.Buffers}), Gc.And(N.Break.next(waits, v, u, b), N.Served(l, v, u)))

def con(a: Tr.Act, +as: Tr.Acts(), +waits: Bool, +b: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, n: Next(a, waits, b, l, two, d, v, d1, u), h: Sy.Hosted(as, b, l, two, d1, u)) -> Sy.Hosted(Con{a, as}, waits, l, two, d, v):
  match a n:
    case Tr.Act.turn{} Tuple{+e, Tuple{+gs, s}}:
      (d1, (u, (gs, (s, (%e : Sy.Hosted(as, _, l, two, d1, u); h)))))
    case Tr.Act.bulk{+d3, +w} Tuple{+e, Tuple{Tuple{+x, +y}, s}}:
      %Equal.sym(S.Cpu, d3, d1, x) : Gc.And(Fo.Stays(v, d, _), Sy.Hosted(as, False{}, l, two, _, w))
      %Equal.sym(Mm.Buffers, w, u, y) : Gc.And(Fo.Stays(v, d, d1), Sy.Hosted(as, False{}, l, two, d1, _))
      (s, (%e : Sy.Hosted(as, _, l, two, d1, u); h))
    case Tr.Act.host{+w} Tuple{Tuple{+x, +y}, Tuple{k, +s}}:
      %Equal.sym(Mm.Buffers, w, u, y) : Hp.Ex(Bool, b2 => Gc.And(Gc.And(N.Break.next(waits, v, _, b2), Gc.And(Fo.Answers(Sy.Is.first(l), Most(), v, _), N.Served.low(v, _))), Sy.Hosted(as, b2, l, two, d, _)))
      (b, ((k, (answers(l, v, u, s), K.p2.fst(N.Served.low(v, u), N.Served.of(l, v, u), s))), (%Equal.sym(S.Cpu, d, d1, x) : Sy.Hosted(as, b, l, two, _, u); h)))

def In(+as: Tr.Acts(), +a: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Tr.In(as, g, d, v, d2, w, hs), Sy.Hosted(as, a, l, N.Prog.two(g), d, v))

def On(+as: Tr.Acts(), +a: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Gc.And(Tr.On(as, g, d, v, d2, w, hs), Sy.Hosted(as, a, l, N.Prog.two(g), d, v))

def in.con(+a: Tr.Act, +wt: Bool, +b: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Tr.Step(a, N.Prog.two(g), d, v, d1, u, gs), o: Tr.Out(a, g, d1, u), e: {hs == Tr.Cat(gs, ks) : N.Halfs()}, n: Next(a, wt, b, l, N.Prog.two(g), d, v, d1, u),
  r: Hp.Ex(Tr.Acts(), as => In(as, b, l, g, d1, u, d2, w, ks))) -> Hp.Ex(Tr.Acts(), as => In(as, wt, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, k}}:
      (Con{a, as}, ((d1, (u, (gs, (ks, ((s, o), (e, h)))))), con(a, as, wt, b, l, N.Prog.two(g), d, v, d1, u, n, k)))

def on.con(+a: Tr.Act, +wt: Bool, +b: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Tr.Step(a, N.Prog.two(g), d, v, d1, u, Nil{}), k: Tr.Calm(a, g, d, v, d1, u), n: Next(a, wt, b, l, N.Prog.two(g), d, v, d1, u),
  r: Hp.Ex(Tr.Acts(), as => On(as, b, l, g, d1, u, d2, w, hs))) -> Hp.Ex(Tr.Acts(), as => On(as, wt, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, q}}:
      (Con{a, as}, (Inr{(d1, (u, ((s, k), h)))}, con(a, as, wt, b, l, N.Prog.two(g), d, v, d1, u, n, q)))

def on.of.in(+wt: Bool, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), r: Hp.Ex(Tr.Acts(), as => In(as, wt, l, g, d, v, d2, w, hs))) -> Hp.Ex(Tr.Acts(), as => On(as, wt, l, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, Tuple{h, k}}:
      (as, (Tr.in.on(as, g, d, v, d2, w, hs, h), k))

# The walk
# --------

def pc.one(+vs: Vs(), d: S.Cpu, +pc: U32, +a: S.Vars.has(vs, Ma.Pc(), pc), c: S.Vars.cpu(vs, d)) -> {pc == Fo.Cpu.pc(d) : U32}:
  match d c:
    case S.Cpu{+p, _, _, _, _} Tuple{+b, _}:
      Tr.at.one(pc, p, Me.At(U32, vs, Ma.Pc(), 0), a, b)

def stays(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +d: S.Cpu, +d1: S.Cpu, +a: S.Vars.cpu(vs, d), +b: S.Vars.cpu(ws, d1), h: N.Bulk.stays(vs, v, ws)) -> Fo.Stays(v, d, d1):
  match h:
    case Tuple{+pc, Tuple{+q, Tuple{+x, Tuple{+y, s}}}}:
      %pc.one(vs, d, pc, x, a) : Gc.Alt({Mk.At(v, _) == True{} : Bool}, Hp.Ex(U32, n => Gc.And(Gc.And(Gc.And({Me.Read(v, 3, _) == Some{189} : Maybe<&2, U32>}, {Me.Read(v, 3, U32.add(_, 1)) == Some{3} : Maybe<&2, U32>}), {Me.Read(v, 3, U32.add(_, 3)) == Some{n} : Maybe<&2, U32>}), {Fo.Cpu.pc(d1) == U32.add(_, n) : U32})))
      %pc.one(ws, d1, q, y, b) : Gc.Alt({Mk.At(v, pc) == True{} : Bool}, Hp.Ex(U32, n => Gc.And(Gc.And(Gc.And({Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, {Me.Read(v, 3, U32.add(pc, 1)) == Some{3} : Maybe<&2, U32>}), {Me.Read(v, 3, U32.add(pc, 3)) == Some{n} : Maybe<&2, U32>}), {_ == U32.add(pc, n) : U32})))
      s

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, d), h: N.Within.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Tr.Acts(), as => In(as, a, l, g, d, v, d2, w, hs)):
  match j h:
    case 0n Tuple{e, Tuple{e2, Tuple{c, _}}}:
      (Nil{}, (Tr.zero(g, vs, d, v, d2, w, hs, Tr.from.cpu(N.Prog.two(g), vs, d, f), e, e2, c), Unit{}))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{Tuple{+y, +r}, Tuple{po, Tuple{+d1, Tuple{+c, o}}}}, Tuple{+e, rest}}}}}}:
      in.con(Tr.Act.turn{}, a, False{}, l, g, d, v, d1, u, N.Turn.half(ws, u), gs, d2, w, hs, (vs, (ws, (f, ((y, r), (c, {==}))))), o, e, ({==}, (N.Turn.half(ws, u), ((vs, (ws, (f, ((y, r), (c, {==}))))), Tr.poor.of(l, N.Prog.two(g), vs, v, ws, u, d, f, (y, r), po)))), within(k, False{}, la, l, g, ws, d1, u, d2, w, gs, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => In(as, a, l, g, d, v, d2, w, hs)), ws, u, Tr.bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        in.con(Tr.Act.bulk{d1, u}, a, False{}, l, g, d, v, d1, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, {==}, ({==}, (({==}, {==}), stays(vs, v, ws, d, d1, Tr.from.cpu(N.Prog.two(g), vs, d, f), c, sy))), within(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, n}, rest}}}}}:
      in.con(Tr.Act.host{u}, a, a2, l, g, d, v, d, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, {==}, (({==}, {==}), n), within(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

def since.go(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: Tr.From(N.Prog.two(g), vs, d), h: N.Since.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Tr.Acts(), as => On(as, a, l, g, d, v, d2, w, hs)):
  match j h:
    case 0n h:
      on.of.in(a, l, g, d, v, d2, w, hs, within(0n, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inl{h}:
      on.of.in(a, l, g, d, v, d2, w, hs, within(1n+k, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{+y, +r}, Tuple{+e, +q}}, rest}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => On(as, a, l, g, d, v, d2, w, hs)), ws, u, Tr.turn.full(N.Prog.two(g), vs, v, ws, u, d, f, r), +d1 => +c =>
        on.con(Tr.Act.turn{}, a, False{}, l, g, d, v, d1, u, d2, w, hs, (vs, (ws, (f, ((y, r), (c, Equal.sym(N.Halfs(), N.Turn.half(ws, u), Nil{}, e)))))), Tr.calm.of(l, g, vs, v, ws, u, d, d1, c, f, (y, r), q), ({==}, (N.Turn.half(ws, u), ((vs, (ws, (f, ((y, r), (c, {==}))))), Tr.poor.of(l, N.Prog.two(g), vs, v, ws, u, d, f, (y, r), Tr.poor.free(l, g, ws, u, q))))), since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest)))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, +sy}, rest}}}}}}:
      Tr.there(Hp.Ex(Tr.Acts(), as => On(as, a, l, g, d, v, d2, w, hs)), ws, u, Tr.bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        on.con(Tr.Act.bulk{d1, u}, a, False{}, l, g, d, v, d1, u, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, ({==}, (({==}, {==}), stays(vs, v, ws, d, d1, Tr.from.cpu(N.Prog.two(g), vs, d, f), c, sy))), since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, Tr.from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, n}, rest}}}}}}:
      on.con(Tr.Act.host{u}, a, a2, l, g, d, v, d, u, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, (({==}, {==}), n), since.go(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

# LEMMA
def of.since(+j: Nat, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +la: Bool, +hs: N.Halfs(), h: N.Since(j, l, g, d, v, d2, w, la, hs)) -> Hp.Ex(Tr.Acts(), as => On(as, False{}, l, g, d, v, d2, w, hs)):
  since.go(j, False{}, la, l, g, S.Cpu.vars(d, Gr.U(N.Prog.two(g))), d, v, d2, w, hs, Tr.from.start(N.Prog.two(g), d), h)

# A cut
# -----

def T() -> Tr.Act:
  Tr.Act.turn{}

def at.one(+r: Tr.Acts(), +wt: Bool, +l: Nat, +two: Nat, +d: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), o: Tr.One(d, u, gs, d2, u2, gs2), h: Sy.Hosted(r, wt, l, two, d, u)) -> Sy.Hosted(r, wt, l, two, d2, u2):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Sy.Hosted(r, wt, l, two, _, u2)
      %b : Sy.Hosted(r, wt, l, two, d, _)
      h

def at.end(+r: Tr.Acts(), +l: Nat, +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +a: {zb == d1 : S.Cpu}, +b: {ub == u : Mm.Buffers}, h: Sy.Hosted(r, False{}, l, two, d1, u)) -> Sy.Hosted(r, False{}, l, two, zb, ub):
  %Equal.sym(S.Cpu, zb, d1, a) : Sy.Hosted(r, False{}, l, two, _, ub)
  %Equal.sym(Mm.Buffers, ub, u, b) : Sy.Hosted(r, False{}, l, two, d1, _)
  h

# bulk and host: the step says d1 and u
def step.bulk(+d3: S.Cpu, +y: Mm.Buffers, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +r: Tr.Acts(), +l: Nat, s: Tr.Step(Tr.Act.bulk{d3, y}, two, z, v, d1, u, gs), h: Sy.Hosted(r, False{}, l, two, d3, y)) -> Sy.Hosted(r, False{}, l, two, d1, u):
  match s:
    case Tuple{Tuple{+a, Tuple{+b, _}}, _}:
      at.end(r, l, two, d3, y, d1, u, a, b, h)

def step.host(+y: Mm.Buffers, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +r: Tr.Acts(), +wt: Bool, +l: Nat, s: Tr.Step(Tr.Act.host{y}, two, z, v, d1, u, gs), h: Sy.Hosted(r, wt, l, two, z, y)) -> Sy.Hosted(r, wt, l, two, d1, u):
  match s:
    case Tuple{Tuple{+a, Tuple{+b, _}}, _}:
      %Equal.sym(S.Cpu, d1, z, a) : Sy.Hosted(r, wt, l, two, _, u)
      %Equal.sym(Mm.Buffers, u, y, b) : Sy.Hosted(r, wt, l, two, z, _)
      h

# LEMMA. zb, ub: where the lane is behind the steps bs, the last one a turn
def cut(bs: Tr.Acts(), +r: Tr.Acts(), +wt: Bool, +l: Nat, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zb: S.Cpu, +ub: Mm.Buffers, +hb: N.Halfs(), +lt: {Tr.Ends.turn(bs) == True{} : Bool}, tr: Tr.Track(bs, two, z, v, zb, ub, hb), h: Sy.Hosted(Tr.Join(bs, r), wt, l, two, z, v)) -> Sy.Hosted(r, False{}, l, two, zb, ub):
  match bs lt tr h:
    case Nil{} lt _ _:
      K.ff(Sy.Hosted(r, False{}, l, two, zb, ub), lt)
    case Con{Tr.Act.turn{}, Nil{}} _ Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, Tuple{+a, Tuple{+b, _}}}}}}}} Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{Tuple{+s2, _}, h}}}}:
      at.end(r, l, two, d1, u, zb, ub, a, b, at.one(r, False{}, l, two, d2, u2, gs2, d1, u, gs, Tr.step.one(T(), two, z, v, d2, u2, gs2, d1, u, gs, s2, s), h))
    case Con{Tr.Act.turn{}, Con{+c, +q}} lt Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+d2, Tuple{+u2, Tuple{+gs2, Tuple{Tuple{+s2, _}, h}}}}:
      cut(Con{c, q}, r, False{}, l, two, d1, u, zb, ub, ks, lt, t, at.one(Tr.Join(Con{c, q}, r), False{}, l, two, d2, u2, gs2, d1, u, gs, Tr.step.one(T(), two, z, v, d2, u2, gs2, d1, u, gs, s2, s), h))
    case Con{Tr.Act.bulk{+d3, +y}, +q} lt Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{_, h}:
      cut(q, r, False{}, l, two, d1, u, zb, ub, ks, lt, t, step.bulk(d3, y, two, z, v, d1, u, gs, Tr.Join(q, r), l, s, h))
    case Con{Tr.Act.host{+y}, +q} lt Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+b, Tuple{_, h}}:
      cut(q, r, b, l, two, d1, u, zb, ub, ks, lt, t, step.host(y, two, z, v, d1, u, gs, Tr.Join(q, r), b, l, s, h))

# LEMMA. One turn more, from zh and vh
def snoc(as: Tr.Acts(), +wt: Bool, +l: Nat, +two: Nat, +z: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +hh: N.Halfs(), +z2: S.Cpu, +u2: Mm.Buffers, +gs2: N.Halfs(), tr: Tr.Track(as, two, z, v, zh, vh, hh), +st: Tr.Step(T(), two, zh, vh, z2, u2, gs2), +ps: Tr.Poor(l, two, zh, vh), h: Sy.Hosted(as, wt, l, two, z, v)) -> Sy.Hosted(Tr.Join(as, [T()]), wt, l, two, z, v):
  match as tr h:
    case Nil{} Tuple{+a, Tuple{+b, _}} _:
      (z2, (u2, (gs2, (((%a : Tr.Step(T(), two, _, v, z2, u2, gs2); (%b : Tr.Step(T(), two, zh, _, z2, u2, gs2); st)), (%a : Tr.Poor(l, two, _, v); (%b : Tr.Poor(l, two, zh, _); ps))), Unit{}))))
    case Con{Tr.Act.turn{}, +q} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{+s, Tuple{_, t}}}}}} Tuple{+d3, Tuple{+u3, Tuple{+gs3, Tuple{Tuple{+s3, po}, h}}}}:
      (d1, (u, (gs, ((s, po), snoc(q, False{}, l, two, d1, u, zh, vh, ks, z2, u2, gs2, t, st, ps, at.one(q, False{}, l, two, d3, u3, gs3, d1, u, gs, Tr.step.one(T(), two, z, v, d3, u3, gs3, d1, u, gs, s3, s), h))))))
    case Con{Tr.Act.bulk{+d3, +y}, +q} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{Tuple{+a, Tuple{+b, _}}, _}, Tuple{_, t}}}}}} Tuple{k, h}:
      (k, snoc(q, False{}, l, two, d3, y, zh, vh, ks, z2, u2, gs2, (%a : Tr.Track(q, two, _, y, zh, vh, ks); (%b : Tr.Track(q, two, d1, _, zh, vh, ks); t)), st, ps, h))
    case Con{Tr.Act.host{+y}, +q} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{Tuple{+a, Tuple{+b, _}}, _}, Tuple{_, t}}}}}} Tuple{+b2, Tuple{k, h}}:
      (b2, (k, snoc(q, b2, l, two, z, y, zh, vh, ks, z2, u2, gs2, (%a : Tr.Track(q, two, _, y, zh, vh, ks); (%b : Tr.Track(q, two, d1, _, zh, vh, ks); t)), st, ps, h)))

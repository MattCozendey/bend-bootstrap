# The state of all lanes when the first lane saved its words at the first call
# ============================================================================
#
# The first lane came to the first call of a turn in the module of many lanes, and saved its words (./lanes_call_goes.bend). All other lanes rest, and the boards are those of the last dispatch (./lanes_call_kept.bend). LEMMA open: that is the state that a lane finds when it opens its dispatch (Open.far of ./lanes_lane.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_calm.bend as Cm
import ./lanes_sees.bend as Se
import ./lanes_lane.bend as L
import ./lanes_used.bend as Us
import ./lanes_boots_act.bend as A
import ./lanes_boots.bend as B
import ./lanes_solo_call.bend as Ca
import ./lanes_call_quiet.bend as Cq
import ./lanes_sole.bend as Ow
import ./lanes_sole_start.bend as Oo

def Program(+c: Ss.Call) -> List<&2, S.Task>:
  [S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}]

# the modes that a dispatch may end with
def no.many(+md: U32, h: B.Calm.mode(md)) -> {U32.is_eq(md, G.Mode.many()) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, md, G.Mode.none(), e) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, md, G.Mode.new(), e) : {U32.is_eq(_, G.Mode.many()) == False{} : Bool}
      {==}

def no.asked(+md: U32, h: B.Calm.mode(md)) -> {U32.is_eq(md, G.Mode.asked()) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, md, G.Mode.none(), e) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, md, G.Mode.new(), e) : {U32.is_eq(_, G.Mode.asked()) == False{} : Bool}
      {==}

def done(c: Ss.Call, +md: U32, h: B.Calm.mode(md)) -> N.Done.mode(Program(c), md):
  match c:
    case Ss.Call.done{_}:
      h
    case Ss.Call.block{_, _, _, _}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

def rested(+y: Rt.Layout, x: S.Space, +c: U32, h: N.Rested(y, None{}, 0n, 0, x)) -> N.Rested(y, None{}, 0n, c, x):
  match x h:
    case S.Space{_, _, _, _, _, _} h:
      h

# The other lanes
# ---------------

def rests.to(+t: N.Turn, +g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +e: U32, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, h: A.Rests(v, N.Prog.two(g), e)) -> N.Lane.has(t, g, e, 1n, Program(c), Nil{}, B.One(m, x), bs, v, 0, 0, 0, l):
  match h:
    case Tuple{+f, Tuple{+a, Tuple{+b, +d}}}:
      (f, (Inl{a}, (Inr{Inl{b}}, Inr{(d, ({==}, Inl{K.le.of_zero(l)}))})))

def lanes(k: Nat, +t: N.Turn, +g: N.Prog, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +e: U32, +bs: Mm.Buffers, h: A.Quiet(k, N.Prog.nums(g), N.Prog.two(g), e, bs)) -> N.Lanes.now(k, t, g, e, 1n, Program(c), Nil{}, B.One(m, x), bs, 0, 0, 0):
  match k h:
    case 0n _:
      Unit{}
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inl{Tuple{+a, +d}}}}, rest}:
      ((v, (w, Inl{(a, (d, ({==}, Inl{K.le.of_zero(l)})))})), lanes(l, t, g, c, m, x, e, bs, rest))
    case 1n++l Tuple{Tuple{+v, Tuple{+w, Inr{Tuple{+z, has}}}}, rest}:
      ((v, (w, Inr{(z, rests.to(t, g, c, m, x, e, l, bs, v, has))})), lanes(l, t, g, c, m, x, e, bs, rest))

# The boards
# ----------

def pieces(b: Bool, +two: Nat, +us: Mm.Buffers, +e: U32, +w0: Nat, +x: S.Space, +m: Ca.Words(), h: N.Firsts(us, two, Me.Bit(b), e, w0, 0, 0, 0, 0)) -> N.Read.pieces(us, two, N.Other(Me.Bit(Bool.not(b))), 0, 0, 0, B.One(m, x)):
  match b h:
    case True{} Tuple{_, Tuple{_, +p}}:
      Inr{(p, (x, {==}))}
    case False{} Tuple{_, Tuple{_, +p}}:
      Inr{(p, (x, {==}))}

def Heard(+g: N.Prog, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +us: Mm.Buffers) -> Data:
  Gc.And(N.Firsts(us, N.Prog.two(g), Me.Bit(b), e, w0, 0, 0, 0, 0), Gc.And(N.Boards.quiet(w0, us, N.Prog.two(g), Me.Bit(b), e), N.Banks.now(us, N.Prog.two(g), Me.Bit(Bool.not(b)), 0n, w)))

# The question
# ------------

# the words of the first lane that say that no question is open
def Calm(+two: Nat, +us: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(us, 0, 0), Gc.And(Hp.Ex(U32, x => S.Control.is(us, 3, x)), Gc.And(S.Link.is(us, two, G.At.asks(), 0), Hp.Ex(U32, p => Gc.And(S.Link.is(us, two, G.At.short(), p), Gc.And({U32.is_eq(p, 2) == False{} : Bool}, Gc.Alt({U32.is_eq(p, 1) == False{} : Bool}, N.Pages.exact(us))))))))

def asks(+two: Nat, +us: Mm.Buffers, h: Calm(two, us)) -> S.Link.is(us, two, G.At.asks(), 0):
  match h:
    case Tuple{_, Tuple{_, Tuple{+a, _}}}:
      a

def pages(+us: Mm.Buffers, +p: U32, +md: U32, +cm: B.Calm.mode(md), h: Gc.Alt({U32.is_eq(p, 1) == False{} : Bool}, N.Pages.exact(us))) -> N.Question.pages.first(us, p, md):
  match h:
    case Inl{a}:
      Inl{(a, (no.asked(md, cm), no.many(md, cm)))}
    case Inr{e}:
      Inr{e}

def question(+two: Nat, +us: Mm.Buffers, +md: U32, +cm: B.Calm.mode(md), +lm: S.Link.is(us, two, G.At.mode(), md), h: Calm(two, us)) -> L.Question.open(us, two):
  match h:
    case Tuple{+st, Tuple{Tuple{+x, +w3}, Tuple{+l0, Tuple{+p, Tuple{+ls, Tuple{+np, x1}}}}}}:
      (0, (x, (0, (p, (md, ((st, (w3, (l0, (ls, lm)))), ((np, Inl{({==}, ({==}, no.asked(md, cm)))}), (Inl{{==}}, pages(us, p, md, cm, x1)))))))))

# The state
# ---------

def Task(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers) -> Data:
  N.Task.goes.far(i, g, e, Nil{}, B.One(m, x), us, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}})

# no lane owes a word
def calm(k: Nat, +n: Lr.Nums, +two: Nat, +e: U32, +bs: Mm.Buffers, +ec: Oo.No(Ow.Owes(bs, two, e, 0n)), h: A.Quiet(k, n, two, e, bs)) -> Oo.Calm(1n+k, bs, two, e):
  match k h:
    case 0n _:
      (ec, Unit{})
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, _}, Inl{Tuple{Tuple{+x, Tuple{+a, +b}}, _}}}}, r}:
      (Oo.older(bs, 1n+l, two, v, e, x, w, a, b), calm(l, n, two, e, bs, ec, r))
    case 1n++l Tuple{Tuple{+v, Tuple{Tuple{+w, _}, Inr{Tuple{_, Tuple{_, Tuple{+a, _}}}}}}, r}:
      (Oo.free(bs, 1n+l, two, v, e, w, a), calm(l, n, two, e, bs, ec, r))

def others(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +fine: S.Cells.fine(N.Prog.layout(g), B.One(m, x)), +real: Gc.And(N.Cells.real(N.Prog.layout(g), us, B.One(m, x)), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), us, B.One(m, x))), +order: N.Spaces.order([S.Lane{0n, x}], N.Prog.layout(g)),
  +task: Task(i, g, e, c, m, x, us), +echo: S.Link.is(us, N.Prog.two(g), G.At.echo(), 0), +qu: A.Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, us)) -> N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 1n, N.Alone(c, None{}), Program(c), B.One(m, x), us, 0, 0, 0):
  (((fine, real), ((order, ({==}, Unit{})), ({==}, (Unit{}, ({==}, ({==}, {==})))))), ((Inl{task}, Unit{}), ((Oo.sole(us, N.Prog.two(g), e, calm(63n, N.Prog.nums(g), N.Prog.two(g), e, us, Oo.first(us, N.Prog.two(g), e, echo), qu)), Unit{}), (((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{}))), (Inl{echo}, lanes(63n, N.Turn{g, q, s, r, e, w}, g, c, m, x, e, us, qu))))))

def memory(g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +md: U32, +cl: U32, +nm: {U32.is_eq(md, G.Mode.many()) == False{} : Bool}, +lg: S.Link.is(us, N.Prog.two(g), G.At.ground(), 0), +lh: S.Link.is(us, N.Prog.two(g), G.At.hole(), 0), +ll: S.Link.is(us, N.Prog.two(g), G.At.last(), 0), +lc: S.Link.is(us, N.Prog.two(g), G.At.class(), cl),
  +rest: N.Rested(N.Prog.layout(g), None{}, 0n, 0, x), +pages: N.Spaces.pages([S.Lane{0n, x}], N.Prog.layout(g)), +limits: N.Root.limits([S.Lane{0n, x}], N.Prog.layout(g), q, None{}), sp: N.Spare.kept(N.Prog.layout(g), m, md)) -> N.Memory.now(g, q, B.One(m, x), us, md, None{}):
  match g sp:
    case N.Prog{_, _, +y, _, _, _} spare:
      ((0n, (lg, ((nm, ({==}, {==})), ((0n, (lh, Inl{{==}})), (ll, (Inr{(cl, (lc, rested(y, x, cl, rest)))}, (Unit{}, spare))))))), (pages, limits))

def body(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +md: U32, +cl: U32, +fine: S.Cells.fine(N.Prog.layout(g), B.One(m, x)), +real: Gc.And(N.Cells.real(N.Prog.layout(g), us, B.One(m, x)), Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), us, B.One(m, x))),
  +order: N.Spaces.order([S.Lane{0n, x}], N.Prog.layout(g)), +pages: N.Spaces.pages([S.Lane{0n, x}], N.Prog.layout(g)), +limits: N.Root.limits([S.Lane{0n, x}], N.Prog.layout(g), q, None{}), +rest: N.Rested(N.Prog.layout(g), None{}, 0n, 0, x), +task: Task(i, g, e, c, m, x, us), +qu: A.Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, us),
  +l20: S.Link.is(us, N.Prog.two(g), 20, 0), +l21: S.Link.is(us, N.Prog.two(g), 21, 0), +l44: S.Link.is(us, N.Prog.two(g), 44, 0), +l45: S.Link.is(us, N.Prog.two(g), 45, 0), +echo: S.Link.is(us, N.Prog.two(g), G.At.echo(), 0), +lm: S.Link.is(us, N.Prog.two(g), G.At.mode(), md), +cm: B.Calm.mode(md), +le: S.Link.is(us, N.Prog.two(g), G.At.epoch(), e), +el: S.Yes(U32.is_lt(e, N.Epoch.end())),
  +lc: S.Link.is(us, N.Prog.two(g), G.At.class(), cl), +c4: S.Yes(U32.is_lt(cl, 4)), +lg: S.Link.is(us, N.Prog.two(g), G.At.ground(), 0), +lh: S.Link.is(us, N.Prog.two(g), G.At.hole(), 0), +ll: S.Link.is(us, N.Prog.two(g), G.At.last(), 0), +lu: S.Link.is(us, N.Prog.two(g), G.At.used(), 0), +lw: Gc.And(S.Link.is(us, N.Prog.two(g), G.At.away.now(), 0), N.Less.now(us, N.Prog.two(g))), +la: S.Link.is(us, N.Prog.two(g), G.At.asks(), 0), spare: N.Spare.kept(N.Prog.layout(g), m, md)) -> L.Body.far(i, N.Turn{g, q, s, r, e, w}, 0n, N.Alone(c, None{}), B.One(m, x), us, md, 0, 0, 0):
  (+la0, +ls) = lw
  +nm = no.many(md, cm)
  (others(i, g, q, s, r, e, w, c, m, x, us, fine, real, order, task, echo, qu), (((Unit{}, Unit{}), Unit{}), ((Inr{((Unit{}, {==}), (Unit{}, Cm.start(63n, N.Turn{g, q, s, r, e, w}, g, e, 1n, Program(c), Nil{}, m, Nil{}, [S.Lane{0n, x}], us, 0, 0, 0, Inr{(Unit{}, {==})}, lanes(63n, N.Turn{g, q, s, r, e, w}, g, c, m, x, e, us, qu))))}, (done(c, md, cm), (Inr{(lg, ((l20, l21), (l44, l45)))}, Inl{no.asked(md, cm)}))),
    (memory(g, q, c, m, x, us, md, cl, nm, lg, lh, ll, lc, rest, pages, limits, spare),
      (((le, ((0, (la, {==})), ((cl, (lc, c4)), (ls, Us.used.none(N.Prog.two(g), us, md, lm, lu, la0))))), (Inl{{==}}, Inl{echo})), (lm, (Inr{(nm, ({==}, (x, {==})))}, el)))))))

def front(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +md: U32, +hn: L.Heard.now(0n, us, N.Prog.two(g), w, B.One(m, x), md, 0, 0, 0), +sm: Sw.Small(N.Prog.two(g)), h: Heard(g, b, e, w, w0, us)) ->
  Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, w0, Program(c), us), Gc.And(N.Deal.now(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 1n, w0, Program(c), B.One(m, x), us), Gc.And(L.Heard.now(0n, us, N.Prog.two(g), w, B.One(m, x), md, 0, 0, 0), N.Read.pieces(us, N.Prog.two(g), N.Other(Me.Bit(Bool.not(b))), 0, 0, 0, B.One(m, x))))), N.Banks.now(us, N.Prog.two(g), Me.Bit(Bool.not(b)), 0n, w)):
  match h:
    case Tuple{+f, Tuple{+bq, +bk}}:
      ((Cq.read(g, q, s, b, e, w, w0, Program(c), us, sm, bq, f), (Cq.deal(g, q, s, b, e, w, w0, Program(c), B.One(m, x), us, sm, bq), (hn, pieces(b, N.Prog.two(g), us, e, w0, x, m, f)))), bk)

def tail(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +md: U32,
  a: Gc.And(N.Read.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, Program(c), us), Gc.And(N.Deal.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, Program(c), B.One(m, x), us), Gc.And(L.Heard.now(0n, us, two, w, B.One(m, x), md, 0, 0, 0), N.Read.pieces(us, two, N.Other(r), 0, 0, 0, B.One(m, x))))), d: N.Banks.now(us, two, r, 0n, w)) ->
  Gc.And(Gc.And(N.Read.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, N.All.tasks(N.Alone(c, None{})), us), Gc.And(N.Deal.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, N.All.tasks(N.Alone(c, None{})), B.One(m, x), us), Gc.And(L.Heard.now(0n, us, two, w, B.One(m, x), md, 0, 0, 0), N.Read.pieces(us, two, N.Other(r), 0, 0, 0, B.One(m, x))))),
          Gc.And(N.Said.first(0n, N.Firsts(us, two, r, e, w, md, 0, 0, 0)), N.Banks.now(us, two, r, 0n, w))):
  (a, (Inl{{==}}, d))

def on.of(+j: Nat, +la: Bool, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +md: U32,
  +bd: L.Body.far(Some{N.Far.on{False{}, j, la}}, N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 0n, N.Alone(c, None{}), B.One(m, x), us, md, 0, 0, 0),
  h: Gc.And(Gc.And(N.Read.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, Program(c), us), Gc.And(N.Deal.now(N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 1n, w0, Program(c), B.One(m, x), us), Gc.And(L.Heard.now(0n, us, two, w, B.One(m, x), md, 0, 0, 0), N.Read.pieces(us, two, N.Other(r), 0, 0, 0, B.One(m, x))))), N.Banks.now(us, two, r, 0n, w))) ->
  L.Open.on.far(Some{N.Far.on{False{}, j, la}}, N.Turn{N.Prog{ps, n, y, top, two, ms}, q, s, r, e, w}, 0n, w0, N.Alone(c, None{}), us):
  match h:
    case Tuple{+a, +d}:
      (B.One(m, x), (md, (0, (0, (0, (bd, tail(ps, n, y, top, two, ms, q, s, r, e, w, w0, c, m, x, us, md, a, d)))))))

def status(+two: Nat, +us: Mm.Buffers, h: Calm(two, us)) -> S.Control.is(us, 0, 0):
  match h:
    case Tuple{+st, _}:
      st

def joined(+j: Nat, +la: Bool, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +c: Ss.Call, +us: Mm.Buffers, +md: U32, +cm: B.Calm.mode(md), +lm: S.Link.is(us, N.Prog.two(g), G.At.mode(), md), +on: L.Open.on.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, q, s, r, e, w}, 0n, w0, N.Alone(c, None{}), us), +cal: Calm(N.Prog.two(g), us), +w64: Gc.Le(w0, N.Lanes.most()), +ld: N.Loaded(N.Turn{g, q, s, r, e, w}, us)) ->
  L.Open.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, q, s, r, e, w}, 0n, w0, N.Alone(c, None{}), us):
  ((Inl{on}, (question(N.Prog.two(g), us, md, cm, lm, cal), Inl{(0, (status(N.Prog.two(g), us, cal), Inl{{==}}))})), (Unit{}, (w64, ld)))

def spare.of(+y: Rt.Layout, +two: Nat, +m: Ca.Words(), +x: S.Space, +v: Mm.Buffers, +md: U32, +z: S.Link.is(v, two, G.At.mode(), md), h: B.Spare.at(y, two, m, x, v)) -> N.Spare.kept(y, m, md):
  (+o, (+a, (k, _))) = h
  %K.some.inj(U32, o, md, (%a : {_ == Some{md} : Maybe<&2, U32>}; z)) : N.Spare.kept(y, m, _)
  k

# LEMMA
def open(+j: Nat, +la: Bool, g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: Bool, +e: U32, +w: Nat, +w0: Nat, +c: Ss.Call, +m: Ca.Words(), +x: S.Space, +us: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), sp: Ca.Space(g, q, m, x, us), +pl: Ca.Places(g, m, x, us), +task: Task(Some{N.Far.on{False{}, j, la}}, g, e, c, m, x, us), +qu: A.Quiet(63n, N.Prog.nums(g), N.Prog.two(g), e, us), rq: B.Root.quiet(N.Prog.two(g), e, us),
  h: Heard(g, b, e, w, w0, us), +cal: Calm(N.Prog.two(g), us), +w64: Gc.Le(w0, N.Lanes.most()), +hw: Gc.Le(1n, w), +ld: N.Loaded(N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, us)) -> L.Open.far(Some{N.Far.on{False{}, j, la}}, N.Turn{g, q, s, Me.Bit(Bool.not(b)), e, w}, 0n, w0, N.Alone(c, None{}), us):
  match g sp rq h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{+fine, Tuple{Tuple{+order, Tuple{+watch, +spare}}, Tuple{+pages, Tuple{+limits, +rest}}}} Tuple{Tuple{+l17, Tuple{+l20, Tuple{+l21, Tuple{+l44, +l45}}}}, Tuple{Tuple{Tuple{+lp, +echo}, Tuple{Tuple{+md, Tuple{+lm, +cm}}, Tuple{+le, +el}}}, Tuple{Tuple{+cl, Tuple{+lc, +c4}}, Tuple{+lg, Tuple{+lh, Tuple{+ll, Tuple{+lu, Tuple{+lw, +ls}}}}}}}} Tuple{+f, Tuple{+bq, +bk}}:
      +r = Me.Bit(Bool.not(b))
      +g1 = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
      joined(j, la, g1, q, s, r, e, w, w0, c, us, md, cm, lm, on.of(j, la, ps, n, y, top, two, ms, q, s, r, e, w, w0, c, m, x, us, md, body(Some{N.Far.on{False{}, j, la}}, g1, q, s, r, e, w, c, m, x, us, md, cl, fine, pl, order, pages, limits, rest, task, qu, l20, l21, l44, l45, echo, lm, cm, le, el, lc, c4, lg, lh, ll, lu, (lw, ls), asks(two, us, cal), spare.of(y, two, m, x, us, md, lm, spare)),
        front(g1, q, s, b, e, w, w0, c, m, x, us, md, Us.heard.none(0n, two, w, us, md, B.One(m, x), 0, 0, 0, no.many(md, cm), hw, lu, lw, (x, {==})), sm, (f, (bq, bk)))), cal, w64, ld)

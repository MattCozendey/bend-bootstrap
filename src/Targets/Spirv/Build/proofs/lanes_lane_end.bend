# The end of a lane: the statements
# =================================
#
# Rests of lanes_lane.bend asks that the last code of the shader leaves the state. Each law of a kind of turn needs that, so it is one law here. Group.end of ../../Machine/group.bend is two things:
#   Save.code   what the lane has in its variables goes to its slice, and when its work failed it says so first
#   the rest    what the lane says to the others and to the host: its board, its bank, how many collections it did, and of the first lane the words that all others read (Owner.end)
# Open is the state between the two: that of the tasks after 1 + l lanes, and that of the boards, the banks and the words of the first lane after l lanes. So an owner of a kind says only what is in the slice. He
# shows Saved, and End.law gives Rests.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_lane.bend as L

# The first half of Group.end, in its order. Skip and the seven words come after the board there, which reads none of these words
def Fail.code() -> Sh.Code:
  G.When(Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0))), G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End())))))))

def Words.code() -> Sh.Code:
  G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End()))))))

def Save.code() -> Sh.Code:
  G.Seq(G.Wrong(), G.Seq(Fail.code(), G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), Words.code()))))

# The state between
# -----------------

# As N.Question.now. The end of the first lane may ask for more memory, when it is short and nothing else was asked for, and it writes the word 5
def Question.open(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, s => Hp.Ex(U32, x => Hp.Ex(U32, a => Hp.Ex(U32, p => Hp.Ex(U32, m => Gc.And(Gc.And(S.Control.is(bs, 0, s), Gc.And(S.Control.is(bs, 3, x), Gc.And(S.Link.is(bs, two, G.At.asks(), a), Gc.And(S.Link.is(bs, two, G.At.short(), p), S.Link.is(bs, two, G.At.mode(), m))))),
    Gc.And(Gc.And({U32.is_eq(p, 2) == False{} : Bool}, Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})),
      Gc.And({s == 4 : U32}, Gc.Alt(Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, {m == G.Mode.asked() : U32})), Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))))),
      Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt({s == 5 : U32}, Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0))))))))))))

# for the first lane f, for another one g
def Either.lane(l: Nat, f: Data, g: Data) -> Data:
  match l:
    case 0n:
      f
    case 1n+_:
      g

# as N.Body
def Body(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, N.All.tasks(a), cs, bs, p, k, c), Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, N.All.tasks(a)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c)),
        Gc.And(Gc.And(N.Mode.now(bs, N.Prog.two(g), r, e, N.All.tasks(a), l, m), N.Done.mode(N.All.tasks(a), m)), Gc.And(N.Memory.now(g, q, cs, bs, m, N.All.check(a)),
          Gc.And(Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), N.Root.idle(g, N.All.tasks(a), cs, bs)), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), Gc.And(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c), S.Yes(U32.is_lt(e, 4294967294)))))))))

# as N.Mid.on
def Open.on(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Body(N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs)),
          Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w)))))))))

# as N.Root.new, for the first lane that did not write its board yet
def Root.new(+g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at(g, q, c, N.All.check(a), v))), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == N.Alone(c, None{}) : S.All}, Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(N.Root.back(g, q, U32.inc(e), c, bs), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()))))))

# as N.Mid.off
def Open.off(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs)),
          Gc.And(Either.lane(l, Root.new(g, q, e, a, bs), Gc.And(N.Root.new(g, q, r, e, a, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)))),
            Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), 4294967294))))))))))))

# as N.Mid.stop
def Open.stop(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == N.Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at(g, q, c, ck, v)))))),
        Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, 1n+l, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), Gc.And(N.Boards.quiet(l, bs, N.Prog.two(g), r, e),
          Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop()), S.Yes(U32.is_lt(e, 4294967294))),
            Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, G.Mode.stop(), 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)), Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, G.Mode.stop(), 0, 0, 0)), N.Banks.now(bs, N.Prog.two(g), r, l, w))))))))

# THE STATE WHEN THE LANE l HAS SAVED ITS WORDS, and has told nobody yet
def Open(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.Alt(Open.on(t, l, w0, a, bs), Gc.Alt(Open.off(t, l, w0, a, bs), Open.stop(t, l, w0, a, bs))), Either.lane(l, Question.open(bs, N.Turn.two(t)), N.Question.now(bs, N.Turn.two(t))))

# as L.After
def After.open(moved: Bool, +h: L.Here, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, Nat, i => N.Means(L.Here.t(h), b) & Gc.And(Open(L.Here.t(h), L.Here.l(h), L.Here.w0(h), b, u), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), u),
    Gc.And(Bo.Sizes(L.Here.bs(h), u), Gc.And(We.Since(L.Here.t(h), L.Here.most(h), b, i, u), L.Went.now(moved, L.Here.t(h), L.Here.l(h), L.Here.a(h), L.Here.j(h), L.Here.bs(h), b, i, u)))))>>

# WHAT AN OWNER SHOWS OF x: the lane has its constant variables, and when it saves its words here, the state is Open
def Saved(moved: Bool, +h: L.Here, +x: Me.St) -> Type:
  Gc.And(L.Known(h, x), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), x)) & Sigma<&2, &1, Me.St, y => {L.Does(Save.code(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & After.open(moved, h, C.St.bs(y))>

# LAW, open. The end of a lane gives the state
def End.law() -> Type:
  @+moved: Bool -> @+h: L.Here -> @+x: Me.St -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> Saved(moved, h, x) -> L.Rests(moved, h, x)

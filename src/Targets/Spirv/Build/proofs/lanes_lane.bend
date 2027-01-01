# A lane that has its turn, pass by pass: the statements
# ======================================================
#
# Lane.law of lanes_main.bend, from laws that each say what one kind of pass does (lanes_lane_proof.bend). handover/lane-law-join.txt says who owns which.
#
# THE STATE IN THE MIDDLE OF A TURN is not written down a second time. The word 2 of control may end the loop after any turn, so after each turn the last code of the shader has to
# leave the state after 1 + l lanes: this is Rests. A law of one kind of turn shows a little less, Saved: the state when the lane has saved its words. End.law gives Rests from it, and it is used once, for the end.
# What the lane only has in its variables, and does not save, is in Knows.
#
# A lane reads the board (Start.law), decides (Decide.law), and does its turns (Turn.law), one law for each kind. A step may be more than one pass: to park a place takes many.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_watches.bend as Wt
import ./lanes_main.bend as M
import ./lanes_boots.bend as Bo
import ./lanes_went.bend as We
import ./lanes_most_turns.bend as Tn
import ./lanes_halt_text.bend as Ht
import ./lanes_pieces.bend as P

# Runs
# ----

# Which lane, in which dispatch, and where it began: a is what the lanes did, the first lane was j turns behind the start of its call, or before it, and bs are the buffers. most: no call takes more turns
type Here is Data:
  Here{t: N.Turn, d: M.Disp, l: Nat, w0: Nat, most: Nat, a: S.All, j: N.Far, bs: Mm.Buffers}

def Here.t(h: Here) -> N.Turn:
  match h:
    case Here{x, _, _, _, _, _, _, _}:
      x

def Here.d(h: Here) -> M.Disp:
  match h:
    case Here{_, x, _, _, _, _, _, _}:
      x

def Here.l(h: Here) -> Nat:
  match h:
    case Here{_, _, x, _, _, _, _, _}:
      x

def Here.w0(h: Here) -> Nat:
  match h:
    case Here{_, _, _, x, _, _, _, _}:
      x

def Here.most(h: Here) -> Nat:
  match h:
    case Here{_, _, _, _, x, _, _, _}:
      x

# this number is the one of ./lanes_most_turns.bend, for some t that no size of a buffer exceeds
def Bounds(+h: Here) -> Data:
  Hp.Ex(Nat, t => Gc.And(Tn.Big(t), {Here.most(h) == Tn.Most(t) : Nat}))

def Here.a(h: Here) -> S.All:
  match h:
    case Here{_, _, _, _, _, x, _, _}:
      x

def Here.j(h: Here) -> N.Far:
  match h:
    case Here{_, _, _, _, _, _, x, _}:
      x

def Here.bs(h: Here) -> Mm.Buffers:
  match h:
    case Here{_, _, _, _, _, _, _, x}:
      x

def Here.n(h: Here) -> U32:
  Gr.U(Here.l(h))

def Here.two(h: Here) -> Nat:
  M.Turn.two(Here.t(h))

# the buffers at the start of the lane, as the state has them
def Here.now(+h: Here) -> Mm.Buffers:
  N.Now(Here.l(h), Here.two(h), Here.bs(h))

def Run(c: Sh.Code, +n: U32, +x: Me.St) -> Maybe<&2, Me.St>:
  Me.Code.run(c, n, 0, 0, C.St.vs(x), C.St.bs(x))

# as the lane runs it, on its slice
def Does(c: Sh.Code, +n: U32, +x: Me.St) -> Maybe<&2, Me.St>:
  Run(G.Group.slice(c), n, x)

# the variables and the memory have already what c gives them
def Stays(c: Sh.Code, +n: U32, +x: Me.St) -> Data:
  {Does(c, n, x) == Some{x} : Maybe<&2, Me.St>}

# the same for code that the shader does not run on its slice
def Holds(c: Sh.Code, +n: U32, +x: Me.St) -> Data:
  {Run(c, n, x) == Some{x} : Maybe<&2, Me.St>}

def Var(+x: Me.St, +i: U32, +a: U32) -> Data:
  S.Vars.has(C.St.vs(x), i, a)

def Same.var(+x: Me.St, +y: Me.St, +i: U32) -> Data:
  Hp.Ex(U32, a => Gc.And(Var(x, i, a), Var(y, i, a)))

# the loop goes on at x, and its pass gives y
def Pass(+n: U32, +x: Me.St, +y: Me.St) -> Data:
  Gc.And(Hp.Ex(U32, a => Gc.And({Me.Exp.eval(Pa.Test(), n, C.St.vs(x), C.St.bs(x)) == Some{a} : Maybe<&2, U32>}, {U32.is_ne(a, 0) == True{} : Bool})), {Run(Pa.Pass(), n, x) == Some{y} : Maybe<&2, Me.St>})

# j passes from x to y
def Passes(j: Nat, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  match j:
    case 0n:
      {x == y : Me.St}
    case 1n+i:
      Hp.Ex(Me.St, z => Gc.And(Pass(n, x, z), Passes(i, n, z, y)))

# the lane is on a walk of several passes: to its parked place (10) or back from it (11), or over the frames that are there, to find its entries (12). Such a pass is no turn
def Walks(+x: Me.St) -> Data:
  Gc.Alt(Var(x, G.Stage(), 10), Gc.Alt(Var(x, G.Stage(), 11), Var(x, G.Stage(), 12)))

# j passes from x to y, and none of them is a turn
def Between(j: Nat, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  match j:
    case 0n:
      {x == y : Me.St}
    case 1n+i:
      Hp.Ex(Me.St, z => Gc.And(Gc.And(Walks(x), Pass(n, x, z)), Between(i, n, z, y)))

# j passes from x to y, where only the first one may be a turn
def Turns(j: Nat, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  match j:
    case 0n:
      {x == y : Me.St}
    case 1n+i:
      Hp.Ex(Me.St, z => Gc.And(Pass(n, x, z), Between(i, n, z, y)))

# the loop has ended
def Stopped(+n: U32, +x: Me.St) -> Data:
  {Me.Exp.eval(Pa.Test(), n, C.St.vs(x), C.St.bs(x)) == Some{0} : Maybe<&2, U32>}

# the last code of the shader
def End() -> Sh.Code:
  G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))

# The state
# ---------

# THE STATE AFTER THE LANE, in the buffers u: what the lanes do now, how far the first one is, and what this one did. No buffer gets longer or shorter
def After(+h: Here, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(Here.t(h), b) & Gc.And(N.Within.far(Some{i}, Here.t(h), 1n+Here.l(h), Here.w0(h), b, u), Gc.And(M.Fits(Here.d(h), Here.two(h), M.Turn.w(Here.t(h)), u),
    Gc.And(Bo.Sizes(Here.bs(h), u), Gc.And(We.Near(Here.most(h), i), We.Went(Here.t(h), Here.l(h), We.Seen(Here.two(h), Here.a(h), Here.now(h)), We.Left(Here.most(h), Here.j(h)), Here.now(h), We.Seen(Here.two(h), b, u), We.Left(Here.most(h), i), u)))))>>

# WHEN THE LANE ENDS HERE, this is the state after it
def Rests(+h: Here, +x: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => {Run(End(), Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & After(h, C.St.bs(y))>

# the variables that no code changes after the first one, as Group.wide and Group.start of ../../Machine/group.bend set them
def Fixed.code() -> Sh.Code:
  Ma.Let(G.Me(), Sh.Exp.lane{}, Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)},
    Ma.Let(G.Rel(), Ma.Add(G.K(128), Ma.Shl(G.V(Ma.Two()), 5)), Ma.Let(G.On(), G.K(1), Ma.End()))))))

# those that are words of the slice too. A lane other than the first one reads the words of the first lane in the bank of this dispatch
def Words.code(l: Nat) -> Sh.Code:
  match l:
    case 0n:
      Ma.Let(G.Bank(), G.M(G.K(G.At.parity())), Ma.Let(G.Mode(), G.M(G.K(G.At.mode())), Ma.Let(G.Aside(), G.M(G.K(G.At.park())), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), G.M(G.K(G.At.class()))), Ma.End()))))
    case 1n+_:
      Ma.Let(G.Mode(), G.K(G.Mode.none()), Ma.Let(G.Aside(), G.K(0), Ma.Let(G.Piece(), Ma.Shift(Sh.Bin.shr{}, G.K(G.Helper.pages()), Ma.Shr(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), 24)), Ma.End())))

# where the cells of a lane other than the first one start: Group.decide sets it
def Lo.code(l: Nat) -> Sh.Code:
  match l:
    case 0n:
      Ma.End()
    case 1n+_:
      Ma.Let(G.Lo(), Ma.Shl(Ma.Add(Ma.And(G.First(Ma.Add(G.K(G.At.pieces()), G.V(G.Bank()))), G.K(65535)), Ma.Mul(Ma.Sub(G.V(G.Me()), G.K(1)), G.V(G.Piece()))), 16), Ma.End())

def Turn.r(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, r, _, _}:
      r

def Turn.e(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, _, e, _}:
      e

def Known(+h: Here, +x: Me.St) -> Data:
  Gc.And(Holds(Fixed.code(), Here.n(h), x), Gc.And(Stays(Words.code(Here.l(h)), Here.n(h), x), Gc.And(Var(x, G.Bank(), N.Other(Turn.r(Here.t(h)))),
    Gc.And(Var(x, G.Vars(), Gr.U(M.Turn.w(Here.t(h)))), {List.length(&2, U32, C.St.vs(x)) == List.length(&2, U32, M.Vars(Here.d(h))) : Nat}))))

# only in the mode many a stop is wanted that need not come at once, and need not be the last one
def Wishing(+x: Me.St) -> Data:
  Gc.Alt(Var(x, G.Mode(), G.Mode.many()), Gc.Alt(Var(x, G.Wish(), 0), Gc.And(Var(x, G.Wish(), 2), Var(x, G.Mode(), G.Mode.none()))))

# the first lane offers calls only with pieces, wants a stop and pushes frames in time only with a checkpoint, and knows whether there are arrays. A lane that works for an offer has none
def Wants(l: Nat, +two: Nat, +x: Me.St) -> Data:
  match l:
    case 0n:
      Gc.And(Gc.Alt(Var(x, G.Allowed(), 0), Var(x, G.Mode(), G.Mode.many())), Gc.And(Gc.Alt(Gc.And(Var(x, G.Wish(), 0), Var(x, G.Early.var(), 0)), Hp.Ex(U32, a => Gc.And(S.Link.is(C.St.bs(x), two, G.At.ground(), a), {U32.is_eq(a, 0) == False{} : Bool}))),
        Gc.And(Gc.Alt({Me.Read(C.St.bs(x), 2, 0) == Some{0} : Maybe<&2, U32>}, Hp.Ex(U32, f => Gc.And(Var(x, G.Flat(), f), {U32.is_eq(f, 0) == False{} : Bool}))), Wishing(x))))
    case 1n+_:
      Gc.And(Var(x, G.Wish(), 0), Var(x, G.Flat(), 0))

# The frame that the lane watches, and its phase, are those of the last entry. They were so at y, some passes ago, when the entries changed the last time or the turns began: a collection at work moves the words that the
# lane watches, and Top looks at them again when it is done
def Watches(+n: U32, +x: Me.St) -> Data:
  Hp.Ex(Nat, j => Hp.Ex(Me.St, y => Gc.And(Passes(j, n, y, x), Gc.And(Stays(G.Top(), n, y), Gc.And(Same.var(y, x, G.Ent()), Gc.And(Same.var(y, x, G.Fc()), Gc.And(Same.var(y, x, G.Watch()), Same.var(y, x, G.Phase()))))))))

# Late.var is 2 when the lane has to learn its entries yet: Learn of ../../Machine/group.bend begins with none, so a lane that has some would lose them. Only a program that has not offered yet has to, and it had no entry since the dispatch began
def Learns(+x: Me.St) -> Data:
  Gc.Alt(Var(x, G.Late.var(), 0), Gc.Alt(Var(x, G.Late.var(), 1), Gc.And(Gc.And(Var(x, G.Late.var(), 2), Var(x, G.Aged(), 0)), Gc.And(Var(x, G.Mode(), G.Mode.new()), Gc.And(Var(x, G.Ent(), 0), Var(x, G.Join(), 0))))))

# The phase of the last entry is the word that the slice has now, or 0. Top of ../../Machine/group.bend sets it, and who writes that word calls Top in the same turn
def Phase.code() -> Sh.Code:
  Ma.Let(G.Phase(), Ma.Or0(Ma.And(Ma.Ne(G.V(G.Ent()), G.K(0)), Ma.Eq(G.V(G.Ent()), G.V(G.Fc()))), G.M(G.Last(1))), Ma.End())

# The variable Watch is the word that the list of the watched frames has now for the last one, or 4294967295 when there is none. Top sets it
def Watch.code() -> Sh.Code:
  Ma.Let(G.Watch(), G.Pick(G.V(G.Ent()), Sh.Exp.at{1, G.Root(Ma.Sub(G.V(G.Ent()), G.K(1)))}, G.None32()), Ma.End())

# for the first lane f, for another one g
def Either.lane(l: Nat, f: Data, g: Data) -> Data:
  match l:
    case 0n:
      f
    case 1n+_:
      g

# a stop begins an epoch, and after it there is one more: the first lane may begin one. M.Few of ./lanes_main.bend, by the epoch of the turn
def Stops(l: Nat, +e: U32) -> Data:
  Either.lane(l, S.Yes(U32.is_lt(U32.inc(e), 4294967294)), Unit)

# the first lane at work has nothing left to say, as its start has written it
def Alone(l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Either.lane(l, S.Link.is(bs, two, G.At.echo(), 0), Unit)

def Asked(m: Maybe<&2, Me.St>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      Maybe.default(&2, U32, Me.At(U32, C.St.vs(x), G.T(), 0), 0)

# the value of e, on the slice; 0 when it has none
def Ask(e: Sh.Exp, +n: U32, +x: Me.St) -> U32:
  Asked(Does(Ma.Let(G.T(), e, Ma.End()), n, x))

def Is(e: Sh.Exp, +n: U32, +x: Me.St) -> Bool:
  U32.is_ne(Ask(e, n, x), 0)

# The program of a lane that works asks nothing, and no error is behind it: each of these writes the word 0 of the slice and ends the run (Ma.Stop). Before the lane has turns again the host has put 0 there, and a helper has put it there
# itself (Wrong of ../../Machine/group.bend)
def Sound(+n: U32, +x: Me.St) -> Data:
  {Is(Sh.Exp.at{0, G.K(0)}, n, x) == False{} : Bool}

# What a lane has in its variables between two turns, and does not save. It still knows the epoch of this dispatch: who begins another one takes no more turn
def Knows(+h: Here, +x: Me.St) -> Data:
  Gc.And(Known(h, x), Gc.And(Stays(Lo.code(Here.l(h)), Here.n(h), x), Gc.And(Wants(Here.l(h), Here.two(h), x), Gc.And(Var(x, G.Fail(), 0), Gc.And(Var(x, G.Goes(), 0), Gc.And(Var(x, G.Again(), 0), Gc.And(Learns(x),
    Gc.And(N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), G.At.epoch(), Turn.e(Here.t(h))), Gc.And(Stays(Phase.code(), Here.n(h), x), Gc.And(Stops(Here.l(h), Turn.e(Here.t(h))), Gc.And(Sound(Here.n(h), x), Alone(Here.l(h), Here.two(h), C.St.bs(x)))))))))))))

# What the lane saves
# -------------------

# Group.end is two things: Save.code, by which what the lane has in its variables goes to its slice, and before that it says that its work failed; and then what the lane says to the others and to the host: its board, its
# bank, how many collections it did, and of the first lane the words that all others read (Owner.end). Open is the state between the two: that of the tasks after 1 + l lanes, and that of the boards, the banks and the words
# of the first lane after l lanes. So a law of one kind of turn speaks only of the slice.

# The first half of Group.end, in its order. Skip and the seven words come after the board there, which reads none of these words
def Fail.code() -> Sh.Code:
  G.When(Ma.And(G.V(G.Fail()), Ma.Ne(G.Lent(), G.K(0))), G.Seq(G.Drops(G.K(0)), Ma.Let(G.Ent(), G.K(0), Ma.Let(G.Fc(), G.K(0), Ma.Let(G.Ripe(), G.K(0), Ma.Let(G.Join(), G.K(0), G.Say(G.K(3), Ma.End())))))))

def Kept.code() -> Sh.Code:
  G.Hold(G.K(45), G.V(G.Ripe()), G.Hold(G.K(20), G.V(G.Ent()), G.Hold(G.K(21), G.V(G.Join()), G.Hold(G.K(22), G.V(G.Spec()), G.Hold(G.K(44), G.V(G.Fc()), G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End()))))))

def Save.code() -> Sh.Code:
  G.Seq(G.Wrong(), G.Seq(Fail.code(), G.Seq(Ma.Machine.save(), G.Seq(G.Skip(), Kept.code()))))

# The state between
# -----------------

# As N.Question.now. The end of the first lane may ask for more memory, when it is short and nothing else was asked for, and it writes the word 5
def Question.open(+bs: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(U32, s => Hp.Ex(U32, x => Hp.Ex(U32, a => Hp.Ex(U32, p => Hp.Ex(U32, m => Gc.And(Gc.And(S.Control.is(bs, 0, s), Gc.And(S.Control.is(bs, 3, x), Gc.And(S.Link.is(bs, two, G.At.asks(), a), Gc.And(S.Link.is(bs, two, G.At.short(), p), S.Link.is(bs, two, G.At.mode(), m))))),
    Gc.And(Gc.And({U32.is_eq(p, 2) == False{} : Bool}, Gc.Alt(Gc.And({U32.is_eq(s, 4) == False{} : Bool}, Gc.And({a == 0 : U32}, {U32.is_eq(m, G.Mode.asked()) == False{} : Bool})),
      Gc.And({s == 4 : U32}, Gc.Alt(Gc.And({x == 1 : U32}, Gc.And({a == 0 : U32}, {m == G.Mode.asked() : U32})), Gc.And(Gc.And({x == a : U32}, Gc.Alt({a == 1 : U32}, {a == 2 : U32})), {U32.is_eq(m, G.Mode.asked()) == False{} : Bool}))))),
      Gc.And(Gc.Alt({s == 0 : U32}, Gc.Alt({s == 4 : U32}, Gc.Alt(Gc.Alt({s == 5 : U32}, {s == 6 : U32}), Gc.And(Gc.Alt({m == G.Mode.none() : U32}, {m == G.Mode.new() : U32}), S.Link.is(bs, two, 20, 0))))), N.Question.pages.first(bs, p, m)))))))))

# what is known of the pages of the others in the turn of the lane l. The first lane has heard it in this dispatch (Ht.Hears), and counts with it when it stops all. The others need not know
def Heard.now(+l: Nat, +bs: Mm.Buffers, +two: Nat, +w: Nat, +cs: S.Cells, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Either.lane(l, Ht.Hears(bs, two, m, cs, p, k, c), Unit), N.Away.now(bs, two, w, P.Lanes.less(N.Cells.lanes(cs), l)))

# as N.Body
def Body.far(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, 1n+l, a, N.All.tasks(a), cs, bs, p, k, c), Gc.And(Gc.And(Gc.And(N.Boards.now(l, bs, N.Prog.two(g), r, e, N.All.tasks(a)), N.Lines(l, 0n, bs, N.Prog.two(g), r, e)), N.Boards.pages(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e, cs, p, k, c)),
        Gc.And(Gc.And(N.Mode.now(bs, N.Prog.two(g), r, e, N.All.tasks(a), l, m), Gc.And(N.Done.mode(N.All.tasks(a), m), Gc.And(N.New.now(bs, N.Prog.two(g), m), N.Asked.now(bs, N.Prog.two(g), m)))), Gc.And(N.Memory.now(g, q, cs, bs, m, N.All.check(a)),
          Gc.And(Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Root.idle(g, N.All.tasks(a), cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))), Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), m), Gc.And(N.Pieces.are(bs, N.Prog.two(g), m, p, k, c, cs), S.Yes(U32.is_lt(e, N.Epoch.top(m, N.All.check(a)))))))))))

def Body(t: N.Turn, +l: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32) -> Data:
  Body.far(None{}, t, l, a, cs, bs, m, p, k, c)

# as N.Mid.on
def Open.on.far(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Body.far(i, N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), Gc.And(Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))),
          Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w)))))))))

def Open.on(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Open.on.far(None{}, t, l, w0, a, bs)

# as N.Root.new, for the first lane that did not write its board yet
def Root.new.far(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(i, g, q, c, N.All.check(a), v))), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == N.Alone(c, None{}) : S.All}, Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(N.Root.back.far(i, g, q, U32.inc(e), c, bs), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()))))))

def Root.new(+g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +bs: Mm.Buffers) -> Data:
  Root.new.far(None{}, g, q, e, a, bs)

# as N.Root.stood, for the first lane that did not write its board yet
def Root.stood.far(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, b => Gc.And(N.Others.stood(N.Prog.layout(g), b, cs), Gc.Alt(Hp.Ex(Ss.Call, c => Gc.And({N.All.halt(a) == N.Alone(c, N.All.check(a)) : S.All}, Gc.And(Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.first.far(i, g, q, c, N.All.check(a), b, cs, v))), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop())))),
    Hp.Ex(Ss.Call, c => Gc.And({S.All.back(a) == N.Alone(c, None{}) : S.All}, Gc.And({N.All.check(a) == Some{c} : Maybe<&2, Ss.Call>}, Gc.And(N.Root.aside.far(i, g, q, U32.inc(e), c, b, bs), S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.off()))))))))

# as N.Mid.off
def Open.off.far(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(S.Cells, cs => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), N.Old.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs))),
          Gc.And(Either.lane(l, Root.stood.far(i, g, q, e, a, cs, bs), Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)))),
            Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end()))))))))))))

def Open.off(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Open.off.far(None{}, t, l, w0, a, bs)

# as N.Mid.stop
def Open.stop.far(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({a == N.Alone(c, ck) : S.All}, Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, 0n, N.Prog.two(g), v), N.Halts.at.far(i, g, q, c, ck, v)))))),
        Gc.And(N.Lanes.now(Nat.sub(N.Lanes.most(), 1n), N.Turn{g, q, s, r, e, w}, g, e, 1n+l, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, bs, 0, 0, 0), Gc.And(N.Boards.quiet(l, bs, N.Prog.two(g), r, e),
          Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), e), N.Root.now(bs, N.Prog.two(g))), Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.mode(), G.Mode.stop()), S.Yes(U32.is_lt(e, N.Epoch.end()))),
            Gc.And(Gc.And(N.Firsts(bs, N.Prog.two(g), N.Other(r), e, w0, G.Mode.stop(), 0, 0, 0), N.Boards.quiet(w0, bs, N.Prog.two(g), N.Other(r), e)), Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, G.Mode.stop(), 0, 0, 0)), N.Banks.now(bs, N.Prog.two(g), r, l, w))))))))

def Open.stop(t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Open.stop.far(None{}, t, l, w0, a, bs)

# THE STATE WHEN THE LANE l HAS SAVED ITS WORDS, and has told nobody yet. A lane from 1 on has the epoch that it read, also when the first lane began a new one: so its board says this epoch
def Open.far(+i: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Alt(Open.on.far(i, t, l, w0, a, bs), Gc.Alt(Open.off.far(i, t, l, w0, a, bs), Open.stop.far(i, t, l, w0, a, bs))), Gc.And(Either.lane(l, Question.open(bs, N.Turn.two(t)), N.Question.now(bs, N.Turn.two(t))), N.Asks.fit(N.Turn.stuck(t), N.Turn.two(t), a, bs))),
    Gc.And(Either.lane(l, Unit, N.Lane.link(bs, N.Turn.two(t), l, G.At.epoch(), Turn.e(t))), Gc.And(Gc.Le(w0, N.Lanes.most()), N.Loaded(t, bs))))

def Open(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers) -> Data:
  Open.far(None{}, t, l, w0, a, bs)

# Open.on and Open.off for the cells cs
def On.with(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(Body.far(i, N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), Gc.And(Heard.now(l, bs, N.Prog.two(g), w, cs, m, p, k, c), N.Read.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs)))),
          Gc.And(N.Said.first(l, N.Firsts(bs, N.Prog.two(g), r, e, w, m, p, k, c)), N.Banks.now(bs, N.Prog.two(g), r, l, w))))))))

def Off.with(+i: Maybe<&2, N.Far>, t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c =>
        Gc.And(N.Others.now(N.Turn{g, q, s, r, e, w}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, bs, p, k, c), Gc.And(Gc.And(N.Read.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), bs), Gc.And(N.Deal.now(N.Turn{g, q, s, r, e, w}, 1n+l, w0, N.All.tasks(a), cs, bs), N.Old.pieces(bs, N.Prog.two(g), N.Other(r), p, k, c, cs))),
          Gc.And(Either.lane(l, Root.stood.far(i, g, q, e, a, cs, bs), Gc.And(N.Root.stood.far(i, g, q, r, e, a, cs, bs), Gc.And(Gc.And(N.Boards.known(Nat.sub(l, 1n), bs, N.Prog.two(g), r, e), N.Board.quiet(bs, N.Prog.two(g), r, U32.inc(e), 0n)), N.Firsts(bs, N.Prog.two(g), r, U32.inc(e), w, 0, 0, 0, 0)))),
            Gc.And(Gc.And(S.Link.is(bs, N.Prog.two(g), G.At.epoch(), U32.inc(e)), N.Root.now(bs, N.Prog.two(g))), Gc.And(N.Banks.now(bs, N.Prog.two(g), r, l, w), Gc.And(S.Yes(U32.is_lt(e, 4294967294)), S.Yes(U32.is_lt(U32.inc(e), N.Epoch.end())))))))))))

# the state for these cells. None: that of a stop, which has none. u: the buffers when the lane has saved its words
def With(w: Maybe<&2, S.Cells>, +h: Here, +i: N.Far, +a: S.All, +u: Mm.Buffers) -> Data:
  match w:
    case Some{+cs}:
      Gc.Alt(On.with(Some{i}, Here.t(h), Here.l(h), Here.w0(h), a, u, cs), Off.with(Some{i}, Here.t(h), Here.l(h), Here.w0(h), a, u, cs))
    case None{}:
      Open.stop.far(Some{i}, Here.t(h), Here.l(h), Here.w0(h), a, u)

# the variable Watch of the lane at x is the frame that its task watches (./lanes_watches.bend)
def Looks(+w: Maybe<&2, S.Cells>, +h: Here, +i: N.Far, +a: S.All, +x: Me.St, +u: Mm.Buffers) -> Data:
  Wt.Looks(w, Here.t(h), Here.l(h), i, a, C.St.vs(x), u)

# before its first turn the first lane made no progress yet: then it is as another lane, which left all as it was
def Went.now(moved: Bool, +t: N.Turn, +l: Nat, +a: S.All, +j: Nat, +bs: Mm.Buffers, +b: S.All, +i: Nat, +u: Mm.Buffers) -> Data:
  match moved:
    case True{}:
      We.Went(t, l, a, j, bs, b, i, u)
    case False{}:
      Gc.Alt(We.Went(t, l, a, j, bs, b, i, u), We.Went(t, 1n+l, a, j, bs, b, i, u))

# when the first lane made a turn, no answer of the host waits for it: what it says to the host at its end may stand where the answer was
def Walked(moved: Bool, l: Nat, i: N.Far) -> Data:
  match moved l i:
    case True{} 0n N.Far.on{_, last}:
      {last == False{} : Bool}
    case True{} 0n N.Far.gathers{_, last}:
      {last == False{} : Bool}
    case _ _ _:
      Unit

# what the state says with these tasks and this number of the first lane
def After.in(+moved: Bool, +h: Here, +b: S.All, +i: N.Far, +u: Mm.Buffers) -> Data:
  Gc.And(Open.far(Some{i}, Here.t(h), Here.l(h), Here.w0(h), b, u), Gc.And(M.Fits(Here.d(h), Here.two(h), M.Turn.w(Here.t(h)), u),
    Gc.And(Bo.Sizes(Here.bs(h), u), Gc.And(Gc.And(We.Near(Here.most(h), i), Walked(moved, Here.l(h), i)), Went.now(moved, Here.t(h), Here.l(h), We.Seen(Here.two(h), Here.a(h), Here.now(h)), We.Left(Here.most(h), Here.j(h)), Here.now(h), We.Seen(Here.two(h), b, u), We.Left(Here.most(h), i), u)))))

# as After
def After.open(+moved: Bool, +h: Here, +u: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(Here.t(h), b) & After.in(moved, h, b, i, u)>>

# WHAT AN OWNER SHOWS OF x: the lane has its constant variables, and when it saves its words here, the state is Open
def Saved(moved: Bool, +h: Here, +x: Me.St) -> Type:
  Gc.And(Known(h, x), Stays(Lo.code(Here.l(h)), Here.n(h), x)) & Sigma<&2, &1, Me.St, y => {Does(Save.code(), Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & After.open(moved, h, C.St.bs(y))>

# the lane has work: a lane from 1 on works for an offer, and so does the first lane while its own place is parked
def Busy(+h: Here, +x: Me.St) -> Data:
  Either.lane(Here.l(h), Gc.Alt(S.Link.is(C.St.bs(x), Here.two(h), G.At.park(), 0), S.Link.is(C.St.bs(x), Here.two(h), 17, 1)), N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), 17, 1))

def Works.vars(+h: Here, +x: Me.St) -> Data:
  Gc.And(Var(x, G.Stage(), 0), Gc.And(Var(x, Ma.Run(), 1), Gc.And(Knows(h, x), Gc.And(Watches(Here.n(h), x), Busy(h, x)))))

# both are what the words say now
def Looked(+n: U32, +x: Me.St) -> Data:
  Gc.And(Stays(Phase.code(), n, x), Stays(Watch.code(), n, x))

# as Saved, and the variable Watch is the frame that the task of the lane watches
def Works.saved(+h: Here, +x: Me.St) -> Type:
  Gc.And(Known(h, x), Stays(Lo.code(Here.l(h)), Here.n(h), x)) & Sigma<&2, &1, Me.St, y => {Does(Save.code(), Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(Here.t(h), b) &
    Gc.And(After.in(False{}, h, b, i, C.St.bs(y)), Hp.Ex(Maybe<&2, S.Cells>, w => Gc.And(With(w, h, i, b, C.St.bs(y)), Looks(w, h, i, b, x, C.St.bs(y)))))>>>

# THE LANE DOES ITS TURNS
def Works(+h: Here, +x: Me.St) -> Type:
  Works.vars(h, x) & Works.saved(h, x)

# LEMMA. Without the frame
def works.open(+h: Here, +x: Me.St, w: Works(h, x)) -> Works.vars(h, x) & Saved(False{}, h, x):
  (v, (k, (+y, (e, (+b, (+i, (me, +s))))))) = w
  (v, (k, (y, (e, (b, (i, (me, K.p2.fst(After.in(False{}, h, b, i, C.St.bs(y)), Hp.Ex(Maybe<&2, S.Cells>, w => Gc.And(With(w, h, i, b, C.St.bs(y)), Looks(w, h, i, b, x, C.St.bs(y)))), s))))))))

# THE LANE IS DONE
def Over(+h: Here, +x: Me.St) -> Type:
  Stopped(Here.n(h), x) & Saved(True{}, h, x)

# The same of a lane that is on its way back to its place. Only Top sets the variable Phase, and it did not run since the lane came: so Phase.code may still change it. Nobody reads Phase before the next Top
def Knows.back(+h: Here, +x: Me.St) -> Data:
  Gc.And(Known(h, x), Gc.And(Stays(Lo.code(Here.l(h)), Here.n(h), x), Gc.And(Wants(Here.l(h), Here.two(h), x), Gc.And(Var(x, G.Fail(), 0), Gc.And(Var(x, G.Goes(), 0), Gc.And(Var(x, G.Again(), 0), Gc.And(Learns(x),
    Gc.And(N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), G.At.epoch(), Turn.e(Here.t(h))), Gc.And(Stops(Here.l(h), Turn.e(Here.t(h))), Gc.And(Sound(Here.n(h), x), Alone(Here.l(h), Here.two(h), C.St.bs(x))))))))))))

# THE FIRST LANE GOES BACK TO ITS PLACE. It has read no word of it yet, and when it ended here it would be away still
def Backs(+h: Here, +x: Me.St) -> Type:
  Gc.And({Here.l(h) == 0n : Nat}, Gc.And(Var(x, G.Stage(), 11), Gc.And(Var(x, G.CH(), 0), Gc.And(Var(x, Ma.Run(), 1), Knows.back(h, x))))) & Saved(False{}, h, x)

# what a helper hears of the record of its last entry: 2, there is a value, or 3, there never will be one
def Heard.exp() -> Sh.Exp:
  G.Rec(G.M(G.Last(0)), Ma.Add(G.K(2), G.V(G.Bank())))

# the save, with the word 17 as it was before the lane decided
def Left.save() -> Sh.Code:
  G.Seq(Save.code(), G.Hold(G.K(17), G.K(4), Ma.End()))

# a bit for each entry before the last one
def Left.bits() -> Sh.Exp:
  Ma.Sub(Ma.Shift(Sh.Bin.shl{}, G.K(1), Ma.Sub(G.V(G.Ent()), G.K(1))), G.K(1))

# and the results without that of the last entry: it has one when the lane hears a value, and the state in which a lane leaves has none for what it waits for. This is no code of the program: there the lane itself reads the word next, and it needs the bit
def Left.code() -> Sh.Code:
  G.Seq(Left.save(), G.Hold(G.K(G.At.ready()), Ma.And(G.V(G.Ready()), Left.bits()), Ma.End()))

# A HELPER GOES ON WITH THE TASK THAT IT SAID IT LEAVES: what it waited for is there now. It makes the same jump again in its next turn, and that takes the last entry away. Until then the phase of this entry is 5, which no entry of a task
# that runs has, so the state is the one in which the lane still leaves. No dispatch ends here: the lane has turns, and only a turn takes them away
def Resumes(+h: Here, +x: Me.St) -> Type:
  Gc.And(Either.lane(Here.l(h), Empty, N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), 17, 1)), Gc.And(S.Yes(Is(Heard.exp(), Here.n(h), x)), Gc.And(Var(x, G.Stage(), 0), Gc.And(Var(x, Ma.Run(), 1), Gc.And(Knows(h, x), Watches(Here.n(h), x)))))) &
    Sigma<&2, &1, Me.St, y => {Does(Left.code(), Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & After.open(False{}, h, C.St.bs(y))>

# Before the turns
# ----------------

# the words that a turn uses from the variables, as Group.start loads them
def Loads.code() -> Sh.Code:
  Ma.Let(G.Ent(), G.M(G.K(20)), Ma.Let(G.Join(), G.M(G.K(21)), Ma.Let(G.Spec(), G.M(G.K(22)), Ma.Let(G.Ready(), G.M(G.K(G.At.ready())), Ma.Let(G.Fc(), G.M(G.K(44)), Ma.Let(G.Ripe(), G.M(G.K(45)), Ma.End()))))))

# they are the saved ones, or the lane has forgotten all, because a stop came
def Loaded(+h: Here, +x: Me.St) -> Data:
  Gc.Alt(Stays(Loads.code(), Here.n(h), x), Gc.And(N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), 17, 0), Gc.And(Var(x, G.Ent(), 0), Gc.And(Var(x, G.Fc(), 0), Gc.And(Var(x, G.Ripe(), 0), Gc.And(Var(x, G.Join(), 0), Gc.And(Var(x, G.Spec(), 0), Var(x, G.Ready(), 0))))))))

# whether the lane reads the boards
def Sees(l: Nat) -> Sh.Exp:
  match l:
    case 0n:
      Ma.Eq(G.V(G.Mode()), G.K(G.Mode.many()))
    case 1n+_:
      Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29))

# the bits of the boards are in the variables, with the pages of all lanes and whether one has a full piece. They are what the boards of this dispatch show
def Boarded(+h: Here, +x: Me.St) -> Data:
  Gc.Alt({Is(Sees(Here.l(h)), Here.n(h), x) == False{} : Bool}, Hp.Ex(List<&2, U32>, xs => Gc.And(N.Shows(xs, C.St.bs(x), Here.two(h), N.Other(Turn.r(Here.t(h))), Turn.e(Here.t(h))),
    Gc.And({List.length(&2, U32, xs) == Nat.min(M.Turn.w(Here.t(h)), Here.w0(h)) : Nat}, Gc.And(Bt.Board.read(C.St.vs(x), xs), Gc.And(Var(x, G.T2(), Bt.Pages(xs, 0)), Var(x, G.U0(), Bt.Full(xs, 0))))))))

# the lane does not owe the bank that the next dispatch reads
def Echoed(+h: Here, +x: Me.St) -> Data:
  Gc.Alt(N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), G.At.echo(), 0), Hp.Ex(Nat, id => N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(Turn.r(Here.t(h)))), 2n)))))

# the state after the lanes before this one, in the buffers u
def Before(+h: Here, +u: Mm.Buffers) -> Type:
  N.Means(Here.t(h), Here.a(h)) & Gc.And(N.Within.far(Some{Here.j(h)}, Here.t(h), Here.l(h), Here.w0(h), Here.a(h), N.Now(Here.l(h), Here.two(h), u)), We.Near(Here.most(h), Here.j(h)))

# from the start of the lane to the buffers u nothing moved that counts, and no buffer got longer or shorter: the lane wrote its clock, its epoch, what it still had to say, and the entries that a stop took. No lane made progress, also not the first one
def Since(+h: Here, +u: Mm.Buffers) -> Data:
  Gc.And(Bo.Sizes(Here.bs(h), u), We.Went(Here.t(h), 1n+Here.l(h), We.Seen(Here.two(h), Here.a(h), Here.now(h)), We.Left(Here.most(h), Here.j(h)), Here.now(h), We.Seen(Here.two(h), Here.a(h), N.Now(Here.l(h), Here.two(h), u)), We.Left(Here.most(h), Here.j(h)), N.Now(Here.l(h), Here.two(h), u)))

# as Before, in the buffers u that the lane has written since
def Came(+h: Here, +u: Mm.Buffers) -> Type:
  N.Means(Here.t(h), Here.a(h)) & Gc.And(N.Within.far(Some{Here.j(h)}, Here.t(h), Here.l(h), Here.w0(h), Here.a(h), N.Now(Here.l(h), Here.two(h), u)), Gc.And(We.Near(Here.most(h), Here.j(h)), Since(h, u)))

# the machine is as it was saved, with all turns to go, and nothing happened yet: Group.start set these variables, and to read the boards leaves them
def Fresh.code() -> Sh.Code:
  Ma.Let(G.Early.var(), Ma.Join(G.V(G.Me()), G.M(G.K(G.At.ground()))), Ma.End())

def Zeros(vs: List<&2, U32>, +x: Me.St) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      Gc.And(Var(x, i, 0), Zeros(rest, x))

def Fresh(+h: Here, +x: Me.St) -> Data:
  Gc.And(Stays(Ma.Machine.resume(G.V(G.Turns())), Here.n(h), x), Gc.And(Stays(Fresh.code(), Here.n(h), x), Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], x)))

# THE LANE DECIDES. The state is still the one after l lanes, and now this lane knows the epoch. After a stop the lane has forgotten its entries and has not said so in its slice yet: so it is the state when the lane
# has saved them (Kept.code)
def Decides(+h: Here, +x: Me.St) -> Type:
  Gc.And(Gc.And(Var(x, G.Stage(), 9), Gc.And(Var(x, Ma.Run(), 1), Fresh(h, x))), Gc.And(Known(h, x), Gc.And(Loaded(h, x), Gc.And(Boarded(h, x), Gc.And(Echoed(h, x), Gc.And(N.Lane.link(C.St.bs(x), Here.two(h), Here.l(h), G.At.epoch(), Turn.e(Here.t(h))),
    Gc.And(M.Fits(Here.d(h), Here.two(h), M.Turn.w(Here.t(h)), C.St.bs(x)), M.Ready(Here.l(h), Here.two(h), C.St.bs(x))))))))) &
    Sigma<&2, &1, Me.St, y => {Does(Kept.code(), Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} & Came(h, C.St.bs(y))>

# The laws
# --------

def OneOf(-A: Type, -B: Type) -> Type:
  Either<&1, &1, A, B>

def Goal(+h: Here, +y: Me.St) -> Type:
  OneOf(Works(h, y), Over(h, y))

# one pass or more, of which only the first one may be a turn, and then the lane works on, or it is done
def Goes(+h: Here, +x: Me.St) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Turns(1n+j, Here.n(h), x, y) & Goal(h, y)>>

# LAW, open. The end of a lane gives the state.
def End.law() -> Type:
  @+h: Here -> @+x: Me.St -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> Saved(True{}, h, x) -> Rests(h, x)

# LAW, open. The first code, and the passes that read the board
def Start.law() -> Type:
  @+h: Here -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> M.Fits(Here.d(h), Here.two(h), M.Turn.w(Here.t(h)), Here.bs(h)) -> M.Ready(Here.l(h), Here.two(h), Here.bs(h)) -> Before(h, Here.bs(h)) ->
    Sigma<&2, &1, Me.St, x => {Me.Code.run(Pa.Start(), Here.n(h), 0, 0, M.Vars(Here.d(h)), Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Passes(j, Here.n(h), x, y) & Decides(h, y)>>>

# What the lane does in the pass in which it decides. The tests are those of Work.start of ../../Machine/group.bend, in their order
type Way is Data:
  # the first lane is at its place: it hears the host and the others, and goes on with the program, or asks the host again
  Way.owner{}
  # the first lane is away from its place: it works for an offer, or it looks whether to go back
  Way.away{}
  # the board has an offer for the lane
  Way.enters{}
  # the lane said that it leaves
  Way.leaves{}
  # nobody needs the work of the lane any more
  Way.ended{}
  # the lane goes on with its work
  Way.works{}
  # the lane has no work
  Way.idle{}

# the offer that the boards give the lane
def Given.exp() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Bits.mine(G.V(G.FL()), G.V(G.FH())), G.K(0)), Ma.Lt(G.Bits.before(G.V(G.FL()), G.V(G.FH())), G.Offers.all()))

def Doing.exp(+a: U32) -> Sh.Exp:
  Ma.Eq(G.M(G.K(17)), G.K(a))

def Unneeded.exp() -> Sh.Exp:
  Ma.Ne(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.K(0))

def Way.pick(b: Bool, a: Way, c: Way) -> Way:
  Bool.pick(Way, b, a, c)

def Way.lent(+n: U32, +x: Me.St) -> Way:
  Way.pick(Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), n, x) && Is(Given.exp(), n, x), Way.enters{}, Way.pick(Is(Doing.exp(4), n, x), Way.leaves{},
    Way.pick(Is(Doing.exp(1), n, x), Way.pick(Is(Unneeded.exp(), n, x), Way.ended{}, Way.works{}), Way.idle{})))

def Way.of(+h: Here, +x: Me.St) -> Way:
  Way.pick(Is(G.V(G.Me()), Here.n(h), x), Way.lent(Here.n(h), x), Way.pick(Is(G.V(G.Aside()), Here.n(h), x), Way.away{}, Way.owner{}))

def Decided(+h: Here, +x: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Pass(Here.n(h), x, y) & OneOf(Goal(h, y), OneOf(Backs(h, y), Resumes(h, y)))>

# LAW, open. The pass in which the lane decides, for each way
def Decide.law(+q: Way) -> Type:
  @+h: Here -> @+x: Me.St -> M.Right(Here.t(h)) -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> {Way.of(h, x) == q : Way} -> Decides(h, x) -> Decided(h, x)

# LAW, open. The passes that take the parked place back
def Back.law() -> Type:
  @+h: Here -> @+x: Me.St -> M.Right(Here.t(h)) -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> Backs(h, x) -> Goes(h, x)

# LAW, open. The turn in which a helper takes what it waited for
def Resume.law() -> Type:
  @+h: Here -> @+x: Me.St -> M.Right(Here.t(h)) -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> Resumes(h, x) -> Goes(h, x)

# A pass with a turn
# ------------------

# What it is, by the instruction and by what Jumps of ../../Machine/group.bend finds
type Deed is Data:
  # the work of the lane has no result: GiveUp, wherever it is
  Deed.fails{}
  # a turn as one lane does it
  Deed.plain{}
  # the instructions of the arrays
  Deed.arrays{}
  # Go with a mark: the collector in bulk, or the way to the blocks for lanes
  Deed.bulk{}
  # a new frame, that may be one to note
  Deed.pushes{}
  # a question to the host
  Deed.asks{}
  # the host refused memory, and the program goes back to its checkpoint
  Deed.again{}
  # Return at the end of all
  Deed.returns{}
  # a jump below the first function of the call
  Deed.inner{}
  # a collection is done
  Deed.collected{}
  # the value of the turn of the program is there
  Deed.last{}
  # a call, or a value for a frame that nobody watches
  Deed.calls{}
  # a call on a frame: it may be one to note
  Deed.notes{}
  # a value for a frame in place of the call beside that was to come: the last entry goes away
  Deed.skips{}
  # a value for the frame that waits for a call beside too
  Deed.joins{}
  # the own work has its value: the record gets it
  Deed.says{}
  # the same, and the lane goes on with the task that wants it
  Deed.adopts{}
  # a value for the last watched frame, which was no offer or is not taken
  Deed.pops{}
  # the call beside: the value of the other lane is there
  Deed.gets{}
  # the call beside: another lane has it, and this lane leaves
  Deed.leaves{}
  # the call beside: another lane has it, and the first lane parks its place
  Deed.parks{}
  # the call beside: the lane runs it itself, or its entry goes away
  Deed.beside{}
  # the first lane walks down the stack, to see which forks are there: Learn, with its passes
  Deed.learns{}
  # the value of a call that the first lane runs itself came from another lane
  Deed.lates{}
  # the first lane stops the others
  Deed.halts{}
  # the first lane gets ready to make the pieces, or asks for the memory for them
  Deed.wants{}
  # the lane shows its cells and offers its calls
  Deed.shows{}

def From(m: Maybe<&2, Me.St>, x: Me.St) -> Me.St:
  match m:
    case None{}:
      x
    case Some{y}:
      y

# Group.turn up to its switch
def Fetch.code() -> Sh.Code:
  +pc = G.V(Ma.Pc())
  +code = G.V(Ma.Code())
  Ma.Let(Ma.Code(), Sh.Exp.at{3, pc}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(pc, G.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(pc, G.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(pc, G.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(code, 12), Ma.Let(Ma.Next(), Ma.Add(pc, G.K(4)), Ma.Let(Ma.To(), G.V(Ma.Fp()), Ma.Let(Ma.Many.var(), G.K(0),
      Ma.Operand(Ma.Shr(code, 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(code, 10), Ma.PB(), Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(code, G.K(255)), Ma.End())))))))))))))

def Op.exp(o: Ma.Op) -> Sh.Exp:
  Ma.Eq(Ma.And(G.V(Ma.Code()), G.K(127)), G.K(Ma.Op.number(o)))

# the frame that a jump goes on with, as Before finds it
def Keys.code() -> Sh.Code:
  +goto = G.Op.is(Ma.Op.goto_one{})
  +one = Op.exp(Ma.Op.jump_one{})
  Ma.Let(G.KL(), G.Pick(one, Ma.X(), Ma.Y()), Ma.Let(G.KH(), G.Pick(one, Ma.XH(), Ma.YH()), Ma.Let(G.KF(), G.Pick(goto, Ma.X(), G.V(Ma.PD())), Ma.End())))

# Jumps up to Before, and what comes behind it up to Due
def Before.code() -> Sh.Code:
  Ma.Let(G.Taken(), G.K(0), Ma.Let(G.Goes(), G.K(0), G.When(G.Safe(), G.Before())))

def Op.code() -> Sh.Code:
  G.When(Ma.Eq(G.Changed(), G.K(0)), Sh.Code.if{G.Op.is(Ma.Op.goto_one{}), Ma.Op.code(Ma.Op.goto_one{}),
    Sh.Code.if{Op.exp(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_one{}), Ma.Op.code(Ma.Op.jump_two{}), Ma.End()}, Ma.End()})

def Deed.pick(b: Bool, a: Deed, c: Deed) -> Deed:
  Bool.pick(Deed, b, a, c)

# x: with the keys; y: after Before
def Deed.frame(+n: U32, +x: Me.St, +y: Me.St) -> Deed:
  Deed.pick(Is(G.Op.is(Ma.Op.goto_one{}), n, x) && Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x),
    Deed.pick(Is(G.V(G.Join()), n, x), Deed.skips{}, Deed.pick(Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x),
      Deed.pick(Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), Deed.joins{}, Deed.pick(Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x),
        Deed.pick(Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Deed.adopts{}, Deed.says{}), Deed.pops{})), Deed.calls{})),
    Deed.pick(Is(G.V(G.Join()), n, x), Deed.pick(Is(G.V(G.Stage()), n, y), Deed.parks{}, Deed.pick(Is(Doing.exp(4), n, y), Deed.leaves{}, Deed.pick(Is(G.V(G.Taken()), n, y), Deed.gets{}, Deed.beside{}))), Deed.notes{}))

def Deed.jump(+n: U32, +x: Me.St, +y: Me.St) -> Deed:
  Deed.pick(Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, x), Deed.collected{},
    Deed.pick(Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), Deed.last{},
      Deed.pick(Is(G.IsFrame(G.V(G.KH())), n, x), Deed.frame(n, x, y), Deed.calls{})))

# z: after the operation. When a jump goes to a function that is known, the first lane may stop the others, and a lane may offer its calls
def Deed.after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Deed:
  +on = Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)
  Deed.pick(on && Is(G.Due(), n, z), Deed.halts{}, Deed.pick(on && Is(G.Soon(), n, z), Deed.pick(Is(G.Bare(), n, z), Deed.wants{}, Deed.shows{}),
    Deed.pick(Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), Deed.learns{}, Deed.pick(Is(G.V(G.Late.var()), n, x) && Bool.not(Is(G.V(G.Late.var()), n, y)), Deed.lates{}, Deed.jump(n, x, y)))))

def Deed.keyed(+n: U32, +x: Me.St, +y: Me.St) -> Deed:
  Deed.after(n, x, y, From(Does(Op.code(), n, y), y))

def Deed.jumps(+n: U32, +x: Me.St) -> Deed:
  Deed.pick(Is(G.Safe(), n, x), Deed.keyed(n, From(Does(Keys.code(), n, x), x), From(Does(Before.code(), n, x), x)), Deed.inner{})

# x: after the operation as the lane has it. Goes says whether it is one for Jumps
def Deed.marked(+n: U32, +x: Me.St) -> Deed:
  Deed.pick(Is(G.V(G.Goes()), n, x), Deed.jumps(n, x), Deed.plain{})

def Deed.op(+n: U32, +x: Me.St) -> Deed:
  Deed.pick(Is(Op.exp(Ma.Op.jump_one{}), n, x), Deed.marked(n, From(Does(G.Group.op(Ma.Op.jump_one{}), n, x), x)),
    Deed.pick(Is(Op.exp(Ma.Op.jump_two{}), n, x), Deed.marked(n, From(Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)),
      Deed.pick(Is(Op.exp(Ma.Op.goto_one{}), n, x), Deed.marked(n, From(Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)),
        Deed.pick(Is(Op.exp(Ma.Op.new{}), n, x) && Is(G.IsFrame(Ma.YH()), n, x), Deed.pushes{},
          Deed.pick(Is(Op.exp(Ma.Op.go{}), n, x) && Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Deed.bulk{},
            Deed.pick(Is(Op.exp(Ma.Op.flat_get{}), n, x) || Is(Op.exp(Ma.Op.flat_set{}), n, x), Deed.arrays{},
              Deed.pick(Is(Op.exp(Ma.Op.host{}), n, x), Deed.pick(Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Deed.again{}, Deed.asks{}),
                Deed.pick(Is(Op.exp(Ma.Op.return{}), n, x), Deed.returns{}, Deed.plain{}))))))))

# no instruction came: the word Code is still that of the turn before, so it says nothing
def Deed.ran(+n: U32, m: Maybe<&2, Me.St>) -> Deed:
  match m:
    case None{}:
      Deed.plain{}
    case Some{+y}:
      Deed.op(n, y)

def Deed.of(+n: U32, +x: Me.St) -> Deed:
  Deed.pick(Is(G.V(G.Fail()), n, From(Run(Pa.Pass(), n, x), x)), Deed.fails{}, Deed.ran(n, Does(Fetch.code(), n, x)))

# LAW, open. A step of the lane, for each kind of turn
def Turn.law(+q: Deed) -> Type:
  @+h: Here -> @+x: Me.St -> M.Right(Here.t(h)) -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> Bounds(h) -> {Deed.of(Here.n(h), x) == q : Deed} -> Works(h, x) -> Goes(h, x)

# The laws of all ways and of all kinds, in their order. A law is a function, and a function can be used once: so they come as often as a lane may need them
def Decide.laws() -> Type:
  Decide.law(Way.owner{}) & Decide.law(Way.away{}) & Decide.law(Way.enters{}) & Decide.law(Way.leaves{}) & Decide.law(Way.ended{}) & Decide.law(Way.works{}) & Decide.law(Way.idle{})

def Turn.laws() -> Type:
  Turn.law(Deed.fails{}) & Turn.law(Deed.plain{}) & Turn.law(Deed.arrays{}) & Turn.law(Deed.bulk{}) & Turn.law(Deed.pushes{}) & Turn.law(Deed.asks{}) & Turn.law(Deed.again{}) & Turn.law(Deed.returns{}) &
    Turn.law(Deed.inner{}) & Turn.law(Deed.collected{}) & Turn.law(Deed.last{}) & Turn.law(Deed.calls{}) & Turn.law(Deed.notes{}) & Turn.law(Deed.skips{}) & Turn.law(Deed.joins{}) & Turn.law(Deed.says{}) &
      Turn.law(Deed.adopts{}) & Turn.law(Deed.pops{}) & Turn.law(Deed.gets{}) & Turn.law(Deed.leaves{}) & Turn.law(Deed.parks{}) & Turn.law(Deed.beside{}) & Turn.law(Deed.learns{}) & Turn.law(Deed.lates{}) & Turn.law(Deed.halts{}) &
        Turn.law(Deed.wants{}) & Turn.law(Deed.shows{})

def Turn.copies(k: Nat) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Turn.laws() & Turn.copies(p)

# the program is right: as often as the lane needs it
def Rights(k: Nat, +t: N.Turn) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      M.Right(t) & Rights(p, t)

# Lane.law of lanes_main.bend, with two changes. The fact Right is a function, and a lane uses it at each jump: so it comes once for each pass that the loop may have, and three times more. And what the lane did is said
# (Went), so the state before and after has names
def Lane.law() -> Type:
  @+h: Here -> Rights(3n+M.Disp.k(Here.d(h)), Here.t(h)) -> Gc.Le(1n+Here.l(h), M.Turn.w(Here.t(h))) -> Bounds(h) -> M.Fits(Here.d(h), Here.two(h), M.Turn.w(Here.t(h)), Here.bs(h)) -> M.Ready(Here.l(h), Here.two(h), Here.bs(h)) -> Before(h, Here.bs(h)) ->
    Sigma<&2, &1, Me.St, x => {M.Run(Here.d(h), Here.l(h), Here.bs(h)) == Some{x} : Maybe<&2, Me.St>} & After(h, C.St.bs(x))>

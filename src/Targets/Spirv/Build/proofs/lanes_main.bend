# A dispatch keeps what the lanes stand for: the statements
# =========================================================
#
# X1 of handover/lemmas.txt, and each law that its proof (lanes_main_proof.bend) takes as a premise. A law here is a Type, X.law. The state is lanes_now.bend.
#
#   Module.law   M3                    the lanes of the model run the shader
#   any_order    M1, proven            ../../Machine/proofs/together_law.bend
#   Apart.law    W7                    no two lanes touch one word that one of them writes
#   Open.law     W3, F2                before the first lane, each offer of the board has its lane
#   Lane.law     W1 W3 W4 W5 W6, C, F  a lane that has its turn
#   Alone.law    the same, W8          and each lane that is alone ends
#   Right        live.right of lanes_live_proof   the program is right (lanes_live.bend). The state says of each task that it is of the program
#   Rest.law     W2                    a lane that takes no part
#   Close.law    proven, lanes_close   and after the last lane it is the state between two dispatches again

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Model/proofs/up.bend as Up
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_goal.bend as Tg
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_live.bend as V
import ./lanes_bound.bend as Bo
import ./lanes_now.bend as N
import ./lanes_jump_tasks.bend as J

# The dispatch
# ------------

# n: how many lanes the host starts; size: the words of control; k: how many passes of the loop a lane has at most
type Disp is Data:
  Disp{n: Nat, size: U32, k: Nat}

# the greatest power of two that is at most n, and at most the most lanes: so many take part
def Wide(+n: Nat) -> Nat:
  Nat.min(N.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))

# a lane reads the board and decides, takes its turns, and the first one may park its place and take it back
def Passes(+turns: U32, +two: Nat) -> Nat:
  Nat.add(U32.to_nat(turns), Nat.add(16n, Nat.double(two)))

# the buffer b has whole pages, fewer than 65536: the host gives no others
def Whole(+bs: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(bs, b) == Some{n} : Maybe<&2, U32>}, Up.Paged(n)))

# what the host puts there: control has a slice for each lane that there can be and the counts, and the loop has passes enough. Control has fewer than 2^30 words: the shader asks for its length in bytes
def Fits(d: Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers) -> Data:
  match d:
    case Disp{+n, +size, +k}:
      Gc.And({w == Wide(n) : Nat}, Gc.And(Gc.And(Gc.Le(1n, w), Gc.And(Gc.Le(w, n), {Nu.fits(Nm.n32(), n) == True{} : Bool})), Gc.And(Gc.And({W.Size(bs, 0) == Some{size} : Maybe<&2, U32>}, {Nu.fits(Nm.n30(), U32.to_nat(size)) == True{} : Bool}),
        Gc.And(Gc.Le(Nat.add(Nat.mul(N.Lanes.most(), Sl.Slice.size(two)), N.Lanes.most()), U32.to_nat(size)), Gc.And({Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>},
          Gc.And(Hp.Ex(U32, t => Gc.And(S.Control.is(bs, 2, t), Gc.Le(Passes(t, two), k))), Gc.And(Whole(bs, 1), Whole(bs, 2))))))))

# a stop begins an epoch, and an epoch is a word: the turn had fewer stops than there are words, but for two
def Few(+two: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, e => Gc.And(S.Link.is(bs, two, G.At.epoch(), e), S.Yes(U32.is_lt(U32.inc(e), 4294967294))))

# The host has answered what the last dispatch asked: no question is open, and when that was for more memory, the word 4 says how many pages there are now. The first lane may have asked, or
# the program: then the word At.asks says for which buffer
def Answered(+two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Control.is(bs, 0, 0), Few(two, bs)), Gc.And(Hp.Ex(U32, m => Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.short(), q),
    Gc.Alt(Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, {U32.is_eq(q, 2) == False{} : Bool}),
      N.Pages.said(bs, 1)))))), Hp.Ex(U32, i => Gc.And(S.Link.is(bs, two, G.At.asks(), i), Gc.Alt({i == 0 : U32}, N.Pages.said(bs, i))))))

# the lane l is not the first one, or the host has answered. The others ask for nothing
def Ready(+l: Nat, +two: Nat, +bs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.Le(1n, l), Answered(two, bs))

# the variables that the dispatch gives each lane
def Vars(d: Disp) -> List<&2, U32>:
  match d:
    case Disp{n, size, _}:
      T.Vars(G.Group.shader(), Gr.U(n), size)

def Disp.k(d: Disp) -> Nat:
  match d:
    case Disp{_, _, k}:
      k

def Disp.n(d: Disp) -> Nat:
  match d:
    case Disp{n, _, _}:
      n

# what the lane l does, alone, with the buffers bs
def Run(+d: Disp, +l: Nat, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  T.Run(G.Group.shader(), Vars(d), Disp.k(d), Gr.U(l), bs)

def Turn.two(+t: N.Turn) -> Nat:
  N.Turn.two(t)

def Turn.w(t: N.Turn) -> Nat:
  match t:
    case N.Turn{_, _, _, _, _, w}:
      w

# The premises
# ------------

# what is true of a program that is right, from the start of the turn on: it does not go wrong, it stays in its limit, and it has the block of each frame that waits
def Right(t: N.Turn) -> Type:
  match t:
    case N.Turn{+g, +q, +s, _, _, _}:
      V.Right(N.Prog.blocks(g), s) & Bo.Bound(g, q, s) & V.Knows(N.Prog.blocks(g), s)

# its last part, which a lane that shows its calls needs by itself
def Knows(t: N.Turn) -> Type:
  match t:
    case N.Turn{+g, _, +s, _, _, _}:
      V.Knows(N.Prog.blocks(g), s)

# the lane l has its turn after those before it
def Lane.after(+t: N.Turn, +d: Disp, +l: Nat, +w0: Nat, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, Me.St, x => {Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>} & N.Mid(t, 1n+l, w0, T.St.buffers(x)) & Fits(d, Turn.two(t), Turn.w(t), T.St.buffers(x))>

def Rights(k: Nat, +t: N.Turn) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Right(t) & Rights(p, t)

def Lane.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+l: Nat -> @+w0: Nat -> @+bs: Mm.Buffers -> Rights(3n+Disp.k(d), t) -> Gc.Le(1n+l, Turn.w(t)) -> Fits(d, Turn.two(t), Turn.w(t), bs) -> Ready(l, Turn.two(t), bs) -> N.Mid(t, l, w0, bs) -> Lane.after(t, d, l, w0, bs)

# each lane that is alone comes to its end: the premise of M1 is for the buffers before the first lane
def Alone.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+l: Nat -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Gc.Le(1n+l, Disp.n(d)) -> Fits(d, Turn.two(t), Turn.w(t), bs) -> Answered(Turn.two(t), bs) -> N.Within(t, 0n, w0, a, bs) -> S.Yes(Maybe.is_some(&2, Me.St, Run(d, l, bs)))

# a lane that takes no part changes nothing
def Rest.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+l: Nat -> @+bs: Mm.Buffers -> Gc.Le(Turn.w(t), l) -> Gc.Le(1n+l, Disp.n(d)) -> Fits(d, Turn.two(t), Turn.w(t), bs) ->
    Sigma<&2, &2, Me.St, x => K.P2({Run(d, l, bs) == Some{x} : Maybe<&2, Me.St>}, {T.St.buffers(x) == bs : Mm.Buffers})>

def Turn.next(t: N.Turn, +e: U32) -> N.Turn:
  match t:
    case N.Turn{g, q, s, r, _, w}:
      N.Turn{g, q, s, r, e, w}

# the turn that ended: it read the other bank, and had w0 lanes
def Turn.last(t: N.Turn, +w0: Nat) -> N.Turn:
  match t:
    case N.Turn{g, q, s, r, e, _}:
      N.Turn{g, q, s, N.Other(r), e, w0}

# before the first lane: the offers of the board get their lanes, all at once. A lane that gives one may forget it in the same dispatch, before the other lane has had its turn
def Open.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Gc.Le(1n, w0) -> Fits(d, Turn.two(t), Turn.w(t), bs) -> Answered(Turn.two(t), bs) -> N.Means(t, a) -> N.Between(Turn.last(t, w0), a, bs) -> N.Mid(t, 0n, w0, bs)

# and after the last one
def Close.law() -> Type:
  @+t: N.Turn -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Gc.Le(1n, Turn.w(t)) -> N.Means(t, a) -> N.Within(t, Turn.w(t), w0, a, bs) -> Sigma<U32, e => Sigma<S.All, a1 => N.Means(t, a1) & N.Between(Turn.next(t, e), a1, bs)>> & N.Question.now(bs, Turn.two(t))

# what all lanes touch, from the buffers before the first one on
def Apart.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> Fits(d, Turn.two(t), Turn.w(t), bs) -> Answered(Turn.two(t), bs) -> N.Within(t, 0n, w0, a, bs) -> Or.Apart(Tl.Touches.of(Disp.n(d), 0n, G.Group.shader(), Vars(d), Disp.k(d), bs))

# the lanes ls of the model have the code c of the shader. r: the most steps of one
def Module.go(w: Nat, +l: Nat, ls: Od.Lanes(), +d: Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers) -> Type:
  match w ls:
    case 0n Nil{}:
      Unit
    case 1n++p Con{+x, +rest}:
      (S.Yes(Maybe.is_some(&2, Me.St, Run(d, l, bs))) -> Tl.Stands(G.Group.shader(), Vars(d), Disp.k(d), c, r, Gr.U(l), x, bs)) & Tg.Alone(G.Group.shader(), Vars(d), Disp.k(d), c, r, Gr.U(l), x, bs) & Module.go(p, 1n+l, rest, d, c, r, bs)
    case _ _:
      Empty

# how a dispatch of the shader starts in the model
def Starts(+d: Disp, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +bs: Mm.Buffers) -> Type:
  Module.go(Disp.n(d), 0n, ls, d, c, r, bs)

# THE LAW
# -------

# A DISPATCH KEEPS THE STATE: whatever the order of the steps of its lanes, it ends, and leaves the state of all lanes for the same turn of the program, and what the host is asked
def X1.law() -> Type:
  @+t: N.Turn -> @+d: Disp -> @+w0: Nat -> @+bs: Mm.Buffers -> @+ls: Od.Lanes() -> @+c: Ln.Code -> @+r: Nat -> @+order: List<&2, Nat> ->
    Gc.Le(1n, w0) -> N.State(Turn.last(t, w0), bs) -> Fits(d, Turn.two(t), Turn.w(t), Mm.Buffers.settle(bs)) -> Answered(Turn.two(t), Mm.Buffers.settle(bs)) -> Starts(d, ls, c, r, Mm.Buffers.settle(bs)) ->
      Sigma<Mm.Buffers, u => Od.Done(Nat.mul(Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & (Sigma<U32, e => N.State(Turn.next(t, e), u)> & N.Question.now(u, Turn.two(t)))>

# a law that is used for each lane comes as many times: a function can be used once. The same for the fact Right
def Lane.laws(n: Nat, +t: N.Turn, +d: Disp) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Lane.law() & Rights(3n+Disp.k(d), t) & Lane.laws(p, t, d)

def Rest.laws(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Rest.law() & Rest.laws(p)

def Alone.laws(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Alone.law() & Alone.laws(p)

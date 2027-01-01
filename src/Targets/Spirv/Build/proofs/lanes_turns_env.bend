# The state of Native at a call, in the words of the link
# =======================================================
#
# For Turns.law of ./lanes_turns.bend. LEMMA state: the state from which Native runs in the state of a lane (Bl.Lane.state) is the one of the link (St.nt), for the environment of ./lanes_turns_begin.bend. LEMMA two, LEMMA mine: the width of a frame, and the numbers of the program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_program.bend as Pr
import ./lanes_turns.bend as Tu
import ./lanes_turns_begin.bend as Bg
import ./lanes_turns_bridge.bend as Br
import ./lanes_turns_most.bend as Mo
import ./lanes_ways.bend as Wy

def Words() -> Data:
  Bl.Words()

def Here(+s: S.Space, +m: Words(), +e: Hp.Eng, +oks: List<&2, Bool>) -> Ss.Here:
  Bl.Space.here(s, m, Tu.Eng.with(e, oks))

def Max(+l: Nat, +e: Hp.Eng) -> Data:
  {Hp.Eng.max(e) == Md.Max(Bg.Most(l, Hp.Eng.max(e))) : Nat}

def max(l: Nat, p: Bl.Where, +v: Mm.Buffers, +e: Hp.Eng, h: Tu.Engine.is(l, p, v, e)) -> Max(l, e):
  match l p h:
    case 0n _ Tuple{_, h}:
      h
    case 1n+_ Bl.Where{_, _, _, _, _, Some{_}} Tuple{h, _}:
      Equal.sym(Nat, Md.Max(Mo.Most(Hp.Eng.max(e))), Hp.Eng.max(e), Mo.max.is(Hp.Eng.max(e), h))
    case 1n+(+j) Bl.Where{+a, +b, +c, +d, +f, None{}} h:
      Empty.absurd(Max(1n+j, e), h)

def state.at(+l: Nat, g: N.Prog, +x: Ss.Fix, e: Hp.Eng, +ds: List<&2, Nat>, p: Bl.Where, s: S.Space, +m: Words(), +oks: List<&2, Bool>, h: Max(l, e)) -> {Bl.Lane.state(p, Here(s, m, e, oks)) == I.St.nt(Bg.State(p, s, m, e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}:
  match g e p s:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Hp.Eng{+pg, +mx, +ok0} Bl.Where{+q, +us, +ks, +w, +k, None{}} S.Space{+a1, +a2, +a3, +a4, +r, S.Lay{+new, +old}}:
      Equal.cong(Nat, Nt.State, z => Nt.State{m, List.append(&2, Nt.Wd, Gc.Regs.words(r), us), pg, z, oks}, mx, Md.Max(Bg.Most(l, mx)), h)
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Hp.Eng{+pg, +mx, +ok0} Bl.Where{+q, +us, +ks, +w, +k, Some{+f}} S.Space{+a1, +a2, +a3, +a4, +r, S.Lay{+new, +old}}:
      Equal.cong(Nat, Nt.State, z => Nt.State{m, List.append(&2, Nt.Wd, Gc.Regs.words(r), us), f, z, oks}, mx, Md.Max(Bg.Most(l, mx)), h)

# LEMMA
def state(+l: Nat, +g: N.Prog, +x: Ss.Fix, +v: Mm.Buffers, +e: Hp.Eng, +ds: List<&2, Nat>, +p: Bl.Where, +s: S.Space, +m: Words(), +oks: List<&2, Bool>, h: Tu.Engine.is(l, p, v, e)) -> {Bl.Lane.state(p, Here(s, m, e, oks)) == I.St.nt(Bg.State(p, s, m, e), Bg.Env(l, g, x, e, ds), oks) : Nt.State}:
  state.at(l, g, x, e, ds, p, s, m, oks, max(l, p, v, e, h))

def Two(+l: Nat, +g: N.Prog, +x: Ss.Fix, +e: Hp.Eng, +ds: List<&2, Nat>) -> Nat:
  Nat.double(I.Env.top(Bg.Env(l, g, x, e, ds)))

# LEMMA
def two(+l: Nat, g: N.Prog, x: Ss.Fix, +e: Hp.Eng, +ds: List<&2, Nat>, +v: Mm.Buffers, h: Tu.Prog.has(g, x, v)) -> {Two(l, g, x, e, ds) == N.Prog.two(g) : Nat}:
  match g x h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ss.Fix{+y0, +lq, +mx, +st, +ps} Tuple{_, Tuple{_, Tuple{Tuple{t, _}, _}}}:
      Equal.sym(Nat, two, Nat.double(top), t)

# the functions of the environment are those of the linked program
def funs(+l: Nat, g: N.Prog, x: Ss.Fix, +e: Hp.Eng, +ds: List<&2, Nat>) -> {I.Env.fs(Bg.Env(l, g, x, e, ds)) == Br.New(x) : List<&2, Nt.Fun>}:
  match g x:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ss.Fix{+y0, +lq, +mx, +st, +ps}:
      {==}

# no name is there twice
def once(+l: Nat, g: N.Prog, x: Ss.Fix, +e: Hp.Eng, +ds: List<&2, Nat>, +v: Mm.Buffers, h: I.Env.pe(Bg.Env(l, g, x, e, ds), v)) -> Br.Once(x):
  match g x h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ss.Fix{+y0, +lq, +mx, +st, +ps} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{d, _}}}}}}}:
      d

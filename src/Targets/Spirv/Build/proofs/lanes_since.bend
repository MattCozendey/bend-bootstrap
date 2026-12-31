# The turns since a call, and the calls among them
# ================================================
#
# N.Walk says that the machine came from the start of the call c to where the lane is. It does not say that it is in c still: a walk may go on through the next call of the program. The lane does not, as it takes each
# jump to one as a new c. Since says it: ONCE THE WALK HAS A FORK, IT COMES TO NO FUNCTION OF THE PROGRAM. Before the first fork it may: after a collection the function starts again, and Rt.eval goes on into the code of an
# unevaluated value and into itself, with no call in Flow between. So a lane that noted a frame is behind the place where its function asks for room.
#
# It speaks of where the machine is, and not of the jumps that the lane machine looks at (Jumps of ../../Machine/group.bend): a jump on a frame that is no fork is a turn as one lane does it, and goes to a block of the program too.
#
# LEMMA walk: these turns are a walk. LEMMAS start, none, more: how they get one turn longer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../shared/place.bend as Pl
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as W

# The functions of the program
# ----------------------------

# those that a call of Flow goes to (Ss.Call.fn): the blocks, and four of the runtime
def Fns(bs: S.Blocks()) -> List<&2, Nt.Fn>:
  match bs:
    case Nil{}:
      [Nt.Fn.rt{Sl.Rt.done()}, Nt.Fn.rt{Sl.Rt.eval()}, Nt.Fn.rt{Sl.Rt.apply(False{})}, Nt.Fn.rt{Sl.Rt.apply(True{})}, Nt.Fn.rt{Rt.Rt.call(False{})}, Nt.Fn.rt{Rt.Rt.call(True{})}]
    case Con{Fl.Block{f, _, _, _}, rest}:
      Con{f, Fns(rest)}

def Place.is(m: Maybe<&2, U32>, +pc: U32) -> Bool:
  match m:
    case Some{at}:
      U32.is_eq(pc, U32.inc(at))
    case None{}:
      False{}

# one of fs starts at pc
def Starts(fs: List<&2, Nt.Fn>, +ps: Pl.Places, +pc: U32) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{f, rest}:
      Place.is(Pl.Places.get(ps, Lk.Fn.key(f), 5), pc) || Starts(rest, ps, pc)

def Starts.nums(n: Lr.Nums, +fs: List<&2, Nt.Fn>, +pc: U32) -> Bool:
  match n:
    case Lr.Nums{ps, _, _}:
      Starts(fs, ps, pc)

# the machine is at the start of a function of the program, and in no call of the runtime
def Enters(g: N.Prog, d: S.Cpu) -> Bool:
  match g d:
    case N.Prog{bs, n, _, _, _, _} S.Cpu{pc, _, _, sp, _}:
      U32.is_eq(sp, 1) && Starts.nums(n, Fns(bs), pc)

def Inside(+g: N.Prog, +vs: W.Vars()) -> Data:
  Hp.Ex(S.Cpu, d => Gc.And(S.Vars.cpu(vs, d), {Enters(g, d) == False{} : Bool}))

# The turns
# ---------

# as N.Walk.go, and no turn comes to a function of the program
def Within.go(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match j:
    case 0n:
      Gc.And({hs == Nil{} : N.Halfs()}, Gc.And({w == v : Mm.Buffers}, S.Vars.cpu(vs, d)))
    case 1n+k:
      Gc.Alt(Hp.Ex(W.Vars(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Gc.And(N.Turned(vs, v, ws, u), Inside(g, ws)),
        Gc.And({hs == List.append(&2, N.Half, N.Turn.half(ws, u), gs) : N.Halfs()}, Within.go(k, g, ws, u, d, w, gs)))))), Gc.Alt(Hp.Ex(W.Vars(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(N.Bulk(N.Prog.two(g), vs, v, ws, u), Within.go(k, g, ws, u, d, w, hs)))),
          Hp.Ex(Mm.Buffers, u => Gc.And(N.Break.puts(v, u, N.Prog.two(g)), Within.go(k, g, vs, u, d, w, hs)))))

# as N.Walk.go, and once there is a fork no turn comes to a function of the program
def Since.go(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match j:
    case 0n:
      Within.go(0n, g, vs, v, d, w, hs)
    case 1n+k:
      Gc.Alt(Within.go(1n+k, g, vs, v, d, w, hs), Gc.Alt(Hp.Ex(W.Vars(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(N.Turned(vs, v, ws, u), {N.Turn.half(ws, u) == Nil{} : N.Halfs()}), Since.go(k, g, ws, u, d, w, hs)))),
        Gc.Alt(Hp.Ex(W.Vars(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(N.Bulk(N.Prog.two(g), vs, v, ws, u), Since.go(k, g, ws, u, d, w, hs)))), Hp.Ex(Mm.Buffers, u => Gc.And(N.Break.puts(v, u, N.Prog.two(g)), Since.go(k, g, vs, u, d, w, hs))))))

# as N.Walk
def Since(+j: Nat, +g: N.Prog, +c: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Since.go(j, g, S.Cpu.vars(c, Gr.U(N.Prog.two(g))), v, d, w, hs)

# They are a walk
# ---------------

def within(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Within.go(j, g, vs, v, d, w, hs)) -> N.Walk.go(j, N.Prog.two(g), vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{r, _}, Tuple{e, rest}}}}}}:
      Inl{(ws, (u, (gs, (r, (e, within(k, g, ws, u, d, w, gs, rest))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{b, rest}}}}}:
      Inr{Inl{(ws, (u, (b, within(k, g, ws, u, d, w, hs, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{b, rest}}}}:
      Inr{Inr{(u, (b, within(k, g, vs, u, d, w, hs, rest)))}}

# LEMMA
def walk(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Since.go(j, g, vs, v, d, w, hs)) -> N.Walk.go(j, N.Prog.two(g), vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+(+k) Inl{a}:
      within(1n+k, g, vs, v, d, w, hs, a)
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{r, +e}, rest}}}}}:
      Inl{(ws, (u, (hs, (r, ((%Equal.sym(N.Halfs(), N.Turn.half(ws, u), Nil{}, e) : {hs == List.append(&2, N.Half, _, hs) : N.Halfs()}; {==}), walk(k, g, ws, u, d, w, hs, rest))))))}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{b, rest}}}}}}:
      Inr{Inl{(ws, (u, (b, walk(k, g, ws, u, d, w, hs, rest))))}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{b, rest}}}}}:
      Inr{Inr{(u, (b, walk(k, g, vs, u, d, w, hs, rest)))}}

# One turn longer
# ---------------

def Is.nil(xs: N.Halfs()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# no turn yet
def start(+g: N.Prog, +c: S.Cpu, +v: Mm.Buffers, h: S.Vars.cpu(S.Cpu.vars(c, Gr.U(N.Prog.two(g))), c)) -> Since(0n, g, c, v, c, v, Nil{}):
  ({==}, ({==}, h))

def of.nil(+gs: N.Halfs(), +hs: N.Halfs(), +e: {gs == Nil{} : N.Halfs()}) -> {hs == List.append(&2, N.Half, gs, hs) : N.Halfs()}:
  %Equal.sym(N.Halfs(), gs, Nil{}, e) : {hs == List.append(&2, N.Half, _, hs) : N.Halfs()}
  {==}

def nil.l(a: N.Halfs(), +b: N.Halfs(), +e: {Nil{} == List.append(&2, N.Half, a, b) : N.Halfs()}) -> {a == Nil{} : N.Halfs()}:
  match a e:
    case Nil{} _:
      {==}
    case Con{+x, +r} e:
      K.ft({Con{x, r} == Nil{} : N.Halfs()}, Equal.cong(N.Halfs(), Bool, l => Is.nil(l), Nil{}, Con{x, List.append(&2, N.Half, r, b)}, e))

def nil.r(+a: N.Halfs(), +b: N.Halfs(), +e: {Nil{} == List.append(&2, N.Half, a, b) : N.Halfs()}) -> {Nil{} == b : N.Halfs()}:
  Equal.trans(N.Halfs(), Nil{}, List.append(&2, N.Half, a, b), b, e, Equal.sym(N.Halfs(), b, List.append(&2, N.Half, a, b), of.nil(a, b, nil.l(a, b, e))))

def of.within(j: Nat, +g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Within.go(j, g, vs, v, d, w, hs)) -> Since.go(j, g, vs, v, d, w, hs):
  match j h:
    case 0n h0:
      h0
    case 1n+_ h1:
      Inl{h1}

def Tw(+g: N.Prog) -> Nat:
  N.Prog.two(g)

def none.last(+g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +q: S.Control.is(v, 0, 0), +d2: S.Cpu, +w2: Mm.Buffers, h: Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == Nil{} : N.Halfs()})))) -> Since.go(1n, g, vs, v, d2, w2, Nil{}):
  (+ws, h1) = h
  (r, h2) = h1
  (c, e) = h2
  Inr{Inl{(ws, (w2, (((q, r), e), ({==}, ({==}, c)))))}}

# LEMMA. There was no fork yet, and the turn has none: it may come to any function
def none(j: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +full: Gt.Full(vs), +t: W.Two.is(vs, two), +q: S.Control.is(w, 0, 0), h: Since.go(j, g, vs, v, d, w, Nil{}), f: W.More(two, d, w, d2, w2, Nil{})) ->
  Since.go(1n+j, g, vs, v, d2, w2, Nil{}):
  match j h:
    case 0n Tuple{_, Tuple{+e, c}}:
      %e : Since.go(1n, g, vs, _, d2, w2, Nil{})
      none.last(g, vs, w, q, d2, w2, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{Tuple{y, +r}, _}, Tuple{+e, rest}}}}}}}:
      Inr{Inl{(ws, (u, (((y, r), nil.l(N.Turn.half(ws, u), gs, e)), none(k, g, two, ws, u, d, w, d2, w2, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), q,
        of.within(k, g, ws, u, d, w, Nil{}, (%Equal.sym(N.Halfs(), Nil{}, gs, nil.r(N.Turn.half(ws, u), gs, e)) : Within.go(k, g, ws, u, d, w, _); rest)), f))))}}
    case 1n+(+k) Inl{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, (b, none(k, g, two, ws, u, d, w, d2, w2, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), q, of.within(k, g, ws, u, d, w, Nil{}, rest), f))))}}}
    case 1n+(+k) Inl{Inr{Inr{Tuple{+u, Tuple{b, rest}}}}}:
      Inr{Inr{Inr{(u, (b, none(k, g, two, vs, u, d, w, d2, w2, full, t, q, of.within(k, g, vs, u, d, w, Nil{}, rest), f)))}}}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{y, +r}, e}, rest}}}}}:
      Inr{Inl{(ws, (u, (((y, r), e), none(k, g, two, ws, u, d, w, d2, w2, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), q, rest, f))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, (b, none(k, g, two, ws, u, d, w, d2, w2, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), q, rest, f))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{b, rest}}}}}:
      Inr{Inr{Inr{(u, (b, none(k, g, two, vs, u, d, w, d2, w2, full, t, q, rest, f)))}}}

def more.last(+g: N.Prog, +vs: W.Vars(), +v: Mm.Buffers, +q: S.Control.is(v, 0, 0), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +o: {Enters(g, d2) == False{} : Bool},
  h: Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(vs, v, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == gs : N.Halfs()})))) -> Within.go(1n, g, vs, v, d2, w2, gs):
  (+ws, h1) = h
  (r, h2) = h1
  (+c, +e) = h2
  Inl{(ws, (w2, (Nil{}, (((q, r), (d2, (c, o))), (Equal.trans(N.Halfs(), gs, N.Turn.half(ws, w2), List.append(&2, N.Half, N.Turn.half(ws, w2), Nil{}), Equal.sym(N.Halfs(), N.Turn.half(ws, w2), gs, e), W.app.nil(N.Turn.half(ws, w2))), ({==}, ({==}, c)))))))}

def more.within(j: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: {Enters(g, d2) == False{} : Bool},
  +q: S.Control.is(w, 0, 0), h: Within.go(j, g, vs, v, d, w, hs), f: W.More(two, d, w, d2, w2, gs)) -> Within.go(1n+j, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n Tuple{+e, Tuple{+e2, c}}:
      %Equal.sym(N.Halfs(), hs, Nil{}, e) : Within.go(1n, g, vs, v, d2, w2, List.append(&2, N.Half, _, gs))
      %e2 : Within.go(1n, g, vs, _, d2, w2, gs)
      more.last(g, vs, w, q, d2, w2, gs, o, f(vs)(full)(c)(t))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+ps, Tuple{Tuple{Tuple{y, +r}, i}, Tuple{+e, rest}}}}}}:
      Inl{(ws, (u, (List.append(&2, N.Half, ps, gs), (((y, r), i), ((%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, N.Turn.half(ws, u), ps), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, N.Turn.half(ws, u), List.append(&2, N.Half, ps, gs)) : N.Halfs()}; W.app.app(N.Turn.half(ws, u), ps, gs)),
        more.within(k, g, two, ws, u, d, w, ps, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), o, q, rest, f))))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inl{(ws, (u, (b, more.within(k, g, two, ws, u, d, w, hs, d2, w2, gs, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), o, q, rest, f))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{b, rest}}}}:
      Inr{Inr{(u, (b, more.within(k, g, two, vs, u, d, w, hs, d2, w2, gs, full, t, o, q, rest, f)))}}

# LEMMA. The turn comes to no function of the program: it may have a fork, whatever there was before
def more(j: Nat, +g: N.Prog, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs(), +full: Gt.Full(vs), +t: W.Two.is(vs, two), +o: {Enters(g, d2) == False{} : Bool},
  +q: S.Control.is(w, 0, 0), h: Since.go(j, g, vs, v, d, w, hs), f: W.More(two, d, w, d2, w2, gs)) -> Since.go(1n+j, g, vs, v, d2, w2, List.append(&2, N.Half, hs, gs)):
  match j h:
    case 0n h0:
      Inl{more.within(0n, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, h0, f)}
    case 1n+(+k) Inl{a}:
      Inl{more.within(1n+k, g, two, vs, v, d, w, hs, d2, w2, gs, full, t, o, q, a, f)}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{y, +r}, e}, rest}}}}}:
      Inr{Inl{(ws, (u, (((y, r), e), more(k, g, two, ws, u, d, w, hs, d2, w2, gs, Gt.turn.full(vs, v, ws, u, full, r), W.two.turn(vs, v, ws, u, two, t, r), o, q, rest, f))))}}
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{+b, rest}}}}}}:
      +fw = W.full.bulk(Tw(g), vs, v, ws, u, full, b)
      Inr{Inr{Inl{(ws, (u, (b, more(k, g, two, ws, u, d, w, hs, d2, w2, gs, fw, W.two.marked(Tw(g), vs, v, ws, u, two, t, fw, b), o, q, rest, f))))}}}
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{b, rest}}}}}:
      Inr{Inr{Inr{(u, (b, more(k, g, two, vs, u, d, w, hs, d2, w2, gs, full, t, o, q, rest, f)))}}}

# A turn of a lane keeps the memory of the state
# ==============================================
#
# N.Memory.now of lanes_now.bend in one lemma: keeps of lanes_ground_turn.bend for the checkpoint, and with it the pages of each lane and what the first lane has at all times. Beside Goes a turn shows Grows:
#
#   pages    the memory of each lane ends where that of one of the lanes did, or it has whole pages, as many as the runtime starts with, or more
#   limits   the first lane has its watched frames where they were. Its registers are those from before but for the next new cell, or they have the limit of the turn: that is for a collection, and for the lane that gets more pages
#
#   memory   the lemma
#   calm     Grows when the memory of no lane changes but for the next new cell of one lane

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_memory.bend as Em
import ./lanes_ground.bend as E
import ./lanes_ground_turn.bend as Tu

# What a turn does with the pages
# -------------------------------

# the pages of a memory with the registers e, which has all of its old space
def Paged(+y: Rt.Layout, +e: Gc.Regs) -> Data:
  Gc.And(Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(e) == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))), N.Regs.ends(e))

# the old space and the memory of one of the lanes end where those of the registers e do
def Bounds(e: Gc.Regs, r: Gc.Regs) -> Data:
  match e r:
    case Gc.Regs{_, _, _, _, +top2, _, +end2, _} Gc.Regs{_, _, _, _, +top, _, +end, _}:
      Gc.And({end2 == end : Nat}, {top2 == top : Nat})

def Ended(ss: List<&2, S.Lane>, +e: Gc.Regs) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, rest}:
      Gc.Alt(Bounds(e, r), Ended(rest, e))

def Pages.go(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +y: Rt.Layout) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, rest}:
      Gc.And(Gc.Alt(Ended(ss, r), Paged(y, r)), Pages.go(rest, ss, y))

# the same registers but for the next new cell
def Bumped(+r: Gc.Regs, +r2: Gc.Regs) -> Data:
  Hp.Ex(Nat, a => {r2 == Hp.Regs.at(r, a) : Gc.Regs})

def Limits.go(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>) -> Data:
  match ss ts:
    case Con{S.Lane{_, S.Space{_, _, +base, _, +r, _}}, _} Con{S.Lane{_, S.Space{_, _, +base2, _, +r2, _}}, _}:
      Gc.And({base2 == base : Nat}, Gc.Alt(Bumped(r, r2), Em.First(q, ck, r2)))
    case _ Nil{}:
      Unit
    case Nil{} Con{_, _}:
      Empty

def Grows(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>) -> Data:
  Gc.And(Pages.go(ss2, ss, y), Limits.go(ss, ss2, q, ck))

# The pages
# ---------

def bounds.refl(r: Gc.Regs) -> Bounds(r, r):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      ({==}, {==})

def paged.same(+y: Rt.Layout, e: Gc.Regs, r: Gc.Regs, h: Bounds(e, r), a: Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))), o: N.Regs.ends(r)) -> Paged(y, e):
  match e r h a o:
    case Gc.Regs{_, _, _, _, +top2, _, +end2, _} Gc.Regs{_, _, _, _, +top, _, +end, _} Tuple{x, z} a0 o0:
      %Equal.sym(Nat, end2, end, x) : Gc.And(Hp.Ex(Nat, p => Gc.And({_ == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))), Gc.Le(top2, _))
      %Equal.sym(Nat, top2, top, z) : Gc.And(Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))), Gc.Le(_, end))
      (a0, o0)

def ended.pages(ss: List<&2, S.Lane>, +y: Rt.Layout, +e: Gc.Regs, p: N.Spaces.pages(ss, y), h: Ended(ss, e)) -> Paged(y, e):
  match ss p h:
    case Nil{} _ x:
      match x:
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, _} Tuple{a, Tuple{o, _}} Inl{x}:
      paged.same(y, e, r, x, a, o)
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, +rest} Tuple{_, Tuple{_, t}} Inr{x}:
      ended.pages(rest, y, e, t, x)

def paged.of(+ss: List<&2, S.Lane>, +y: Rt.Layout, +e: Gc.Regs, +p: N.Spaces.pages(ss, y), h: Gc.Alt(Ended(ss, e), Paged(y, e))) -> Paged(y, e):
  match h:
    case Inl{x}:
      ended.pages(ss, y, e, p, x)
    case Inr{x}:
      x

def pages.with(+r: Gc.Regs, +rest: List<&2, S.Lane>, +y: Rt.Layout, a: Paged(y, r), t: N.Spaces.pages(rest, y)) -> Gc.And(Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most())))), Gc.And(N.Regs.ends(r), N.Spaces.pages(rest, y))):
  (b, c) = a
  (b, (c, t))

def pages(ts: List<&2, S.Lane>, +ss: List<&2, S.Lane>, +y: Rt.Layout, +p: N.Spaces.pages(ss, y), h: Pages.go(ts, ss, y)) -> N.Spaces.pages(ts, y):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, +rest} Tuple{a, t}:
      pages.with(r, rest, y, paged.of(ss, y, r, p, a), pages(rest, ss, y, p, t))

# The limit
# ---------

# it does not say where the next new cell goes
def bounds.at(+y: Rt.Layout, lq: Gc.Lim, r: Gc.Regs, +a: Nat, h: Gc.Lim.bounds(y, lq, r)) -> Gc.Lim.bounds(y, lq, Hp.Regs.at(r, a)):
  match lq r h:
    case Gc.Lim.none{} _ _:
      Unit{}
    case Gc.Lim.most{_, _} Gc.Regs{_, _, _, _, _, _, _, _} h0:
      h0

def first.at(q: Ss.Fix, ck: Maybe<&2, Ss.Call>, +r: Gc.Regs, +a: Nat, h: Em.First(q, ck, r)) -> Em.First(q, ck, Hp.Regs.at(r, a)):
  match q ck h:
    case _ Some{_} _:
      Unit{}
    case Ss.Fix{+y, +lq, _, _, _} None{} Tuple{+oks, Tuple{g, b}}:
      (oks, (g, bounds.at(y, lq, r, a, b)))

def first.of(+q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +r: Gc.Regs, +r2: Gc.Regs, +was: Em.First(q, ck, r), h: Gc.Alt(Bumped(r, r2), Em.First(q, ck, r2))) -> Em.First(q, ck, r2):
  match h:
    case Inl{(+a, e)}:
      %Equal.sym(Gc.Regs, r2, Hp.Regs.at(r, a), e) : Em.First(q, ck, _)
      first.at(q, ck, r, a, was)
    case Inr{x}:
      x

def limits(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, h: Limits.go(ss, ts, q, ck), l: N.Root.limits(ss, y, q, ck)) -> N.Root.limits(ts, y, q, ck):
  match ss ts h l:
    case _ Nil{} _ _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, +base, _, +r, _}}, _} Con{S.Lane{_, S.Space{_, _, +base2, _, +r2, _}}, _} Tuple{e, x} Tuple{b, +f}:
      (Equal.trans(Nat, base2, base, Rt.Layout.start(y), e, b), first.of(q, ck, r, r2, f, x))
    case Nil{} Con{_, _} x _:
      match x:

# The lemma
# ---------

def Memory.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+l: Nat -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+m2: H.Mem() -> @+shown2: H.Spots() -> @+notes2: H.Spots() -> @+ss2: List<&2, S.Lane> -> @+v: Mm.Buffers -> @+w: Mm.Buffers -> @+mo: U32 -> @+ck: Maybe<&2, Ss.Call> ->
    Gc.Layout.fine(N.Prog.layout(g)) -> S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}) -> (@+lo: Nat -> Tu.Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2)) -> Grows(N.Prog.layout(g), q, ck, ss, ss2) -> Tu.Spares(ck, N.Prog.layout(g), m, m2) -> E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)) -> Tu.Quiet(N.Prog.layout(g), notes, ss, v, w) ->
      N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck) -> N.Memory.now(g, q, S.Cells{m2, shown2, notes2, ss2}, w, mo, ck)

def memory.go(+g: N.Prog, +q: Ss.Fix, +l: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m2: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +ck: Maybe<&2, Ss.Call>, +fine: Gc.Layout.fine(N.Prog.layout(g)),
  +cells: S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, ss}), go: @+lo: Nat -> Tu.Goes(N.Prog.layout(g), l, lo, mo, m, shown, notes, ss, m2, shown2, notes2, ss2), gr: Grows(N.Prog.layout(g), q, ck, ss, ss2), sp: Tu.Spares(ck, N.Prog.layout(g), m, m2), li: E.Links.same(Tu.Marks(), v, w, N.Prog.two(g)), qu: Tu.Quiet(N.Prog.layout(g), notes, ss, v, w),
  h: N.Memory.now(g, q, S.Cells{m, shown, notes, ss}, v, mo, ck)) -> N.Memory.now(g, q, S.Cells{m2, shown2, notes2, ss2}, w, mo, ck):
  match gr h:
    case Tuple{p, r} Tuple{c, Tuple{+a, b}}:
      (Tu.keeps()(g)(q)(l)(m)(shown)(notes)(ss)(m2)(shown2)(notes2)(ss2)(v)(w)(mo)(ck)(fine)(cells)(go)(sp)(li)(qu)(c), (pages(ss2, ss, N.Prog.layout(g), a, p), limits(ss, ss2, N.Prog.layout(g), q, ck, r, b)))

# LEMMA: a turn that does no more than Goes and Grows keeps the memory of the state
def memory() -> Memory.law():
  +g => +q => +l => +m => +shown => +notes => +ss => +m2 => +shown2 => +notes2 => +ss2 => +v => +w => +mo => +ck => +fine => +cells => go => gr => sp => li => qu => h =>
    memory.go(g, q, l, m, shown, notes, ss, m2, shown2, notes2, ss2, v, w, mo, ck, fine, cells, go, gr, sp, li, qu, h)

# A turn without a collection
# ---------------------------

# the same memory, but the next new cell of each lane may be at another word
def Calm(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>) -> Data:
  match ss ts:
    case Nil{} Nil{}:
      Unit
    case Con{S.Lane{_, S.Space{_, _, +base, _, +r, _}}, rest} Con{S.Lane{_, S.Space{_, _, +base2, _, +r2, _}}, more}:
      Gc.And(Gc.And({base2 == base : Nat}, Bumped(r, r2)), Calm(rest, more))
    case _ _:
      Empty

def bounds.same(r: Gc.Regs, +a: Nat) -> Bounds(Hp.Regs.at(r, a), r):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      ({==}, {==})

def bumped.end(+r: Gc.Regs, +r2: Gc.Regs, h: Bumped(r, r2)) -> Bounds(r2, r):
  (+a, e) = h
  %Equal.sym(Gc.Regs, r2, Hp.Regs.at(r, a), e) : Bounds(_, r)
  bounds.same(r, a)

def ended.more(+x: S.Lane, +ss: List<&2, S.Lane>, +e: Gc.Regs, h: Ended(ss, e)) -> Ended(Con{x, ss}, e):
  match x:
    case S.Lane{_, S.Space{_, _, _, _, _, _}}:
      Inr{h}

def more.if(+x: S.Lane, +ss: List<&2, S.Lane>, +y: Rt.Layout, +e: Gc.Regs, h: Gc.Alt(Ended(ss, e), Paged(y, e))) -> Gc.Alt(Ended(Con{x, ss}, e), Paged(y, e)):
  match h:
    case Inl{a}:
      Inl{ended.more(x, ss, e, a)}
    case Inr{a}:
      Inr{a}

def pages.more(ts: List<&2, S.Lane>, +x: S.Lane, +ss: List<&2, S.Lane>, +y: Rt.Layout, h: Pages.go(ts, ss, y)) -> Pages.go(ts, Con{x, ss}, y):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, +r, _}}, +rest} Tuple{a, t}:
      (more.if(x, ss, y, r, a), pages.more(rest, x, ss, y, t))

def calm.pages(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +y: Rt.Layout, h: Calm(ss, ts)) -> Pages.go(ts, ss, y):
  match ss ts h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{S.Lane{+l, S.Space{+s0, +l0, +base, +o0, +r, +y0}}, +rest} Con{S.Lane{_, S.Space{_, _, _, _, +r2, _}}, +more} Tuple{Tuple{_, b}, t}:
      (Inl{Inl{bumped.end(r, r2, b)}}, pages.more(more, S.Lane{l, S.Space{s0, l0, base, o0, r, y0}}, rest, y, calm.pages(rest, more, y, t)))
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

def calm.limits(ss: List<&2, S.Lane>, ts: List<&2, S.Lane>, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, h: Calm(ss, ts)) -> Limits.go(ss, ts, q, ck):
  match ss ts h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Con{S.Lane{_, S.Space{_, _, _, _, _, _}}, _} Tuple{Tuple{e, b}, _}:
      (e, Inl{b})
    case Nil{} Con{_, _} e:
      match e:
    case Con{_, _} Nil{} e:
      match e:

# LEMMA: most turns are so
def calm(+y: Rt.Layout, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +ss: List<&2, S.Lane>, +ss2: List<&2, S.Lane>, +h: Calm(ss, ss2)) -> Grows(y, q, ck, ss, ss2):
  (calm.pages(ss, ss2, y, h), calm.limits(ss, ss2, q, ck, h))

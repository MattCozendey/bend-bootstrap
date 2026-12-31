# What the first lane did in a turn that stays in its call
# ========================================================
#
# A turn in the middle of a call changes neither the list of tasks nor a word that counts (Same). Then Step of ./lanes_went.bend needs only that the first lane has fewer turns left in its call; for another lane, as many. LEMMA step.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St
import ./lanes_went_still.bend as Sl

def Mu() -> Data:
  Maybe<&2, U32>

# The words that count
# --------------------

# as Same of ./lanes_went_still.bend, for a lane that writes cells: no buffer got longer, and no record of an offer of a says now that its work was lost
def Same(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Wr.Size(v, 1) == Wr.Size(u, 1) : Mu()}, Gc.And({Wr.Size(v, 2) == Wr.Size(u, 2) : Mu()}, Gc.And({Me.Read(v, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Mu()}, {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}))),
    Gc.And(Gc.And(Sl.Keeps(two, v, u, G.At.mode()), Gc.And(Sl.Keeps(two, v, u, G.At.class()), Sl.Keeps(two, v, u, G.At.less()))),
      Gc.And(Sl.Keeps(two, v, u, G.At.last()), Gc.And(Sl.Keeps(two, v, u, G.At.idle()), Gc.And(Sl.Keeps(two, v, u, G.At.ground()), Sl.Keeps(two, v, u, G.At.short()))))))

def Rooms(b: Mu()) -> Nat:
  Nat.sub(Nat.mul(N.Pages.most(), 16384n), Sl.Num(b))

def Before(+a: S.All, +md: Nat, +m: Mu(), +f: Mu(), +pg: Mu(), +cl: Nat, +ls: Nat) -> W.Nats():
  [W.Again(a, Sl.Off(md)), W.Root(a, p => W.Point.live(p)), Bool.pick(Nat, Sl.Off(md), 0n, 1n), Rooms(m), Rooms(f), Nat.sub(N.Pages.most(), Sl.Num(pg)), Nat.sub(3n, cl), Nat.sub(6n, ls)]

def before.eq(+a: S.All, +md: Nat, +m: Mu(), +f: Mu(), +pg: Mu(), +cl: Nat, +ls: Nat, +md1: Nat, +m1: Mu(), +f1: Mu(), +pg1: Mu(), +cl1: Nat, +ls1: Nat,
  a1: {md == md1 : Nat}, a2: {m == m1 : Mu()}, a3: {f == f1 : Mu()}, a4: {pg == pg1 : Mu()}, a5: {cl == cl1 : Nat}, a6: {ls == ls1 : Nat}) -> {Before(a, md, m, f, pg, cl, ls) == Before(a, md1, m1, f1, pg1, cl1, ls1) : W.Nats()}:
  %a1 : {Before(a, md, m, f, pg, cl, ls) == Before(a, _, m1, f1, pg1, cl1, ls1) : W.Nats()}
  %a2 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, _, f1, pg1, cl1, ls1) : W.Nats()}
  %a3 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, _, pg1, cl1, ls1) : W.Nats()}
  %a4 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, _, cl1, ls1) : W.Nats()}
  %a5 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, pg, _, ls1) : W.Nats()}
  %a6 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, pg, cl, _) : W.Nats()}
  {==}

def before(+two: Nat, +a: S.All, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u)) -> {W.Before(two, a, v) == W.Before(two, a, u) : W.Nats()}:
  match h:
    case Tuple{Tuple{b1, Tuple{b2, Tuple{pg, _}}}, Tuple{Tuple{md, Tuple{cl, ls}}, _}}:
      before.eq(a, W.At(two, v, G.At.mode()), Wr.Size(v, 1), Wr.Size(v, 2), Me.Read(v, 0, G.Pages.all()), W.At(two, v, G.At.class()), W.At(two, v, G.At.less()),
        W.At(two, u, G.At.mode()), Wr.Size(u, 1), Wr.Size(u, 2), Me.Read(u, 0, G.Pages.all()), W.At(two, u, G.At.class()), W.At(two, u, G.At.less()),
        Sl.num(two, v, u, G.At.mode(), md), b1, b2, pg, Sl.num(two, v, u, G.At.class(), cl), Sl.num(two, v, u, G.At.less(), ls))

def place(+two: Nat, +a: S.All, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u)) -> {W.Place(two, a, v) == W.Place(two, a, u) : W.Nats()}:
  match h:
    case Tuple{_, Tuple{Tuple{md, _}, Tuple{la, Tuple{_, Tuple{_, sh}}}}}:
      Sl.place(two, a, v, u, Sl.mode.eq(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode()), W.At(two, u, G.At.last()), W.At(two, u, G.At.mode()), Sl.num(two, v, u, G.At.last(), la), Sl.num(two, v, u, G.At.mode(), md)), Sl.num(two, v, u, G.At.short(), sh))

def idle(+two: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u)) -> {W.At(two, v, G.At.idle()) == W.At(two, u, G.At.idle()) : Nat}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{i, _}}}}:
      Sl.num(two, v, u, G.At.idle(), i)

def after(+two: Nat, +a: S.All, +r: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u)) -> {W.After(two, a, r, v) == W.After(two, a, r, u) : W.Nats()}:
  Equal.cong(Nat, W.Nats(), x => Sl.After(a, r, x), W.At(two, v, G.At.idle()), W.At(two, u, G.At.idle()), idle(two, b, v, u, h))

# the turns left are the last part of the number
def Last(+x: Nat, +y: Nat, +r: Nat) -> W.Nats():
  [x, y, r]

def last.of(+x: Nat, +y: Nat, +r: Nat, +q: Nat, h: Gc.Le(1n+q, r)) -> W.Lex(Last(x, y, r), Last(x, y, q), W.No()):
  Inr{({==}, Inr{({==}, Inl{h})})}

def after.falls(+two: Nat, +a: S.All, +r: Nat, +q: Nat, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u), f: Gc.Le(1n+q, r)) -> W.Lex(W.After(two, a, r, v), W.After(two, a, q, u), W.No()):
  %idle(two, b, v, u, h) : W.Lex(W.After(two, a, r, v), Sl.After(a, q, _), W.No())
  last.of(W.Hand.of(a, W.At(two, v, G.At.idle())), W.Passes(N.All.tasks(a)), r, q, f)

# What the others see
# -------------------

def seen(+two: Nat, +a: S.All, +b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, b, v, u)) -> {W.Seen(two, a, v) == W.Seen(two, a, u) : S.All}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{gd, _}}}}}:
      Equal.cong(Nat, S.All, x => Bool.pick(S.All, Nat.is_eq(x, U32.to_nat(0)), S.All.back(a), a), W.At(two, v, G.At.ground()), W.At(two, u, G.At.ground()), Sl.num(two, v, u, G.At.ground(), gd))

def lost.back(a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}) -> {W.Lost(S.All.back(a), v) == W.Lost(S.All.back(a), u) : W.Nats()}:
  match a h:
    case S.All{_, _, Some{_}} _:
      {==}
    case S.All{_, _, None{}} h:
      h

def lost.pick(b: Bool, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}) -> {W.Lost(Bool.pick(S.All, b, S.All.back(a), a), v) == W.Lost(Bool.pick(S.All, b, S.All.back(a), a), u) : W.Nats()}:
  match b:
    case True{}:
      lost.back(a, v, u, h)
    case False{}:
      h

def lost(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, a, v, u)) -> {W.Lost(W.Seen(two, a, v), v) == W.Lost(W.Seen(two, a, v), u) : W.Nats()}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, e}}}, _}:
      lost.pick(W.At.is(two, v, G.At.ground(), 0), a, v, u, e)

def once.back(a: S.All, h: S.All.once(a)) -> S.All.once(S.All.back(a)):
  match a h:
    case S.All{_, _, Some{_}} _:
      ({==}, (Unit{}, ({==}, ({==}, {==}))))
    case S.All{_, _, None{}} h:
      h

def once.pick(b: Bool, +a: S.All, h: S.All.once(a)) -> S.All.once(Bool.pick(S.All, b, S.All.back(a), a)):
  match b:
    case True{}:
      once.back(a, h)
    case False{}:
      h

# The step
# --------

def grown(+b: S.All, +v: Mm.Buffers, +u: Mm.Buffers, e: {W.Lost(b, v) == W.Lost(b, u) : W.Nats()}) -> St.Grown(W.Had(b, W.Lost(b, v)), W.Had(b, W.Lost(b, u))):
  %e : St.Grown(W.Had(b, W.Lost(b, v)), W.Had(b, _))
  Sl.grown.all(W.Had(b, W.Lost(b, v)))

# the first lane has fewer turns left, another one does not count them
def Turns(l: Nat, +r: Nat, +q: Nat) -> Data:
  match l:
    case 0n:
      Gc.Le(1n+q, r)
    case 1n+_:
      {r == q : Nat}

def Jobs(+bl: S.Blocks(), +two: Nat, +b: S.All, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(W.Jobs.fell(bl, b, W.Lost(b, v), b, W.Lost(b, u)), W.Lex(W.After(two, b, r, v), W.After(two, b, q, u), W.No()))

def step.of(l: Nat, +g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +b: S.All, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(b), +h: Same(N.Prog.two(g), a, v, u),
  +gr: St.Grown(W.Had(b, W.Lost(b, v)), W.Had(b, W.Lost(b, u))), +rt: W.Root.went(N.All.tasks(b), N.All.tasks(b), N.Prog.blocks(g), W.Had(b, W.Lost(b, v)), W.Had(b, W.Lost(b, u)), 0n), f: Turns(l, r, q)) -> W.Step(Nat.is_eq(l, 0n), N.Turn{g, x, s, r0, e, w}, b, r, v, b, q, u):
  match l f:
    case 0n f:
      +two = {N.Prog.two(g) : Nat}
      +bl = {N.Prog.blocks(g) : S.Blocks()}
      Inr{(0n, (rt, ((o, Sl.jobs(bl, b, v, u, gr)), Sl.lex(W.Before(two, b, v), W.Before(two, b, u), Gc.Alt(Gc.Le(1n, 0n), W.Lex(W.Place(two, b, v), W.Place(two, b, u), Jobs(bl, two, b, r, q, v, u))), before(two, b, a, v, u, h),
        Inr{Sl.lex(W.Place(two, b, v), W.Place(two, b, u), Jobs(bl, two, b, r, q, v, u), place(two, b, a, v, u, h), Inr{after.falls(two, b, r, q, a, v, u, h, f)})}))))}
    case 1n+_ +f:
      +two = {N.Prog.two(g) : Nat}
      (rt, ((o, Sl.jobs(N.Prog.blocks(g), b, v, u, gr)), ({==}, (before(two, b, a, v, u, h), (place(two, b, a, v, u, h), (%f : {W.After(two, b, r, v) == W.After(two, b, _, u) : W.Nats()}; after(two, b, r, a, v, u, h)))))))

# LEMMA. a: what the lanes do, before the turn and after it
def step(+l: Nat, t: N.Turn, +a: S.All, +r: Nat, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(a), +h: Same(N.Turn.two(t), a, v, u), f: Turns(l, r, q)) -> W.Step(Nat.is_eq(l, 0n), t, W.Seen(N.Turn.two(t), a, v), r, v, W.Seen(N.Turn.two(t), a, u), q, u):
  match t h:
    case N.Turn{+g, +x, +s, +r0, +e, +w} +h:
      +two = {N.Prog.two(g) : Nat}
      +b = {W.Seen(two, a, v) : S.All}
      +ob = {once.pick(W.At.is(two, v, G.At.ground(), 0), a, o) : S.All.once(W.Seen(two, a, v))}
      +gr = {grown(b, v, u, lost(two, a, v, u, h)) : St.Grown(W.Had(b, W.Lost(b, v)), W.Had(b, W.Lost(b, u)))}
      %seen(two, a, a, v, u, h) : W.Step(Nat.is_eq(l, 0n), N.Turn{g, x, s, r0, e, w}, W.Seen(two, a, v), r, v, _, q, u)
      step.of(l, g, x, s, r0, e, w, a, b, r, q, v, u, ob, h, gr, St.root.stays(N.All.tasks(b), N.All.tasks(b), N.Prog.blocks(g), W.Had(b, W.Lost(b, v)), W.Had(b, W.Lost(b, u)), Sl.root(N.All.tasks(b), Sl.lead(b, ob)), gr), f)

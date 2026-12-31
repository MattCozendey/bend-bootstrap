# What a lane did stays so when it ends
# ======================================
#
# For End.law of ./lanes_lane.bend. At its end a lane writes its board and its bank, and the first lane writes what the others and the host read. None of this is a word of the number (./lanes_went.bend), but At.short of the first lane: it
# goes from 1 to 2 when the lane asks the host for memory, and that is progress. FACT still: so Went up to the save of the lane gives Went up to its end, for the same number of the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as Wr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as W
import ./lanes_went_steps.bend as St

def Keeps(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32) -> Data:
  {S.Link(v, two, i) == S.Link(u, two, i) : Maybe<&2, U32>}

# the memory and the arrays, the pages, and the words of the first lane that count, but At.short
def Same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sc.Buffer.same(v, u, 1), Gc.And(Sc.Buffer.same(v, u, 2), {Me.Read(v, 0, G.Pages.all()) == Me.Read(u, 0, G.Pages.all()) : Maybe<&2, U32>})), Gc.And(Gc.And(Keeps(two, v, u, G.At.mode()), Gc.And(Keeps(two, v, u, G.At.class()), Keeps(two, v, u, G.At.less()))),
    Gc.And(Keeps(two, v, u, G.At.last()), Gc.And(Keeps(two, v, u, G.At.idle()), Keeps(two, v, u, G.At.ground())))))

# At.short stays, or the first lane asks for memory
def Asks(+l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Keeps(two, v, u, G.At.short()), Gc.And({l == 0n : Nat}, Gc.And(S.Link.is(v, two, G.At.short(), 1), S.Link.is(u, two, G.At.short(), 2))))

def Num(x: Maybe<&2, U32>) -> Nat:
  U32.to_nat(Maybe.default(&2, U32, x, 0))

def num(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, h: Keeps(two, v, u, i)) -> {W.At(two, v, i) == W.At(two, u, i) : Nat}:
  Equal.cong(Maybe<&2, U32>, Nat, x => Num(x), S.Link(v, two, i), S.Link(u, two, i), h)

# The parts, by the numbers that they read
# ----------------------------------------

def Off(+md: Nat) -> Bool:
  Nat.is_eq(md, U32.to_nat(G.Mode.off()))

def Rooms(b: Maybe<&2, Mm.Buffer>) -> Nat:
  Nat.sub(Nat.mul(N.Pages.most(), 16384n), Num(Wr.Size.of(b)))

def Before(+a: S.All, +md: Nat, +m: Maybe<&2, Mm.Buffer>, +f: Maybe<&2, Mm.Buffer>, +pg: Maybe<&2, U32>, +cl: Nat, +ls: Nat) -> W.Nats():
  [W.Again(a, Off(md)), W.Root(a, p => W.Point.live(p)), Bool.pick(Nat, Off(md), 0n, 1n), Rooms(m), Rooms(f), Nat.sub(N.Pages.most(), Num(pg)), Nat.sub(3n, cl), Nat.sub(6n, ls)]

def before.is(+two: Nat, +a: S.All, +v: Mm.Buffers) -> {W.Before(two, a, v) == Before(a, W.At(two, v, G.At.mode()), Mm.Buffers.at(v, 1), Mm.Buffers.at(v, 2), Me.Read(v, 0, G.Pages.all()), W.At(two, v, G.At.class()), W.At(two, v, G.At.less())) : W.Nats()}:
  {==}

def before.eq(+a: S.All, +md: Nat, +m: Maybe<&2, Mm.Buffer>, +f: Maybe<&2, Mm.Buffer>, +pg: Maybe<&2, U32>, +cl: Nat, +ls: Nat, +md1: Nat, +m1: Maybe<&2, Mm.Buffer>, +f1: Maybe<&2, Mm.Buffer>, +pg1: Maybe<&2, U32>, +cl1: Nat, +ls1: Nat,
  a1: {md == md1 : Nat}, a2: {m == m1 : Maybe<&2, Mm.Buffer>}, a3: {f == f1 : Maybe<&2, Mm.Buffer>}, a4: {pg == pg1 : Maybe<&2, U32>}, a5: {cl == cl1 : Nat}, a6: {ls == ls1 : Nat}) -> {Before(a, md, m, f, pg, cl, ls) == Before(a, md1, m1, f1, pg1, cl1, ls1) : W.Nats()}:
  %a1 : {Before(a, md, m, f, pg, cl, ls) == Before(a, _, m1, f1, pg1, cl1, ls1) : W.Nats()}
  %a2 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, _, f1, pg1, cl1, ls1) : W.Nats()}
  %a3 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, _, pg1, cl1, ls1) : W.Nats()}
  %a4 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, _, cl1, ls1) : W.Nats()}
  %a5 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, pg, _, ls1) : W.Nats()}
  %a6 : {Before(a, md, m, f, pg, cl, ls) == Before(a, md, m, f, pg, cl, _) : W.Nats()}
  {==}

def before(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {W.Before(two, a, v) == W.Before(two, a, u) : W.Nats()}:
  match h:
    case Tuple{Tuple{b1, Tuple{b2, pg}}, Tuple{Tuple{md, Tuple{cl, ls}}, _}}:
      before.eq(a, W.At(two, v, G.At.mode()), Mm.Buffers.at(v, 1), Mm.Buffers.at(v, 2), Me.Read(v, 0, G.Pages.all()), W.At(two, v, G.At.class()), W.At(two, v, G.At.less()),
        W.At(two, u, G.At.mode()), Mm.Buffers.at(u, 1), Mm.Buffers.at(u, 2), Me.Read(u, 0, G.Pages.all()), W.At(two, u, G.At.class()), W.At(two, u, G.At.less()),
        num(two, v, u, G.At.mode(), md), b1, b2, pg, num(two, v, u, G.At.class(), cl), num(two, v, u, G.At.less(), ls))

def Mode(+ls: Nat, +md: Nat) -> Nat:
  W.Mode(Nat.is_eq(ls, U32.to_nat(2)), md)

def mode.eq(+ls: Nat, +md: Nat, +ls1: Nat, +md1: Nat, a: {ls == ls1 : Nat}, b: {md == md1 : Nat}) -> {Mode(ls, md) == Mode(ls1, md1) : Nat}:
  %a : {Mode(ls, md) == Mode(_, md1) : Nat}
  %b : {Mode(ls, md) == Mode(ls, _) : Nat}
  {==}

def mode(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {Mode(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode())) == Mode(W.At(two, u, G.At.last()), W.At(two, u, G.At.mode())) : Nat}:
  match h:
    case Tuple{_, Tuple{Tuple{md, _}, Tuple{la, _}}}:
      mode.eq(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode()), W.At(two, u, G.At.last()), W.At(two, u, G.At.mode()), num(two, v, u, G.At.last(), la), num(two, v, u, G.At.mode(), md))

def Place(+m: Nat, +sh: Nat, +p: Nat) -> W.Nats():
  [m, Nat.sub(3n, sh), p]

def place(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, m: {Mode(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode())) == Mode(W.At(two, u, G.At.last()), W.At(two, u, G.At.mode())) : Nat}, s: {W.At(two, v, G.At.short()) == W.At(two, u, G.At.short()) : Nat}) ->
  {W.Place(two, a, v) == W.Place(two, a, u) : W.Nats()}:
  +p = {W.Root(a, p => W.Point.parked(p)) : Nat}
  +mv = {Mode(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode())) : Nat}
  %m : {Place(mv, W.At(two, v, G.At.short()), p) == Place(_, W.At(two, u, G.At.short()), p) : W.Nats()}
  %s : {Place(mv, W.At(two, v, G.At.short()), p) == Place(mv, _, p) : W.Nats()}
  {==}

def After(+a: S.All, +r: Nat, +i: Nat) -> W.Nats():
  [W.Hand.of(a, i), W.Passes(N.All.tasks(a)), r]

def after(+two: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {W.After(two, a, r, v) == W.After(two, a, r, u) : W.Nats()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{i, _}}}}:
      Equal.cong(Nat, W.Nats(), x => After(a, r, x), W.At(two, v, G.At.idle()), W.At(two, u, G.At.idle()), num(two, v, u, G.At.idle(), i))

# The records are the same
# ------------------------

def Lost.at(b: Maybe<&2, Mm.Buffer>, +id: Nat, +i: U32) -> Nat:
  Num(Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, U32.add(Ls.At(id), i))))

def Is.lost(+b: Maybe<&2, Mm.Buffer>, +id: Nat) -> Bool:
  Bool.or(Nat.is_eq(Lost.at(b, id, 2), 3n), Nat.is_eq(Lost.at(b, id, 3), 3n))

def is.lost(+v: Mm.Buffers, +u: Mm.Buffers, +id: Nat, h: Sc.Buffer.same(v, u, 1)) -> {W.Is.lost(v, id) == W.Is.lost(u, id) : Bool}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Bool, b => Is.lost(b, id), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), h)

def lost.of(ids: W.Nats(), +v: Mm.Buffers, +u: Mm.Buffers, +h: Sc.Buffer.same(v, u, 1)) -> {W.Lost.of(ids, v) == W.Lost.of(ids, u) : W.Nats()}:
  match ids:
    case Nil{}:
      {==}
    case Con{+id, +rest}:
      %is.lost(v, u, id, h) : {W.Lost.of(Con{id, rest}, v) == Bool.pick(W.Nats(), _, Con{id, W.Lost.of(rest, u)}, W.Lost.of(rest, u)) : W.Nats()}
      %lost.of(rest, v, u, h) : {W.Lost.of(Con{id, rest}, v) == Bool.pick(W.Nats(), W.Is.lost(v, id), Con{id, _}, _) : W.Nats()}
      {==}

def lost(a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, +h: Sc.Buffer.same(v, u, 1)) -> {W.Lost(a, v) == W.Lost(a, u) : W.Nats()}:
  match a:
    case S.All{ts, _, _}:
      lost.of(S.Tasks.wants(ts), v, u, h)

# Nobody moved
# ------------

def grown.up(xs: St.Ids(), +ys: St.Ids(), +y: Nat, h: St.Grown(xs, ys)) -> St.Grown(xs, Con{y, ys}):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, b}:
      ((%Equal.sym(Bool, S.Nats.has(ys, x), True{}, a) : {Bool.or(Nat.is_eq(x, y), _) == True{} : Bool}; K.or.t(Nat.is_eq(x, y))), grown.up(rest, ys, y, b))

def grown.all(xs: St.Ids()) -> St.Grown(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      ((%Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)) : {Bool.or(_, S.Nats.has(rest, x)) == True{} : Bool}; {==}), grown.up(rest, rest, x, grown.all(rest)))

def root(ts: W.Tasks(), h: S.Tasks.lead(ts)) -> St.Same.root(ts, ts):
  match ts h:
    case Nil{} h:
      Empty.absurd(St.Same.root(Nil{}, Nil{}), h)
    case Con{+t, _} _:
      {==}

def lead(a: S.All, h: S.All.once(a)) -> S.Tasks.lead(N.All.tasks(a)):
  match a h:
    case S.All{_, _, _} Tuple{x, _}:
      x

# THE END OF A LANE, for one that writes At.short, or not
# -------------------------------------------------------

def grown(+a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Sc.Buffer.same(v, u, 1)) -> St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u))):
  %lost(a, v, u, h) : St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, _))
  grown.all(W.Had(a, W.Lost(a, v)))

def jobs(+bl: S.Blocks(), +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, g: St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)))) -> St.Jobs(bl, a, v, a, u):
  St.stay(S.Tasks.rest(N.All.tasks(a)), bl, S.Tasks.rest(N.All.tasks(a)), W.Free(a, W.Lost(a, v)), W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)), St.among.all(S.Tasks.rest(N.All.tasks(a))), g)

def first(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> Sc.Buffer.same(v, u, 1):
  match h:
    case Tuple{Tuple{b1, _}, _}:
      b1

# nothing that counts
def quiet(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(a), +h: Same(N.Prog.two(g), v, u), sh: Keeps(N.Prog.two(g), v, u, G.At.short())) -> W.Went(N.Turn{g, x, s, r0, e, w}, 1n+l, a, r, v, a, r, u):
  +two = {N.Prog.two(g) : Nat}
  +gr = {grown(a, v, u, first(two, v, u, h)) : St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)))}
  St.quiet(g, x, s, r0, e, w, l, a, r, v, a, u, root(N.All.tasks(a), lead(a, o)), gr, o, jobs(N.Prog.blocks(g), a, v, u, gr), before(two, a, v, u, h), place(two, a, v, u, mode(two, v, u, h), num(two, v, u, G.At.short(), sh)), after(two, a, r, v, u, h))

def lex.same(xs: W.Nats(), -more: Data, h: more) -> W.Lex(xs, xs, more):
  match xs:
    case Nil{}:
      h
    case Con{+x, rest}:
      Inr{({==}, lex.same(rest, more, h))}

# the parts before are the same
def lex(+xs: W.Nats(), +ys: W.Nats(), -more: Data, e: {xs == ys : W.Nats()}, h: more) -> W.Lex(xs, ys, more):
  %e : W.Lex(xs, _, more)
  lex.same(xs, more, h)

def falls(+m: Nat, +n: Nat, +p: Nat, +s: Nat, +t: Nat, -more: Data, e: {m == n : Nat}, a: {s == 1n : Nat}, b: {t == 2n : Nat}) -> W.Lex(Place(m, s, p), Place(n, t, p), more):
  %Equal.sym(Nat, s, 1n, a) : W.Lex(Place(m, _, p), Place(n, t, p), more)
  %Equal.sym(Nat, t, 2n, b) : W.Lex(Place(m, 1n, p), Place(n, _, p), more)
  Inr{(e, Inl{{==}})}

# what counts less than At.short
def More(+two: Nat, +bl: S.Blocks(), +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(W.Jobs.fell(bl, a, W.Lost(a, v), a, W.Lost(a, u)), W.Lex(W.After(two, a, r, v), W.After(two, a, r, u), W.No()))

# the first lane asks for memory
def asks(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +a: S.All, +r: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(a), +h: Same(N.Prog.two(g), v, u), p: S.Link.is(v, N.Prog.two(g), G.At.short(), 1), q: S.Link.is(u, N.Prog.two(g), G.At.short(), 2)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, 0n, a, r, v, a, r, u):
  +two = {N.Prog.two(g) : Nat}
  +bl = {N.Prog.blocks(g) : S.Blocks()}
  +gr = {grown(a, v, u, first(two, v, u, h)) : St.Grown(W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)))}
  +f = {falls(Mode(W.At(two, v, G.At.last()), W.At(two, v, G.At.mode())), Mode(W.At(two, u, G.At.last()), W.At(two, u, G.At.mode())), W.Root(a, p => W.Point.parked(p)), W.At(two, v, G.At.short()), W.At(two, u, G.At.short()), More(two, bl, a, r, v, u), mode(two, v, u, h),
    Equal.cong(Maybe<&2, U32>, Nat, x => Num(x), S.Link(v, two, G.At.short()), Some{1}, p), Equal.cong(Maybe<&2, U32>, Nat, x => Num(x), S.Link(u, two, G.At.short()), Some{2}, q)) : W.Lex(W.Place(two, a, v), W.Place(two, a, u), More(two, bl, a, r, v, u))}
  St.forth(g, x, s, r0, e, w, 0n, a, r, v, a, r, u, St.root.stays(N.All.tasks(a), N.All.tasks(a), bl, W.Had(a, W.Lost(a, v)), W.Had(a, W.Lost(a, u)), root(N.All.tasks(a), lead(a, o)), gr), o, jobs(bl, a, v, u, gr),
    lex(W.Before(two, a, v), W.Before(two, a, u), Gc.Alt(Gc.Le(1n, 0n), W.Lex(W.Place(two, a, v), W.Place(two, a, u), More(two, bl, a, r, v, u))), before(two, a, v, u, h), Inr{f}))

# What the others see
# -------------------

def seen(+two: Nat, +a: S.All, +v: Mm.Buffers, +u: Mm.Buffers, h: Same(two, v, u)) -> {W.Seen(two, a, v) == W.Seen(two, a, u) : S.All}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, gd}}}}:
      Equal.cong(Nat, S.All, x => Bool.pick(S.All, Nat.is_eq(x, U32.to_nat(0)), S.All.back(a), a), W.At(two, v, G.At.ground()), W.At(two, u, G.At.ground()), num(two, v, u, G.At.ground(), gd))

# LEMMA: one more step, of any lane, that is no progress
def then.quiet(l: Nat, +t: N.Turn, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: W.Went(t, l, a, r, bs, b, q, v), k: W.Went(t, 1n, b, q, v, b, q, u)) -> W.Went(t, l, a, r, bs, b, q, u):
  match l:
    case 0n:
      W.first.then(1n, t, a, r, bs, b, q, v, b, q, u, h, k)
    case 1n+(+m):
      W.other.then(m, t, a, r, bs, b, q, v, b, q, u, h, k)

def still.of(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(b), +h: Same(N.Prog.two(g), v, u), k: Asks(l, N.Prog.two(g), v, u), m: W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, b, q, v)) ->
  W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, b, q, u):
  match k:
    case Inl{sh}:
      then.quiet(l, N.Turn{g, x, s, r0, e, w}, a, r, bs, b, q, v, u, m, quiet(g, x, s, r0, e, w, 0n, b, q, v, u, o, h, sh))
    case Inr{Tuple{+z, Tuple{c, d}}}:
      %Equal.sym(Nat, l, 0n, z) : W.Went(N.Turn{g, x, s, r0, e, w}, _, a, r, bs, b, q, u)
      W.first.then(0n, N.Turn{g, x, s, r0, e, w}, a, r, bs, b, q, v, b, q, u, (%z : W.Went(N.Turn{g, x, s, r0, e, w}, _, a, r, bs, b, q, v); m), asks(g, x, s, r0, e, w, b, q, v, u, o, h, c, d))

# FACT: as After of ./lanes_lane.bend has it. b: what the lanes do now, v: the words when the lane has saved, u: those at its end
def still(+g: N.Prog, +x: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +b: S.All, +q: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +o: S.All.once(W.Seen(N.Prog.two(g), b, v)), +h: Same(N.Prog.two(g), v, u), k: Asks(l, N.Prog.two(g), v, u),
  m: W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, W.Seen(N.Prog.two(g), b, v), q, v)) -> W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, W.Seen(N.Prog.two(g), b, u), q, u):
  %seen(N.Prog.two(g), b, v, u, h) : W.Went(N.Turn{g, x, s, r0, e, w}, l, a, r, bs, _, q, u)
  still.of(g, x, s, r0, e, w, l, a, r, bs, W.Seen(N.Prog.two(g), b, v), q, v, u, o, h, k, m)

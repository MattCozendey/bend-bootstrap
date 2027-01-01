# The measure does not see another tree of the same words
# =======================================================
#
# LEMMA since: Since of ./lanes_lane.bend for the memory w that has the words of u (./lanes_ghost.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sg
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_boots.bend as Bo
import ./lanes_ghost.bend as Gh
import ./lanes_gives_went.bend as Gw
import ./lanes_lane.bend as La
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nx
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We
import ./lanes_went_steps.bend as Ws
import ./lanes_went_still.bend as Sl

def Mu() -> Data:
  Maybe<&2, U32>

def linked(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +h: Gh.Only(u, w)) -> Lo.Link.same(two, u, w, i):
  +j = U32.add(Gr.U(Sg.Slice.links(two)), i)
  Equal.sym(Mu(), Me.Read(w, 0, j), Me.Read(u, 0, j), Gh.same(u, w, 0, j, Gh.control(u, w, h)))

def size(+u: Mm.Buffers, +w: Mm.Buffers, h: Gh.Only(u, w)) -> Gc.And({W.Size(u, 1) == W.Size(w, 1) : Mu()}, {W.Size(u, 2) == W.Size(w, 2) : Mu()}):
  match h:
    case Tuple{_, Tuple{Tuple{s, _}, Tuple{+c, _}}}:
      (s, Equal.sym(Mu(), W.Size(w, 2), W.Size(u, 2), Gh.size.same(u, w, 2, c)))

def sizes(+u: Mm.Buffers, +w: Mm.Buffers, h: Gh.Only(u, w)) -> Bo.Sizes(u, w):
  match h:
    case Tuple{+a, Tuple{Tuple{+s, _}, Tuple{+c, +d}}}:
      (Gh.size.same(u, w, 0, a), (Equal.sym(Mu(), W.Size(u, 1), W.Size(w, 1), s), (Gh.size.same(u, w, 2, c), Gh.size.same(u, w, 3, d))))

def quiet(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Gh.Only(u, w)) -> Lo.Quiet(two, u, w):
  ((linked(two, u, w, G.At.mode(), h), (linked(two, u, w, G.At.class(), h), (linked(two, u, w, G.At.less(), h), (linked(two, u, w, G.At.last(), h), (linked(two, u, w, G.At.short(), h), linked(two, u, w, G.At.idle(), h)))))),
    (Equal.sym(Mu(), Me.Read(w, 0, G.Pages.all()), Me.Read(u, 0, G.Pages.all()), Gh.same(u, w, 0, G.Pages.all(), Gh.control(u, w, h))), size(u, w, h)))

# The offers that are lost
# ------------------------

def note(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +h: Gh.Only(u, w)) -> {We.Note.at(u, id, i) == We.Note.at(w, id, i) : Nat}:
  Equal.cong(Mu(), Nat, x => U32.to_nat(Maybe.default(&2, U32, x, 0)), Me.Read(u, 1, U32.add(Ls.At(id), i)), Me.Read(w, 1, U32.add(Ls.At(id), i)), Gh.read(u, w, U32.add(Ls.At(id), i), h))

def is.lost(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +h: Gh.Only(u, w)) -> {We.Is.lost(u, id) == We.Is.lost(w, id) : Bool}:
  %note(u, w, id, 2, h) : {We.Is.lost(u, id) == Bool.or(Nat.is_eq(_, 3n), Nat.is_eq(We.Note.at(w, id, 3), 3n)) : Bool}
  %note(u, w, id, 3, h) : {We.Is.lost(u, id) == Bool.or(Nat.is_eq(We.Note.at(u, id, 2), 3n), Nat.is_eq(_, 3n)) : Bool}
  {==}

def losts(ids: We.Nats(), +u: Mm.Buffers, +w: Mm.Buffers, +h: Gh.Only(u, w)) -> Gw.Losts(ids, u, w):
  match ids:
    case Nil{}:
      {==}
    case Con{+id, +rest}:
      %is.lost(u, w, id, h) : {We.Lost.of(Con{id, rest}, u) == Bool.pick(We.Nats(), _, Con{id, We.Lost.of(rest, w)}, We.Lost.of(rest, w)) : We.Nats()}
      %losts(rest, u, w, h) : {We.Lost.of(Con{id, rest}, u) == Bool.pick(We.Nats(), We.Is.lost(u, id), Con{id, _}, _) : We.Nats()}
      {==}

def grown(+ts: Re.Tasks(), +ss: Gw.Saids(), +ck: Gw.Ck(), +u: Mm.Buffers, +w: Mm.Buffers, +h: Gh.Only(u, w)) -> Ws.Grown(We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u)), We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, w))):
  +a = We.Had(S.All{ts, ss, ck}, We.Lost(S.All{ts, ss, ck}, u))
  %losts(S.Tasks.wants(ts), u, w, h) : Ws.Grown(a, List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Said.ids(ss), _)))
  Gw.grown.all(a)

# The step
# --------

def step(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: Gw.Saids(), +ck: Gw.Ck(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(Gw.A(t0, xs, ss, ck)), +h: Gh.Only(u, w)) -> We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, Gw.A(t0, xs, ss, ck), r, u, Gw.A(t0, xs, ss, ck), r, w):
  +two = N.Prog.two(g)
  +gr = {grown(Con{t0, xs}, ss, ck, u, w, h) : Ws.Grown(We.Had(Gw.A(t0, xs, ss, ck), We.Lost(Gw.A(t0, xs, ss, ck), u)), We.Had(Gw.A(t0, xs, ss, ck), We.Lost(Gw.A(t0, xs, ss, ck), w)))}
  +qu = {quiet(two, u, w, h) : Lo.Quiet(two, u, w)}
  Ws.quiet(g, q, s, r0, e, wd, j, Gw.A(t0, xs, ss, ck), r, u, Gw.A(t0, xs, ss, ck), w, {==}, gr, on, Sl.jobs(N.Prog.blocks(g), Gw.A(t0, xs, ss, ck), u, w, gr), Gw.before.mem(two, t0, xs, ss, ck, u, w, qu), Gw.place.mem(two, t0, xs, ss, ck, u, w, qu), Gw.after.mem(two, t0, xs, ss, ck, r, u, w, qu))

def seen(x: Bool, ck: Gw.Ck(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: Gw.Saids(), +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(Gw.A(t0, xs, ss, ck)), +h: Gh.Only(u, w)) -> We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, Gw.Sees(x, Gw.A(t0, xs, ss, ck)), r, u, Gw.Sees(x, Gw.A(t0, xs, ss, ck)), r, w):
  match x ck on:
    case False{} +ck +on:
      step(g, q, s, r0, e, wd, j, t0, xs, ss, ck, r, u, w, on, h)
    case True{} None{} +on:
      step(g, q, s, r0, e, wd, j, t0, xs, ss, None{}, r, u, w, on, h)
    case True{} Some{+c} _:
      step(g, q, s, r0, e, wd, j, S.Task{None{}, S.Hand.runs{0n}, S.Point.call{c}, Nil{}}, Nil{}, Nil{}, None{}, r, u, w, ({==}, (Unit{}, ({==}, ({==}, {==})))), h)

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r0: U32, +e: U32, +wd: Nat, +j: Nat, +r: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Gh.Only(u, w), a: S.All, on: S.All.once(a)) -> We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, We.Seen(N.Prog.two(g), a, u), r, u, We.Seen(N.Prog.two(g), a, w), r, w):
  match a on:
    case S.All{Nil{}, +ss, +ck} on:
      Empty.absurd(We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, We.Seen(N.Prog.two(g), S.All{Nil{}, ss, ck}, u), r, u, We.Seen(N.Prog.two(g), S.All{Nil{}, ss, ck}, w), r, w), K.p2.fst(Empty, Gc.And(S.Tasks.help(Nil{}), Gc.And(S.Yes(S.Nats.once(S.Tasks.lanes(Nil{}))), Gc.And(S.Yes(S.Nats.once(List.append(&2, Nat, S.Tasks.owns(Nil{}), S.Said.ids(ss)))), S.Yes(S.Nats.once(S.Tasks.wants(Nil{})))))), on))
    case S.All{Con{+t0, +xs}, +ss, +ck} +on:
      +two = N.Prog.two(g)
      +a = {Gw.A(t0, xs, ss, ck) : S.All}
      %Lo.at.same(two, u, w, G.At.ground(), linked(two, u, w, G.At.ground(), h)) : We.Went(N.Turn{g, q, s, r0, e, wd}, 1n+j, We.Seen(two, a, u), r, u, Gw.Sees(Nat.is_eq(_, U32.to_nat(0)), a), r, w)
      seen(We.At.is(two, u, G.At.ground(), 0), ck, g, q, s, r0, e, wd, j, t0, xs, ss, r, u, w, on, h)

# LEMMA
def since(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +on: S.All.once(a), +h: Gh.Only(u, w), i: La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), u)) -> La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), w):
  match i:
    case Tuple{+z, we}:
      +two = N.Prog.two(g)
      +r = {We.Left(most, j) : Nat}
      (Nx.sizes(us, u, w, z, sizes(u, w, h)), We.other.then(1n+k, O.T(g, q, s, c, e, wd), We.Seen(two, a, us), r, us, We.Seen(two, a, u), r, u, We.Seen(two, a, w), r, w, we, went(g, q, s, Me.Bit(c), e, wd, 1n+k, r, u, w, h, a, on)))

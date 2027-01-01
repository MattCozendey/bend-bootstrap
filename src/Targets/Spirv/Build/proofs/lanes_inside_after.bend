# The way of the lane behind its turn
# ===================================
#
# A lane is in its call in one of three ways (./lanes_inside_ahead.bend). Here is, of each, what the state says of it behind one turn more: the same way (Way of ./lanes_inside_clause.bend) with the next number (Next of ./lanes_inside_law.bend), and one turn less is left. vs and v: the variables and the slice before the turn,
# ws and w: those of the machine and the slice behind it, and own2: the own variables of the lane then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_next_call.bend as Nc
import ./lanes_went.bend as We
import ./lanes_most_turns.bend as Tn
import ./lanes_inside_law.bend as I
import ./lanes_inside_count.bend as Co
import ./lanes_inside_like.bend as Lk
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_before.bend as Bf

def Vs() -> Data:
  List<&2, U32>

def Mb() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The way
# -------

# what the way needs of what the turn leaves, for each own2
def After(+j: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Type:
  @+own2: Vs() -> @+sz: So.Sized(N.Prog.two(g), w) -> @+ls: Sm.Ls(N.Prog.two(g), So.Out(N.Prog.two(g), vs, v), So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w)) -> Cl.Way(j, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w))

def count.next(+g: N.Prog, l: Nat, +c: Ss.Call, +s: S.Space, +i: N.Far, now: Ah.Now, next: Ah.Now, ei: Ah.Count.is(g, l, c, s, i, Ah.Number(now)), la: Ah.Later(1n+Ah.Turns(now), next)) -> Ah.Count.is(g, l, c, s, I.Next(l, i), Ah.Number(next)):
  match l now next ei la:
    case 0n Ah.Now{+j, _, _, _, +last} Ah.Now{+j2, _, _, _, +last2} Tuple{+ag, Tuple{+ei, +ro}} Tuple{+a, +b}:
      %Equal.sym(N.Far, i, N.Far.on{ag, j, last}, ei) : Hp.Ex(Bool, a9 => Gc.And({I.Next(0n, _) == N.Far.on{a9, j2, last2} : N.Far}, N.Roomed(a9, g, c, s)))
      %Equal.sym(Nat, j2, 1n+j, a) : Hp.Ex(Bool, a9 => Gc.And({N.Far.on{ag, 1n+j, False{}} == N.Far.on{a9, _, last2} : N.Far}, N.Roomed(a9, g, c, s)))
      %Equal.sym(Bool, last2, False{}, b) : Hp.Ex(Bool, a9 => Gc.And({N.Far.on{ag, 1n+j, False{}} == N.Far.on{a9, 1n+j, _} : N.Far}, N.Roomed(a9, g, c, s)))
      (ag, ({==}, ro))
    case 1n+_ Ah.Now{_, _, _, _, _} Ah.Now{_, _, _, _, _} _ _:
      Unit{}

def start.forks(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: Ah.At, +gs: N.Halfs(), st: Ah.Start.is(g, l, own, c, es, k, cs, s, at)) -> Ah.Start.is(g, l, own, c, es, k, cs, s, Ah.Forks(at, gs)):
  match g at st:
    case N.Prog{_, _, _, _, _, _} Ah.At{_, _, _, _, +hs, _, +ys} Tuple{a, Tuple{b, Tuple{+zs, +e}}}:
      (a, (b, (List.append(&2, N.Half, zs, gs), (%Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, ys, zs), e) : {List.append(&2, N.Half, _, gs) == List.append(&2, N.Half, ys, List.append(&2, N.Half, zs, gs)) : N.Halfs()}; K.app.assoc(N.Half, ys, zs, gs)))))

def words.forks(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: Ah.At, +gs: N.Halfs(), +v: Mm.Buffers, +u: Mm.Buffers, +ls: Sm.Ls(N.Prog.two(g), v, u), wd: Cl.Words(g, own, c, es, k, cs, s, at, v)) -> Cl.Words(g, own, c, es, k, cs, s, Ah.Forks(at, gs), u):
  match at wd:
    case Ah.At{_, _, +m, +ks, _, +xs, +ys} wd:
      Sm.words(own, c, k, es, xs, ys, N.Prog.two(g), v, u, Se.Cells.seen(cs, m, ks), s, ls, wd)

# LEMMA
def goes(+g: N.Prog, +l: Nat, +j: N.Far, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +at: Ah.At, +next: Ah.Now, +gs: N.Halfs(), +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +ei: Ah.Count.is(g, l, c, s, j, Ah.Number(next)), +st: Ah.Start.is(g, l, own, c, es, k, cs, s, at),
  +h: Ah.Goes.on(g, l, own, es, cs, s, Ah.Forks(at, gs), next, ws, w), +wd: Cl.Words(g, own, c, es, k, cs, s, at, So.Out(N.Prog.two(g), vs, v))) -> After(j, g, l, own, c, es, cs, s, vs, v, ws, w):
  +two = N.Prog.two(g)
  +own2 => +sz => +ls => Inl{Cl.goes(g, l, j, own, c, es, k, cs, s, Ah.Forks(at, gs), next, Gt.Lane.vars(ws, own2), ws, own2, w, sz, {==}, ei, start.forks(g, l, own, c, es, k, cs, s, at, gs, st), h, words.forks(g, own, c, es, k, cs, s, at, gs, So.Out(two, vs, v), So.Out(two, Gt.Lane.vars(ws, own2), w), ls, wd))}

# the start of the call is there
def At.of(+x: S.Cpu, +u: Mm.Buffers, +cs: S.Cells) -> Ah.At:
  Ah.At{x, u, S.Cells.mem(cs), Se.Cells.shown(cs), Nil{}, Nil{}, Nil{}}

def start.now(g: N.Prog, +c: Ss.Call, +k: Nt.Wd, cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +vm: Vs(), +v: Mm.Buffers, h: Ah.Comes.on(g, c, k, cs, s, 0n, x, u, vm, v)) -> Ah.Start.is(g, 0n, None{}, c, Nil{}, k, cs, s, At.of(x, u, cs)):
  match g cs h:
    case N.Prog{_, _, _, _, _, _} S.Cells{_, _, _, _} Tuple{_, Tuple{sn, ca}}:
      (((sn, Unit{}), ca), (Unit{}, (Nil{}, {==})))

def words.now(+g: N.Prog, +c: Ss.Call, +k: Nt.Wd, cs: S.Cells, +s: S.Space, +x: S.Cpu, +u: Mm.Buffers, +o: Mm.Buffers, wd: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, o, N.Prog.two(g), cs, s)) -> Cl.Words(g, None{}, c, Nil{}, k, cs, s, At.of(x, u, cs), o):
  match cs wd:
    case S.Cells{_, _, _, _} wd:
      wd

def count.now(+g: N.Prog, +c: Ss.Call, +s: S.Space, next: Ah.Now, la: Ah.Later(1n, next)) -> Ah.Count.is(g, 0n, c, s, N.Far.on{False{}, 1n, False{}}, Ah.Number(next)):
  match next la:
    case Ah.Now{+j2, _, _, _, +last2} Tuple{+a, +b}:
      %Equal.sym(Nat, j2, 1n, a) : Hp.Ex(Bool, a9 => Gc.And({N.Far.on{False{}, 1n, False{}} == N.Far.on{a9, _, last2} : N.Far}, N.Roomed(a9, g, c, s)))
      %Equal.sym(Bool, last2, False{}, b) : Hp.Ex(Bool, a9 => Gc.And({N.Far.on{False{}, 1n, False{}} == N.Far.on{a9, 1n, _} : N.Far}, N.Roomed(a9, g, c, s)))
      (False{}, ({==}, Inl{{==}}))

def many(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +ls: Sm.Ls(two, v, u), h: Bf.Many.not(two, v)) -> Bf.Many.not(two, u):
  ((+m, (a, b)), (((+k, (c, d)), (s, n)), r)) = h
  ((m, (Sm.link(G.At.mode(), m, two, v, u, ls, {==}, a), b)), (((k, (Sm.link(G.At.mode(), k, two, v, u, ls, {==}, c), d)), (Sm.link(G.At.short(), 0, two, v, u, ls, {==}, s), Sm.link(G.At.asks(), 0, two, v, u, ls, {==}, n))), Sm.link(G.At.echo(), 0, two, v, u, ls, {==}, r)))

def comes.of(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +y: S.Cpu, +t: Mm.Buffers, +ws: Vs(), +own2: Vs(), +w: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), w), +h: Ah.Comes.on(g, c, k, cs, s, p, y, t, ws, w), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n), +wd: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w), N.Prog.two(g), cs, s),
  mn: Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w))) -> Cl.Way(N.Far.to{p}, g, 0n, None{}, c, Nil{}, cs, s, So.Out(N.Prog.two(g), Gt.Lane.vars(ws, own2), w)):
  ((+m, (a, b)), sl) = mn
  Inr{Inl{Cl.comes(g, N.Far.to{p}, c, k, cs, s, p, y, t, Gt.Lane.vars(ws, own2), ws, own2, w, m, sz, {==}, {==}, h, a, b, sl, ro, wd)}}

# LEMMA
def comes(+g: N.Prog, +p: Nat, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +y: S.Cpu, +t: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +h: Ah.Comes.on(g, c, k, cs, s, p, y, t, ws, w), +mn: Bf.Many.not(N.Prog.two(g), So.Out(N.Prog.two(g), vs, v)), +ro: N.Room.keeps(S.Cells.mem(cs), s, 24n),
  +wd: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g), cs, s)) -> After(N.Far.to{p}, g, 0n, None{}, c, Nil{}, cs, s, vs, v, ws, w):
  +two = N.Prog.two(g)
  +own2 => +sz => +ls => comes.of(g, p, c, k, cs, s, y, t, ws, own2, w, sz, h, ro, Sm.words(None{}, c, k, Nil{}, Nil{}, Nil{}, two, So.Out(two, vs, v), So.Out(two, Gt.Lane.vars(ws, own2), w), cs, s, ls, wd), many(two, So.Out(two, vs, v), So.Out(two, Gt.Lane.vars(ws, own2), w), ls, mn))

def two.same(+two: Nat, +ws: Vs(), +w: Mm.Buffers, h: Nc.Sees(two, w, So.Out(two, ws, w)), +z: {Me.Read(w, 2, 0) == Some{0} : Mb()}) -> {Me.Read(So.Out(two, ws, w), 2, 0) == Some{0} : Mb()}:
  ((_, (e, _)), _) = h
  Equal.trans(Mb(), Me.Read(So.Out(two, ws, w), 2, 0), Me.Read(w, 2, 0), Some{0}, Equal.sym(Mb(), Me.Read(w, 2, 0), Me.Read(So.Out(two, ws, w), 2, 0), Lk.read.at(w, So.Out(two, ws, w), 2, 0, e)), z)

def mode.of(+two: Nat, +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, w), +ls: Sm.Ls(two, v, So.Out(two, ws, w)), +z: {Me.Read(w, 2, 0) == Some{0} : Mb()}, h: N.Gathers.mode(v, two)) -> N.Gathers.mode(So.Out(two, ws, w), two):
  (a, (_, (+x, (b, d)))) = h
  (Sm.link(G.At.mode(), G.Mode.none(), two, v, So.Out(two, ws, w), ls, {==}, a), (two.same(two, ws, w, Ns.sees(two, ws, w, sz), z), (x, (Sm.link(G.At.many(), x, two, v, So.Out(two, ws, w), ls, {==}, b), d))))

# LEMMA
def gathers(+g: N.Prog, +j: Nat, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +u: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +xs: Ah.Notes(), +z: S.Cpu, +t: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +b: Ah.Before.call(g, c, es, k, cs, s, x0, x, u, m, ks), +h: Ah.Gathers.on(g, cs, s, x, u, m, ks, j, z, t, False{}, ws, w),
  +r0: {Me.Read(w, 2, 0) == Some{0} : Mb()}, +mo: N.Gathers.mode(So.Out(N.Prog.two(g), vs, v), N.Prog.two(g)), +nf: N.Noted.fine(xs, c, N.Entries.deep(es, 0n)), +wd: N.Task.words(None{}, c, k, es, xs, Nil{}, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)) -> After(N.Far.gathers{j, False{}}, g, 0n, None{}, c, es, cs, s, vs, v, ws, w):
  +two = N.Prog.two(g)
  +own2 => +sz => +ls => Inr{Inr{Cl.gathers(g, N.Far.gathers{j, False{}}, c, es, k, cs, s, x0, x, u, m, ks, xs, j, z, t, False{}, Gt.Lane.vars(ws, own2), ws, own2, w, sz, {==}, {==}, mode.of(two, So.Out(two, vs, v), Gt.Lane.vars(ws, own2), w, sz, ls, r0, mo), b, h, nf,
    Sm.words(None{}, c, k, es, xs, Nil{}, two, So.Out(two, vs, v), So.Out(two, Gt.Lane.vars(ws, own2), w), Se.Cells.seen(cs, m, ks), s, ls, wd))}}

# How many turns are left
# -----------------------

# the bound of the lane (L.Bounds)
def Bound(+most: Nat) -> Data:
  Hp.Ex(Nat, t => Gc.And(Tn.Big(t), {most == Tn.Most(t) : Nat}))

def since(+j: Nat, +most: Nat, +l: Nat, +g: N.Prog, +x: S.Cpu, +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +la: Bool, +hs: N.Halfs(), +y: N.Since(j, l, g, x, u, d, w, la, hs), b: Bound(most), f: Ah.Stops(N.Prog.two(g), x, u)) -> Gc.Le(j, most):
  match b f:
    case Tuple{+t, Tuple{+bt, +e}} Tuple{+n, st}:
      %Equal.sym(Nat, most, Tn.Most(t), e) : Gc.Le(j, _)
      Tn.since(t, bt, j, n, l, g, x, u, d, w, la, hs, y, st)

def steps(+j: Nat, +most: Nat, +two: Nat, +x: S.Cpu, +u: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +y: N.Steps(j, two, x, u, d, w), b: Bound(most), f: Ah.Stops(two, x, u)) -> Gc.Le(j, most):
  match b f:
    case Tuple{+t, Tuple{+bt, +e}} Tuple{+n, st}:
      %Equal.sym(Nat, most, Tn.Most(t), e) : Gc.Le(j, _)
      Tn.steps(t, bt, j, n, two, x, u, d, w, y, st)

def since.goes(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, at: Ah.At, +gs: N.Halfs(), next: Ah.Now, +ws: Vs(), +w: Mm.Buffers, +most: Nat, h: Ah.Goes.on(g, l, own, es, cs, s, Ah.Forks(at, gs), next, ws, w), b: Bound(most), f: Ah.Start.stops(N.Prog.two(g), at)) -> Gc.Le(Ah.Turns(next), most):
  match g at next h b f:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Ah.At{+x, +u, _, _, +hs, _, _} Ah.Now{+j, +z, +t, _, +last} Tuple{+si, _} b f:
      since(j, most, l, N.Prog{bs, n, y, top, two, ms}, x, u, z, t, last, List.append(&2, N.Half, hs, gs), si, b, f)

def later(+j: Nat, next: Ah.Now, +most: Nat, la: Ah.Later(j, next), h: Gc.Le(Ah.Turns(next), most)) -> Gc.Le(j, most):
  match next la h:
    case Ah.Now{+i, _, _, _, _} Tuple{+a, _} h:
      %a : Gc.Le(_, most)
      h

# LEMMA
def less.goes(+g: N.Prog, l: Nat, +c: Ss.Call, +s: S.Space, +most: Nat, +i: N.Far, now: Ah.Now, ei: Ah.Count.is(g, l, c, s, i, Ah.Number(now)), h: Gc.Le(1n+Ah.Turns(now), most)) -> Co.Turns(l, We.Left(most, i), We.Left(most, I.Next(l, i))):
  match l now ei h:
    case 0n Ah.Now{+j, _, _, _, +last} Tuple{+ag, Tuple{ei, _}} h:
      %Equal.sym(N.Far, i, N.Far.on{ag, j, last}, ei) : Gc.Le(1n+We.Left(most, I.Next(0n, _)), We.Left(most, _))
      We.on.falls(ag, most, j, False{}, last, h)
    case 1n+_ _ _ _:
      {==}

# LEMMA
def less.now(+most: Nat, h: Gc.Le(1n, most)) -> Co.Turns(0n, We.Left(most, N.Far.to{0n}), We.Left(most, N.Far.on{False{}, 1n, False{}})):
  %Equal.sym(Nat, Nat.add(most, 0n), most, K.add.zero(most)) : Gc.Le(1n+We.Left(most, N.Far.on{False{}, 1n, False{}}), 2n+Nat.add(most, Nat.add(most, _)))
  %K.sub.zero(most) : Gc.Le(1n+We.Left(most, N.Far.on{False{}, 1n, False{}}), 2n+Nat.add(most, Nat.add(most, _)))
  We.on.falls(False{}, most, 0n, False{}, False{}, h)

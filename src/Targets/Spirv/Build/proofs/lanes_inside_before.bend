# The way of a lane in its call, before the pass
# ==============================================
#
# u: what the lane saved before the pass, vs: its variables, v: its slice. The task in u (Task.goes.far of ./lanes_now.bend) is said of a view of u. LEMMA way says it of vs and v: the lane is on one of the three ways of ./lanes_inside_ahead.bend, and the words
# of the task are those of its slice with the words of the save. LEMMA few: it counts eight calls or fewer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_next_call.bend as Nc
import ./lanes_bulk.bend as Bu
import ./lanes_boots_loop.bend as Bl
import ./lanes_rest_told.bend as Rd
import ./lanes_rest.bend as Re
import ./lanes_steps.bend as T
import ./lanes_own_state.bend as Ow
import ./lanes_end_few.bend as Fw
import ../../Machine/proofs/lets.bend as Le
import ./lanes_save_plain.bend as Sp
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_shows_views.bend as Vw
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as Sn
import ./lanes_still_task.bend as Sk
import ./lanes_inside_same.bend as Sm
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The variables of the machine and those of the lane
# --------------------------------------------------

def sized(+vs: Vs(), h: {List.length(&2, U32, vs) == 88n : Nat}) -> Bu.Sized(vs):
  Bl.full.of(88n, vs, h)

def cut(+vs: Vs(), h: {List.length(&2, U32, vs) == 88n : Nat}) -> Ah.Cut(vs, Bu.Of.machine(vs), Bu.Of.lane(vs)):
  (Equal.sym(Vs(), List.append(&2, U32, Bu.Of.machine(vs), Bu.Of.lane(vs)), vs, Bu.join(28n, vs)), Bu.full.front(vs, sized(vs, h)))

# The slice and its words with the save
# -------------------------------------

def both.back(n: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: Nat, h: S.Words.both(n, u, b, i, v, b, i)) -> S.Words.both(n, v, b, i, u, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, r}:
      (Equal.sym(Mu(), Me.Read(u, b, Gr.U(Nat.add(i, p))), Me.Read(v, b, Gr.U(Nat.add(i, p))), e), both.back(p, u, v, b, i, r))

def sees.back(+two: Nat, +v: Mm.Buffers, +o: Mm.Buffers, h: Nc.Sees(two, v, o)) -> Nc.Sees(two, o, v):
  ((a, (b, c)), (d, (e, w))) = h
  ((Equal.sym(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(o, 1), a), (Equal.sym(Mb(), Mm.Buffers.at(v, 2), Mm.Buffers.at(o, 2), b), Equal.sym(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(o, 3), c))),
    (both.back(Nat.sub(Sl.Slice.links(two), 16n), v, o, 0, 16n, d), (both.back(4n, v, o, 0, Nat.add(Sl.Slice.links(two), 96n), e), Equal.sym(Mu(), Me.Read(o, 0, 0), Me.Read(v, 0, 0), w))))

def mode(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v)) -> Se.Mode.goes(0n, So.Out(two, vs, v), v, two):
  +m2 => a2 => Ns.off(two, vs, v, G.At.mode(), m2, Ns.stays(two, vs, v, 49n, sz, {==}, Ns.six(49, {==}, {==}, {==}, {==}, {==}, {==})), a2)

def status(+l: Nat, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +sz: So.Sized(two, v), h: N.Status.now(l, two, w, So.Out(two, vs, v))) -> N.Status.now(l, two, w, v):
  Sk.status.same(l, two, w, So.Out(two, vs, v), v, both.back(5n, So.Out(two, vs, v), v, 0, 0n, Cl.five(two, vs, v, sz)), +x => a => Ns.off(two, vs, v, G.At.asks(), x, Ns.stays(two, vs, v, 123n, sz, {==}, Ns.six(123, {==}, {==}, {==}, {==}, {==}, {==})), a), h)

def unread(+last: Bool, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +sz: So.Sized(two, v), h: N.Unread(last, w, So.Out(two, vs, v))) -> N.Unread(last, w, v):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{b, c}}:
      Inr{(Cl.three(w, So.Out(two, vs, v), v, b, both.back(6n, v, So.Out(two, vs, v), 0, 0n, Cl.six(two, vs, v, sz))), N.unasked.same(w, So.Out(two, vs, v), v, Cl.zeroth(v, So.Out(two, vs, v), Cl.six(two, vs, v, sz)), c))}

# a word of the save says the variable
def var(+vs: Vs(), +i: U32, +x: U32, +m: Mu(), +h: S.Vars.has(vs, i, T.D(vs, i)), a: {m == Some{T.D(vs, i)} : Mu()}, b: {m == Some{x} : Mu()}) -> S.Vars.has(vs, i, x):
  %K.some.inj(U32, T.D(vs, i), x, Equal.trans(Mu(), Some{T.D(vs, i)}, m, Some{x}, Equal.sym(Mu(), m, Some{T.D(vs, i)}, a), b)) : S.Vars.has(vs, i, _)
  h

def Here(+vs: Vs()) -> S.Cpu:
  S.Cpu{T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())}

def cpu.of(z: S.Cpu, +vs: Vs(), +o: Mm.Buffers, +k: S.Vars.cpu(vs, Here(vs)), a: S.Cpu.saved(Here(vs), o), b: S.Cpu.saved(z, o)) -> S.Vars.cpu(vs, z):
  match z k a b:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+k1, Tuple{+k2, Tuple{+k3, Tuple{+k4, +k5}}}} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, a5}}}} Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, b5}}}}:
      (var(vs, Ma.Pc(), pc, Me.Read(o, 0, 6), k1, a1, b1), (var(vs, Ma.Fp(), fp, Me.Read(o, 0, 7), k2, a2, b2), (var(vs, Ma.Alt(), alt, Me.Read(o, 0, 8), k3, a3, b3), (var(vs, Ma.Sp(), sp, Me.Read(o, 0, 9), k4, a4, b4), var(vs, Ma.Acc(), acc, Me.Read(o, 0, 10), k5, a5, b5)))))

def here(+vs: Vs(), +r: Le.Room(vs)) -> S.Vars.cpu(vs, Here(vs)):
  (T.held(vs, Ma.Pc(), r, {==}), (T.held(vs, Ma.Fp(), r, {==}), (T.held(vs, Ma.Alt(), r, {==}), (T.held(vs, Ma.Sp(), r, {==}), T.held(vs, Ma.Acc(), r, {==})))))

def machine(+z: S.Cpu, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v), +r: Le.Room(vs), +h: {List.length(&2, U32, vs) == 88n : Nat}, s: S.Cpu.stands(z, So.Out(two, vs, v))) -> Ah.Machine(z, Bu.Of.machine(vs)):
  (a, b) = s
  +k = {here(vs, r) : S.Vars.cpu(vs, Here(vs))}
  (Bu.front.cpu(vs, z, Bu.full.front(vs, sized(vs, h)), cpu.of(z, vs, So.Out(two, vs, v), k, Ns.machine(Here(vs), two, vs, v, sz, k), a)), b)

# The three ways
# --------------

def Goes(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(Ah.At, at => Hp.Ex(Ah.Now, now => Hp.Ex(Nt.Wd, k => Gc.And(Gc.And(Ah.Start.is(g, l, own, c, es, k, cs, s, at), Ah.Count.is(g, l, c, s, i, Ah.Number(now))), Gc.And(Ah.Goes.on(g, l, own, es, cs, s, at, now, Bu.Of.machine(vs), v), Cl.Words(g, own, c, es, k, cs, s, at, So.Out(N.Prog.two(g), vs, v)))))))

def Alone(+l: Nat, +own: Maybe<&2, S.Own>) -> Data:
  Gc.And({l == 0n : Nat}, {own == None{} : Maybe<&2, S.Own>})

# nothing is asked either
def Many.not(+two: Nat, +o: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, m => Gc.And(S.Link.is(o, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})), N.Silent.back(o, two))

def Comes(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers) -> Data:
  +two = N.Prog.two(g)
  +o = So.Out(two, vs, v)
  Gc.And(Gc.And(Alone(l, own), {es == Nil{} : Es()}), Hp.Ex(Nat, j => Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(Nt.Wd, k => Gc.And(Gc.And({i == N.Far.to{j} : N.Far}, Ah.Comes.on(g, c, k, cs, s, j, x, u, Bu.Of.machine(vs), v)),
    Gc.And(Many.not(two, o), Gc.And(N.Room.keeps(S.Cells.mem(cs), s, 24n), N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, o, two, cs, s)))))))))

def Gathers(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers) -> Data:
  +two = N.Prog.two(g)
  +o = So.Out(two, vs, v)
  Gc.And(Gc.And(Alone(l, own), N.Gathers.mode(o, two)), Hp.Ex(S.Cpu, x0 => Hp.Ex(S.Cpu, x => Hp.Ex(S.Cpu, z => Hp.Ex(Mm.Buffers, u => Hp.Ex(Mm.Buffers, w => Hp.Ex(Ah.Wds(), m => Hp.Ex(Ah.Spots(), ks => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, k => Hp.Ex(Bool, last => Hp.Ex(Ah.Notes(), xs =>
    Gc.And(Gc.And({i == N.Far.gathers{j, last} : N.Far}, Ah.Before.call(g, c, es, k, cs, s, x0, x, u, m, ks)), Gc.And(Ah.Gathers.on(g, cs, s, x, u, m, ks, j, z, w, last, Bu.Of.machine(vs), v), Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, 0n)), N.Task.words(None{}, c, k, es, xs, Nil{}, o, two, Se.Cells.seen(cs, m, ks), s))))))))))))))))

def On(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.Alt(Goes(i, g, l, own, c, es, cs, s, vs, v), Gc.Alt(Comes(i, g, l, own, c, es, cs, s, vs, v), Gathers(i, g, l, own, c, es, cs, s, vs, v)))

def goes(g: N.Prog, l: Nat, +i: N.Far, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +r: Le.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: N.Lane.goes.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Goes(i, g, l, own, c, es, cs, s, vs, v):
  match g l h:
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 0n Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, Tuple{ei, Tuple{ro, Tuple{st, Tuple{si, Tuple{Tuple{mc, Tuple{Tuple{s1, s2}, ar}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{nf, Tuple{hv, Tuple{nk, Tuple{Tuple{he, sc}, wd}}}}}}}}}}}}}}}}}}}}}}}:
      +o = {So.Out(two, vs, v) : Mm.Buffers}
      +se = {sees.back(two, v, o, Ns.sees(two, vs, v, sz)) : Nc.Sees(two, o, v)}
      (Ah.At{x, u, m, ks, hs, xs, ys}, (Ah.Now{j, z, w, t, last}, (k, (((st, (nf, hv)), (ag, (ei, ro))), ((si, ((machine(z, two, vs, v, sz, r, n, mc), ((status(0n, two, vs, w, v, sz, s1), unread(last, two, vs, w, v, sz, s2)), ar)), (nk, (Cl.held(0n, y, ks, cs, s, m, t, o, v, two, se, mode(two, vs, v, sz), he), Cl.scan(two, t, o, v, se, sc))))), wd)))))
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 1n+(+q) Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{_, Tuple{_, Tuple{st, Tuple{si, Tuple{Tuple{mc, Tuple{Tuple{s1, s2}, ar}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{nf, Tuple{hv, Tuple{nk, Tuple{Tuple{he, sc}, wd}}}}}}}}}}}}}}}}}}}}}}:
      +o = {So.Out(two, vs, v) : Mm.Buffers}
      +se = {sees.back(two, v, o, Ns.sees(two, vs, v, sz)) : Nc.Sees(two, o, v)}
      (Ah.At{x, u, m, ks, hs, xs, ys}, (Ah.Now{j, z, w, t, last}, (k, (((st, (nf, hv)), Unit{}), ((si, ((machine(z, two, vs, v, sz, r, n, mc), ((status(1n+q, two, vs, w, v, sz, s1), unread(last, two, vs, w, v, sz, s2)), ar)), (nk, (Cl.held(1n+q, y, ks, cs, s, m, t, o, v, two, se, Unit{}, he), Cl.scan(two, t, o, v, se, sc))))), wd)))))

def comes(g: N.Prog, l: Nat, +i: N.Far, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +r: Le.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: N.Lane.comes.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Comes(i, g, l, own, c, es, cs, s, vs, v):
  match g l h:
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 0n Tuple{Tuple{e1, Tuple{e2, e3}}, Tuple{+x, Tuple{+u, Tuple{+j, Tuple{+k, Tuple{ei, Tuple{Tuple{mc, Tuple{lo, Tuple{sc, Tuple{ct, mo}}}}, Tuple{Tuple{sn, wy}, Tuple{ro, wd}}}}}}}}}:
      +o = {So.Out(two, vs, v) : Mm.Buffers}
      +se = {sees.back(two, v, o, Ns.sees(two, vs, v, sz)) : Nc.Sees(two, o, v)}
      (((e1, e2), e3), (j, (x, (u, (k, ((ei, ((machine(x, two, vs, v, sz, r, n, mc), (Cl.loads(S.Cells.mem(cs), two, u, o, v, se, lo), (Cl.scan(two, u, o, v, se, sc), ct))), (sn, wy))), (mo, (ro, wd))))))))
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 1n+(+q) Tuple{Tuple{e1, _}, _}:
      K.zero.succ(Comes(i, N.Prog{bs, ns, y, top, two, ms}, 1n+q, own, c, es, cs, s, vs, v), q, Equal.sym(Nat, 1n+q, 0n, e1))

def gathers(g: N.Prog, l: Nat, +i: N.Far, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +r: Le.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: N.Lane.gathers.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Gathers(i, g, l, own, c, es, cs, s, vs, v):
  match g l h:
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 0n Tuple{Tuple{e1, e2}, Tuple{mo, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{ei, Tuple{Tuple{sn, Tuple{ca, ga}}, Tuple{sp, Tuple{Tuple{mc, Tuple{s1, s2}}, Tuple{+xs, Tuple{nf, Tuple{Tuple{he, sc}, wd}}}}}}}}}}}}}}}}}}}:
      +o = {So.Out(two, vs, v) : Mm.Buffers}
      +se = {sees.back(two, v, o, Ns.sees(two, vs, v, sz)) : Nc.Sees(two, o, v)}
      (((e1, e2), mo), (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, (xs, ((ei, (sn, (ca, ga))), ((sp, ((machine(z, two, vs, v, sz, r, n, mc), (status(0n, two, vs, w, v, sz, s1), unread(last, two, vs, w, v, sz, s2))), (Cl.held(0n, y, ks, cs, s, m, w, o, v, two, se, mode(two, vs, v, sz), he), Cl.scan(two, w, o, v, se, sc)))), (nf, wd)))))))))))))))
    case N.Prog{+bs, +ns, +y, +top, +two, +ms} 1n+(+q) Tuple{Tuple{e1, _}, _}:
      K.zero.succ(Gathers(i, N.Prog{bs, ns, y, top, two, ms}, 1n+q, own, c, es, cs, s, vs, v), q, Equal.sym(Nat, 1n+q, 0n, e1))

def on(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), +r: Le.Room(vs), +n: {List.length(&2, U32, vs) == 88n : Nat}, h: Cl.Way(i, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> On(i, g, l, own, c, es, cs, s, vs, v):
  match h:
    case Inl{a}:
      Inl{goes(g, l, i, own, c, es, cs, s, vs, v, sz, r, n, a)}
    case Inr{Inl{a}}:
      Inr{Inl{comes(g, l, i, own, c, es, cs, s, vs, v, sz, r, n, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{gathers(g, l, i, own, c, es, cs, s, vs, v, sz, r, n, a)}}

# From one view of the save to the other
# --------------------------------------

def reads(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, a: S.View.of(bs, l, two, v), c: S.View.of(bs, l, two, u)) -> Sk.Reads(v, u):
  match a c:
    case Tuple{+a1, _} Tuple{+c1, _}:
      ((Cl.three(v, v, u, ({==}, ({==}, ({==}, Unit{}))), Vw.six(6n, Sl.Slice.size(two), bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), u, v, K.le.trans(6n, 128n, Nat.add(128n, Sl.Slice.links(two)), {==}, K.le.add(128n, Sl.Slice.links(two))), c1, a1))), Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(u, 0, 0), Cl.zeroth(v, u, Vw.six(6n, Sl.Slice.size(two), bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), u, v, K.le.trans(6n, 128n, Nat.add(128n, Sl.Slice.links(two)), {==}, K.le.add(128n, Sl.Slice.links(two))), c1, a1))))

def way(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, +u: Mm.Buffers, +q: Q.Sim(False{}, False{}, N.Prog.two(g), v, u), +an: Sk.Reads(v, u), h: Cl.Way(i, g, l, own, c, es, cs, s, v)) -> Cl.Way(i, g, l, own, c, es, cs, s, u):
  match h:
    case Inl{a}:
      Inl{Sk.goes(g, Some{i}, l, own, c, es, cs, s, False{}, False{}, v, u, q, (Inl{an}, Sk.own.same(l, N.Prog.two(g), v, u, Q.same(False{}, False{}, N.Prog.two(g), v, u, 0n, Q.first.lt(N.Prog.two(g), 0n, {==}), {==}, q))), a)}
    case Inr{Inl{a}}:
      Inr{Inl{Sk.comes(g, Some{i}, l, own, c, es, cs, s, False{}, False{}, v, u, q, Q.wish.same(l, False{}, N.Prog.two(g), v, u, q), a)}}
    case Inr{Inr{a}}:
      Inr{Inr{Sk.gathers(g, Some{i}, l, own, c, es, cs, s, False{}, False{}, v, u, q, (Inl{an}, Sk.own.same(l, N.Prog.two(g), v, u, Q.same(False{}, False{}, N.Prog.two(g), v, u, 0n, Q.first.lt(N.Prog.two(g), 0n, {==}), {==}, q))), a)}}

# The task on the view u of the save
def Task(+i: N.Far, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(S.Records.at(es, cs), Gc.And(Cl.Told(g, e, said, l, own, es, u), Hp.Ex(S.Space, s => Gc.And(Ah.Space.is(l, cs, s), Cl.Way(i, g, l, own, c, es, cs, s, u)))))

def task(+i: N.Far, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +bs: Mm.Buffers, +u: Mm.Buffers, +vu: S.View.of(bs, l, N.Prog.two(g), u), h: N.Task.goes.far(Some{i}, g, e, said, cs, bs, Nc.Runs(l, own, c, es))) -> Task(i, g, e, said, l, own, c, es, cs, u):
  (rs, (+v, (+vw, (ep, ((a, (pl, rd)), (+s, (sp, w))))))) = h
  +two = N.Prog.two(g)
  +q = {Vw.sim(bs, l, two, v, u, vw, vu) : Q.Sim(False{}, False{}, two, v, u)}
  (rs, ((Q.link(False{}, False{}, two, v, u, 47n, e, q, {==}, {==}, ep), (Q.link(False{}, False{}, two, v, u, 17n, S.Doing(l, own), q, {==}, {==}, a), (Sn.place(own, False{}, False{}, two, v, u, q, pl), Sn.ready(False{}, False{}, two, v, u, own, es, said, q, rd)))), (s, (sp, way(i, g, l, own, c, es, cs, s, v, u, q, reads(bs, l, two, v, u, vw, vu), w)))))

# At most eight calls
# -------------------

def few.of(k: Bool, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +e: {So.Over(two, vs, v) == k : Bool}, +h: Gc.Le(U32.to_nat(So.Fc.on(two, vs, v)), 8n)) -> Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n):
  match k:
    case False{}:
      %Ns.over.no(two, vs, v, e) : Gc.Le(U32.to_nat(_), 8n)
      h
    case True{}:
      +f = T.D(vs, G.Fc())
      +lt = {K.and.r(U32.is_lt(f, T.D(vs, G.Ripe())), U32.is_lt(f, 8), K.and.l(So.Asks(vs), U32.is_eq(So.Rec(two, vs, v), 0), e)) : {U32.is_lt(f, 8) == True{} : Bool}}
      K.le.trans(U32.to_nat(f), 1n+U32.to_nat(f), 8n, K.le.succ(U32.to_nat(f), U32.to_nat(f), K.le.refl(U32.to_nat(f))), K.lt.le(U32.to_nat(f), 8n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(f), 8n), U32.is_lt(f, 8), True{}, Equal.sym(Bool, U32.is_lt(f, 8), Nat.is_lt(U32.to_nat(f), 8n), Nm.lt.to(f, 8)), lt)))

def len.app(xs: Es(), +ys: Es()) -> Gc.Le(List.length(&2, S.Entry, xs), List.length(&2, S.Entry, List.append(&2, S.Entry, xs, ys))):
  match xs:
    case Nil{}:
      K.le.of_zero(List.length(&2, S.Entry, ys))
    case Con{_, xs}:
      len.app(xs, ys)

def few.count(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v), +o: Nat, +es: Es(), h: N.Entries.count(So.Out(two, vs, v), two, o, es)) -> Gc.Le(U32.to_nat(So.Fc.on(two, vs, v)), 8n):
  (+ds, (+os, (+ee, (_, (_, (+le, (+k, _))))))) = h
  +x = Gr.U(Nat.add(o, List.length(&2, S.Entry, ds)))
  +m = {S.Link(So.Out(two, vs, v), two, 44) : Mu()}
  +ef = {K.some.inj(U32, x, So.Fc.on(two, vs, v), Equal.trans(Mu(), Some{x}, m, Some{So.Fc.on(two, vs, v)}, Equal.sym(Mu(), m, Some{x}, k), Ns.six.fc(two, vs, v, Ns.written(two, vs, v, sz)))) : {x == So.Fc.on(two, vs, v) : U32}}
  %ef : Gc.Le(U32.to_nat(_), 8n)
  Fw.small(Nat.add(o, List.length(&2, S.Entry, ds)), K.le.trans(Nat.add(o, List.length(&2, S.Entry, ds)), Nat.add(o, List.length(&2, S.Entry, es)), 8n, K.le.mono(o, List.length(&2, S.Entry, ds), List.length(&2, S.Entry, es),
    (%Equal.sym(Es(), es, List.append(&2, S.Entry, ds, os), ee) : Gc.Le(List.length(&2, S.Entry, ds), List.length(&2, S.Entry, _)); len.app(ds, os))), le))

def few(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), v), h: Cl.Way(i, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v))) -> Gc.Le(U32.to_nat(T.D(vs, G.Fc())), 8n):
  few.of(So.Over(N.Prog.two(g), vs, v), N.Prog.two(g), vs, v, {==}, few.count(N.Prog.two(g), vs, v, sz, S.Own.count(own), es, K.p2.fst(N.Entries.count(So.Out(N.Prog.two(g), vs, v), N.Prog.two(g), S.Own.count(own), es), S.Own.at(own, So.Out(N.Prog.two(g), vs, v), N.Prog.two(g)), Ow.either.words(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), vs, v), h))))

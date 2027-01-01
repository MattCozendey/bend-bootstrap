# The lane is still in its call, behind the save
# ==============================================
#
# ./lanes_inside_ahead.bend says the three ways of a lane in its call of the variables and of the slice from which it runs. LEMMAS goes, comes, gathers: so the clause of ./lanes_now.bend for this way holds on what the lane saves (Out of
# ./lanes_saves_on.bend), when the words of its task hold there. LEMMA task: so the clause of the whole task.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_steps.bend as T
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_next_call.bend as Nc
import ./lanes_saves_on.bend as So
import ./lanes_start_saved.bend as Ns
import ./lanes_still_lane.bend as Sl2
import ./lanes_still_task.bend as Tk
import ./lanes_inside_same.bend as Sa
import ./lanes_inside_ahead.bend as Ah

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# What the save leaves
# --------------------

def far(+two: Nat, k: Rl.Links(So.Lk(two))) -> Gc.Le(64n, So.Lk(two)):
  (_, a) = k
  a

# a word below the registers that the save does not write
def low(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +i: Nat, +sz: So.Sized(two, v), +h: Gc.Le(1n+i, 64n), b: {St.Not(Sp.Low(T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc())), 0, Gr.U(i)) == True{} : Bool}) -> {Me.Read(So.Out(two, vs, v), 0, Gr.U(i)) == Me.Read(v, 0, Gr.U(i)) : Mu()}:
  +k = So.links.of(two, v, sz)
  +lo = far(two, k)
  Equal.trans(Mu(), Me.Read(So.Out(two, vs, v), 0, Gr.U(i)), St.Get(So.Puts(two, vs, v), v, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), St.get(So.Puts(two, vs, v), v, 0, Gr.U(i), So.there(two, vs, v, sz)),
    Sv.stays(So.Lk(two), T.D(vs, Ma.Pc()), T.D(vs, Ma.Fp()), T.D(vs, Ma.Alt()), T.D(vs, Ma.Sp()), T.D(vs, Ma.Acc()), T.D(vs, G.Ripe()), T.D(vs, G.Ent()), T.D(vs, G.Join()), T.D(vs, G.Spec()), So.Fc.on(two, vs, v), T.D(vs, G.Ready()), Nil{}, v, Gr.U(i), Sv.six.low(So.Lk(two), i, k, K.le.trans(1n+i, 64n, So.Lk(two), h, lo)), b))

def six(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v)) -> S.Words.both(6n, v, 0, 0n, So.Out(two, vs, v), 0, 0n):
  (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 5), Me.Read(v, 0, 5), low(two, vs, v, 5n, sz, {==}, {==})),
    (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 4), Me.Read(v, 0, 4), low(two, vs, v, 4n, sz, {==}, {==})),
    (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 3), Me.Read(v, 0, 3), low(two, vs, v, 3n, sz, {==}, {==})),
    (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 2), Me.Read(v, 0, 2), low(two, vs, v, 2n, sz, {==}, {==})),
    (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 1), Me.Read(v, 0, 1), low(two, vs, v, 1n, sz, {==}, {==})),
    (Equal.sym(Mu(), Me.Read(So.Out(two, vs, v), 0, 0), Me.Read(v, 0, 0), low(two, vs, v, 0n, sz, {==}, {==})), Unit{}))))))

def first(n: Nat, +m: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(Nat.add(n, m), v, 0, 0n, u, 0, 0n)) -> S.Words.both(m, v, 0, 0n, u, 0, 0n):
  match n h:
    case 0n h:
      h
    case 1n+p Tuple{_, r}:
      first(p, m, v, u, r)

# those of the slice after the save, as those before it
def five(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v)) -> S.Words.both(5n, So.Out(two, vs, v), 0, 0n, v, 0, 0n):
  (low(two, vs, v, 4n, sz, {==}, {==}), (low(two, vs, v, 3n, sz, {==}, {==}), (low(two, vs, v, 2n, sz, {==}, {==}), (low(two, vs, v, 1n, sz, {==}, {==}), (low(two, vs, v, 0n, sz, {==}, {==}), Unit{})))))

def status(+l: Nat, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +sz: So.Sized(two, v), h: N.Status.now(l, two, w, v)) -> N.Status.now(l, two, w, So.Out(two, vs, v)):
  Tk.status.same(l, two, w, v, So.Out(two, vs, v), five(two, vs, v, sz), +x => a => Ns.on(two, vs, v, G.At.asks(), x, Ns.stays(two, vs, v, 123n, sz, {==}, Ns.six(123, {==}, {==}, {==}, {==}, {==}, {==})), a), h)

def three(+w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(3n, w, 0, 3n, v, 0, 3n), b: S.Words.both(6n, v, 0, 0n, u, 0, 0n)) -> S.Words.both(3n, w, 0, 3n, u, 0, 3n):
  match a b:
    case Tuple{a5, Tuple{a4, Tuple{a3, _}}} Tuple{b5, Tuple{b4, Tuple{b3, _}}}:
      (Equal.trans(Mu(), Me.Read(w, 0, 5), Me.Read(v, 0, 5), Me.Read(u, 0, 5), a5, b5), (Equal.trans(Mu(), Me.Read(w, 0, 4), Me.Read(v, 0, 4), Me.Read(u, 0, 4), a4, b4), (Equal.trans(Mu(), Me.Read(w, 0, 3), Me.Read(v, 0, 3), Me.Read(u, 0, 3), a3, b3), Unit{})))

def zeroth(+v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(6n, v, 0, 0n, u, 0, 0n)) -> {Me.Read(v, 0, 0) == Me.Read(u, 0, 0) : Mu()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a

def unread(+last: Bool, +two: Nat, +vs: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +sz: So.Sized(two, v), h: N.Unread(last, w, v)) -> N.Unread(last, w, So.Out(two, vs, v)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{b, c}}:
      Inr{(three(w, v, So.Out(two, vs, v), b, six(two, vs, v, sz)), N.unasked.same(w, v, So.Out(two, vs, v), Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(So.Out(two, vs, v), 0, 0), zeroth(v, So.Out(two, vs, v), six(two, vs, v, sz))), c))}

def held(+l: Nat, +y: Rt.Layout, +ks: Ah.Spots(), +cs: S.Cells, +s: S.Space, +m: Ah.Wds(), +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, se: Nc.Sees(two, v, u), md: Se.Mode.goes(l, v, u, two), h: Se.Lane.held(l, y, ks, cs, s, m, t, v, two)) -> Se.Lane.held(l, y, ks, cs, s, m, t, u, two):
  match se:
    case Tuple{Tuple{+e1, Tuple{+e2, e3}}, Tuple{w, _}}:
      Se.held.moved(l, y, ks, cs, s, m, t, v, u, two, e1, e2, e3, z => Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), t, v, u, 0, 16n, z, w), md, h)

# the save writes no mode
def mode(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +sz: So.Sized(two, v)) -> Se.Mode.goes(0n, v, So.Out(two, vs, v), two):
  +m2 => a2 => Ns.on(two, vs, v, G.At.mode(), m2, Ns.stays(two, vs, v, 49n, sz, {==}, Ns.six(49, {==}, {==}, {==}, {==}, {==}, {==})), a2)

def scan(+two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, se: Nc.Sees(two, v, u), h: N.Scan.same(t, v, two)) -> N.Scan.same(t, u, two):
  (_, (_, (a, _))) = se
  Se.words.trans(4n, t, v, u, 0, Nat.add(Sl.Slice.links(two), 96n), h, a)

def back(+v: Mm.Buffers, +u: Mm.Buffers, +k: U32, e: Sc.Buffer.same(v, u, k)) -> Sc.Buffer.same(u, v, k):
  Sl2.back(u, v, k, e)

def loads(+m: Ah.Wds(), +two: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, se: Nc.Sees(two, v, u), h: N.Loads.same(m, t, v, two)) -> N.Loads.same(m, t, u, two):
  match se:
    case Tuple{Tuple{+e1, Tuple{+e2, +e3}}, Tuple{w, _}}:
      Sl2.loads.of(m, two, t, v, u, (back(v, u, 1, e1), (back(v, u, 2, e2), back(v, u, 3, e3))), z => Se.words.trans(Nat.sub(Sl.Slice.links(two), 16n), t, v, u, 0, 16n, z, w), h)

# the machine, in the variables of a lane
def cpu.app(z: S.Cpu, +vm: Vs(), +more: Vs(), h: S.Vars.cpu(vm, z)) -> S.Vars.cpu(Gt.Lane.vars(vm, more), z):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      (Gt.at.app(vm, more, Ma.Pc(), 0, pc, a), (Gt.at.app(vm, more, Ma.Fp(), 0, fp, b), (Gt.at.app(vm, more, Ma.Alt(), 0, alt, c), (Gt.at.app(vm, more, Ma.Sp(), 0, sp, d), Gt.at.app(vm, more, Ma.Acc(), 0, acc, e)))))

def machine(+z: S.Cpu, +two: Nat, +ws: Vs(), +wm: Vs(), +more: Vs(), +w: Mm.Buffers, +sz: So.Sized(two, w), +e: {ws == Gt.Lane.vars(wm, more) : Vs()}, h: Ah.Machine(z, wm)) -> S.Cpu.stands(z, So.Out(two, ws, w)):
  (a, b) = h
  Ns.machine.on(z, two, ws, w, sz, ((%Equal.sym(Vs(), ws, Gt.Lane.vars(wm, more), e) : S.Vars.cpu(_, z); cpu.app(z, wm, more, a)), b))

# The three ways
# --------------

def Words(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: Ah.At, +u: Mm.Buffers) -> Data:
  match at:
    case Ah.At{_, _, +m, +ks, _, +xs, +ys}:
      N.Task.words(own, c, k, es, xs, ys, u, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)

# LEMMA. w: the slice after the turn, and ws the variables. The machine is the first ones of them, wm
def goes(g: N.Prog, l: Nat, +i: N.Far, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, at: Ah.At, now: Ah.Now, +ws: Vs(), +wm: Vs(), +more: Vs(), +w: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), w), +e: {ws == Gt.Lane.vars(wm, more) : Vs()}, ei: Ah.Count.is(l, i, Ah.Number(now)),
  st: Ah.Start.is(g, l, own, c, es, k, cs, s, at), h: Ah.Goes.on(g, l, own, es, cs, s, at, now, wm, w), wd: Words(g, own, c, es, k, cs, s, at, So.Out(N.Prog.two(g), ws, w))) -> N.Lane.goes.far(Some{i}, g, l, own, c, es, cs, s, So.Out(N.Prog.two(g), ws, w)):
  match g l at now ei st h wd:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} 0n Ah.At{+x, +u, +m, +ks, +hs, +xs, +ys} Ah.Now{+j, +z, +v, +t, +last} ei Tuple{Tuple{sn, ca}, Tuple{nf, hv}} Tuple{si, Tuple{Tuple{mc, Tuple{Tuple{s1, s2}, ar}}, Tuple{nk, Tuple{he, sc}}}} wd:
      +o = {So.Out(two, ws, w) : Mm.Buffers}
      +se = {Ns.sees(two, ws, w, sz) : Nc.Sees(two, w, o)}
      (x, (z, (u, (v, (m, (ks, (j, (hs, (k, (last, (ei, ((sn, ca), (si, ((machine(z, two, ws, wm, more, w, sz, e, mc), ((status(0n, two, ws, v, w, sz, s1), unread(last, two, ws, v, w, sz, s2)), ar)), (xs, (ys, (t, (nf, (hv, (nk,
        ((held(0n, y, ks, cs, s, m, t, w, o, two, se, mode(two, ws, w, sz), he), scan(two, t, w, o, se, sc)), wd)))))))))))))))))))))
    case N.Prog{+bs, +n, +y, +top, +two, +ms} 1n+(+q) Ah.At{+x, +u, +m, +ks, +hs, +xs, +ys} Ah.Now{+j, +z, +v, +t, +last} ei Tuple{Tuple{sn, ca}, Tuple{nf, hv}} Tuple{si, Tuple{Tuple{mc, Tuple{Tuple{s1, s2}, ar}}, Tuple{nk, Tuple{he, sc}}}} wd:
      +o = {So.Out(two, ws, w) : Mm.Buffers}
      +se = {Ns.sees(two, ws, w, sz) : Nc.Sees(two, w, o)}
      (x, (z, (u, (v, (m, (ks, (j, (hs, (k, (last, ((sn, ca), (si, ((machine(z, two, ws, wm, more, w, sz, e, mc), ((status(1n+q, two, ws, v, w, sz, s1), unread(last, two, ws, v, w, sz, s2)), ar)), (xs, (ys, (t, (nf, (hv, (nk,
        ((held(1n+q, y, ks, cs, s, m, t, w, o, two, se, Unit{}, he), scan(two, t, w, o, se, sc)), wd))))))))))))))))))))

# LEMMA. m: the lane is not in the mode of the many
def comes(g: N.Prog, +i: N.Far, +c: Ss.Call, +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +j: Nat, +x: S.Cpu, +u: Mm.Buffers, +ws: Vs(), +wm: Vs(), +more: Vs(), +w: Mm.Buffers, +m: U32, +sz: So.Sized(N.Prog.two(g), w), +e: {ws == Gt.Lane.vars(wm, more) : Vs()}, ei: {i == N.Far.to{j} : N.Far}, h: Ah.Comes.on(g, c, k, cs, s, j, x, u, wm, w),
  lm: S.Link.is(So.Out(N.Prog.two(g), ws, w), N.Prog.two(g), G.At.mode(), m), nm: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, sl: N.Silent(So.Out(N.Prog.two(g), ws, w), N.Prog.two(g)), ro: N.Room.keeps(S.Cells.mem(cs), s, 24n), wd: N.Task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, So.Out(N.Prog.two(g), ws, w), N.Prog.two(g), cs, s)) -> N.Lane.comes.far(Some{i}, g, 0n, None{}, c, Nil{}, cs, s, So.Out(N.Prog.two(g), ws, w)):
  match g ei h lm wd:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} ei Tuple{Tuple{mc, Tuple{lo, Tuple{sc, ct}}}, Tuple{sn, wy}} lm wd:
      +o = {So.Out(two, ws, w) : Mm.Buffers}
      +se = {Ns.sees(two, ws, w, sz) : Nc.Sees(two, w, o)}
      (({==}, ({==}, {==})), (x, (u, (j, (k, (ei, ((machine(x, two, ws, wm, more, w, sz, e, mc), (loads(S.Cells.mem(cs), two, u, w, o, se, lo), (scan(two, u, w, o, se, sc), (ct, ((m, (lm, nm)), sl))))), ((sn, wy), (ro, wd)))))))))

# LEMMA
def gathers(g: N.Prog, +i: N.Far, +c: Ss.Call, +es: Es(), +k: Nt.Wd, +cs: S.Cells, +s: S.Space, +x0: S.Cpu, +x: S.Cpu, +u: Mm.Buffers, +m: Ah.Wds(), +ks: Ah.Spots(), +xs: Ah.Notes(), +j: Nat, +z: S.Cpu, +v: Mm.Buffers, +last: Bool, +ws: Vs(), +wm: Vs(), +more: Vs(), +w: Mm.Buffers, +sz: So.Sized(N.Prog.two(g), w), +e: {ws == Gt.Lane.vars(wm, more) : Vs()}, ei: {i == N.Far.gathers{j, last} : N.Far},
  md: N.Gathers.mode(So.Out(N.Prog.two(g), ws, w), N.Prog.two(g)), b: Ah.Before.call(g, c, es, k, cs, s, x0, x, u, m, ks), h: Ah.Gathers.on(g, cs, s, x, u, m, ks, j, z, v, last, wm, w), nf: N.Noted.fine(xs, c, N.Entries.deep(es, 0n)), wd: N.Task.words(None{}, c, k, es, xs, Nil{}, So.Out(N.Prog.two(g), ws, w), N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)) ->
  N.Lane.gathers.far(Some{i}, g, 0n, None{}, c, es, cs, s, So.Out(N.Prog.two(g), ws, w)):
  match g md b h wd:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} md b Tuple{st, Tuple{Tuple{mc, Tuple{s1, s2}}, Tuple{he, sc}}} wd:
      +o = {So.Out(two, ws, w) : Mm.Buffers}
      +se = {Ns.sees(two, ws, w, sz) : Nc.Sees(two, w, o)}
      (({==}, {==}), (md, (x0, (x, (z, (u, (v, (m, (ks, (j, (k, (last, (ei, (b, (st, ((machine(z, two, ws, wm, more, w, sz, e, mc), (status(0n, two, ws, v, w, sz, s1), unread(last, two, ws, v, w, sz, s2))), (xs, (nf, ((held(0n, y, ks, cs, s, m, v, w, o, two, se, mode(two, ws, w, sz), he), scan(two, v, w, o, se, sc)), wd)))))))))))))))))))

# The task
# --------

def Way(+i: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers) -> Data:
  Gc.Alt(N.Lane.goes.far(Some{i}, g, l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, l, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, l, own, c, es, cs, s, v)))

# what the task says of the links, but for its way
def Told(+g: N.Prog, +e: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +v: Mm.Buffers) -> Data:
  +two = N.Prog.two(g)
  Gc.And(S.Link.is(v, two, G.At.epoch(), e), Gc.And(S.Link.is(v, two, 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, two), N.Ready.of(v, two, own, es, said))))

def told(+g: N.Prog, +e: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +v: Mm.Buffers, +u: Mm.Buffers, +ls: Sa.Ls(N.Prog.two(g), v, u), h: Told(g, e, said, l, own, es, v)) -> Told(g, e, said, l, own, es, u):
  (a, (b, (c, d))) = h
  +two = N.Prog.two(g)
  (Sa.link(G.At.epoch(), e, two, v, u, ls, {==}, a), (Sa.link(17, S.Doing(l, own), two, v, u, ls, {==}, b), (Sa.place(own, two, v, u, ls, c), Sa.ready(two, v, u, own, es, said, ls, d))))

# LEMMA. bs: the buffers after the save, v: what the lane sees of them
def task(+i: N.Far, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +v: Mm.Buffers, rs: S.Records.at(es, cs), vw: S.View.of(bs, l, N.Prog.two(g), v), t: Told(g, e, said, l, own, es, v), sp: Ah.Space.is(l, cs, s), w: Way(i, g, l, own, c, es, cs, s, v)) ->
  N.Task.goes.far(Some{i}, g, e, said, cs, bs, Nc.Runs(l, own, c, es)):
  (a, (b, (c2, d))) = t
  (rs, (v, (vw, (a, ((b, (c2, d)), (s, (sp, w)))))))

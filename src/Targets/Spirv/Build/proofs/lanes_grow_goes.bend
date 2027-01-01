# A lane that goes on, after the host's answer
# ============================================
#
# N.Lane.goes of ./lanes_now.bend. The first lane: when the answer changed nothing, its walk stands where it stood; else the walk takes one step more, the answer (./lanes_grow_out.bend). Another lane sees the same as before (./lanes_grow_held.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_clean_code.bend as Cc
import ./lanes_pieces.bend as P
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_grow.bend as Q
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/impl.bend as Sv
import ./lanes_host.bend as H
import ./lanes_boots_host.bend as Bh
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_grow_lane.bend as L
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_break.bend as B
import ./lanes_grow_walk.bend as Wk
import ../../Model/proofs/up.bend as Up
import ./lanes_apart.bend as Ap
import ./lanes_rest_half.bend as Rh
import ./lanes_lists.bend as Ll
import ./lanes_left_watch.bend as Lf
import ./lanes_follow_hat.bend as Fh
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_grow_held.bend as Hd
import ./lanes_grow_bond.bend as Bo
import ../../../../Shared/proofs/u32.bend as Uu
import ./lanes_grow_step.bend as Sp
import ./lanes_grow_stay.bend as St
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as Ho
import ./lanes_grow_out.bend as Ot
import ./lanes_still_task.bend as Tk
import ./lanes_solo_break.bend as Sk

def Mu() -> Data:
  Maybe<&2, U32>

def Entries() -> Data:
  List<&2, S.Entry>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The number of the first lane
# ----------------------------

def ix.of(i: Maybe<&2, N.Far>, +k: Q.Reply, +f: N.Far, +f2: N.Far, -X: Data, -Y: Data, +e: {Q.Later(k, f) == f2 : N.Far}, g: X -> Y, h: N.Asked(i, 0n, f, X)) -> N.Asked(Q.Ix.of(i, k), 0n, f2, Y):
  match i h:
    case None{} a:
      g(a)
    case Some{+f0} Tuple{+q, a}:
      (Equal.trans(N.Far, Q.Later(k, f0), Q.Later(k, f), f2, Equal.cong(N.Far, N.Far, z => Q.Later(k, z), f0, f, q), e), g(a))

def Sort(r: Q.Host) -> Q.Reply:
  match r:
    case Q.Host{_, _, _, k}:
      k

def ix(r: Q.Host, +i: Maybe<&2, N.Far>, +f: N.Far, +f2: N.Far, -X: Data, -Y: Data, +e: {Q.Later(Sort(r), f) == f2 : N.Far}, g: X -> Y, h: N.Asked(i, 0n, f, X)) -> N.Asked(Q.Ix(r, i), 0n, f2, Y):
  match r e:
    case Q.Host{_, _, _, +k} +e:
      ix.of(i, k, f, f2, X, Y, e, g, h)

# another lane says no number
def other.of(i: Maybe<&2, N.Far>, i2: Maybe<&2, N.Far>, +j: Nat, +f: N.Far, +f2: N.Far, -X: Data, -Y: Data, g: X -> Y, h: N.Asked(i, 1n+j, f, X)) -> N.Asked(i2, 1n+j, f2, Y):
  match i i2 h:
    case None{} None{} a:
      g(a)
    case None{} Some{_} a:
      g(a)
    case Some{_} None{} a:
      g(a)
    case Some{_} Some{_} a:
      g(a)

# The status, when the answer changed nothing
# -------------------------------------------

def zero.idle(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: N.Status.first(two, w, v)) -> S.Control.is(w, 0, 0):
  match h:
    case Inl{Tuple{a, _}}:
      a
    case Inr{Tuple{+s, _}}:
      Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{0}, Bo.word.zero(w, v, s), z)

def walk.zero(x: H.Act, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, h: St.Stay(x, two, v), +s: N.Status.first(two, w, v)) -> S.Control.is(w, 0, 0):
  match x h:
    case H.Act.idle{} +z:
      zero.idle(two, w, v, z, s)
    case H.Act.more{_, _} Tuple{_, Tuple{+v0, Tuple{+as, _}}}:
      Bo.status.more(two, w, v, v0, as, s)

def lane.zero(+x: H.Act, +t: Nat, +two: Nat, +v: Mm.Buffers, +f: H.Fine(v, x), h: H.Has(v, 0)) -> S.Control.is(Gh.Up(x, t, v), 0, 0):
  +c = {H.Done(v, x) : Mm.Buffers}
  Equal.trans(Mu(), Me.Read(Gh.Up(x, t, v), 0, 0), Me.Read(H.To(v, x, t), 0, 0), Some{0}, Q.say.word(x, v, H.To(v, x, t), 0, f, ({==}, {==})),
    Equal.trans(Mu(), Me.Read(H.To(v, x, t), 0, 0), Me.Read(Sv.Spirv.with_control(c, 0, 0), 0, 0), Some{0}, H.put.other(Sv.Spirv.with_control(c, 0, 0), 2, U32.from_nat(t), 0, {==}), H.put.there(c, 0, 0, H.done.has(v, x, 0, f, h))))

def idle.word(+t: Nat, +v: Mm.Buffers, +j: U32, +h0: H.No(U32.is_eq(j, 0)), +h2: H.No(U32.is_eq(j, 2))) -> {Me.Read(H.To(v, H.Act.idle{}, t), 0, j) == Me.Read(v, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(H.To(v, H.Act.idle{}, t), 0, j), Me.Read(Sv.Spirv.with_control(v, 0, 0), 0, j), Me.Read(v, 0, j), H.put.other(Sv.Spirv.with_control(v, 0, 0), 2, U32.from_nat(t), j, h2), H.put.other(v, 0, 0, j, h0))

def idle.back(+t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +j: U32, +h0: H.No(U32.is_eq(j, 0)), +h2: H.No(U32.is_eq(j, 2)), +e: {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}) -> {Me.Read(w, 0, j) == Me.Read(H.To(v, H.Act.idle{}, t), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(v, 0, j), Me.Read(H.To(v, H.Act.idle{}, t), 0, j), e, Equal.sym(Mu(), Me.Read(H.To(v, H.Act.idle{}, t), 0, j), Me.Read(v, 0, j), idle.word(t, v, j, h0, h2)))

def unread(x: H.Act, +t: Nat, +two: Nat, +last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +f: H.Fine(v, x), +w0: S.Control.is(w, 0, 0), h: St.Stay(x, two, v), u: N.Unread(last, w, v)) -> N.Unread(last, w, Gh.Up(x, t, v)):
  match x h u:
    case H.Act.more{_, _} Tuple{_, Tuple{+v0, _}} u:
      Inl{Bo.unread.more(last, w, v, v0, w0, u)}
    case H.Act.idle{} _ Inl{e}:
      Inl{e}
    case H.Act.idle{} +z Inr{Tuple{Tuple{+a, Tuple{+b, Tuple{+c, _}}}, _}}:
      Inr{((idle.back(t, w, v, 5, {==}, {==}, a), (idle.back(t, w, v, 4, {==}, {==}, b), (idle.back(t, w, v, 3, {==}, {==}, c), Unit{}))), Inl{lane.zero(H.Act.idle{}, t, two, v, Unit{}, H.has(v, 0, 0, z))})}

def Status2(+two: Nat, +last: Bool, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(N.Status.first(two, w, v), N.Unread(last, w, v))

def status.of(+x: H.Act, +t: Nat, +two: Nat, +last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +f: H.Fine(v, x), +h: St.Stay(x, two, v), +w0: S.Control.is(w, 0, 0), u: N.Unread(last, w, v)) -> Status2(two, last, w, Gh.Up(x, t, v)):
  (Inl{(w0, Inl{lane.zero(x, t, two, v, f, Q.facts.has(Q.Reply.stay{}, x, two, v, h))})}, unread(x, t, two, last, w, v, f, w0, h, u))

def status.to(r: Q.Host, +two: Nat, +last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: St.Is.stay(r), e: {u == Q.To(r, v) : Mm.Buffers}, b: Q.Base(r, two, v), h: Status2(two, last, w, v)) -> Status2(two, last, w, u):
  match r k e b h:
    case Q.Host{_, +x, +t, Q.Reply.stay{}} _ +e Tuple{+f, Tuple{_, +y}} Tuple{+s, +un}:
      %Equal.sym(Mm.Buffers, u, Gh.Up(x, t, v), e) : Status2(two, last, w, _)
      status.of(x, t, two, last, w, v, f, y, walk.zero(x, two, w, v, y, s), un)
    case Q.Host{_, _, _, Q.Reply.said{}} k _ _ _:
      Empty.absurd(Status2(two, last, w, u), k)
    case Q.Host{_, _, _, Q.Reply.more{}} k _ _ _:
      Empty.absurd(Status2(two, last, w, u), k)

# LEMMA
def status(+r: Q.Host, +two: Nat, +last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, k: St.Is.stay(r), s: Q.Sim(True{}, r, two, v, u), h: Status2(two, last, w, v)) -> Status2(two, last, w, u):
  match s:
    case Tuple{_, Tuple{Tuple{e, b}, _}}:
      status.to(r, two, last, w, v, u, k, e, b, h)

# The clauses of a lane that goes on
# ----------------------------------

def goes.stay(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +ok: St.Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +q: Q.Sim(True{}, r, two, v, u), h: Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, v)) -> Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, u):
  match h:
    case (a1, (a2, ((a3, (a4, a6)), (+xs, (+ys, (+t, (a7, (a8, (a9, ((b1, b2), b3)))))))))):
      (a1, (a2, ((L.stands(z, True{}, r, two, v, u, q, a3), (status(r, two, last, w, v, u, ok, q, a4), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((St.held(y, ks, cs, p, m, r, two, t, v, u, ok, fs, q, b1), L.scan.same(True{}, r, two, t, v, u, q, b2)),
        L.task.words(own, c, k, es, xs, ys, True{}, r, two, v, u, Se.Cells.seen(cs, m, ks), p, q, b3)))))))))))

# A new walk
# ----------

# the first lane stands at g, one step further
def New(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +next: Bool, +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, g => Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, u0, g, m, ks, 1n+j, hs, k, next, u))

# the parts of the clauses that the answer leaves
def Rest(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, +xs: List<&2, S.Noted>, +ys: N.Halfs()) -> Data:
  Gc.And(Gc.And(Gc.And(Gc.And(N.Calls.in(u0, two), Unit), N.Call.at(n, ms, top, 0n, c, k, x, u0, Se.Cells.seen(cs, m, ks), p)), N.Since(j, 0n, N.Prog{bs, n, y, top, two, ms}, x, u0, z, w, last, hs)),
    Gc.And(Gc.And(S.Cpu.stands(z, v), Gc.And(N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs))), Gc.And(Gc.And(Se.Lane.memory(ks, cs, m), Se.Cap.now(0n, p, v, two)), N.Task.words(own, c, k, es, xs, ys, v, two, Se.Cells.seen(cs, m, ks), p))))

def new.at(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +next: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +xs: List<&2, S.Noted>, +ys: N.Halfs(), +q: Q.Sim(True{}, r, two, v, u), a: Rest(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, v, xs, ys),
  o: Ot.Out(On.Notes(ys, N.Task.count(own, es, xs), p), y, ks, p, two, w, u, last, next)) -> New(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, next, u):
  match a o:
    case Tuple{Tuple{a1, a2}, Tuple{Tuple{a3, Tuple{a4, a5}}, Tuple{Tuple{b1, b2}, b3}}} Tuple{+g, Tuple{+t2, Tuple{Tuple{+h1, Tuple{+h2, +h3}}, Tuple{s, Tuple{+e, Tuple{vw, sc}}}}}}:
      (g, (a1, (Sk.walk(j, False{}, last, 0n, N.Prog{bs, n, y, top, two, ms}, S.Cpu.vars(x, Gr.U(two)), u0, z, w, hs, g, next, h1, h2, h3, a2), ((L.stands(z, True{}, r, two, v, u, q, a3), (s, Unit{})), (xs, (ys, (t2, (a4, (a5, (Wk.puts.to(ys, N.Task.count(own, es, xs), p, g, t2, e),
        ((((b1, Hd.cap(0n, True{}, r, two, p, v, u, q, b2)), vw), sc), L.task.words(own, c, k, es, xs, ys, True{}, r, two, v, u, Se.Cells.seen(cs, m, ks), p, q, b3))))))))))))

# Whether an answer waits then
def Next(k: Q.Reply, +last: Bool) -> Bool:
  match k:
    case Q.Reply.said{}:
      True{}
    case _:
      last

# the answer is a step of the walk
def Is.step(r: Q.Host) -> Data:
  match r:
    case Q.Host{_, _, _, Q.Reply.stay{}}:
      Empty
    case _:
      Unit

def out.to(r: Q.Host, +ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +la: Bool, k: Is.step(r), e: {u == Q.To(r, v) : Mm.Buffers}, b: Q.Base(r, two, v), gr: Q.Grows(v, u, 1), +h: Ot.In(ps, y, ks, p, two, w, t, v, la)) -> Ot.Out(ps, y, ks, p, two, w, u, la, Next(Sort(r), la)):
  match r k e b gr:
    case Q.Host{_, _, _, Q.Reply.stay{}} k _ _ _:
      Empty.absurd(Ot.Out(ps, y, ks, p, two, w, u, la, la), k)
    case Q.Host{_, H.Act.more{+a, +kk}, +tt, Q.Reply.said{}} _ +e Tuple{+f, Tuple{+hw, +q}} +gr:
      %Equal.sym(Mm.Buffers, u, Gh.Up(H.Act.more{a, kk}, tt, v), e) : Ot.Out(ps, y, ks, p, two, w, _, la, True{})
      Ot.said(ps, y, ks, p, two, a, kk, tt, w, t, v, la, (%e : Q.Grows(v, _, 1); gr), f, hw, q, h)
    case Q.Host{_, H.Act.more{+a, +kk}, +tt, Q.Reply.more{}} _ +e Tuple{+f, Tuple{+hw, +q}} +gr:
      %Equal.sym(Mm.Buffers, u, Gh.Up(H.Act.more{a, kk}, tt, v), e) : Ot.Out(ps, y, ks, p, two, w, _, la, la)
      Ot.more(ps, y, ks, p, two, a, kk, tt, w, t, v, la, (%e : Q.Grows(v, _, 1); gr), f, hw, q, h)
    case Q.Host{_, H.Act.idle{}, _, Q.Reply.said{}} _ _ Tuple{_, Tuple{_, q}} _:
      Empty.absurd(Ot.Out(ps, y, ks, p, two, w, u, la, True{}), q)
    case Q.Host{_, H.Act.idle{}, _, Q.Reply.more{}} _ _ Tuple{_, Tuple{_, q}} _:
      Empty.absurd(Ot.Out(ps, y, ks, p, two, w, u, la, la), q)

# LEMMA
def out(+r: Q.Host, +ps: O.Ps(), +y: Rt.Layout, +ks: Spots(), +p: S.Space, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +la: Bool, k: Is.step(r), s: Q.Sim(True{}, r, two, v, u), +h: Ot.In(ps, y, ks, p, two, w, t, v, la)) -> Ot.Out(ps, y, ks, p, two, w, u, la, Next(Sort(r), la)):
  match s:
    case Tuple{_, Tuple{Tuple{e, b}, Tuple{g, _}}}:
      out.to(r, ps, y, ks, p, two, w, t, v, u, la, k, e, b, g, h)

def goes.step(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +ok: Is.step(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +q: Q.Sim(True{}, r, two, v, u), h: Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, v)) -> New(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, Next(Sort(r), last), u):
  match h:
    case (a1, (a2, ((a3, (a4, a6)), (+xs, (+ys, (+t, (a7, (a8, (a9, (((b0, +vw), +b2), b3)))))))))):
      +ps = {On.Notes(ys, N.Task.count(own, es, xs), p) : O.Ps()}
      new.at(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, Next(Sort(r), last), r, v, u, xs, ys, q, ((a1, a2), ((a3, (a7, a8)), (b0, b3))),
        out(r, ps, y, ks, p, two, w, t, v, u, last, ok, q, ((fs, a4), ((Wk.ones(ys, N.Task.count(own, es, xs), p), Wk.puts.of(ys, N.Task.count(own, es, xs), p, w, t, a9)), (vw, b2)))))

# A lane that is not the first one
# --------------------------------

def last.same(+w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: S.Words.both(5n, u, 0, 0n, v, 0, 0n), h: N.Status.last(w, v)) -> N.Status.last(w, u):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{Tk.six(5n, w, v, u, a, e)}

def read.at(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +q: Q.Sim(False{}, r, two, v, u)) -> {Me.Read(v, 0, Gr.U(i)) == Me.Read(u, 0, Gr.U(i)) : Mu()}:
  Equal.sym(Mu(), Me.Read(u, 0, Gr.U(i)), Me.Read(v, 0, Gr.U(i)), Q.same(False{}, r, two, v, u, i, Q.first.lt(two, i, hi), {==}, q))

def reads(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Q.Sim(False{}, r, two, v, u)) -> Tk.Reads(v, u):
  ((read.at(r, two, v, u, 5n, {==}, q), (read.at(r, two, v, u, 4n, {==}, q), (read.at(r, two, v, u, 3n, {==}, q), Unit{}))), Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(u, 0, 0), read.at(r, two, v, u, 0n, {==}, q)))

def other.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +i: Nat, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +rl: Hd.Real(y, cs, 1n+i, p, v), +q: Q.Sim(False{}, r, two, v, u), h: Tk.Goes(bs, n, y, top, two, ms, 1n+i, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, v)) -> Tk.Goes(bs, n, y, top, two, ms, 1n+i, own, c, es, cs, p, x, z, u0, w, m, ks, j, hs, k, last, u):
  match h:
    case (a1, (a2, ((a3, ((a4, a5), a6)), (+xs, (+ys, (+t, (a7, (a8, (a9, ((b1, b2), b3)))))))))):
      (a1, (a2, ((L.stands(z, False{}, r, two, v, u, q, a3), ((last.same(w, v, u, Q.status(False{}, r, two, v, u, q), a4), Tk.unread(last, w, v, u, Inl{reads(r, two, v, u, q)}, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((Hd.held(i, y, ks, cs, p, m, r, two, t, v, u, q, rl, b1), L.scan.same(False{}, r, two, t, v, u, q, b2)),
        L.task.words(own, c, k, es, xs, ys, False{}, r, two, v, u, Se.Cells.seen(cs, m, ks), p, q, b3)))))))))))

# A collection
# ------------

def steps(j: Nat, +a: Bool, +la: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +next: Bool, +p: N.Break.puts(w, u, two), +q: N.Break.next(la, w, u, next), h: N.Steps.go(j, a, la, two, vs, v, d, w)) -> N.Steps.go(1n+j, a, next, two, vs, v, d, u):
  match j h:
    case 0n Tuple{+e, Tuple{c, +e3}}:
      Inr{Inr{(u, (next, (((%e : N.Break.puts(_, u, two); p), (%e3 : N.Break.next(_, v, u, next); (%e : N.Break.next(la, _, u, next); q))), ({==}, (c, {==})))))}}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}:
      Inl{(ws, (u1, (r, steps(k, False{}, la, two, ws, u1, d, w, u, next, p, q, rest))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u1, (r, steps(k, False{}, la, two, ws, u1, d, w, u, next, p, q, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u1, Tuple{+b, Tuple{r, rest}}}}}:
      Inr{Inr{(u1, (b, (r, steps(k, b, la, two, vs, u1, d, w, u, next, p, q, rest))))}}

def collects(j: Nat, +a: Bool, +la: Bool, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +u: Mm.Buffers, +next: Bool, +p: N.Break.puts(w, u, two), +q: N.Break.next(la, w, u, next), h: N.Collects.go(j, a, la, two, vs, v, d, w)) -> N.Collects.go(1n+j, a, next, two, vs, v, d, u):
  match j h:
    case 0n Tuple{+e, Tuple{c, +e3}}:
      Inr{Inr{(u, (next, (((%e : N.Break.puts(_, u, two); p), (%e3 : N.Break.next(_, v, u, next); (%e : N.Break.next(la, _, u, next); q))), ({==}, (c, {==})))))}}
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}:
      Inl{(ws, (u1, (r, collects(k, False{}, la, two, ws, u1, d, w, u, next, p, q, rest))))}
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u1, Tuple{r, rest}}}}}:
      Inr{Inl{(ws, (u1, (r, collects(k, False{}, la, two, ws, u1, d, w, u, next, p, q, rest))))}}
    case 1n+(+k) Inr{Inr{Tuple{+u1, Tuple{+b, Tuple{r, rest}}}}}:
      Inr{Inr{(u1, (b, (r, collects(k, b, la, two, vs, u1, d, w, u, next, p, q, rest))))}}

def gathers.stay(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +k: Nt.Wd, +last: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +ok: St.Is.stay(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +q: Q.Sim(True{}, r, two, v, u), h: Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, v)) -> Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, u):
  match h:
    case (a1, (a2, ((a3, a4), (+xs, (a7, ((b1, b2), b3)))))):
      (a1, (a2, ((L.stands(z, True{}, r, two, v, u, q, a3), status(r, two, last, w, v, u, ok, q, a4)), (xs, (a7, ((St.held(y, ks, cs, p, m, r, two, w, v, u, ok, fs, q, b1), L.scan.same(True{}, r, two, w, v, u, q, b2)),
        L.task.words(None{}, c, k, es, xs, Nil{}, True{}, r, two, v, u, Se.Cells.seen(cs, m, ks), p, q, b3)))))))

def Gathered(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +k: Nt.Wd, +last: Bool, +next: Bool, +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, g => Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, u0, g, m, ks, 1n+j, k, next, u))

def Rest.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +k: Nt.Wd, +last: Bool, +v: Mm.Buffers, +xs: List<&2, S.Noted>) -> Data:
  Gc.And(Gc.And(Gc.And(N.Calls.in(u0, two), Gc.And(N.Call.at(n, ms, top, 0n, c, k, x0, u0, Se.Cells.seen(cs, m, ks), p), N.Gathers.at(n, top, c, x0, x, u0))), N.Collects.on(j, two, x, u0, z, w, last)),
    Gc.And(Gc.And(S.Cpu.stands(z, v), N.Noted.fine(xs, c, N.Entries.deep(es, 0n))), Gc.And(Gc.And(Se.Lane.memory(ks, cs, m), Se.Cap.now(0n, p, v, two)), N.Task.words(None{}, c, k, es, xs, Nil{}, v, two, Se.Cells.seen(cs, m, ks), p))))

def gathered.at(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +k: Nt.Wd, +last: Bool, +next: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +xs: List<&2, S.Noted>, +q: Q.Sim(True{}, r, two, v, u), a: Rest.in(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, v, xs),
  o: Ot.Out(Nil{}, y, ks, p, two, w, u, last, next)) -> Gathered(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, next, u):
  match a o:
    case Tuple{Tuple{a1, a2}, Tuple{Tuple{a3, a4}, Tuple{Tuple{b1, b2}, b3}}} Tuple{+g, Tuple{+t2, Tuple{Tuple{+h1, Tuple{+h2, _}}, Tuple{s, Tuple{+e, Tuple{+vw, +sc}}}}}}:
      +eg = {K.some.inj(Mm.Buffers, t2, g, Equal.sym(O.Ms(), Some{g}, Some{t2}, e)) : {t2 == g : Mm.Buffers}}
      (g, (a1, (collects(j, False{}, last, two, S.Cpu.vars(x, Gr.U(two)), u0, z, w, g, next, h1, h2, a2), ((L.stands(z, True{}, r, two, v, u, q, a3), s), (xs, (a4, ((((b1, Hd.cap(0n, True{}, r, two, p, v, u, q, b2)), (%eg : Se.Lane.view(0n, y, ks, p, _, u, two); vw)), (%eg : N.Scan.same(_, u, two); sc)),
        L.task.words(None{}, c, k, es, xs, Nil{}, True{}, r, two, v, u, Se.Cells.seen(cs, m, ks), p, q, b3))))))))

def gathers.step(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +u0: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ks: Spots(), +j: Nat, +k: Nt.Wd, +last: Bool, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +ok: Is.step(r), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +q: Q.Sim(True{}, r, two, v, u), h: Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, v)) -> Gathered(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, Next(Sort(r), last), u):
  match h:
    case (a1, (a2, ((a3, a4), (+xs, (a7, (((b0, +vw), +b2), b3)))))):
      gathered.at(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, u0, w, m, ks, j, k, last, Next(Sort(r), last), r, v, u, xs, q, ((a1, a2), ((a3, a7), (b0, b3))), out(r, Nil{}, y, ks, p, two, w, w, v, u, last, ok, q, ((fs, a4), ((Unit{}, {==}), (vw, b2)))))

# The way back: nobody asks then
# ------------------------------

def quiet.said(-X: Type, +two: Nat, +v: Mm.Buffers, +a: U32, pa: H.Place(a), +as: S.Link.is(v, two, G.At.asks(), a), +z: S.Link.is(v, two, G.At.asks(), 0)) -> X:
  match pa:
    case Inl{e}:
      Bo.asks.two(X, v, two, 0, 1, {==}, z, (%e : S.Link.is(v, two, G.At.asks(), _); as))
    case Inr{e}:
      Bo.asks.two(X, v, two, 0, 2, {==}, z, (%e : S.Link.is(v, two, G.At.asks(), _); as))

def link.two(-X: Type, +v: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, +h: {U32.is_eq(x, y) == False{} : Bool}, a: S.Link.is(v, two, i, x), b: S.Link.is(v, two, i, y)) -> X:
  K.ff(X, Equal.trans(Bool, False{}, U32.is_eq(x, y), True{}, Equal.sym(Bool, U32.is_eq(x, y), False{}, h), (%K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), i)), Some{y}, Equal.sym(Mu(), Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), i)), Some{x}, a), b)) : {U32.is_eq(x, _) == True{} : Bool}; Qn.eq.same(x))))

def quiet.more(-X: Type, +two: Nat, +v: Mm.Buffers, w: Q.Wish(two, v), h: N.Silent(v, two)) -> X:
  match w h:
    case Inl{a} Tuple{Tuple{+m, Tuple{b, +n}}, _}:
      link.two(X, v, two, G.At.mode(), m, G.Mode.asked(), n, b, a)
    case Inr{a} Tuple{_, Tuple{b, _}}:
      link.two(X, v, two, G.At.short(), 0, 2, {==}, b, a)

def quiet.of(k: Q.Reply, x: H.Act, +two: Nat, +v: Mm.Buffers, f: H.Fine(v, x), q: Q.Facts(k, x, two, v), h: N.Silent(v, two)) -> St.Is.stay(Q.Host{False{}, x, 0n, k}):
  match k x f q h:
    case Q.Reply.stay{} _ _ _ _:
      Unit{}
    case Q.Reply.said{} H.Act.more{+a, _} Tuple{pa, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+as, _}}}} Tuple{_, Tuple{_, +z}}:
      quiet.said(Empty, two, v, a, pa, as, z)
    case Q.Reply.more{} H.Act.more{_, _} _ Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{w, _}}}}}}} h:
      quiet.more(Empty, two, v, w, h)
    case Q.Reply.said{} H.Act.idle{} _ q _:
      q
    case Q.Reply.more{} H.Act.idle{} _ q _:
      q

def quiet.at(r: Q.Host, +two: Nat, +v: Mm.Buffers, b: Q.Base(r, two, v), h: N.Silent(v, two)) -> St.Is.stay(r):
  match r b:
    case Q.Host{_, +x, _, Q.Reply.stay{}} _:
      Unit{}
    case Q.Host{_, +x, _, Q.Reply.said{}} Tuple{f, Tuple{_, q}}:
      quiet.of(Q.Reply.said{}, x, two, v, f, q, h)
    case Q.Host{_, +x, _, Q.Reply.more{}} Tuple{f, Tuple{_, q}}:
      quiet.of(Q.Reply.more{}, x, two, v, f, q, h)

# LEMMA
def quiet(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Sim(True{}, r, two, v, u), h: N.Silent(v, two)) -> St.Is.stay(r):
  match s:
    case Tuple{_, Tuple{Tuple{_, b}, _}}:
      quiet.at(r, two, v, b, h)

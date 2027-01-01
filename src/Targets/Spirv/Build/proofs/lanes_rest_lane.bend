# The clause of another lane, with the view after the turn
# ========================================================
#
# For ./lanes_rest.bend. x has the control of v (e). So each clause on control holds of x when it held of v, and Lane.goes and Lane.leaves only need what the lane holds (Se.Lane.held) anew.

import Base
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/rel.bend as Lr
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
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_rest_view.bend as Vi
import ./lanes_still_task.bend as Tk
import ./lanes_clean_code.bend as Cc
import ../../Code/impl.bend as Cd

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# x has the control of v
def Ctl(+v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Sc.Buffer.same(x, v, 0)

def control(+v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +k: U32, +e: Ctl(v, x), h: S.Control.is(v, i, k)) -> S.Control.is(x, i, k):
  Equal.trans(Mu(), Me.Read(x, 0, i), Me.Read(v, 0, i), Some{k}, Vi.at.read(v, x, 0, i, e), h)

def link(+v: Mm.Buffers, +x: Mm.Buffers, +two: Nat, +i: U32, +k: U32, +e: Ctl(v, x), h: S.Link.is(v, two, i, k)) -> S.Link.is(x, two, i, k):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{k}, Vi.at.read(v, x, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), e), h)

# nothing is asked and nothing is wished
def silent(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Silent(v, two)) -> N.Silent(x, two):
  match h:
    case ((+m, (a, n)), (s, k)):
      ((m, (link(v, x, two, G.At.mode(), m, e, a), n)), (link(v, x, two, G.At.short(), 0, e, s), link(v, x, two, G.At.asks(), 0, e, k)))

def silent.lane(l: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Silent.lane(l, v, two)) -> N.Silent.lane(l, x, two):
  match l h:
    case 0n h:
      silent(two, v, x, e, h)
    case 1n+_ _:
      Unit{}

def right(n: Nat, +t: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +i: Nat, +e: Sc.Buffer.same(x, v, b), h: S.Words.both(n, t, b, i, v, b, i)) -> S.Words.both(n, t, b, i, x, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, r}:
      +j = Gr.U(Nat.add(i, p))
      (Equal.trans(Mu(), Me.Read(t, b, j), Me.Read(v, b, j), Me.Read(x, b, j), a, Equal.sym(Mu(), Me.Read(x, b, j), Me.Read(v, b, j), Vi.at.read(v, x, b, j, e))), right(p, t, v, x, b, i, e, r))

def saved(c: S.Cpu, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: S.Cpu.saved(c, v)) -> S.Cpu.saved(c, x):
  match c h:
    case S.Cpu{+a, +f, +g, +p, +k} Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, x5}}}}:
      (control(v, x, 6, a, e, x1), (control(v, x, 7, f, e, x2), (control(v, x, 8, g, e, x3), (control(v, x, 9, p, e, x4), control(v, x, 10, k, e, x5)))))

def stands(+c: S.Cpu, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: S.Cpu.stands(c, v)) -> S.Cpu.stands(c, x):
  match h:
    case Tuple{h1, h2}:
      (saved(c, v, x, e, h1), h2)

def own.at(o: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: S.Own.at(o, v, two)) -> S.Own.at(o, x, two):
  match o h:
    case None{} _:
      Unit{}
    case Some{S.Own{+id, _, _}} Tuple{a, Tuple{b, c}}:
      (link(v, x, two, 64, S.Bytes(id), e, a), (link(v, x, two, 65, 3, e, b), link(v, x, two, G.At.own(), S.Bytes(id), e, c)))

def offers.at(es: Es(), +two: Nat, +i: U32, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: S.Offers.at(es, v, two, i)) -> S.Offers.at(es, x, two, i):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, r}:
      ((link(v, x, two, i, 0, e, a), link(v, x, two, U32.inc(i), 4, e, b)), offers.at(rest, two, U32.add(i, 2), v, x, e, r))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, r}:
      ((link(v, x, two, i, S.Bytes(id), e, a), link(v, x, two, U32.inc(i), S.Phase.number(p), e, b)), offers.at(rest, two, U32.add(i, 2), v, x, e, r))

def waits(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +id: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Waits.at(v, two, own, es, id)) -> N.Waits.at(x, two, own, es, id):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{p, q}}}}:
      +k = Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))
      (a, (own.at(own, two, v, x, e, b), (offers.at(es, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), v, x, e, c), (link(v, x, two, Gr.U(Nat.add(64n, Nat.double(k))), S.Bytes(id), e, p), link(v, x, two, Gr.U(Nat.add(65n, Nat.double(k))), 5, e, q)))))

def entries.count(+two: Nat, +o: Nat, +es: Es(), +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Entries.count(v, two, o, es)) -> N.Entries.count(x, two, o, es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+y, Tuple{x6, Inl{x7}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (link(v, x, two, 44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds))), e, x5), (y, (link(v, x, two, 45, y, e, x6), Inl{x7})))))))))
    case Tuple{+ds, Tuple{+os, Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{+y, Tuple{x6, Inr{Tuple{x7, Tuple{+z, Tuple{x8, x9}}}}}}}}}}}}}:
      (ds, (os, (x1, (x2, (x3, (x4, (link(v, x, two, 44, Gr.U(Nat.add(o, List.length(&2, S.Entry, ds))), e, x5), (y, (link(v, x, two, 45, y, e, x6), Inr{(x7, (z, (link(v, x, two, 20, z, e, x8), x9)))})))))))))

def join.now(+two: Nat, +c: Ss.Call, +own: Bool, +xs: List<&2, S.Frames()>, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Join.now(v, two, c, own, xs)) -> N.Join.now(x, two, c, own, xs):
  match h:
    case Inl{Tuple{a, Tuple{Tuple{+z, Tuple{z1, Tuple{z2, z3}}}, y}}}:
      Inl{(link(v, x, two, 21, 1, e, a), ((z, (link(v, x, two, 20, z, e, z1), (link(v, x, two, 44, z, e, z2), z3))), y))}
    case Inr{Tuple{a, y}}:
      Inr{(link(v, x, two, 21, 0, e, a), y)}

def given(+two: Nat, +es: List<&2, S.Entry>, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Join.given(v, two, es)) -> N.Join.given(x, two, es):
  match h:
    case Inl{a}:
      Inl{link(v, x, two, 21, 0, e, a)}
    case Inr{y}:
      Inr{y}

def task.words(+own: Maybe<&2, S.Own>, +c: Ss.Call, +k: Nt.Wd, +es: Es(), +xs: List<&2, S.Noted>, +ys: N.Halfs(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +p: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x),
  h: N.Task.words(own, c, k, es, xs, ys, v, two, S.Cells{m, shown, ns, ss}, p)) -> N.Task.words(own, c, k, es, xs, ys, x, two, S.Cells{m, shown, ns2, ss2}, p):
  match h:
    case Tuple{x1, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{Tuple{x5, y5}, x6}}}}}:
      (entries.count(two, S.Own.count(own), es, v, x, e, x1), (link(v, x, two, 20, Gr.U(Nat.add(N.Task.count(own, es, xs), List.length(&2, N.Half, ys))), e, x2), (own.at(own, two, v, x, e, x3), (offers.at(es, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own)))), v, x, e, x4),
        ((join.now(two, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(xs))), v, x, e, x5), given(two, es, v, x, e, y5)), x6)))))

def ready(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +said: List<&2, Nat>, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Ready.of(v, two, own, es, said)) -> N.Ready.of(x, two, own, es, said):
  match h:
    case Tuple{+y, Tuple{a, c}}:
      (y, (link(v, x, two, G.At.ready(), y, e, a), c))

def place(own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Own.place(own, v, two)) -> N.Own.place(own, x, two):
  match own h:
    case None{} h:
      link(v, x, two, G.At.park(), 0, e, h)
    case Some{_} h:
      link(v, x, two, G.At.echo(), 0, e, h)

def status(+l: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Status.now(l, two, w, v)) -> N.Status.now(l, two, w, x):
  Tk.status.same(l, two, w, v, x, (Vi.at.read(v, x, 0, 4, e), (Vi.at.read(v, x, 0, 3, e), (Vi.at.read(v, x, 0, 2, e), (Vi.at.read(v, x, 0, 1, e), (Vi.at.read(v, x, 0, 0, e), Unit{}))))), +k => a => link(v, x, two, G.At.asks(), k, e, a), h)

def unread(+last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Unread(last, w, v)) -> N.Unread(last, w, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{a, c}}:
      Inr{(right(3n, w, v, x, 0, 3n, e, a), N.unasked.same(w, v, x, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Read.at(m, 0), Mm.Buffers.at(x, 0), Mm.Buffers.at(v, 0), e), c))}

# What the lane does
# ------------------

# LAW. h2: what it held it holds now
def goes(nr: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +n: H.Mem(), +sh: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +n2: H.Mem(), +sh2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +p: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x),
  h: N.Lane.goes.far(nr, g, l, own, c, es, S.Cells{n, sh, ns, ss}, p, v), h2: @+ks: H.Spots() -> @+m: H.Mem() -> @+t: Mm.Buffers -> Se.Lane.held(l, N.Prog.layout(g), ks, S.Cells{n, sh, ns, ss}, p, m, t, v, N.Prog.two(g)) -> Se.Lane.held(l, N.Prog.layout(g), ks, S.Cells{n2, sh2, ns2, ss2}, p, m, t, x, N.Prog.two(g))) ->
  N.Lane.goes.far(nr, g, l, own, c, es, S.Cells{n2, sh2, ns2, ss2}, p, x):
  match nr g l h h2:
    case None{} N.Prog{_, _, +y, _, +two, _} +l Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, Tuple{ro, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{Tuple{a4, a5}, a6}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}}}}}} h2:
      (S.Cpu{r1, r2, r3, r4, r5}, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, (ag, (ro, (a1, (a2, ((stands(z, v, x, e, a3), ((status(l, two, w, v, x, e, a4), unread(last, w, v, x, e, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((h2(ks)(m)(t)(b1), right(4n, t, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(own, c, k, es, xs, ys, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3)))))))))))))))))))))))
    case Some{_} N.Prog{_, _, +y, _, +two, _} 0n Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, Tuple{e9, Tuple{ro, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{Tuple{a4, a5}, a6}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}}}}}}} h2:
      (S.Cpu{r1, r2, r3, r4, r5}, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, (ag, (e9, (ro, (a1, (a2, ((stands(z, v, x, e, a3), ((status(0n, two, w, v, x, e, a4), unread(last, w, v, x, e, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((h2(ks)(m)(t)(b1), right(4n, t, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(own, c, k, es, xs, ys, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3))))))))))))))))))))))))
    case Some{_} N.Prog{_, _, +y, _, +two, _} 1n+(+l) Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, Tuple{ro, Tuple{a1, Tuple{a2, Tuple{Tuple{a3, Tuple{Tuple{a4, a5}, a6}}, Tuple{+xs, Tuple{+ys, Tuple{+t, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}}}}}} h2:
      (S.Cpu{r1, r2, r3, r4, r5}, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, (ag, (ro, (a1, (a2, ((stands(z, v, x, e, a3), ((status(1n+l, two, w, v, x, e, a4), unread(last, w, v, x, e, a5)), a6)), (xs, (ys, (t, (a7, (a8, (a9, ((h2(ks)(m)(t)(b1), right(4n, t, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(own, c, k, es, xs, ys, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3)))))))))))))))))))))))

# LEMMA. The first lane collects before it makes pieces. Its walk is on buffers of its own
def gathers(nr: Maybe<&2, N.Far>, g: N.Prog, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +n: H.Mem(), +sh: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +n2: H.Mem(), +sh2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +p: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), +f: Sc.Buffer.same(x, v, 2),
  h: N.Lane.gathers.far(nr, g, l, own, c, es, S.Cells{n, sh, ns, ss}, p, v), h2: @+ks: H.Spots() -> @+m: H.Mem() -> @+t: Mm.Buffers -> Se.Lane.held(0n, N.Prog.layout(g), ks, S.Cells{n, sh, ns, ss}, p, m, t, v, N.Prog.two(g)) -> Se.Lane.held(0n, N.Prog.layout(g), ks, S.Cells{n2, sh2, ns2, ss2}, p, m, t, x, N.Prog.two(g))) ->
  N.Lane.gathers.far(nr, g, l, own, c, es, S.Cells{n2, sh2, ns2, ss2}, p, x):
  match nr g l h h2:
    case None{} N.Prog{_, +ni, +y, +top, +two, +mk} +l Tuple{b0, Tuple{Tuple{g1, Tuple{g2, Tuple{+q, Tuple{g3, g4}}}}, Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{S.Cpu{+q1, +q2, +q3, +q4, +q5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{Tuple{a1, Tuple{a2, a0}}, Tuple{a3, Tuple{Tuple{a4, Tuple{a5, a6}}, Tuple{+xs, Tuple{a7, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}} h2:
      (b0, ((link(v, x, two, G.At.mode(), G.Mode.none(), e, g1), (Equal.trans(Maybe<&2, U32>, Me.Read(x, 2, 0), Me.Read(v, 2, 0), Some{0}, Vi.at.read(v, x, 2, 0, f), g2), (q, (link(v, x, two, G.At.many(), q, e, g3), g4)))), (S.Cpu{r1, r2, r3, r4, r5}, (S.Cpu{q1, q2, q3, q4, q5}, (z, (u, (w, (m, (ks, (j, (k, (last, ((a1, (a2, a0)), (a3, ((stands(z, v, x, e, a4), (status(0n, two, w, v, x, e, a5), unread(last, w, v, x, e, a6))), (xs, (a7, ((h2(ks)(m)(w)(b1), right(4n, w, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(None{}, c, k, es, xs, Nil{}, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3)))))))))))))))))))
    case Some{_} N.Prog{_, +ni, +y, +top, +two, +mk} 0n Tuple{b0, Tuple{Tuple{g1, Tuple{g2, Tuple{+q, Tuple{g3, g4}}}}, Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{S.Cpu{+q1, +q2, +q3, +q4, +q5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{e9, Tuple{Tuple{a1, Tuple{a2, a0}}, Tuple{a3, Tuple{Tuple{a4, Tuple{a5, a6}}, Tuple{+xs, Tuple{a7, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}}} h2:
      (b0, ((link(v, x, two, G.At.mode(), G.Mode.none(), e, g1), (Equal.trans(Maybe<&2, U32>, Me.Read(x, 2, 0), Me.Read(v, 2, 0), Some{0}, Vi.at.read(v, x, 2, 0, f), g2), (q, (link(v, x, two, G.At.many(), q, e, g3), g4)))), (S.Cpu{r1, r2, r3, r4, r5}, (S.Cpu{q1, q2, q3, q4, q5}, (z, (u, (w, (m, (ks, (j, (k, (last, (e9, ((a1, (a2, a0)), (a3, ((stands(z, v, x, e, a4), (status(0n, two, w, v, x, e, a5), unread(last, w, v, x, e, a6))), (xs, (a7, ((h2(ks)(m)(w)(b1), right(4n, w, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(None{}, c, k, es, xs, Nil{}, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3))))))))))))))))))))
    case Some{_} N.Prog{_, +ni, +y, +top, +two, +mk} 1n+(+l) Tuple{b0, Tuple{Tuple{g1, Tuple{g2, Tuple{+q, Tuple{g3, g4}}}}, Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{S.Cpu{+q1, +q2, +q3, +q4, +q5}, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, Tuple{Tuple{a1, Tuple{a2, a0}}, Tuple{a3, Tuple{Tuple{a4, Tuple{a5, a6}}, Tuple{+xs, Tuple{a7, Tuple{Tuple{b1, b2}, b3}}}}}}}}}}}}}}}}}} h2:
      (b0, ((link(v, x, two, G.At.mode(), G.Mode.none(), e, g1), (Equal.trans(Maybe<&2, U32>, Me.Read(x, 2, 0), Me.Read(v, 2, 0), Some{0}, Vi.at.read(v, x, 2, 0, f), g2), (q, (link(v, x, two, G.At.many(), q, e, g3), g4)))), (S.Cpu{r1, r2, r3, r4, r5}, (S.Cpu{q1, q2, q3, q4, q5}, (z, (u, (w, (m, (ks, (j, (k, (last, ((a1, (a2, a0)), (a3, ((stands(z, v, x, e, a4), (status(0n, two, w, v, x, e, a5), unread(last, w, v, x, e, a6))), (xs, (a7, ((h2(ks)(m)(w)(b1), right(4n, w, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2)),
        task.words(None{}, c, k, es, xs, Nil{}, two, m, ks, ns, ss, ns2, ss2, p, v, x, e, b3)))))))))))))))))))

# the next turn reads only the memory and the shown cells of that time
def jumps(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +q: Nc.Beside, +fs: S.Frames(), +a: S.Cpu, +u: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +p: S.Space, h: N.Lane.jumps(g, l, own, es, q, fs, a, u, S.Cells{m, ks, ns, ss}, p)) ->
  N.Lane.jumps(g, l, own, es, q, fs, a, u, S.Cells{m, ks, ns2, ss2}, p):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{+c, Tuple{S.Cpu{+r1, +r2, +r3, +r4, +r5}, Tuple{+w, Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{+k, Tuple{b5, b6}}}}}}}}}:
      (c, (S.Cpu{r1, r2, r3, r4, r5}, (w, (b1, (b2, (b3, (b4, (k, (b5, b6)))))))))

def has.on(+n: Lr.Nums, +a: Nt.Wd, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: Ls.Has(n, a, v, 0, i)) -> Ls.Has(n, a, x, 0, i):
  (+lo, (+hi, (z, (a1, a2)))) = h
  (lo, (hi, (z, (Equal.trans(Mu(), Me.Read(x, 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{lo}, Vi.at.read(v, x, 0, Ls.At(i), e), a1), Equal.trans(Mu(), Me.Read(x, 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, Vi.at.read(v, x, 0, U32.add(Ls.At(i), 1), e), a2)))))

def space.regs(+n: Lr.Nums, s: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Space.regs(n, v, s)) -> N.Space.regs(n, x, s):
  match s h:
    case S.Space{+start, _, +base, _, _, _} Tuple{a, b}:
      (has.on(n, Nt.Wd.adr{start}, 20n, v, x, e, a), has.on(n, Nt.Wd.adr{base}, 27n, v, x, e, b))

def read.on(+j: U32, +y: U32, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: {Me.Read(v, 0, j) == Some{y} : Mu()}) -> {Me.Read(x, 0, j) == Some{y} : Mu()}:
  Equal.trans(Mu(), Me.Read(x, 0, j), Me.Read(v, 0, j), Some{y}, Vi.at.read(v, x, 0, j, e), h)

def adr.on(+i: Nat, +a: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: Cc.Adr(v, i, a)) -> Cc.Adr(x, i, a):
  (a1, a2) = h
  (read.on(Ls.At(i), Cd.Low8(a), v, x, e, a1), read.on(U32.add(Ls.At(i), 1), 0, v, x, e, a2))

def idle.regs(+n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, x, start, lim, base, old, end, next):
  ((a1, (a2, (a3, (a4, a5)))), (b1, (b2, (c1, (c2, (c3, c4)))))) = h
  ((adr.on(20n, start, v, x, e, a1), (adr.on(25n, lim, v, x, e, a2), (adr.on(27n, base, v, x, e, a3), (adr.on(21n, old, v, x, e, a4), adr.on(14n, end, v, x, e, a5))))),
    (has.on(n, next, 15n, v, x, e, b1), (has.on(n, Nt.Wd.num{0n}, 22n, v, x, e, b2), (read.on(17, 0, v, x, e, c1), (read.on(19, 0, v, x, e, c2), (read.on(21, 0, v, x, e, c3), read.on(25, 0, v, x, e, c4)))))))

def idle.on(s: S.Space, +n: Lr.Nums, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Space.idle(n, v, s)) -> N.Space.idle(n, x, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      idle.regs(n, start, lim, base, old, end, next, v, x, e, h)

def own.silent(own: Maybe<&2, S.Own>, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x), h: N.Own.silent(own, v, two)) -> N.Own.silent(own, x, two):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      link(v, x, two, G.At.echo(), 0, e, h)

# LAW. The same for a lane that leaves its task. h3: its two words that count
def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +q: Nc.Beside, +fs: S.Frames(), +id: Nat, +n: H.Mem(), +sh: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +n2: H.Mem(), +sh2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +p: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +e: Ctl(v, x),
  h: N.Lane.leaves(g, l, own, es, q, fs, id, S.Cells{n, sh, ns, ss}, p, v), h2: @+ks: H.Spots() -> @+m: H.Mem() -> @+t: Mm.Buffers -> Se.Lane.held(l, N.Prog.layout(g), ks, S.Cells{n, sh, ns, ss}, p, m, t, v, N.Prog.two(g)) -> Se.Lane.held(l, N.Prog.layout(g), ks, S.Cells{n2, sh2, ns2, ss2}, p, m, t, x, N.Prog.two(g)), h3: N.Room.rests(N.Prog.nums(g), S.Cells{n, sh, ns, ss}, v, p) -> N.Room.rests(N.Prog.nums(g), S.Cells{n2, sh2, ns2, ss2}, x, p)) ->
  N.Lane.leaves(g, l, own, es, q, fs, id, S.Cells{n2, sh2, ns2, ss2}, p, x):
  match h:
    case Tuple{+a, Tuple{+u, Tuple{+m, Tuple{+ks, Tuple{b1, Tuple{b2, Tuple{a3, Tuple{Tuple{a4, a5}, Tuple{Tuple{l1, Tuple{l0, l9}}, Tuple{l2, Tuple{Tuple{l3, Tuple{l4, l5}}, Tuple{l6, Tuple{l7, l8}}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+List.length(&2, S.Entry, es)))
      (a, (u, (m, (ks, (h2(ks)(m)(u)(b1), (right(4n, u, v, x, 0, Nat.add(Sl.Slice.links(two), 96n), e, b2), (stands(a, v, x, e, a3), ((jumps(g, l, own, es, q, fs, a, u, m, ks, ns, ss, ns2, ss2, p, a4), a5),
        ((link(v, x, two, 17, 4, e, l1), (silent.lane(l, two, v, x, e, l0), own.silent(own, two, v, x, e, l9))), (link(v, x, two, 21, 1, e, l2), ((link(v, x, two, 20, k, e, l3), (link(v, x, two, 44, k, e, l4), link(v, x, two, 45, k, e, l5))), (waits(two, own, es, id, v, x, e, l6), (space.regs(N.Prog.nums(g), p, v, x, e, l7), h3(l8))))))))))))))

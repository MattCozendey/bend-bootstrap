# The first call in the slice of the lane
# =======================================
#
# For So.Early of ./lanes_solo.bend. LEMMA comes: Comes.law of ./lanes_done_early.bend. The way is at the first call of the program in the buffers m (Arrival of ./lanes_done_join.bend), and the real lane has u. What the lane sees of u is w, and with 0 in the word 5 this is where the way can be too: ./lanes_done_arrive.bend moves the call there. When the host had put more memory between two dispatches, the call first goes to the way with the same pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_done_answer.bend as An
import ./lanes_done_arrive.bend as Ar
import ./lanes_done_begin.bend as Bg
import ./lanes_done_closed.bend as Cl
import ./lanes_done_early.bend as Ea
import ./lanes_done_fives.bend as Fv
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gw
import ./lanes_done_join.bend as Jn
import ./lanes_done_look.bend as Lk
import ./lanes_done_near.bend as Ne
import ./lanes_done_parts.bend as Dp
import ./lanes_done_put.bend as Pt
import ./lanes_done_solo.bend as Sm
import ./lanes_done_stand.bend as St
import ./lanes_done_state.bend as Ds
import ./lanes_done_told.bend as Td
import ./lanes_done_turned.bend as Tn
import ./lanes_first_turn.bend as Ft
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_grant.bend as Fr
import ./lanes_like_host.bend as Lh
import ./lanes_live.bend as V
import ./lanes_now.bend as N
import ./lanes_part_asks.bend as Pa
import ./lanes_part_calm.bend as Pc
import ./lanes_part_grow.bend as Pg
import ./lanes_program.bend as Pr
import ./lanes_sees.bend as Se
import ./lanes_first_saves.bend as Fsv
import ./lanes_saves_on.bend as Sv
import ./lanes_solo.bend as So
import ./lanes_solo_first.bend as Fs
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_unasked.bend as Qu
import ./lanes_ways.bend as Wy
import ./lanes_words.bend as Lw
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_legal.bend as Lg
import ./lanes_x2_word.bend as Xw

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mode(+two: Nat) -> Nat:
  Nat.add(Sl.Slice.links(two), 49n)

# What the real lane keeps of the way
# -----------------------------------
# as Moved of ./lanes_done_arrive.bend, but for the word 5
def Seen(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ne.Alls(Pt.Tail(two), m, u), S.Control.is(u, 0, 0)), Gc.And(Gc.And(Pg.Memory(m, u), N.Longer(m, u, 1)), Gc.And(Gc.And({Mm.Buffers.at(u, 2) == Mm.Buffers.at(m, 2) : MB()}, {Me.Read(m, 0, 38) == Me.Read(u, 0, 38) : Mu()}), Ne.Capped(two, Ds.Base(), u))))

def tail.of(last: Bool, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Alls(Ne.Kept(two, last), m, u)) -> Ne.Alls(Pt.Tail(two), m, u):
  match last h:
    case True{} Tuple{_, Tuple{_, r}}:
      r
    case False{} Tuple{_, r}:
      r

def seen(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +u0: S.Control.is(u, 0, 0), +ct: Wy.Count.true(m, 34, 1), +c2: Wy.Count.true(m, 38, 2), h: Ne.Bond(two, Ds.Base(), keep, last, m, u)) -> Seen(two, m, u):
  match ct h:
    case Tuple{+p, Tuple{+ep, Tuple{+lp, +sp}}} Tuple{Tuple{al, Tuple{+ms, n38}}, Tuple{Tuple{Tuple{lo, Tuple{+w2, _}}, +sz}, Tuple{_, Tuple{_, Tuple{_, Tuple{cap, _}}}}}}:
      +e34 = {Tn.thirty(m, u, (p, (ep, (lp, sp))), sz, ms) : {Me.Read(m, 0, 34) == Me.Read(u, 0, 34) : Mu()}}
      +q2 = {Equal.sym(MB(), Mm.Buffers.at(m, 2), Mm.Buffers.at(u, 2), w2) : {Mm.Buffers.at(u, 2) == Mm.Buffers.at(m, 2) : MB()}}
      ((tail.of(last, two, m, u, al), u0), (((p, (p, (((lp, sp), (lp, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{U32.mul(p, 16384)}, sz, sp))), (Gw.refl(p), (%e34 : {_ == Some{p} : Mu()}; ep))))), lo), ((q2, Td.eight(m, u, c2, Gi.size.cong(u, m, 2, q2), n38)), cap)))

# What the lane sees
# ------------------

def seen.at(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +vw: S.View.of(u, 0n, two, w), +p: Nat, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two)))) -> {Me.Read(w, 0, Gr.U(p)) == Me.Read(u, 0, Gr.U(p)) : Mu()}:
  Ft.inside(w, u, Sl.Slice.size(two), p, lt, vw)

def through(n: Nat, +i: Nat, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +hn: Gc.Le(Nat.add(i, n), Sl.Slice.size(two)), +vw: S.View.of(u, 0n, two, w), h: S.Words.both(n, m, 0, i, u, 0, i)) -> S.Words.both(n, m, 0, i, w, 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+e, more}:
      +j = Nat.add(i, p)
      +z = Sl.Slice.size(two)
      +le = {(%K.add.succ(i, p) : Gc.Le(_, Sl.Slice.size(two)); hn) : Gc.Le(1n+j, z)}
      (Equal.trans(Mu(), Me.Read(m, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), Me.Read(w, 0, Gr.U(j)), e, Equal.sym(Mu(), Me.Read(w, 0, Gr.U(j)), Me.Read(u, 0, Gr.U(j)), seen.at(two, u, w, vw, j, K.le.lt(j, z, le)))),
        through(p, i, two, m, u, w, K.le.trans(j, 1n+j, z, K.le.succ(j, j, K.le.refl(j)), le), vw, more))

def links.in(+two: Nat, +i: Nat, +n: Nat, +l: Gc.Le(Nat.add(i, n), 128n)) -> Gc.Le(Nat.add(Nat.add(Sl.Slice.links(two), i), n), Sl.Slice.size(two)):
  +o = Sl.Slice.links(two)
  %Equal.sym(Nat, Nat.add(Nat.add(o, i), n), Nat.add(o, Nat.add(i, n)), K.add.assoc(o, i, n)) : Gc.Le(_, Sl.Slice.size(two))
  %K.add.comm(o, 128n) : Gc.Le(Nat.add(o, Nat.add(i, n)), _)
  K.le.mono(o, Nat.add(i, n), 128n, l)

def four.in(+two: Nat) -> Gc.Le(Nat.add(50n, Nat.sub(Sl.Slice.links(two), 50n)), Sl.Slice.size(two)):
  +o = Sl.Slice.links(two)
  %Equal.sym(Nat, Nat.add(50n, Nat.sub(o, 50n)), o, K.le.sub(50n, o, Pt.links.le(two))) : Gc.Le(_, Sl.Slice.size(two))
  %K.add.comm(o, 128n) : Gc.Le(o, _)
  K.le.add(o, 128n)

def tail.see(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +vw: S.View.of(u, 0n, two, w), h: Ne.Alls(Pt.Tail(two), m, u)) -> Ne.Alls(Pt.Tail(two), m, w):
  (a1, (a2, (a3, (a4, (a5, _))))) = h
  +o = Sl.Slice.links(two)
  (through(18n, 16n, two, m, u, w, {==}, vw, a1), (through(3n, 35n, two, m, u, w, {==}, vw, a2), (through(7n, 39n, two, m, u, w, {==}, vw, a3), (through(Nat.sub(o, 50n), 50n, two, m, u, w, four.in(two), vw, a4), (through(4n, Nat.add(o, 96n), two, m, u, w, links.in(two, 96n, 4n, {==}), vw, a5), Unit{})))))

def view.at(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: S.View.of(u, 0n, two, w)) -> Gc.And({Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(u, 2) : MB()}):
  (_, (_, (a, (b, _)))) = h
  (a, b)

def read.as(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(u, b) : MB()}) -> {Me.Read(v, b, j) == Me.Read(u, b, j) : Mu()}:
  %e : {Me.Read(v, b, j) == W.Read.at(_, j) : Mu()}
  {==}

def both.as(n: Nat, +i: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +e: Mm.Buffers, +q: {Mm.Buffers.at(e, 1) == Mm.Buffers.at(u, 1) : MB()}, h: S.Words.both(n, m, 1, i, u, 1, i)) -> S.Words.both(n, m, 1, i, e, 1, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+a, more}:
      +j = Gr.U(Nat.add(i, p))
      (Equal.trans(Mu(), Me.Read(m, 1, j), Me.Read(u, 1, j), Me.Read(e, 1, j), a, Equal.sym(Mu(), Me.Read(e, 1, j), Me.Read(u, 1, j), read.as(e, u, 1, j, q))), both.as(p, i, m, u, e, q, more))

def longer.as(+m: Mm.Buffers, +u: Mm.Buffers, +e: Mm.Buffers, +q: {Mm.Buffers.at(e, 1) == Mm.Buffers.at(u, 1) : MB()}, h: N.Longer(m, u, 1)) -> N.Longer(m, e, 1):
  (+n, (s, b)) = h
  (n, (s, both.as(U32.to_nat(n), 0n, m, u, e, q, b)))

def mode.see(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +f: Pt.Fits(two), +vw: S.View.of(u, 0n, two, w)) -> {S.Link(u, two, G.At.mode()) == S.Link(Fv.Put(w, 0), two, G.At.mode()) : Mu()}:
  Bh.mode.same(two, u, Fv.Put(w, 0), Pt.words(1n, Mode(two), Nil{}, [Pt.Put{5, 0}], u, w, u, w, {==}, {==}, {==}, Pt.clear.link(two, 1n, 49n, [Pt.Put{5, 0}], f, {==}, {==}), through(1n, Mode(two), two, u, u, w, links.in(two, 49n, 1n, {==}), vw, ({==}, Unit{}))))

# a word of the slice, but for the word 5. p: its number
def put.read(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +p: Nat, +ei: {Gr.U(p) == i : U32}, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +o: Yes(Pt.Out([Pt.Put{5, 0}], i)), +vw: S.View.of(u, 0n, two, w)) -> {Me.Read(Fv.Put(w, 0), 0, i) == Me.Read(u, 0, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(Fv.Put(w, 0), 0, i), Me.Read(w, 0, i), Me.Read(u, 0, i), Pt.out([Pt.Put{5, 0}], w, w, i, {==}, o), (%ei : {Me.Read(w, 0, _) == Me.Read(u, 0, _) : Mu()}; seen.at(two, u, w, vw, p, lt)))

def put.says(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +p: Nat, +x: U32, +ei: {Gr.U(p) == i : U32}, +lt: Yes(Nat.is_lt(p, Sl.Slice.size(two))), +o: Yes(Pt.Out([Pt.Put{5, 0}], i)), +vw: S.View.of(u, 0n, two, w), +h: S.Control.is(u, i, x)) -> S.Control.is(Fv.Put(w, 0), i, x):
  Equal.trans(Mu(), Me.Read(Fv.Put(w, 0), 0, i), Me.Read(u, 0, i), Some{x}, put.read(two, u, w, i, p, ei, lt, o, vw), h)

def memory.put(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +vw: S.View.of(u, 0n, two, w), +o1: {Mm.Buffers.at(Fv.Put(w, 0), 1) == Mm.Buffers.at(u, 1) : MB()}, h: Pg.Memory(m, u)) -> Pg.Memory(m, Fv.Put(w, 0)):
  (+p, (+q, ((a, (+lq, +sq)), (le, +e34)))) = h
  +e = Fv.Put(w, 0)
  (p, (q, ((a, (lq, Equal.trans(Mu(), W.Size(e, 1), W.Size(u, 1), Some{U32.mul(q, 16384)}, Gi.size.cong(e, u, 1, o1), sq))), (le, put.says(two, u, w, 34, 34n, q, {==}, {==}, {==}, vw, e34)))))

def capped(+two: Nat, +u: Mm.Buffers, +e: Mm.Buffers, +md: {S.Link(u, two, G.At.mode()) == S.Link(e, two, G.At.mode()) : Mu()}, +o1: {Mm.Buffers.at(e, 1) == Mm.Buffers.at(u, 1) : MB()}, h: Ne.Capped(two, Ds.Base(), u)) -> B.Spare.most(two, e, Me.Read(e, 1, Ne.Spare(Ds.Base()))):
  (+o, (+l, +r)) = h
  (o, ((%md : {_ == Some{o} : Mu()}; l), Equal.trans(Mu(), Me.Read(e, 1, Ne.Spare(Ds.Base())), Me.Read(u, 1, Ne.Spare(Ds.Base())), Some{U32.from_nat(Se.Cap.of(o))}, read.as(e, u, 1, Ne.Spare(Ds.Base()), o1), r)))

# WHERE THE WAY CAN BE: the slice, with 0 in the word 5
def moved(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +f: Pt.Fits(two), +bg: Lo.Big(w), +vw: S.View.of(u, 0n, two, w), h: Seen(two, m, u)) -> Ar.Moved(two, m, Fv.Put(w, 0)):
  ((al, +u0), ((me, lo), ((+e2, +e38), cap))) = h
  +e = Fv.Put(w, 0)
  +o1 = {Equal.trans(MB(), Mm.Buffers.at(e, 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Fv.other(w, 0, 1, {==}), K.p2.fst({Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(u, 2) : MB()}, view.at(two, u, w, vw))) : {Mm.Buffers.at(e, 1) == Mm.Buffers.at(u, 1) : MB()}}
  +o2 = {Equal.trans(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), Fv.other(w, 0, 2, {==}), K.p2.snd({Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(u, 2) : MB()}, view.at(two, u, w, vw))) : {Mm.Buffers.at(e, 2) == Mm.Buffers.at(u, 2) : MB()}}
  ((Pt.tail(two, Nil{}, [Pt.Put{5, 0}], m, w, m, w, f, {==}, {==}, {==}, {==}, tail.see(two, m, u, w, vw, al)), (put.says(two, u, w, 0, 0n, 0, {==}, {==}, {==}, vw, u0), Fv.five(w, 0, Fv.in.five(w, bg)))),
    ((memory.put(two, m, u, w, vw, o1, me), longer.as(m, u, e, o1, lo)), ((Equal.trans(MB(), Mm.Buffers.at(e, 2), Mm.Buffers.at(u, 2), Mm.Buffers.at(m, 2), o2, e2), Equal.trans(Mu(), Me.Read(e, 0, 38), Me.Read(u, 0, 38), Me.Read(m, 0, 38), put.read(two, u, w, 38, 38n, {==}, {==}, {==}, vw), Equal.sym(Mu(), Me.Read(m, 0, 38), Me.Read(u, 0, 38), e38))),
      Inr{capped(two, u, e, mode.see(two, u, w, f, vw), o1, cap)})))

# The counts of the pages
# -----------------------
def hosted.by(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +two: Nat, +en: {n == Lw.Marked(n, ms) : Lr.Nums}, h: Gc.And({Lr.Marks.has_host(ms) == True{} : Bool}, {two == Nat.double(top) : Nat})) -> {Lr.Nums.has_host(n) == True{} : Bool}:
  (+a, _) = h
  Equal.trans(Bool, Lr.Nums.has_host(n), Lr.Nums.has_host(Lw.Marked(n, ms)), True{}, Equal.cong(Lr.Nums, Bool, x => Lr.Nums.has_host(x), n, Lw.Marked(n, ms), en), a)

# the program has its host
def hosted(fx: Ss.Fix, +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +v: Mm.Buffers, +l: Pr.Loaded(fx, bs, n, y, top, two, ms, v)) -> {Lr.Nums.has_host(n) == True{} : Bool}:
  match fx l:
    case Ss.Fix{+a, +b, +c, +d, +e} Tuple{x, Tuple{Tuple{p, +en}, r}}:
      hosted.by(n, ms, top, two, en, Pc.host.at(Ss.Fix{a, b, c, d, e}, bs, n, y, top, two, ms, v, (x, ((p, en), r))))

def flat.count(+n: Lr.Nums, +m: Mm.Buffers, +w: Nt.Wd, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, h: Ls.Arrays(w, n, m)) -> Wy.Count.true(m, 38, 2):
  (_, c) = h
  Pa.count(m, 2, Nms.n18(), Nt.Flat.pages(w), Ls.counts.mine(Lr.Nums.has_host(n), hh, m, 2, Nms.n18(), Nt.Flat.pages(w), c))

def arrays.count(+n: Lr.Nums, +m: Mm.Buffers, +k: List<&2, Nt.Wd>, s: S.Space, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, h: S.Arrays.at(0n, n, m, k, s)) -> Wy.Count.true(m, 38, 2):
  match s h:
    case S.Space{_, _, _, _, +r, _} Tuple{Tuple{a, _}, _}:
      flat.count(n, m, Nt.Mem.get(k, Nt.Flat.at()), hh, a)

# the word 34 and the word 38 say how many pages there are
def Counts(+m: Mm.Buffers) -> Data:
  Gc.And(Wy.Count.true(m, 34, 1), Wy.Count.true(m, 38, 2))

def memory.count(+n: Lr.Nums, +m: Mm.Buffers, +k: List<&2, Nt.Wd>, s: S.Space, h: S.Arrays.at(0n, n, m, k, s)) -> Wy.Count.true(m, 34, 1):
  match s h:
    case S.Space{_, _, _, _, +r, _} Tuple{_, Tuple{+p, Tuple{_, c}}}:
      Pa.count(m, 1, Nms.n16(), p, c)

def call.count(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ss.Call, +w: Nt.Wd, x: S.Cpu, +m: Mm.Buffers, cs: S.Cells, +s: S.Space, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, h: N.Call.at(n, ms, top, 0n, c, w, x, m, cs, s)) -> Counts(m):
  match x cs h:
    case S.Cpu{+pc, +fp, +alt, +cp, +acc} S.Cells{+k, +shown, +notes, +ss} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ar, _}}}}}}}}}}}}:
      (memory.count(n, m, k, s, ar), arrays.count(n, m, k, s, hh, ar))

def arrives.count(g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +z: S.Cpu, +v: Mm.Buffers, +m: Mm.Buffers, co: B.Code.there(g, fx, v), h: B.Arrives(g, fx, s, z, m)) -> Counts(m) & B.Arrives(g, fx, s, z, m):
  match g co h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+l, _} Tuple{+c, Tuple{a, Tuple{b, Tuple{d, Tuple{e, Tuple{f, Tuple{+mm, Tuple{+x, Tuple{+w, Tuple{+ca, r}}}}}}}}}}:
      (call.count(n, ms, top, c, w, z, m, B.One(mm, x), x, hosted(fx, bs, n, y, top, two, ms, v, l), ca), (c, (a, (b, (d, (e, (f, (mm, (x, (w, (ca, r)))))))))))

# The program of the turn
# -----------------------

def home.there(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +i: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Dp.Rests(z, f, i, d, v)) -> B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, ((_, (_, (c, _))), _))))))))))) = h
  c

def ready.there(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +d: S.Cpu, +v: Mm.Buffers, h: Dp.Ready(z, f, x, d, v)) -> B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{c, _}}}, _}}}}}}}}}}}}}:
      c
    case Inr{Tuple{_, Tuple{_, r}}}:
      home.there(z, f, 1n, d, v, r)

def legal(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), h: L.Turn.at(z, s, xs)) -> L.Legal(z, s):
  (fi, (t, (n, (asked, (k, (j, r)))))) = h
  (fi, (t, (n, (xs, (asked, (k, (j, r)))))))

def never(+bs: S.Blocks(), +s: Fl.Step, h: V.Right(bs, s)) -> V.Never(bs, s):
  (a, _) = h
  a

# What the lane is then
# ---------------------

def exact(+m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +e34: {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Mu()}, +e1: {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, h: Pg.Memory(m, u)) -> N.Pages.exact(w):
  (_, (+q, ((_, (+lq, +sq)), (_, +r)))) = h
  (q, (Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(u, 0, 34), Some{q}, e34, r), (lq, Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{U32.mul(q, 16384)}, Gi.size.cong(w, u, 1, e1), sq))))

def counted(+w: Mm.Buffers, h: N.Pages.exact(w)) -> N.Counted(w):
  (+q, (+r, (+lq, +sq))) = h
  (q, (U32.mul(q, 16384), (r, (sq, (lq, (q, ((lq, {==}), Gw.refl(q))))))))

def short.at(+two: Nat, +w: Mm.Buffers, +ex: N.Pages.exact(w), h: Hp.Ex(U32, x => S.Link.is(w, two, G.At.short(), x))) -> B.Short.exact(two, w):
  (+x, +l) = h
  (x, (l, Inr{ex}))

def sized(+two: Nat, +f: Ac.Fits(two)) -> Yes(Nm.fits(Nms.n30(), Sl.Slice.size(two))):
  Nm.fits.le(Nms.n30(), Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two))), f)

def short(+two: Nat, +w: Mm.Buffers, +fa: Ac.Fits(two), +s: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, +ex: N.Pages.exact(w)) -> B.Short.exact(two, w):
  short.at(two, w, ex, Fsv.in.read(w, U32.add(Gr.U(Sl.Slice.links(two)), G.At.short()), Sv.link.at(two, w, 89n, (sized(two, fa), s), {==})))

def regs(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, al: Ne.Alls(Pt.Tail(two), m, w), h: B.Regs.there(m)) -> B.Regs.there(w):
  (+a, (+r, o)) = h
  (a, (Equal.trans(Mu(), Me.Read(w, 0, G.Reg.start()), Me.Read(m, 0, G.Reg.start()), Some{a}, Ar.same(two, m, w, G.Reg.start(), {==}, al), r), o))

def fives(+two: Nat, +w: Mm.Buffers, +g: Lo.Big(w), +s: {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: Sigma<&2, &2, U32, x => S.Control.is(w, 5, x)>) -> B.Fives(two, Fv.Put(w, 0), w):
  (+x, +r) = h
  Fv.make(two, w, x, g, s, r)

def view.size(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: S.View.of(u, 0n, two, w)) -> {W.Size(w, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (_, (s, _)) = h
  s

def seen.parts(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Seen(two, m, u)) -> Gc.And(Ne.Alls(Pt.Tail(two), m, u), Gc.And(S.Control.is(u, 0, 0), Pg.Memory(m, u))):
  ((a, b), ((c, _), _)) = h
  (a, (b, c))

def came(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: L.Legal(z, s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v), +pl: S.Placed(zc), +rg: B.Regs.there(m), +vw: S.View.of(u, 0n, St.Two(z), w), +sn: Seen(St.Two(z), m, u),
  ps: Gc.And(Ne.Alls(Pt.Tail(St.Two(z)), m, u), Gc.And(S.Control.is(u, 0, 0), Pg.Memory(m, u))), ar: B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)) -> B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, w):
  (al, (+u0, me)) = ps
  +two = St.Two(z)
  +fa = Xw.fits(z, fi)
  +g = {Fs.big(two, u, w, fa, vw) : Lo.Big(w)}
  +e = Fv.Put(w, 0)
  +e1 = {K.p2.fst({Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}, {Mm.Buffers.at(w, 2) == Mm.Buffers.at(u, 2) : MB()}, view.at(two, u, w, vw)) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(u, 1) : MB()}}
  +ex = {exact(m, u, w, seen.at(two, u, w, vw, 34n, {==}), e1, me) : N.Pages.exact(w)}
  ((Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(u, 0, 0), Some{0}, seen.at(two, u, w, vw, 0n, {==}), u0), (counted(w, ex), (regs(two, m, w, tail.see(two, m, u, w, vw, al), rg), short(two, w, fa, view.size(two, u, w, vw), ex)))),
    (zc, (e, ((pl, (e, (fives(two, w, g, view.size(two, u, w, vw), Fe.has(w, 5, g, {==})), (Nil{}, (Nil{}, (({==}, Inl{{==}}), ({==}, ({==}, {==})))))))),
      Ar.arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, v, m, e, never(N.Prog.blocks(X.Fixed.g(z)), s, Lg.right.runs(z, s, le)), co, moved(two, m, u, w, Ac.link.fits(100n, two, fa, {==}), g, vw, sn), ar)))))

# The host put more memory
# ------------------------

def words.self(n: Nat, +i: Nat, +m: Mm.Buffers) -> S.Words.both(n, m, 0, i, m, 0, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, words.self(p, i, m))

def tail.self(+two: Nat, +m: Mm.Buffers) -> Ne.Alls(Pt.Tail(two), m, m):
  +o = Sl.Slice.links(two)
  (words.self(18n, 16n, m), (words.self(3n, 35n, m), (words.self(7n, 39n, m), (words.self(Nat.sub(o, 50n), 50n, m), (words.self(4n, Nat.add(o, 96n), m), Unit{})))))

def le.of(+p: U32, +q: U32, +l: Yes(U32.is_lt(p, q))) -> Yes(U32.is_le(p, q)):
  Lh.le.of.nat(p, q, Gw.lt.le(U32.to_nat(p), U32.to_nat(q), Q.lt.nat(p, q, l)))

def more.memory(+m: Mm.Buffers, +x: Mm.Buffers, +y: U32, +pw: N.Pages.are(x, 1, y), +e34: S.Control.is(x, 34, y), h: N.Break.next(False{}, m, x, False{})) -> Pg.Memory(m, x):
  match h:
    case Inl{Tuple{_, e}}:
      K.ff(Pg.Memory(m, x), e)
    case Inr{Tuple{Tuple{_, Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, +lt}}}}, _}}:
      +qy = {Pg.pages.same(x, 1, q, y, b, pw) : {q == y : U32}}
      (p, (y, ((a, pw), ((%qy : Yes(U32.is_le(p, _)); le.of(p, q, lt)), e34))))

# LEMMA: the way with the same pages
def more.moved(+two: Nat, +cap: U32, +m: Mm.Buffers, +y: U32, +d: Mm.Buffer, +f: Pt.Fits(two), +ly: Yes(U32.is_lt(y, 65536)), +e34: S.Control.is(Gw.Way(m, y, d), 34, y), h: Gi.Host(two, cap, m, Gw.Way(m, y, d)), +nx: N.Break.next(False{}, m, Gw.Way(m, y, d), False{})) -> Ar.Moved(two, m, Gw.Way(m, y, d)):
  ((+pt, (_, +z5)), _) = h
  +g = Fr.Given(m, 1, y, d)
  +x = Gw.Way(m, y, d)
  +eg = {Fr.given.other(d, m, 1, y, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}}
  ((Pt.tail(two, Nil{}, Gw.Ps(y), m, g, m, m, f, {==}, eg, {==}, {==}, tail.self(two, m)), (An.zero.host(two, m, x, pt), z5)), ((more.memory(m, x, y, (ly, Gi.new.size(Gw.Ps(y), m, 1, y, d, {==})), e34, nx), Pg.long(two, m, x, pt)),
    ((Gi.at.same(Gw.Ps(y), m, 1, y, d, 2, {==}, {==}), Pt.out(Gw.Ps(y), g, m, 38, eg, {==})), Inl{Bh.mode.same(two, m, x, Pt.stay(1n, Mode(two), Gw.Ps(y), g, m, eg, Pt.clear.link(two, 1n, 49n, Gw.Ps(y), f, {==}, {==})))})))

# Both cases
# ----------

def known(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: L.Legal(z, s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v), +pl: S.Placed(zc), +rg: B.Regs.there(m), +vw: S.View.of(u, 0n, St.Two(z), w),
  +u0: S.Control.is(u, 0, 0), +bd: Ne.Bond(St.Two(z), Ds.Base(), keep, last, m, u), h: Counts(m) & B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)) -> B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, w):
  ((+ct, +c2), ar) = h
  +sn = {seen(St.Two(z), keep, last, m, u, u0, ct, c2, bd) : Seen(St.Two(z), m, u)}
  came(z, s, zc, m, u, w, v, fi, le, co, pl, rg, vw, sn, seen.parts(St.Two(z), m, u, sn), ar)

def way.regs(+two: Nat, +m: Mm.Buffers, +x: Mm.Buffers, +rg: B.Regs.there(m), h: Ar.Moved(two, m, x)) -> B.Regs.there(x):
  ((+al, _), _) = h
  regs(two, m, x, al, rg)

def more.word(+two: Nat, +m: Mm.Buffers, +y: U32, +d: Mm.Buffer, +bm: Lo.Big(m)) -> S.Control.is(Gw.Way(m, y, d), 34, y):
  +g = Fr.Given(m, 1, y, d)
  Gi.word(Gw.Ps(y), g, 34, y, Gi.big(two, m, g, Fr.given.other(d, m, 1, y, 0, {==}), bm), {==}, {==})

def more(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: L.Legal(z, s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v), +pl: S.Placed(zc), +rg: B.Regs.there(m), +vw: S.View.of(u, 0n, St.Two(z), w), +u0: S.Control.is(u, 0, 0), +bm: Lo.Big(m), +y: U32, +d: Mm.Buffer,
  mo: Bg.More(St.Two(z), Ds.Base(), m, u, y, d), ar: B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)) -> B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, w):
  (+ly, (+bd, (+ho, +nx))) = mo
  +two = St.Two(z)
  +x = Gw.Way(m, y, d)
  +e34 = {more.word(two, m, y, d, bm) : S.Control.is(x, 34, y)}
  +mv = {more.moved(two, Bg.Most(), m, y, d, Ac.link.fits(100n, two, Xw.fits(z, fi), {==}), ly, e34, ho, nx) : Ar.Moved(two, m, x)}
  known(z, s, zc, False{}, False{}, x, u, w, v, fi, le, co, pl, way.regs(two, m, x, rg, mv), vw, u0, bd,
    arrives.count(X.Fixed.g(z), X.Fixed.x(z), s, zc, v, x, co, Ar.arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, v, m, x, never(N.Prog.blocks(X.Fixed.g(z)), s, Lg.right.runs(z, s, le)), co, mv, ar)))

def go(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +fi: X.Fixed.fine(z), +le: L.Legal(z, s), +co: B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v), +pl: S.Placed(zc), +rg: B.Regs.there(m), +vw: S.View.of(u, 0n, St.Two(z), w),
  +u0: S.Control.is(u, 0, 0), b: Lk.Beside(z, keep, last, m, u), ar: B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)) -> B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, w):
  match b:
    case Inl{Tuple{_, Inl{+bd}}}:
      known(z, s, zc, keep, last, m, u, w, v, fi, le, co, pl, rg, vw, u0, bd, arrives.count(X.Fixed.g(z), X.Fixed.x(z), s, zc, v, m, co, ar))
    case Inl{Tuple{Tuple{Tuple{+bm, _}, _}, Inr{Tuple{_, Tuple{+y, Tuple{+d, mo}}}}}}:
      more(z, s, zc, m, u, w, v, fi, le, co, pl, rg, vw, u0, bm, y, d, mo, ar)
    case Inr{Tuple{_, Tuple{_, +s6}}}:
      Empty.absurd(B.Came(True{}, X.Fixed.g(z), X.Fixed.x(z), s, zc, w), Cl.ne(0, 6, Cl.one(u, 0, 0, 6, u0, s6), {==}, {==}))

# the memory of the real lane has whole pages
def bond.memory(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +p: U32, a: N.Pages.are(m, 1, p), h: Ne.Bond(two, Ds.Base(), keep, last, m, u)) -> B.Memory(u):
  (+lp, +sp) = a
  (_, ((_, +sz), _)) = h
  Pc.whole(u, p, (lp, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{U32.mul(p, 16384)}, sz, sp)))

def memory(+z: X.Fixed, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +u0: S.Control.is(u, 0, 0), cn: N.Counted(m), b: Lk.Beside(z, keep, last, m, u)) -> B.Memory(u):
  match cn b:
    case Tuple{_, Tuple{+n, Tuple{_, Tuple{+sn, Tuple{_, Tuple{+p, Tuple{Tuple{+lp, +e}, _}}}}}}} Inl{Tuple{_, Inl{bd}}}:
      bond.memory(St.Two(z), keep, last, m, u, p, (lp, (%e : {W.Size(m, 1) == Some{_} : Mu()}; sn)), bd)
    case _ Inl{Tuple{_, Inr{Tuple{_, Tuple{+y, Tuple{+d, Tuple{+ly, Tuple{bd, _}}}}}}}}:
      bond.memory(St.Two(z), False{}, False{}, Gw.Way(m, y, d), u, y, (ly, Gi.new.size(Gw.Ps(y), m, 1, y, d, {==})), bd)
    case _ Inr{Tuple{_, Tuple{_, +s6}}}:
      Empty.absurd(B.Memory(u), Cl.ne(0, 6, Cl.one(u, 0, 0, 6, u0, s6), {==}, {==}))

# what the start of the way says
def Begun(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu) -> Data:
  Gc.And(L.Legal(z, s), Gc.And(S.Placed(zc), Hp.Ex(Mm.Buffers, v => B.Code.there(X.Fixed.g(z), X.Fixed.x(z), v))))

def begun(+z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, h: Lk.Closes(St.Seg.first{f, x}, z, s, n, keep, B.Says.has{}, xs, zc, u, as, last, m)) -> Begun(z, s, zc):
  ((((+d, (+v, ((_, (+es, (at, rd))), _))), (_, (pl, _))), _), _) = h
  (legal(z, s, xs, (%Equal.sym(Fl.Step, s, X.Start(f, x), es) : L.Turn.at(z, _, xs); at)), (pl, (v, ready.there(z, f, x, d, v, rd))))

def beside(+z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +f: Maybe<&2, Fl.Val>, +x: Dp.Bytes(), +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +as: Tr.Acts(), +last: Bool, +m: Mm.Buffers, h: Lk.Closes(St.Seg.first{f, x}, z, s, n, keep, B.Says.has{}, xs, zc, u, as, last, m)) -> Lk.Beside(z, keep, last, m, u):
  (_, b) = h
  b

def all(+z: X.Fixed, +s: Fl.Step, +zc: S.Cpu, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +ro: So.Roomy(St.Two(z), u), +u0: S.Control.is(u, 0, 0), +cn: N.Counted(m), +rg: B.Regs.there(m), +b: Lk.Beside(z, keep, last, m, u), h: Begun(z, s, zc), ar: B.Arrives(X.Fixed.g(z), X.Fixed.x(z), s, zc, m)) -> So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u):
  (+le, (+pl, (+v, +co))) = h
  ((ro, memory(z, keep, last, m, u, u0, cn, b)), +w => +vw => go(z, s, zc, keep, last, m, u, w, v, fi, le, co, pl, rg, vw, u0, b, ar))

def arrived(+z: X.Fixed, +s: Fl.Step, +n: Nat, +keep: Bool, +xs: X.Bs(), +zc: S.Cpu, +u: Mm.Buffers, +fi: X.Fixed.fine(z), +ro: So.Roomy(St.Two(z), u), h: Jn.Arrival(z, s, n, keep, xs, zc, u)) -> So.Early.came(X.Fixed.g(z), X.Fixed.x(z), s, zc, u):
  (+f, (+x, (+as, (+last, (+m, ((+cl, (+u0, (_, (+cn, (+rg, _))))), ar)))))) = h
  all(z, s, zc, keep, last, m, u, fi, ro, u0, cn, rg, beside(z, s, n, keep, f, x, xs, zc, u, as, last, m, cl), begun(z, s, n, keep, f, x, xs, zc, u, as, last, m, cl), ar)

# LAW
def comes() -> Ea.Comes.law():
  +z => +s => +n => +keep => +xs => +zc => +u => +fi => +ro => h => arrived(z, s, n, keep, xs, zc, u, fi, ro, h)

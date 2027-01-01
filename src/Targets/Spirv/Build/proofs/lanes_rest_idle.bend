# A lane that waits for a work
# ============================
#
# For ./lanes_rest_parks.bend. LEMMA waits: N.Lane.waits of a lane i stays in a turn of l. Its own words, the watched frames of its memory and its piece among the notes are not written by l.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Wh
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf

import ./lanes_rest_task.bend as Ta

import ./lanes_rest_kinds.bend as Ki

import ../../Link/proofs/rel.bend as Lr
import ./lanes_areas.bend as As2
import ./lanes_clean_code.bend as Cc
import ../../Code/impl.bend as Cd
import ./lanes_fresh_code.bend as Fc
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_packed.bend as Pd
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_waits.bend as Wa

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Rd(+v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +j: U32) -> Data:
  {Me.Read(v, b, j) == Me.Read(x, b, j) : Mu()}

def as.was(+v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +j: U32, +y: U32, e: Rd(v, x, b, j), h: {Me.Read(v, b, j) == Some{y} : Mu()}) -> {Me.Read(x, b, j) == Some{y} : Mu()}:
  Equal.trans(Mu(), Me.Read(x, b, j), Me.Read(v, b, j), Some{y}, Equal.sym(Mu(), Me.Read(v, b, j), Me.Read(x, b, j), e), h)

# The watched frames
# ------------------

def Watched(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.And({Hp.Mem.words(960n, k, a) == Hp.Mem.words(960n, m, a) : H.Mem()}, S.Words.both(Nat.double(960n), v, 1, Nat.double(a), x, 1, Nat.double(a))))

def low.of(+a: Nat, h: Gc.Alt(Gc.Le(4n, a), Gc.Le(Nat.add(960n, a), 0n))) -> Gc.Le(4n, a):
  match h:
    case Inl{e}:
      e
    case Inr{e}:
      K.ff(Gc.Le(4n, a), e)

def sub.zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def head.of(+t: S.Space, +y: Rt.Layout, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +kn: Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), c: Sn.Clears(S.Space.spans(y, t), g, l, rs, gone, S.Cells{m, shown, ns, ss}), f: Me2.Fit(S.Space.spans(y, t)), p: Ap.Apart([Gc.Spot{0n, 4n}], S.Space.spans(y, t)), +v: Mm.Buffers, +x: Mm.Buffers, +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1)) -> Watched(m, k, v, x, As2.Watch(t)):
  match t c f p:
    case S.Space{+start, +lim, +base, +old, +rr, +yy} Tuple{+c1, _} Tuple{f1, _} Tuple{Tuple{p1, _}, _}:
      +a = Nat.sub(base, 960n)
      (low.of(a, p1), (Sn.mem(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, 960n, kn, c1), Sn.move(Nat.double(960n), u, w, v, x, 1, Nat.double(a), ev, ex, Sn.both(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, 960n, f1, kn, c1))))

# LEMMA. Those of another lane are as they were
def watched(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1)) -> Watched(m, k, v, x, As2.Watch(t)):
  match h:
    case Tuple{+kn, Tuple{Tuple{Tuple{_, +na}, Tuple{_, Tuple{+are, Tuple{Tuple{Tuple{_, +z4}, +he}, Tuple{_, Tuple{_, fa}}}}}}, _}}:
      +y = N.Prog.layout(g)
      head.of(t, y, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, kn, Sn.clears(S.Space.spans(y, t), g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, kn, Wh.joins(S.Space.spans(y, t), ss, l, y, Cl.other(ss, y, l, i, t, ne, ei, are), Wh.other(y, S.Cells{m, shown, ns, ss}, l, i, t, ne, ei, he)), Ap.apart.sym(ns, S.Space.spans(y, t), Ap.spans.of(ss, y, i, t, ns, ei, na))), Sn.spans.fit(ss, y, i, t, ei, fa), Ap.spans.of(ss, y, i, t, [Gc.Spot{0n, 4n}], ei, (z4, Unit{})), v, x, ev, ex)

# its word q
def get(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +j: Nat, +e: {j == Nat.add(q, a) : Nat}, +lt: Gc.Le(1n+q, 960n), h: Watched(m, k, v, x, a)) -> {Nt.Mem.get(k, j) == Nt.Mem.get(m, j) : Nt.Wd}:
  match h:
    case Tuple{_, Tuple{b, _}}:
      %Equal.sym(Nat, j, Nat.add(q, a), e) : {Nt.Mem.get(k, _) == Nt.Mem.get(m, _) : Nt.Wd}
      No2.get(960n, q, m, k, a, lt, b)

def half.at(+a: Nat, +q: Nat, +i: Nat) -> {Nat.add(Nat.double(Nat.add(q, a)), i) == Nat.add(Nat.double(a), Nat.add(Nat.double(q), i)) : Nat}:
  Li.le.eq(Nat.add(Nat.double(Nat.add(q, a)), i), Nat.add(Nat.double(a), Nat.add(Nat.double(q), i)),
    Li.le([a, q, i], Nil{}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Unit{}, {==}),
    Li.le([a, q, i], Nil{}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}, Unit{}, {==}))

def half.in(+q: Nat, +i: Nat, +lt: Gc.Le(1n+q, 960n), +hi: Gc.Le(i, 1n)) -> Gc.Le(1n+Nat.add(Nat.double(q), i), Nat.double(960n)):
  Li.le([q, i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{960n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{960n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.d{Li.E.k{960n}}, (lt, (lt, (hi, Unit{}))), {==})

# the half i of it in the buffer
def half(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +j: Nat, +i: U32, +e: {j == Nat.add(q, a) : Nat}, +lt: Gc.Le(1n+q, 960n), +hi: Gc.Le(U32.to_nat(i), 1n), h: Watched(m, k, v, x, a)) -> Rd(v, x, 1, U32.add(Ls.At(j), i)):
  match h:
    case Tuple{_, Tuple{_, b}}:
      +n = U32.to_nat(i)
      %Equal.sym(Nat, j, Nat.add(q, a), e) : Rd(v, x, 1, U32.add(Ls.At(_), i))
      %Equal.sym(U32, U32.add(Ls.At(Nat.add(q, a)), i), Gr.U(Nat.add(Nat.double(Nat.add(q, a)), n)), No2.index(Nat.add(q, a), i)) : Rd(v, x, 1, _)
      %Equal.sym(Nat, Nat.add(Nat.double(Nat.add(q, a)), n), Nat.add(Nat.double(a), Nat.add(Nat.double(q), n)), half.at(a, q, n)) : Rd(v, x, 1, Gr.U(_))
      No2.pick(Nat.double(960n), Nat.add(Nat.double(q), n), v, x, Nat.double(a), half.in(q, n, lt, hi), b)

def low.half(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +j: Nat, +e: {j == Nat.add(q, a) : Nat}, +lt: Gc.Le(1n+q, 960n), +h: Watched(m, k, v, x, a)) -> Rd(v, x, 1, Ls.At(j)):
  %Gr.zero(Ls.At(j)) : Rd(v, x, 1, _)
  half(m, k, v, x, a, q, j, 0, e, lt, {==}, h)

def has(+n: Lr.Nums, +y: Nt.Wd, +m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +q: Nat, +j: Nat, +e: {j == Nat.add(q, a) : Nat}, +lt: Gc.Le(1n+q, 960n), +h: Watched(m, k, v, x, a), g0: Ls.Has(n, y, v, 1, j)) -> Ls.Has(n, y, x, 1, j):
  (+lo, (+hi, (r, (b1, b2)))) = g0
  (lo, (hi, (r, (as.was(v, x, 1, Ls.At(j), lo, low.half(m, k, v, x, a, q, j, e, lt, h), b1), as.was(v, x, 1, U32.add(Ls.At(j), 1), hi, half(m, k, v, x, a, q, j, 1, e, lt, {==}, h), b2)))))

# the two that count
def first.at(+t: S.Space, +h: Gc.Le(4n, As2.Watch(t))) -> {Nat.sub(S.Space.watch(t, 0n), 1n) == Nat.add(0n, As2.Watch(t)) : Nat}:
  %Equal.sym(Nat, S.Space.watch(t, 0n), 1n+As2.Watch(t), As2.watch.word(t, 0n, h)) : {Nat.sub(_, 1n) == As2.Watch(t) : Nat}
  sub.zero(As2.Watch(t))

def Watched.low(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, h: Watched(m, k, v, x, a)) -> Gc.Le(4n, a):
  match h:
    case Tuple{b, _}:
      b

def same.get(+m: H.Mem(), +k: H.Mem(), +j: Nat, +y: Nt.Wd, e: {Nt.Mem.get(k, j) == Nt.Mem.get(m, j) : Nt.Wd}, h: {Nt.Mem.get(m, j) == y : Nt.Wd}) -> {Nt.Mem.get(k, j) == y : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(k, j), Nt.Mem.get(m, j), y, e, h)

def room.now(+m: H.Mem(), +k: H.Mem(), +v: Mm.Buffers, +x: Mm.Buffers, +t: S.Space, +q: Nat, +h: Watched(m, k, v, x, As2.Watch(t)), g0: N.Room.now(m, t, q)) -> N.Room.now(k, t, q):
  match g0:
    case Tuple{b1, Tuple{+z, Tuple{b2, b3}}}:
      +a = As2.Watch(t)
      +lo = Watched.low(m, k, v, x, a, h)
      (same.get(m, k, Nat.sub(S.Space.watch(t, 0n), 1n), Nt.Wd.num{q}, get(m, k, v, x, a, 0n, Nat.sub(S.Space.watch(t, 0n), 1n), first.at(t, lo), {==}, h), b1), (z, (same.get(m, k, S.Space.watch(t, 958n), Nt.Wd.num{z}, get(m, k, v, x, a, 959n, S.Space.watch(t, 958n), As2.watch.word(t, 958n, lo), {==}, h), b2), b3)))

# The words of the lane
# ---------------------

def Low(+v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  S.Words.both(64n, v, 0, 0n, x, 0, 0n)

def low.if(b: Bool, +p: Nat, +n: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: {Nat.is_eq(p, n) == b : Bool}, +lt: Gc.Le(1n+p, 1n+n), +h: Rd(v, x, 0, Gr.U(n)), next: Gc.Le(1n+p, n) -> Rd(v, x, 0, Gr.U(p))) -> Rd(v, x, 0, Gr.U(p)):
  match b:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Rd(v, x, 0, Gr.U(_))
      h
    case False{}:
      next(K.lt.le(p, n, K.lt.before(p, n, K.le.lt(p, 1n+n, lt), e)))

def low.pick(n: Nat, +p: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +lt: Gc.Le(1n+p, n), h: S.Words.both(n, v, 0, 0n, x, 0, 0n)) -> Rd(v, x, 0, Gr.U(p)):
  match n lt h:
    case 0n lt _:
      K.ff(Rd(v, x, 0, Gr.U(p)), lt)
    case 1n++d +lt Tuple{+e, r}:
      low.if(Nat.is_eq(p, d), p, d, v, x, {==}, lt, e, q => low.pick(d, p, v, x, q, r))

def low(+v: Mm.Buffers, +x: Mm.Buffers, +h: Low(v, x), +p: Nat, lt: Gc.Le(1n+p, 64n)) -> Rd(v, x, 0, Gr.U(p)):
  low.pick(64n, p, v, x, lt, h)

def back(+v: Mm.Buffers, +x: Mm.Buffers, +j: U32, e: Rd(v, x, 0, j)) -> {Me.Read(x, 0, j) == Me.Read(v, 0, j) : Mu()}:
  Equal.sym(Mu(), Me.Read(v, 0, j), Me.Read(x, 0, j), e)

def adr(+v: Mm.Buffers, +x: Mm.Buffers, +i: Nat, +a: Nat, +e: Rd(v, x, 0, Ls.At(i)), +f: Rd(v, x, 0, U32.add(Ls.At(i), 1)), h: Cc.Adr(v, i, a)) -> Cc.Adr(x, i, a):
  match h:
    case Tuple{a1, a2}:
      (as.was(v, x, 0, Ls.At(i), Cd.Low8(a), e, a1), as.was(v, x, 0, U32.add(Ls.At(i), 1), 0, f, a2))

def idle.regs(+v: Mm.Buffers, +x: Mm.Buffers, +h: Low(v, x), +n: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, g0: Cc.Idle(n, v, start, lim, base, old, end, next)) -> Cc.Idle(n, x, start, lim, base, old, end, next):
  ((a1, (a2, (a3, (a4, a5)))), (b1, (b2, (c1, (c2, (c3, c4)))))) = g0
  ((adr(v, x, 20n, start, low(v, x, h, 40n, {==}), low(v, x, h, 41n, {==}), a1), (adr(v, x, 25n, lim, low(v, x, h, 50n, {==}), low(v, x, h, 51n, {==}), a2), (adr(v, x, 27n, base, low(v, x, h, 54n, {==}), low(v, x, h, 55n, {==}), a3), (adr(v, x, 21n, old, low(v, x, h, 42n, {==}), low(v, x, h, 43n, {==}), a4), adr(v, x, 14n, end, low(v, x, h, 28n, {==}), low(v, x, h, 29n, {==}), a5))))),
    (Cc.has.kept(n, next, v, x, 15n, back(v, x, 30, low(v, x, h, 30n, {==})), back(v, x, 31, low(v, x, h, 31n, {==})), b1), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, back(v, x, 44, low(v, x, h, 44n, {==})), back(v, x, 45, low(v, x, h, 45n, {==})), b2),
      (as.was(v, x, 0, 17, 0, low(v, x, h, 17n, {==}), c1), (as.was(v, x, 0, 19, 0, low(v, x, h, 19n, {==}), c2), (as.was(v, x, 0, 21, 0, low(v, x, h, 21n, {==}), c3), as.was(v, x, 0, 25, 0, low(v, x, h, 25n, {==}), c4)))))))

def idle.space(s: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +h: Low(v, x), +n: Lr.Nums, g0: N.Space.idle(n, v, s)) -> N.Space.idle(n, x, s):
  match s:
    case S.Space{+start, +lim, +base, +old, Gc.Regs{_, _, _, _, _, _, +end, +next}, _}:
      idle.regs(v, x, h, n, start, lim, base, old, end, next, g0)

def blank(+v: Mm.Buffers, +x: Mm.Buffers, +h: Low(v, x), +n: Lr.Nums, +next: Nt.Wd, g0: Fc.Blank(n, v, next)) -> Fc.Blank(n, x, next):
  (b1, (b2, ((c1, (c2, (c3, (c4, (c5, c6))))), (d1, (d2, (d3, (d4, d5))))))) = g0
  (Cc.has.kept(n, next, v, x, 15n, back(v, x, 30, low(v, x, h, 30n, {==})), back(v, x, 31, low(v, x, h, 31n, {==})), b1), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, back(v, x, 44, low(v, x, h, 44n, {==})), back(v, x, 45, low(v, x, h, 45n, {==})), b2),
    ((as.was(v, x, 0, 17, 0, low(v, x, h, 17n, {==}), c1), (as.was(v, x, 0, 19, 0, low(v, x, h, 19n, {==}), c2), (as.was(v, x, 0, 21, 0, low(v, x, h, 21n, {==}), c3), (as.was(v, x, 0, 23, 0, low(v, x, h, 23n, {==}), c4), (as.was(v, x, 0, 25, 0, low(v, x, h, 25n, {==}), c5), as.was(v, x, 0, 27, 0, low(v, x, h, 27n, {==}), c6)))))),
      (as.was(v, x, 0, 29, 0, low(v, x, h, 29n, {==}), d1), (as.was(v, x, 0, 41, 0, low(v, x, h, 41n, {==}), d2), (as.was(v, x, 0, 43, 0, low(v, x, h, 43n, {==}), d3), (as.was(v, x, 0, 51, 0, low(v, x, h, 51n, {==}), d4), as.was(v, x, 0, 55, 0, low(v, x, h, 55n, {==}), d5))))))))

# the epoch of its nursery
def Epoch(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  {S.Link(v, two, G.At.made()) == S.Link(x, two, G.At.made()) : Mu()}

def made(+n: Lr.Nums, +two: Nat, +e: U32, +v: Mm.Buffers, +x: Mm.Buffers, +h: Low(v, x), +ep: Epoch(two, v, x), g0: N.Made.not(n, v, two, e)) -> N.Made.not(n, x, two, e):
  match g0:
    case Tuple{Tuple{+y, Tuple{a, b}}, c}:
      ((y, (as.was(v, x, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.made()), y, ep, a), b)), blank(v, x, h, n, Nt.Wd.raw{Nil{}}, c))

def rests(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +v: Mm.Buffers, +x: Mm.Buffers, +t: S.Space, +h: Low(v, x), +wd: Watched(m, k, v, x, As2.Watch(t)), g0: N.Room.rests(n, S.Cells{m, shown, ns, ss}, v, t)) -> N.Room.rests(n, S.Cells{k, shown2, ns2, ss2}, x, t):
  match g0:
    case Tuple{a, Tuple{Tuple{+q, b}, Tuple{+y, Tuple{+z, Tuple{c, d}}}}}:
      +o = As2.Watch(t)
      +lo = Watched.low(m, k, v, x, o, wd)
      (idle.space(t, v, x, h, n, a), ((q, room.now(m, k, v, x, t, q, wd, b)), (y, (z, (has(n, Nt.Wd.num{y}, m, k, v, x, o, 0n, Nat.sub(S.Space.watch(t, 0n), 1n), first.at(t, lo), {==}, wd, c), has(n, Nt.Wd.num{z}, m, k, v, x, o, 959n, S.Space.watch(t, 958n), As2.watch.word(t, 958n, lo), {==}, wd, d))))))

def idle(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +n: Lr.Nums, +e: U32, +i: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +lw: Low(v, x), +ep: Epoch(N.Prog.two(g), v, x), g0: N.Room.idle(n, N.Prog.two(g), e, i, S.Cells{m, shown, ns, ss}, v)) -> N.Room.idle(n, N.Prog.two(g), e, i, S.Cells{k, shown2, ns2, ss2}, x):
  match g0:
    case Inl{a}:
      Inl{made(n, N.Prog.two(g), e, v, x, lw, ep, a)}
    case Inr{Tuple{+t, Tuple{+ei, a}}}:
      Inr{(t, (Hd.fst(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n), Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h)), rests(n, m, shown, ns, ss, k, shown2, ns2, ss2, v, x, t, lw, watched(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), ev, ex), a)))}

# the same buffer has the same words
def low.view(n: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: La.Ctl(v, x)) -> S.Words.both(n, v, 0, 0n, x, 0, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Equal.sym(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Vi.at.read(v, x, 0, Gr.U(p), e)), low.view(p, v, x, e))

# The first lane reads its own slice at its place
def zero.word(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(N.Prog.two(g))), h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> Rd(u, w, 0, Gr.U(p)):
  match h:
    case Tuple{Tuple{kp, Tuple{room, Tuple{fine, _}}}, _}:
      %Gr.zero.l(Gr.U(p)) : Rd(u, w, 0, _)
      Equal.sym(Mu(), Me.Read(w, 0, U32.add(Gr.U(0n), Gr.U(p))), Me.Read(u, 0, U32.add(Gr.U(0n), Gr.U(p))), Vi.same.read(u, w, 0, U32.add(Gr.U(0n), Gr.U(p)), Vi.word(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, u, w, 0n, p, fine, room, {==}, Ta.flip(l, 0n, ne), hp, kp)))

def low.zero(n: Nat, +g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +hn: Gc.Le(n, 64n), +h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> S.Words.both(n, u, 0, 0n, w, 0, 0n):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      (zero.word(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, p, K.le.trans(1n+p, 64n, Sl.Slice.size(N.Prog.two(g)), hn, {==}), h), low.zero(p, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, K.le.trans(p, 1n+p, 64n, K.le.succ(p, p, K.le.refl(p)), hn), h))

def epoch.zero(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ne: No(Nat.is_eq(l, 0n)), +h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> Epoch(N.Prog.two(g), u, w):
  +two = N.Prog.two(g)
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), G.At.made()), Gr.U(Nat.add(Sl.Slice.links(two), 86n)), Wo.link.nat(two, G.At.made())) : Rd(u, w, 0, _)
  zero.word(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, Nat.add(Sl.Slice.links(two), 86n), Sl.link.word(two, 86n, {==}), h)

def room.view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +n: Lr.Nums, +e: U32, +i: Nat, +v: Mm.Buffers, +ne: No(Nat.is_eq(l, 1n+i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, 1n+i, N.Prog.two(g), x))), g0: N.Room.idle(n, N.Prog.two(g), e, 1n+i, S.Cells{m, shown, ns, ss}, v)) -> N.Room.at(1n+i, n, N.Prog.two(g), e, S.Cells{k, shown2, ns2, ss2}, w):
  match q:
    case Tuple{+x, Tuple{+new, y}}:
      +e0 = Ki.ctl(v, w, x, new)
      (x, (y, idle(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, n, e, 1n+i, v, x, ne, h, Hd.one(v, u, sv), Hd.one(x, w, Hd.snd(Sc.Buffer.same(x, v, 0), Sc.Shared.same(x, w), new)), low.view(64n, v, x, e0), Equal.sym(Mu(), S.Link(x, N.Prog.two(g), G.At.made()), S.Link(v, N.Prog.two(g), G.At.made()), Vi.at.read(v, x, 0, U32.add(Gr.U(Sl.Slice.links(N.Prog.two(g))), G.At.made()), e0)), g0)))

# LEMMA
def room(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +n: Lr.Nums, +e: U32, i: Nat, +hi: Gc.Le(1n+i, 64n), +ne: No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), g0: N.Room.at(i, n, N.Prog.two(g), e, S.Cells{m, shown, ns, ss}, u)) -> N.Room.at(i, n, N.Prog.two(g), e, S.Cells{k, shown2, ns2, ss2}, w):
  match i hi ne g0:
    case 0n _ +ne g0:
      +wo = Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
      idle(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, n, e, 0n, u, w, ne, h, {==}, {==}, low.zero(64n, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, {==}, wo), epoch.zero(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ne, wo), g0)
    case 1n++j +hi +ne Tuple{+v, Tuple{+y, g0}}:
      room.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, n, e, j, v, ne, h, Ta.shared(u, 1n+j, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 1n+j, v, ne, hi, h, y), g0)

# What it says of itself
# ----------------------

def offers(i: Nat, +two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +e: La.Ctl(v, x), g0: N.Still.offers(i, v, two)) -> N.Still.offers(i, x, two):
  match i g0:
    case 0n Tuple{+p, Tuple{+q, Tuple{a, Tuple{b, c}}}}:
      (p, (q, (La.link(v, x, two, 44, p, e, a), (La.link(v, x, two, 45, q, e, b), c))))
    case 1n+_ Tuple{a, b}:
      (La.link(v, x, two, 44, 0, e, a), La.link(v, x, two, 45, 0, e, b))

def still(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 64n), +ne: No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +v: Mm.Buffers, q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, i, N.Prog.two(g), x))), g0: N.Lane.still(i, v, N.Prog.two(g))) -> Hp.Ex(Mm.Buffers, x => Gc.And(S.View.of(w, i, N.Prog.two(g), x), N.Lane.still(i, x, N.Prog.two(g)))):
  match q g0:
    case Tuple{+x, Tuple{+new, y}} Tuple{a, b}:
      +e0 = Ki.ctl(v, w, x, new)
      (x, (y, (La.link(v, x, N.Prog.two(g), 17, 0, e0, a), offers(i, N.Prog.two(g), v, x, e0, b))))

# Its piece
# ---------

def either.if(b: Bool, +i: Nat, +j: Nat, +p: U32, +c: U32, +e: {Nat.is_lt(i, j) == b : Bool}, +ne: No(Nat.is_eq(j, i)), +hc: S.Yes(U32.is_lt(c, 4)), g0: Gc.Spots.has([N.Piece.spot(j, p, c)], Pi.At(i, p, c), Pi.Size(c))) -> Empty:
  match b g0:
    case True{} g0:
      Pi.one.not(i, j, p, c, Pi.Size(c), K.lt.le(i, j, e), hc, g0)
    case False{} Inl{Tuple{e2, _}}:
      Pi.one.not(j, i, p, c, Pi.Size(c), K.lt.le(j, i, K.lt.before(j, i, K.le.lt(j, 1n+i, K.lt.not(i, j, e)), ne)), hc, Inl{(Equal.sym(Nat, Pi.At(j, p, c), Pi.At(i, p, c), e2), {==})})
    case False{} Inr{no}:
      no

def gone.no(l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +i: Nat, +p: U32, +c: U32, +ne: No(Nat.is_eq(l, 1n+i)), +hc: S.Yes(U32.is_lt(c, 4)), +hp: S.Link.is(u, N.Prog.two(g), G.At.base(), p), +hk: S.Link.is(u, N.Prog.two(g), G.At.class(), c), r: Re.Gone.right(l, g, gone, cs, u), q: Gc.Spots.has(gone, Pi.At(i, p, c), Pi.Size(c))) -> Empty:
  match l ne r:
    case _ _ Inl{+e}:
      %e : Gc.Spots.has(_, Pi.At(i, p, c), Pi.Size(c))
      q
    case 0n _ Inr{no}:
      no
    case 1n++j +ne Inr{Tuple{+p2, Tuple{+c2, Tuple{Tuple{+a, +b}, Tuple{+e, _}}}}}:
      either.if(Nat.is_lt(i, j), i, j, p, c, {==}, ne, hc, (%Pi.same.word(u, N.Prog.two(g), G.At.base(), p2, p, a, hp) : Gc.Spots.has([N.Piece.spot(j, _, c)], Pi.At(i, p, c), Pi.Size(c)); %Pi.same.word(u, N.Prog.two(g), G.At.class(), c2, c, b, hk) : Gc.Spots.has([N.Piece.spot(j, p2, _)], Pi.At(i, p, c), Pi.Size(c)); %e : Gc.Spots.has(_, Pi.At(i, p, c), Pi.Size(c)); q))

# the place and the size of the pieces, as the first lane has them
def Placed(+g: N.Prog, +u: Mm.Buffers, +p: U32, +c: U32) -> Data:
  Gc.And(S.Link.is(u, N.Prog.two(g), G.At.base(), p), S.Link.is(u, N.Prog.two(g), G.At.class(), c))

def none(+i: Nat, +q: U32, +e: {q == 0 : U32}, h: Gc.Le(1n+i, U32.to_nat(q))) -> Empty:
  K.ff(Empty, (%e : Gc.Le(1n+i, U32.to_nat(_)); h))

def placed.of(+g: N.Prog, +u: Mm.Buffers, +cs: S.Cells, +i: Nat, +p: U32, +q: U32, +c: U32, +m: U32, +p0: U32, +k0: U32, +c0: U32, h: Pd.Same(p, q, c, p0, k0, c0), +le: Gc.Le(1n+i, U32.to_nat(q)), a: N.Pieces.are(u, N.Prog.two(g), m, p0, k0, c0, cs)) -> Placed(g, u, p, c):
  match h a:
    case Tuple{+e1, Tuple{_, +e3}} Inl{Tuple{_, Tuple{b1, Tuple{_, Tuple{b2, _}}}}}:
      ((%Equal.sym(U32, p, p0, e1) : S.Link.is(u, N.Prog.two(g), G.At.base(), _); b1), (%Equal.sym(U32, c, c0, e3) : S.Link.is(u, N.Prog.two(g), G.At.class(), _); b2))
    case Tuple{_, Tuple{+e2, _}} Inr{Tuple{_, Tuple{+z, _}}}:
      Empty.absurd(Placed(g, u, p, c), none(i, q, Equal.trans(U32, q, k0, 0, e2, z), le))

def less.three(+c: U32, h: Gc.Le(U32.to_nat(c), 3n)) -> Gc.Le(U32.to_nat(c), 63n):
  K.le.trans(U32.to_nat(c), 3n, 63n, h, {==})

def zero.parts(+i: Nat, +p: U32, +q: U32, +c: U32, h: Pd.Same(p, q, c, 0, 0, 0), +le: Gc.Le(1n+i, U32.to_nat(q))) -> Empty:
  match h:
    case Tuple{_, Tuple{+e, _}}:
      none(i, q, e, le)

def placed(+g: N.Prog, +u: Mm.Buffers, +cs: S.Cells, +b: U32, +i: Nat, +p: U32, +q: U32, +c: U32, +w0: S.Link.is(u, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c)), +le: Gc.Le(1n+i, U32.to_nat(q)), +hp: Gc.Le(U32.to_nat(p), U32.to_nat(65535)), +hq: Gc.Le(U32.to_nat(q), 63n), +hc: Gc.Le(U32.to_nat(c), 3n), h: Tk.Dealt(g, b, cs, u)) -> Placed(g, u, p, c):
  match h:
    case Tuple{+m, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{Inl{Tuple{+w1, Tuple{a1, Tuple{a2, a3}}}}, a}}}}}:
      placed.of(g, u, cs, i, p, q, c, m, p0, k0, c0, Pd.parts(p, q, c, p0, k0, c0, (hp, (hq, less.three(c, hc))), (a1, (a2, less.three(c0, a3))), Pi.same.word(u, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), N.Pieces.word(G.Mode.many(), p0, k0, c0), w0, w1)), le, a)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{Tuple{+w1, _}}, _}}}}}:
      Empty.absurd(Placed(g, u, p, c), zero.parts(i, p, q, c, Pd.parts(p, q, c, 0, 0, 0, (hp, (hq, less.three(c, hc))), ({==}, ({==}, {==})), Pi.same.word(u, N.Prog.two(g), U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), 0, w0, w1)), le))

def class.lt(+c: U32, h: Gc.Le(U32.to_nat(c), 3n)) -> S.Yes(U32.is_lt(c, 4)):
  %Equal.sym(Bool, U32.is_lt(c, 4), Nat.is_lt(U32.to_nat(c), U32.to_nat(4)), Na.lt.to(c, 4)) : S.Yes(_)
  K.le.lt(U32.to_nat(c), 4n, h)

def note.or(+ns2: Re.Spots(), +gone: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Alt(Gc.Spots.has(ns2, a, n), Gc.Spots.has(gone, a, n)), no: Gc.Spots.has(gone, a, n) -> Empty) -> N.Notes.have(ns2, Gc.Spot{a, n}):
  match h:
    case Inl{b}:
      Pi.has.have(ns2, a, n, b)
    case Inr{b}:
      Empty.absurd(N.Notes.have(ns2, Gc.Spot{a, n}), no(b))

def note(+ns: Re.Spots(), +ns2: Re.Spots(), +l: Nat, +g: N.Prog, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +i: Nat, +p: U32, +c: U32, +ne: No(Nat.is_eq(l, 1n+i)), +hc: S.Yes(U32.is_lt(c, 4)), pl: Placed(g, u, p, c), +r: Re.Gone.right(l, g, gone, cs, u), +had: Re.All.had(ns, List.append(&2, Gc.Spot, ns2, gone)), h: N.Notes.have(ns, N.Piece.spot(i, p, c))) -> N.Notes.have(ns2, N.Piece.spot(i, p, c)):
  match pl:
    case Tuple{+b1, +b2}:
      +a = Pi.At(i, p, c)
      +n = Pi.Size(c)
      note.or(ns2, gone, a, n, Pi.app(ns2, gone, a, n, Pi.had(ns, List.append(&2, Gc.Spot, ns2, gone), a, n, had, Pi.have.has(ns, a, n, h))), q => gone.no(l, g, gone, cs, u, i, p, c, ne, hc, b1, b2, r, q))

def had.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> Re.All.had(ns, List.append(&2, Gc.Spot, ns2, gone)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def gone.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> Re.Gone.right(l, g, gone, S.Cells{m, shown, ns, ss}, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, _}}}}:
      a

def pieces.told(+b: U32, h: Wa.Bank(b)) -> S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), b))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), _)))
      {==}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : S.Yes(Re.Told.has(Re.Told.links(), U32.add(G.At.pieces(), _)))
      {==}

# LEMMA
def piece(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, i: Nat, +b: U32, +bk: Wa.Bank(b), +ne: No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), g0: N.Due.piece(i, N.Prog.layout(g), N.Prog.two(g), b, S.Cells{m, shown, ns, ss}, u)) -> N.Due.piece(i, N.Prog.layout(g), N.Prog.two(g), b, S.Cells{k, shown2, ns2, ss2}, w):
  match i ne ex g0:
    case 0n _ _ _:
      Unit{}
    case 1n++j +ne Tuple{+st, Tuple{+mi, +de}} Tuple{+p, Tuple{+q, Tuple{+c, Tuple{+a1, Tuple{Tuple{+a2, Tuple{+a3, +a4}}, Tuple{+a5, Inl{a6}}}}}}}:
      +hp = K.le.trans(U32.to_nat(p), Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p))), U32.to_nat(65535), K.le.trans(U32.to_nat(p), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)), Nat.add(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p))), K.le.right(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)), K.le.right(N.Spare.pages(c), Nat.add(Nat.mul(U32.to_nat(q), N.Piece.pages(c)), U32.to_nat(p)))), a5)
      (p, (q, (c, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), pieces.told(b, bk), a1), ((a2, (a3, a4)), (a5, Inl{note(ns, ns2, l, g, gone, S.Cells{m, shown, ns, ss}, u, j, p, c, ne, class.lt(c, a4), placed(g, u, S.Cells{m, shown, ns, ss}, b, j, p, q, c, a1, a2, hp, a3, a4, de), gone.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st), had.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)), a6)}))))))
    case 1n++j +ne Tuple{+st, Tuple{+mi, _}} Tuple{+p, Tuple{+q, Tuple{+c, Tuple{a1, Tuple{a2, Tuple{a5, Inr{Tuple{+t, Tuple{+ei, a6}}}}}}}}}:
      (p, (q, (c, (Wo.first(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, st, mi, U32.add(G.At.pieces(), b), N.Pieces.word(G.Mode.many(), p, q, c), pieces.told(b, bk), a1), (a2, (a5, Inr{(t, (Hd.fst(Ap.Of(ss2, 1n+j, t), Gc.Le(2n+j, 64n), Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 1n+j, t, ne, ei, h)), a6))}))))))

# LEMMA
def waits(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +n: Lr.Nums, +b: U32, +bk: Wa.Bank(b), +e: U32, +i: Nat, +hi: Gc.Le(1n+i, 64n), +ne: No(Nat.is_eq(l, i)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, b), g0: N.Lane.waits(n, N.Prog.layout(g), N.Prog.two(g), b, e, i, S.Cells{m, shown, ns, ss}, u)) -> N.Lane.waits(n, N.Prog.layout(g), N.Prog.two(g), b, e, i, S.Cells{k, shown2, ns2, ss2}, w):
  match g0:
    case Tuple{Tuple{+v, Tuple{+y, a}}, Tuple{c, d}}:
      (still(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, hi, ne, h, v, Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, hi, h, y), a), (room(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, n, e, i, hi, ne, h, c), piece(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, b, bk, ne, h, ex, d)))

# A task of the program, after the host's answer
# ==============================================
#
# N.Root.goes and its kin of ./lanes_now.bend. A lane that runs, and one that collects, go on (./lanes_grow_goes.bend). A lane that comes back or leaves asks for nothing, so the host changed nothing that it sees.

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
import ./lanes_grow_goes.bend as Go
import ./lanes_scans.bend as Cn
import ../../../../Shared/proofs/double.bend as Dd
import ./lanes_lists.bend as Li

def Mu() -> Data:
  Maybe<&2, U32>

# The number
# ----------

def later.stay(r: Q.Host, +f: N.Far, k: St.Is.stay(r)) -> {Q.Later(Go.Sort(r), f) == f : N.Far}:
  match r f k:
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.on{_, _, _} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.to{_} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.gathers{_, _} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.said{}} +f k:
      Empty.absurd({Q.Later(Q.Reply.said{}, f) == f : N.Far}, k)
    case Q.Host{_, _, _, Q.Reply.more{}} +f k:
      Empty.absurd({Q.Later(Q.Reply.more{}, f) == f : N.Far}, k)

def later.on(r: Q.Host, +ag: Bool, +j: Nat, +last: Bool, k: Go.Is.step(r)) -> {Q.Later(Go.Sort(r), N.Far.on{ag, j, last}) == N.Far.on{ag, 1n+j, Go.Next(Go.Sort(r), last)} : N.Far}:
  match r k:
    case Q.Host{_, _, _, Q.Reply.stay{}} k:
      Empty.absurd({Q.Later(Q.Reply.stay{}, N.Far.on{ag, j, last}) == N.Far.on{ag, 1n+j, last} : N.Far}, k)
    case Q.Host{_, _, _, Q.Reply.said{}} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.more{}} _:
      {==}

def later.gathers(r: Q.Host, +j: Nat, +last: Bool, k: Go.Is.step(r)) -> {Q.Later(Go.Sort(r), N.Far.gathers{j, last}) == N.Far.gathers{1n+j, Go.Next(Go.Sort(r), last)} : N.Far}:
  match r k:
    case Q.Host{_, _, _, Q.Reply.stay{}} k:
      Empty.absurd({Q.Later(Q.Reply.stay{}, N.Far.gathers{j, last}) == N.Far.gathers{1n+j, last} : N.Far}, k)
    case Q.Host{_, _, _, Q.Reply.said{}} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.more{}} _:
      {==}

def sort(r: Q.Host) -> Gc.Alt(St.Is.stay(r), Go.Is.step(r)):
  match r:
    case Q.Host{_, _, _, Q.Reply.stay{}}:
      Inl{Unit{}}
    case Q.Host{_, _, _, Q.Reply.said{}}:
      Inr{Unit{}}
    case Q.Host{_, _, _, Q.Reply.more{}}:
      Inr{Unit{}}

def take(i: Maybe<&2, N.Far>, +f: N.Far, -X: Data, h: N.Asked(i, 0n, f, X)) -> X:
  match i h:
    case None{} a:
      a
    case Some{_} Tuple{_, a}:
      a

# A lane that goes on
# -------------------

def goes.new(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ns: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +ag: Bool, +next: Bool, +i: Maybe<&2, N.Far>, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Q.Later(Go.Sort(r), N.Far.on{ag, j, last}) == N.Far.on{ag, 1n+j, next} : N.Far}, +a: N.Asked(i, 0n, N.Far.on{ag, j, last}, Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v))), q: Go.New(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, next, u))
  -> N.Lane.goes.far(Q.Ix(r, i), N.Prog{bs, n, y, top, two, ms}, 0n, own, c, es, cs, p, u):
  match q:
    case Tuple{+w2, +d}:
      (x, (z, (o, (w2, (m, (ns, (1n+j, (hs, (k, (next, (ag, Go.ix(r, i, N.Far.on{ag, j, last}, N.Far.on{ag, 1n+j, next}, Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w2, m, ns, 1n+j, hs, k, next, u)), e, t => N.Roomed.and(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w2, m, ns, 1n+j, hs, k, next, u), _ => d, t), a))))))))))))

def goes.first(g: N.Prog, +i: Maybe<&2, N.Far>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), k: Gc.Alt(St.Is.stay(r), Go.Is.step(r)), h: N.Lane.goes.far(i, g, 0n, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, 0n, own, c, es, cs, p, u):
  match g fs s k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inl{+ok} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, +a}}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, (ag, Go.ix(r, i, N.Far.on{ag, j, last}, N.Far.on{ag, j, last}, Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u)), later.stay(r, N.Far.on{ag, j, last}, ok), t => N.Roomed.and(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), a9 => Go.goes.stay(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, r, v, u, ok, fs, s, a9), t), a))))))))))))
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inr{+ok} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, +a}}}}}}}}}}}:
      goes.new(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, ag, Go.Next(Go.Sort(r), last), i, r, v, u, later.on(r, ag, j, last, ok), a, Go.goes.step(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, r, v, u, ok, fs, s, K.p2.snd(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), take(i, N.Far.on{ag, j, last}, Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), a))))

def goes.other(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), +rl: Hd.Real(N.Prog.layout(g), cs, 1n+l, p, v), h: N.Lane.goes.far(i, g, 1n+l, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, 1n+l, own, c, es, cs, p, u):
  match g s rl h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s +rl Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, +a}}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, (ag, Go.other.of(i, Q.Ix(r, i), l, N.Far.on{ag, j, last}, N.Far.on{ag, j, last}, Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), Gc.And(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u)), t => N.Roomed.and(N.Roomed(ag, N.Prog{bs, n, y, top, two, ms}, c, p), Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), a9 => Go.other.in(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, l, r, v, u, rl, s, a9), t), a))))))))))))

# LEMMA
def goes(+g: N.Prog, +i: Maybe<&2, N.Far>, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), rl: Hd.Real(N.Prog.layout(g), cs, l, p, v), h: N.Lane.goes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, l, own, c, es, cs, p, u):
  match l s rl h:
    case 0n s _ h:
      goes.first(g, i, own, c, es, cs, p, r, v, u, fs, s, sort(r), h)
    case 1n+(+l) s rl h:
      goes.other(g, i, l, own, c, es, cs, p, r, v, u, s, rl, h)

# A lane that collects
# --------------------

def mode.not(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat}))) -> Hp.Ex(U32, m => Gc.And(S.Link.is(d, two, G.At.mode(), m), {Se.Cap.of(m) == 24n : Nat})):
  match h:
    case (+m, (a, e)):
      (m, (Q.link(b, r, two, v, d, 49n, m, q, {==}, {==}, a), e))

# a word of the arrays that is there stays
def arrays.of(+v: Mm.Buffers, +u: Mm.Buffers, e: Q.Shared.same(u, v), h: {Me.Read(v, 2, 0) == Some{0} : Mu()}) -> {Me.Read(u, 2, 0) == Some{0} : Mu()}:
  match e:
    case Tuple{_, Tuple{Tuple{l, _}, _}}:
      Cn.longer(2, v, u, l, 0, 0, h)

def arrays(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Q.Sim(b, r, two, v, u), h: {Me.Read(v, 2, 0) == Some{0} : Mu()}) -> {Me.Read(u, 2, 0) == Some{0} : Mu()}:
  arrays.of(v, u, Q.shared(b, r, two, v, u, q), h)

def gathers.mode(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: N.Gathers.mode(v, two)) -> N.Gathers.mode(d, two):
  match h:
    case (a, (e, (+x, (c, n)))):
      (Q.link(b, r, two, v, d, 49n, G.Mode.none(), q, {==}, {==}, a), (arrays(b, r, two, v, d, q, e), (x, (Q.link(b, r, two, v, d, 55n, x, q, {==}, {==}, c), n))))

def gathers.new(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +x0: S.Cpu, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ns: List<&2, Gc.Spot>, +j: Nat, +k: Nt.Wd, +last: Bool, +next: Bool, +i: Maybe<&2, N.Far>, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Q.Later(Go.Sort(r), N.Far.gathers{j, last}) == N.Far.gathers{1n+j, next} : N.Far}, +d0: N.Gathers.mode(u, two), +a: N.Asked(i, 0n, N.Far.gathers{j, last}, Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v)), q: Go.Gathered(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, next, u))
  -> N.Lane.gathers.far(Q.Ix(r, i), N.Prog{bs, n, y, top, two, ms}, 0n, None{}, c, es, cs, p, u):
  match q:
    case Tuple{+w2, +d}:
      (({==}, {==}), (d0, (x0, (x, (z, (o, (w2, (m, (ns, (1n+j, (k, (next, Go.ix(r, i, N.Far.gathers{j, last}, N.Far.gathers{1n+j, next}, Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v), Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w2, m, ns, 1n+j, k, next, u), e, _ => d, a)))))))))))))

def gathers.first(g: N.Prog, +i: Maybe<&2, N.Far>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), k: Gc.Alt(St.Is.stay(r), Go.Is.step(r)), h: N.Lane.gathers.far(i, g, 0n, None{}, c, es, cs, p, v)) -> N.Lane.gathers.far(Q.Ix(r, i), g, 0n, None{}, c, es, cs, p, u):
  match g fs s k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inl{+ok} Tuple{Tuple{+a0, +a8}, Tuple{d0, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+k, Tuple{+last, +a}}}}}}}}}}}}:
      ((a0, a8), (gathers.mode(True{}, r, two, v, u, s, d0), (x0, (x, (z, (o, (w, (m, (ns, (j, (k, (last, Go.ix(r, i, N.Far.gathers{j, last}, N.Far.gathers{j, last}, Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v), Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, u), later.stay(r, N.Far.gathers{j, last}, ok), t => Go.gathers.stay(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, r, v, u, ok, fs, s, t), a)))))))))))))
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inr{+ok} Tuple{Tuple{+a0, +a8}, Tuple{d0, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+k, Tuple{+last, +a}}}}}}}}}}}}:
      gathers.new(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, Go.Next(Go.Sort(r), last), i, r, v, u, later.gathers(r, j, last, ok), gathers.mode(True{}, r, two, v, u, s, d0), a, Go.gathers.step(bs, n, y, top, two, ms, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, r, v, u, ok, fs, s, take(i, N.Far.gathers{j, last}, Tk.Gathers(bs, n, y, top, two, ms, 0n, None{}, c, es, cs, p, x0, x, z, o, w, m, ns, j, k, last, v), a)))

def gathers.is(+g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(i, g, l, own, c, es, cs, p, v)) -> Gc.And({l == 0n : Nat}, {own == None{} : Maybe<&2, S.Own>}):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{a, _}:
      a

def gathers.at(+g: N.Prog, +i: Maybe<&2, N.Far>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), +e: {own == None{} : Maybe<&2, S.Own>}, h: N.Lane.gathers.far(i, g, 0n, own, c, es, cs, p, v)) -> N.Lane.gathers.far(Q.Ix(r, i), g, 0n, own, c, es, cs, p, u):
  %Equal.sym(Maybe<&2, S.Own>, own, None{}, e) : N.Lane.gathers.far(Q.Ix(r, i), g, 0n, _, c, es, cs, p, u)
  gathers.first(g, i, c, es, cs, p, r, v, u, fs, s, sort(r), (%e : N.Lane.gathers.far(i, g, 0n, _, c, es, cs, p, v); h))

def gathers.or(+g: N.Prog, +i: Maybe<&2, N.Far>, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), a: Gc.And({l == 0n : Nat}, {own == None{} : Maybe<&2, S.Own>}), h: N.Lane.gathers.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.gathers.far(Q.Ix(r, i), g, l, own, c, es, cs, p, u):
  match l s a h:
    case 0n s Tuple{_, e} h:
      gathers.at(g, i, own, c, es, cs, p, r, v, u, fs, s, e, h)
    case 1n+(+j) _ Tuple{e, _} _:
      K.ft(N.Lane.gathers.far(Q.Ix(r, i), g, 1n+j, own, c, es, cs, p, u), Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+j, 0n, e)))

# LEMMA
def gathers(+g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), +h: N.Lane.gathers.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.gathers.far(Q.Ix(r, i), g, l, own, c, es, cs, p, u):
  gathers.or(g, i, l, own, c, es, cs, p, r, v, u, fs, s, gathers.is(g, i, l, own, c, es, cs, p, v, h), h)

# A lane that comes back
# ----------------------

def silent(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Q.Sim(b, r, two, v, u), h: N.Silent(v, two)) -> N.Silent(u, two):
  match h:
    case ((+m, (a, e)), (d, k)):
      ((m, (Q.link(b, r, two, v, u, 49n, m, q, {==}, {==}, a), e)), (Q.link(b, r, two, v, u, 89n, 0, q, {==}, {==}, d), Q.link(b, r, two, v, u, 123n, 0, q, {==}, {==}, k)))

def comes.in(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +o: Mm.Buffers, +j: Nat, +k: Nt.Wd, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: Q.Sim(True{}, r, two, v, u), h: Tk.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, v)) -> Tk.Comes(bs, n, y, top, two, ms, l, own, c, es, cs, p, x, o, j, k, u):
  match h:
    case ((a1, (a2, (a3, (a4, (a5, (+a9, aa)))))), (a6, (a7, a8))):
      ((L.stands(x, True{}, r, two, v, u, s, a1), (St.loads.same(S.Cells.mem(cs), r, two, o, v, u, Go.quiet(r, two, v, u, s, a9), fs, s, a2), (L.scan.same(True{}, r, two, o, v, u, s, a3), (a4, (mode.not(True{}, r, two, v, u, s, a5), (silent(True{}, r, two, v, u, s, a9), Q.link(True{}, r, two, v, u, 104n, 0, s, {==}, {==}, aa))))))), (a6, (a7, L.task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, True{}, r, two, v, u, cs, p, s, a8))))

def later.to(k: Q.Reply, +j: Nat) -> {Q.Later(k, N.Far.to{j}) == N.Far.to{j} : N.Far}:
  match k:
    case Q.Reply.stay{}:
      {==}
    case Q.Reply.said{}:
      {==}
    case Q.Reply.more{}:
      {==}

def comes.first(g: N.Prog, +i: Maybe<&2, N.Far>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), h: N.Lane.comes.far(i, g, 0n, own, c, es, cs, p, v)) -> N.Lane.comes.far(Q.Ix(r, i), g, 0n, own, c, es, cs, p, u):
  match g fs s h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Tuple{a0, Tuple{+x, Tuple{+o, Tuple{+j, Tuple{+k, a}}}}}:
      (a0, (x, (o, (j, (k, Go.ix(r, i, N.Far.to{j}, N.Far.to{j}, Tk.Comes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, o, j, k, v), Tk.Comes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, o, j, k, u), later.to(Go.Sort(r), j), t => comes.in(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, o, j, k, r, v, u, fs, s, t), a))))))

def comes.no(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, -X: Type, h: N.Lane.comes.far(i, g, 1n+l, own, c, es, cs, p, v)) -> X:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{e, _}, _}:
      K.ft(X, Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+l, 0n, e)))

# LEMMA
def comes(+g: N.Prog, +i: Maybe<&2, N.Far>, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), h: N.Lane.comes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.comes.far(Q.Ix(r, i), g, l, own, c, es, cs, p, u):
  match l s h:
    case 0n s h:
      comes.first(g, i, own, c, es, cs, p, r, v, u, fs, s, h)
    case 1n+(+l) _ h:
      comes.no(g, i, l, own, c, es, cs, p, v, N.Lane.comes.far(Q.Ix(r, i), g, 1n+l, own, c, es, cs, p, u), h)

# A lane that left
# ----------------

def has.memory(+k: Lr.Nums, +w: Nt.Wd, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +e: L.Memory.same(v, u), h: Ls.Has(k, w, v, 1, i)) -> Ls.Has(k, w, u, 1, i):
  match h:
    case (+lo, (+hi, (z, (a, c)))):
      (lo, (hi, (z, (Q.read(v, u, Ls.At(i), lo, e, a), Q.read(v, u, U32.add(Ls.At(i), 1), hi, e, c)))))

def rests(+k: Lr.Nums, ks: S.Cells, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +x: S.Space, +m: Q.Sim(b, r, two, v, u), h: N.Room.rests(k, ks, v, x)) -> N.Room.rests(k, ks, u, x):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{c, Tuple{+p, Tuple{+q, Tuple{d, e}}}}}:
      +i = Q.memory(b, r, two, v, u, m)
      (L.idle(k, b, r, two, v, u, x, m, a), (c, (p, (q, (has.memory(k, Nt.Wd.num{p}, v, u, Nat.sub(S.Space.watch(x, 0n), 1n), i, d), has.memory(k, Nt.Wd.num{q}, v, u, S.Space.watch(x, 958n), i, e))))))

def silent.lane(l: Nat, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +s: Q.Sim(Nat.is_eq(l, 0n), r, two, v, u), h: N.Silent.lane(l, v, two)) -> N.Silent.lane(l, u, two):
  match l s h:
    case 0n +s h:
      silent(True{}, r, two, v, u, s, h)
    case 1n+_ _ _:
      Unit{}

def held(l: Nat, +y: Rt.Layout, +ks: List<&2, Gc.Spot>, +cs: S.Cells, +p: S.Space, +m: List<&2, Nt.Wd>, +two: Nat, +t: Mm.Buffers, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +s: Q.Sim(Nat.is_eq(l, 0n), r, two, v, u), q: N.Silent.lane(l, v, two), rl: Hd.Real(y, cs, l, p, v), h: Se.Lane.held(l, y, ks, cs, p, m, t, v, two)) -> Se.Lane.held(l, y, ks, cs, p, m, t, u, two):
  match l s q rl h:
    case 0n +s q _ h:
      St.held(y, ks, cs, p, m, r, two, t, v, u, Go.quiet(r, two, v, u, s, q), fs, s, h)
    case 1n+(+j) +s _ rl h:
      Hd.held(j, y, ks, cs, p, m, r, two, t, v, u, s, rl, h)

# LEMMA
def own.silent(own: Maybe<&2, S.Own>, +b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: N.Own.silent(own, v, two)) -> N.Own.silent(own, u, two):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      Q.link(b, r, two, v, u, 104n, 0, s, {==}, {==}, h)

def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: L.Entries(), +q: Nc.Beside, +fr: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), rl: Hd.Real(N.Prog.layout(g), cs, l, p, v), h: N.Lane.leaves(g, l, own, es, q, fr, id, cs, p, v)) -> N.Lane.leaves(g, l, own, es, q, fr, id, cs, p, u):
  match h:
    case Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, Tuple{+b1, b2}}, Tuple{a6, Tuple{Tuple{a7, Tuple{a8, a9}}, Tuple{c1, Tuple{c2, c3}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = Nat.is_eq(l, 0n)
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+L.Len(es)))
      (x, (o, (m, (ns, (held(l, N.Prog.layout(g), ns, cs, p, m, two, o, r, v, u, fs, s, b1, rl, a1), (L.scan.same(b, r, two, o, v, u, s, a2), (L.stands(x, b, r, two, v, u, s, a3), (a4, ((Q.link(b, r, two, v, u, 17n, 4, s, {==}, {==}, a5), (silent.lane(l, r, v, u, two, s, b1), own.silent(own, b, r, two, v, u, s, b2))), (Q.link(b, r, two, v, u, 21n, 1, s, {==}, {==}, a6),
        ((Q.link(b, r, two, v, u, 20n, k, s, {==}, {==}, a7), (Q.link(b, r, two, v, u, 44n, k, s, {==}, {==}, a8), Q.link(b, r, two, v, u, 45n, k, s, {==}, {==}, a9))), (L.waits(b, r, two, v, u, own, es, id, s, c1), (L.space.regs(N.Prog.nums(g), p, b, r, two, v, u, s, c2), rests(N.Prog.nums(g), cs, b, r, two, v, u, p, s, c3))))))))))))))

# A parked program
# ----------------
#
# It may ask for pages of the memory, but not for the arrays. So the arrays stay, and the memory grows behind its words.

def arrays.more(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, e: {a == 1 : U32}) -> Sc.Buffer.same(Gh.Up(H.Act.more{a, k}, t, v), v, 2):
  %Equal.sym(U32, a, 1, e) : Sc.Buffer.same(Gh.Up(H.Act.more{_, k}, t, v), v, 2)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Gh.Up(H.Act.more{1, k}, t, v), 2), Mm.Buffers.at(H.Done(v, H.Act.more{1, k}), 2), Mm.Buffers.at(v, 2), Bo.one.up(H.Act.more{1, k}, t, v, 2, {==}),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(H.Done(v, H.Act.more{1, k}), 2), Mm.Buffers.at(H.Grown(v, 1, k), 2), Mm.Buffers.at(v, 2), H.put.at(H.Grown(v, 1, k), 4, k, 2, {==}), H.grown.other(v, 1, k, 2, {==})))

def one.of(-X: Type, +two: Nat, +v: Mm.Buffers, +a: U32, pa: H.Place(a), +as: S.Link.is(v, two, G.At.asks(), a), no: N.Asks.flat.no(v, two), f: {a == 1 : U32} -> X) -> X:
  match pa no:
    case Inl{e} _:
      f(e)
    case Inr{+e} Tuple{+b, Tuple{c, n}}:
      Go.link.two(X, v, two, G.At.asks(), b, 2, n, c, (%e : S.Link.is(v, two, G.At.asks(), _); as))

def same.at(r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, e: {u == Q.To(r, v) : Mm.Buffers}, b: Q.Base(r, two, v), no: N.Asks.flat.no(v, two)) -> Sc.Buffer.same(u, v, 2):
  match r e b no:
    case Q.Host{_, +x, +t, Q.Reply.stay{}} +e Tuple{_, Tuple{_, y}} _:
      %Equal.sym(Mm.Buffers, u, Gh.Up(x, t, v), e) : Sc.Buffer.same(_, v, 2)
      St.arrays(x, t, two, v, y)
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.said{}} +e Tuple{Tuple{pa, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+as, _}}}}}} no:
      %Equal.sym(Mm.Buffers, u, Gh.Up(H.Act.more{a, k}, t, v), e) : Sc.Buffer.same(_, v, 2)
      one.of(Sc.Buffer.same(Gh.Up(H.Act.more{a, k}, t, v), v, 2), two, v, a, pa, as, no, q => arrays.more(a, k, t, v, q))
    case Q.Host{_, H.Act.more{+a, +k}, +t, Q.Reply.more{}} +e Tuple{_, Tuple{_, Tuple{q, _}}} _:
      %Equal.sym(Mm.Buffers, u, Gh.Up(H.Act.more{a, k}, t, v), e) : Sc.Buffer.same(_, v, 2)
      arrays.more(a, k, t, v, q)
    case Q.Host{_, H.Act.idle{}, _, Q.Reply.said{}} _ Tuple{_, Tuple{_, q}} _:
      Empty.absurd(Sc.Buffer.same(u, v, 2), q)
    case Q.Host{_, H.Act.idle{}, _, Q.Reply.more{}} _ Tuple{_, Tuple{_, q}} _:
      Empty.absurd(Sc.Buffer.same(u, v, 2), q)

# LEMMA
def arrays.same(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Sim(True{}, r, two, v, u), no: N.Asks.flat.no(v, two)) -> Sc.Buffer.same(u, v, 2):
  match s:
    case Tuple{_, Tuple{Tuple{e, b}, _}}:
      same.at(r, two, v, u, e, b, no)

# the words of the place stay, for the place is in the memory
def place(+c: Nat, +d: Nat, +i: Nat, +k: Nat, +a: Nat, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Hd.Same(n, v, u), +le: Gc.Le(Nat.add(k, a), U32.to_nat(U32.shrn(n, 1n))), +e: {Nat.add(i, Nat.add(c, d)) == Nat.add(Nat.double(a), Nat.double(k)) : Nat}) -> S.Words.both(c, v, 1, i, u, 1, i):
  Hd.words(c, i, n, v, u, h, K.le.trans(Nat.add(i, c), Nat.add(i, Nat.add(c, d)), U32.to_nat(n), K.le.mono(i, c, Nat.add(c, d), K.le.add(c, d)), (%Equal.sym(Nat, Nat.add(i, Nat.add(c, d)), Nat.add(Nat.double(a), Nat.double(k)), e) : Gc.Le(_, U32.to_nat(n)); Hd.spot.le(a, k, n, le))))

def parked.words(+c: Nat, +o: Mm.Buffers, +f: U32, +j: Nat, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, a: S.Words.both(c, o, f, j, v, 1, i), b: S.Words.both(c, v, 1, i, u, 1, i)) -> S.Words.both(c, o, f, j, u, 1, i):
  match c a b:
    case 0n _ _:
      Unit{}
    case 1n++q Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Mu(), Me.Read(o, f, Gr.U(Nat.add(j, q))), Me.Read(v, 1, Gr.U(Nat.add(i, q))), Me.Read(u, 1, Gr.U(Nat.add(i, q))), x, y), parked.words(q, o, f, j, i, v, u, xs, ys))

# all that the parked lane reads in its place
def Place(+a: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  +at = {Nat.add(a, two) : Nat}
  Gc.And(S.Words.both(Nat.double(two), v, 1, Nat.double(a), u, 1, Nat.double(a)), Gc.And(S.Words.both(16n, v, 1, Nat.double(at), u, 1, Nat.double(at)), S.Words.both(16n, v, 1, Nat.add(Nat.double(at), 16n), u, 1, Nat.add(Nat.double(at), 16n))))

def parked.at(g: N.Prog, +a: Nat, x: S.Cpu, +o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: L.Memory.same(v, u), q: Place(a, N.Prog.two(g), v, u), h: S.Parked.at(N.Prog.old(g), a, x, o, v)) -> S.Parked.at(N.Prog.old(g), a, x, o, u):
  match g x q h:
    case N.Prog{_, _, _, _, +two, _} S.Cpu{+pc, +fp, +alt, _, +acc} Tuple{q1, Tuple{q2, _}} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}:
      +at = {Nat.add(a, two) : Nat}
      (parked.words(Nat.double(two), o, 0, Nat.add(128n, Nat.double(two)), Nat.double(a), v, u, a1, q1), (parked.words(16n, o, 0, Nat.add(Sl.Slice.links(two), 64n), Nat.double(at), v, u, a2, q2),
        (L.note(v, u, at, 36, fp, e, a3), (L.note(v, u, at, 37, alt, e, a4), (L.note(v, u, at, 38, acc, e, a5), (L.note(v, u, at, 39, pc, e, a6), a7))))))

def sum.one(+a: Nat, +two: Nat) -> {Nat.add(Nat.double(a), Nat.add(Nat.double(two), 48n)) == Nat.add(Nat.double(a), Nat.double(Nat.add(24n, two))) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(Nat.double(a), z), Nat.add(Nat.double(two), 48n), Nat.add(48n, Nat.double(two)), K.add.comm(Nat.double(two), 48n))

def sum.two(+a: Nat, +two: Nat) -> {Nat.add(Nat.double(Nat.add(a, two)), 48n) == Nat.add(Nat.double(a), Nat.double(Nat.add(24n, two))) : Nat}:
  +x = {Nat.add(Nat.double(a), Nat.double(Nat.add(24n, two))) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(a, two)), Nat.add(Nat.double(a), Nat.double(two)), Dd.double.add(a, two)) : {Nat.add(_, 48n) == x : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(a), Nat.double(two)), 48n), Nat.add(Nat.double(a), Nat.add(Nat.double(two), 48n)), K.add.assoc(Nat.double(a), Nat.double(two), 48n)) : {_ == x : Nat}
  sum.one(a, two)

def sum.three(+a: Nat, +two: Nat) -> {Nat.add(Nat.add(Nat.double(Nat.add(a, two)), 16n), 32n) == Nat.add(Nat.double(a), Nat.double(Nat.add(24n, two))) : Nat}:
  +i = {Nat.double(Nat.add(a, two)) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(i, 16n), 32n), Nat.add(i, 48n), Nat.add(Nat.double(a), Nat.double(Nat.add(24n, two))), K.add.assoc(i, 16n, 32n), sum.two(a, two))

def placed(+a: Nat, +two: Nat, +n: U32, +v: Mm.Buffers, +u: Mm.Buffers, +h: Hd.Same(n, v, u), +le: Gc.Le(Nat.add(Nat.add(24n, two), a), U32.to_nat(U32.shrn(n, 1n)))) -> Place(a, two, v, u):
  +k = {Nat.add(24n, two) : Nat}
  +i = {Nat.double(Nat.add(a, two)) : Nat}
  (place(Nat.double(two), 48n, Nat.double(a), k, a, n, v, u, h, le, sum.one(a, two)), (place(16n, 32n, i, k, a, n, v, u, h, le, sum.two(a, two)), place(16n, 16n, Nat.add(i, 16n), k, a, n, v, u, h, le, sum.three(a, two))))

def place.ends(+y: Rt.Layout, +cs: S.Cells, +a: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +g: Q.Grows(v, u, 1), +i: Gc.Spots.has(N.Cells.notes(cs), a, Nat.add(24n, two)), h: Hp.Ex(U32, n => Gc.And({W.Size(v, 1) == Some{n} : Mu()}, Hd.Ends(y, cs, n)))) -> Place(a, two, v, u):
  match h:
    case Tuple{+n, Tuple{+s, +e}}:
      +top = {U32.to_nat(U32.shrn(n, 1n)) : Nat}
      placed(a, two, n, v, u, Hd.same.n(n, v, u, s, Hd.same(v, u, g)), Li.within.has(N.Cells.notes(cs), a, Nat.add(24n, two), 0n, top, K.p2.fst(Ap.Within(N.Cells.notes(cs), 0n, top), Ap.Within(S.Spaces.spans(N.Cells.lanes(cs), y), 0n, top), Hd.ends.rest(y, cs, n, e)), i))

def before(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +s: Q.Sim(b, r, two, v, u), h: N.Pieces.before(v, two, a)) -> N.Pieces.before(u, two, a):
  match h:
    case (+p, (+k, (+c, (x, (y, (z, t)))))):
      (p, (k, (c, (Q.link(b, r, two, v, u, 54n, p, s, {==}, {==}, x), (Q.link(b, r, two, v, u, 55n, k, s, {==}, {==}, y), (Q.link(b, r, two, v, u, 100n, c, s, {==}, {==}, z), t))))))

def asks.flat(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Q.Sim(b, r, two, v, u), h: N.Asks.flat.no(v, two)) -> N.Asks.flat.no(u, two):
  match h:
    case (+a, (e, n)):
      (a, (Q.link(b, r, two, v, u, 123n, a, q, {==}, {==}, e), n))

def code(+o: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e2: Sc.Buffer.same(u, v, 2), k: Q.Shared.same(u, v), h: Gc.And(Sc.Buffer.same(o, v, 2), Sc.Buffer.same(o, v, 3))) -> Gc.And(Sc.Buffer.same(o, u, 2), Sc.Buffer.same(o, u, 3)):
  match k h:
    case Tuple{_, Tuple{_, +e3}} Tuple{+a, +c}:
      (L.buffer(o, v, u, 2, e2, a), L.buffer(o, v, u, 3, e3, c))

def last(+a: Nat, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: Place(a, two, v, u)) -> S.Words.both(16n, v, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n), u, 1, Nat.add(Nat.double(Nat.add(a, two)), 16n)):
  match h:
    case Tuple{_, Tuple{_, x}}:
      x

# LEMMA
def parks(+g: N.Prog, +es: L.Entries(), +q: Nc.Beside, +fr: S.Frames(), +id: Nat, +said: List<&2, Nat>, +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), rl: N.Cells.real(N.Prog.layout(g), v, cs), h: N.Root.parks(g, es, q, fr, id, said, cs, p, v)) -> N.Root.parks(g, es, q, fr, id, said, cs, p, u):
  match h:
    case Tuple{+a, Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{+rs, Tuple{+a1, Tuple{Tuple{+a2, +b2}, Tuple{Tuple{+a3, Tuple{+f1, +f2}}, Tuple{+a4, Tuple{Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+d1, Tuple{+d2, +d3}}}}}}, Tuple{+c1, Tuple{Tuple{+c2, +c3}, +c4}}}}}}}}}}}}}:
      +b = {True{} : Bool}
      +two = {N.Prog.two(g) : Nat}
      +e = {Q.memory(b, r, two, v, u, s) : Q.Grows(v, u, 1)}
      +at = {Nat.add(a, two) : Nat}
      +k = Gr.U(1n+L.Len(es))
      +pl = {place.ends(N.Prog.layout(g), cs, a, two, v, u, e, a3, Hd.ends(N.Prog.layout(g), v, cs, rl)) : Place(a, two, v, u)}
      (a, (x, (o, (m, (ns, (rs, (Q.link(b, r, two, v, u, 119n, S.Bytes(a), s, {==}, {==}, a1), ((Q.link(b, r, two, v, u, 120n, S.Bytes(id), s, {==}, {==}, a2), asks.flat(b, r, two, v, u, s, b2)), ((a3, (before(b, r, two, v, u, a, s, f1), arrays(b, r, two, v, u, s, f2))), (parked.at(g, a, x, o, v, u, e, pl, a4),
        ((L.note(v, u, at, 32, k, e, a5), (L.note(v, u, at, 33, k, e, a6), (L.note(v, u, at, 34, k, e, a7), (L.note(v, u, at, 35, rs, e, a8), (parked.words(16n, o, 1, Nat.double(S.Space.watch(p, 0n)), Nat.add(Nat.double(at), 16n), v, u, d1, last(a, two, v, u, pl)), (Q.read(v, u, U32.add(Ls.At(Nat.sub(S.Space.watch(p, 0n), 1n)), 1), 0, e, d2), Q.read(v, u, U32.add(Ls.At(S.Space.watch(p, 958n)), 1), 0, e, d3))))))),
          (c1, ((c2, code(o, v, u, arrays.same(r, two, v, u, s, b2), Q.shared(b, r, two, v, u, s), c3)), c4)))))))))))))

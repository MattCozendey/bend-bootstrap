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

def Mu() -> Data:
  Maybe<&2, U32>

# The number
# ----------

def later.stay(r: Q.Host, +f: N.Far, k: St.Is.stay(r)) -> {Q.Later(Go.Sort(r), f) == f : N.Far}:
  match r f k:
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.on{_, _} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.to{_} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.stay{}} N.Far.gathers{_, _} _:
      {==}
    case Q.Host{_, _, _, Q.Reply.said{}} +f k:
      Empty.absurd({Q.Later(Q.Reply.said{}, f) == f : N.Far}, k)
    case Q.Host{_, _, _, Q.Reply.more{}} +f k:
      Empty.absurd({Q.Later(Q.Reply.more{}, f) == f : N.Far}, k)

def later.on(r: Q.Host, +j: Nat, +last: Bool, k: Go.Is.step(r)) -> {Q.Later(Go.Sort(r), N.Far.on{j, last}) == N.Far.on{1n+j, Go.Next(Go.Sort(r), last)} : N.Far}:
  match r k:
    case Q.Host{_, _, _, Q.Reply.stay{}} k:
      Empty.absurd({Q.Later(Q.Reply.stay{}, N.Far.on{j, last}) == N.Far.on{1n+j, last} : N.Far}, k)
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

def goes.new(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +x: S.Cpu, +z: S.Cpu, +o: Mm.Buffers, +w: Mm.Buffers, +m: List<&2, Nt.Wd>, +ns: List<&2, Gc.Spot>, +j: Nat, +hs: N.Halfs(), +k: Nt.Wd, +last: Bool, +next: Bool, +i: Maybe<&2, N.Far>, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Q.Later(Go.Sort(r), N.Far.on{j, last}) == N.Far.on{1n+j, next} : N.Far}, +a: N.Asked(i, 0n, N.Far.on{j, last}, Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v)), q: Go.New(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, next, u))
  -> N.Lane.goes.far(Q.Ix(r, i), N.Prog{bs, n, y, top, two, ms}, 0n, own, c, es, cs, p, u):
  match q:
    case Tuple{+w2, +d}:
      (x, (z, (o, (w2, (m, (ns, (1n+j, (hs, (k, (next, Go.ix(r, i, N.Far.on{j, last}, N.Far.on{1n+j, next}, Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w2, m, ns, 1n+j, hs, k, next, u), e, _ => d, a)))))))))))

def goes.first(g: N.Prog, +i: Maybe<&2, N.Far>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(True{}, r, N.Prog.two(g), v, u), k: Gc.Alt(St.Is.stay(r), Go.Is.step(r)), h: N.Lane.goes.far(i, g, 0n, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, 0n, own, c, es, cs, p, u):
  match g fs s k h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inl{+ok} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, +a}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, Go.ix(r, i, N.Far.on{j, last}, N.Far.on{j, last}, Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), later.stay(r, N.Far.on{j, last}, ok), t => Go.goes.stay(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, r, v, u, ok, fs, s, t), a)))))))))))
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +fs +s Inr{+ok} Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, +a}}}}}}}}}}:
      goes.new(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, Go.Next(Go.Sort(r), last), i, r, v, u, later.on(r, j, last, ok), a, Go.goes.step(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, r, v, u, ok, fs, s, take(i, N.Far.on{j, last}, Tk.Goes(bs, n, y, top, two, ms, 0n, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), a)))

def goes.other(g: N.Prog, +i: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(False{}, r, N.Prog.two(g), v, u), +rl: Hd.Real(N.Prog.layout(g), cs, 1n+l, p, v), h: N.Lane.goes.far(i, g, 1n+l, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, 1n+l, own, c, es, cs, p, u):
  match g s rl h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} +s +rl Tuple{+x, Tuple{+z, Tuple{+o, Tuple{+w, Tuple{+m, Tuple{+ns, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, +a}}}}}}}}}}:
      (x, (z, (o, (w, (m, (ns, (j, (hs, (k, (last, Go.other.of(i, Q.Ix(r, i), l, N.Far.on{j, last}, N.Far.on{j, last}, Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, v), Tk.Goes(bs, n, y, top, two, ms, 1n+l, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, u), t => Go.other.in(bs, n, y, top, two, ms, own, c, es, cs, p, x, z, o, w, m, ns, j, hs, k, last, l, r, v, u, rl, s, t), a)))))))))))

# LEMMA
def goes(+g: N.Prog, +i: Maybe<&2, N.Far>, l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), rl: Hd.Real(N.Prog.layout(g), cs, l, p, v), h: N.Lane.goes.far(i, g, l, own, c, es, cs, p, v)) -> N.Lane.goes.far(Q.Ix(r, i), g, l, own, c, es, cs, p, u):
  match l s rl h:
    case 0n s _ h:
      goes.first(g, i, own, c, es, cs, p, r, v, u, fs, s, sort(r), h)
    case 1n+(+l) s rl h:
      goes.other(g, i, l, own, c, es, cs, p, r, v, u, s, rl, h)

# A lane that collects
# --------------------

def mode.not(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +d: Mm.Buffers, +q: Q.Sim(b, r, two, v, d), h: Hp.Ex(U32, m => Gc.And(S.Link.is(v, two, G.At.mode(), m), {U32.is_eq(m, G.Mode.many()) == False{} : Bool}))) -> Hp.Ex(U32, m => Gc.And(S.Link.is(d, two, G.At.mode(), m), {U32.is_eq(m, G.Mode.many()) == False{} : Bool})):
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
    case ((a1, (a2, (a3, (a4, (a5, +a9))))), (a6, (a7, a8))):
      ((L.stands(x, True{}, r, two, v, u, s, a1), (St.loads.same(S.Cells.mem(cs), r, two, o, v, u, Go.quiet(r, two, v, u, s, a9), fs, s, a2), (L.scan.same(True{}, r, two, o, v, u, s, a3), (a4, (mode.not(True{}, r, two, v, u, s, a5), silent(True{}, r, two, v, u, s, a9)))))), (a6, (a7, L.task.words(None{}, c, k, Nil{}, Nil{}, Nil{}, True{}, r, two, v, u, cs, p, s, a8))))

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
def leaves(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: L.Entries(), +q: Nc.Beside, +fr: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +r: Q.Host, +v: Mm.Buffers, +u: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(N.Prog.two(g)))), +s: Q.Sim(Nat.is_eq(l, 0n), r, N.Prog.two(g), v, u), rl: Hd.Real(N.Prog.layout(g), cs, l, p, v), h: N.Lane.leaves(g, l, own, es, q, fr, id, cs, p, v)) -> N.Lane.leaves(g, l, own, es, q, fr, id, cs, p, u):
  match h:
    case Tuple{+x, Tuple{+o, Tuple{+m, Tuple{+ns, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{Tuple{a5, +b1}, Tuple{a6, Tuple{Tuple{a7, Tuple{a8, a9}}, Tuple{c1, Tuple{c2, c3}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +b = Nat.is_eq(l, 0n)
      +k = Gr.U(Nat.add(S.Own.count(own), 1n+L.Len(es)))
      (x, (o, (m, (ns, (held(l, N.Prog.layout(g), ns, cs, p, m, two, o, r, v, u, fs, s, b1, rl, a1), (L.scan.same(b, r, two, o, v, u, s, a2), (L.stands(x, b, r, two, v, u, s, a3), (a4, ((Q.link(b, r, two, v, u, 17n, 4, s, {==}, {==}, a5), silent.lane(l, r, v, u, two, s, b1)), (Q.link(b, r, two, v, u, 21n, 1, s, {==}, {==}, a6),
        ((Q.link(b, r, two, v, u, 20n, k, s, {==}, {==}, a7), (Q.link(b, r, two, v, u, 44n, k, s, {==}, {==}, a8), Q.link(b, r, two, v, u, 45n, k, s, {==}, {==}, a9))), (L.waits(b, r, two, v, u, own, es, id, s, c1), (L.space.regs(N.Prog.nums(g), p, b, r, two, v, u, s, c2), rests(N.Prog.nums(g), cs, b, r, two, v, u, p, s, c3))))))))))))))

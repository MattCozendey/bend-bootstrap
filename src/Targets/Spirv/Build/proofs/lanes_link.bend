# From the state of a lane to the walk of the link
# ================================================
#
# UNFINISHED. For Turns.law of ./lanes_turns.bend: what ../../Link/proofs/lane_start.bend asks of a slice comes from Stands. LEMMA stands, for the first lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rg
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as St
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Ls
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/program.bend as Rp
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Machine/proofs/group.bend as Sc
import ../../Link/proofs/alike.bend as Al
import ../../Link/proofs/contracts.bend as Ic
import ./lanes_program.bend as Pr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Select/forks.bend as Fk
import ../group.bend as Bg
import ../../../../Compiler/Native/calls.bend as Nc
import ../../Code/impl.bend as Cd
import ../../../../Compiler/Flow/spec.bend as Fs
import ./lanes_bodies.bend as Bo
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu

def Words() -> Data:
  List<&2, Nt.Wd>

# Registers
# ---------

# the registers of Native, and behind them those of the lane
def words.app(as: Words(), +bs: Words(), +n: Lr.Nums, +v: Mm.Buffers, +b: U32, +i: Nat, h: St.Words(as, n, v, b, i), k: St.Words(bs, n, v, b, Nat.add(Nv.Wds.length(as), i))) -> St.Words(List.append(&2, Nt.Wd, as, bs), n, v, b, i):
  match as h:
    case Nil{} _:
      k
    case Con{+a, +rest} Tuple{x, y}:
      (x, words.app(rest, bs, n, v, b, 1n+i, y, (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : St.Words(bs, n, v, b, _); k)))

def regs(r: Gc.Regs, +us: Words(), +n: Lr.Nums, +v: Mm.Buffers, h: St.Words(Gc.Regs.words(r), n, v, 0, 8n), k: St.Words(us, n, v, 0, 16n)) -> St.Words(List.append(&2, Nt.Wd, Gc.Regs.words(r), us), n, v, 0, 8n):
  match r h:
    case Gc.Regs{+a, +b, +c, +d, +e, +f, +g, +w} h:
      words.app(Gc.Regs.words(Gc.Regs{a, b, c, d, e, f, g, w}), us, n, v, 0, 8n, h, k)

def regs.fit(r: Gc.Regs, +us: Words(), +b: St.Blanks(4n, us), +l: Li.Le(Nv.Wds.length(us), 16n)) -> St.Regs(List.append(&2, Nt.Wd, Gc.Regs.words(r), us)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (l, b)

# The state of Native
# -------------------

# in the form of the link
def Regs(h: Gc.Regs, +us: Words()) -> Words():
  List.append(&2, Nt.Wd, Gc.Regs.words(h), us)

def holds(+n: Lr.Nums, +v: Mm.Buffers, +m: Words(), +r: Gc.Regs, +us: Words(), +p: Nat, +most: Nat, +ok: List<&2, Bool>, a: St.Words(Gc.Regs.words(r), n, v, 0, 8n), b: St.Words(us, n, v, 0, 16n), c: St.Words(m, n, v, 1, 0n), d: St.Counts(Lr.Nums.has_host(n), v, 1, Nu.n16(), p),
  e: St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v)) -> St.Is(n, Nt.State{m, Regs(r, us), p, most, ok}, v):
  (regs(r, us, n, v, a, b), (c, (d, e)))

# The slice between two turns
# ---------------------------

def Two(+top: Nat) -> U32:
  Gr.U(Nat.double(top))

# the environment of the link, for the program c with the numbers ps, ls and ms. most: the pages that its host gives
def Env.of(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +qs: Md.Bytes(), +most: U32) -> I.Env:
  I.Env{c, ds, top, ps, ls, Nil{}, qs, most, ms}

def Holds.of(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +qs: Md.Bytes(), +most: U32, +v: Mm.Buffers, +m: Words(), +r: Gc.Regs, +us: Words(), +p: Nat,
  +sz: {W.Size(v, 0) == Some{Gr.U(Sc.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, +ft: {Nm.fits(Nu.n30(), Sc.Slice.size(Nat.double(top))) == True{} : Bool}, +r4: {Me.Read(v, 3, 4) == Some{Two(top)} : Maybe<&2, U32>}, +calm: N.Calm(v),
  a: St.Words(Gc.Regs.words(r), Lr.Nums{ps, ls, ms}, v, 0, 8n), b: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, Lr.Nums{ps, ls, ms}, v), w: St.Words(m, Lr.Nums{ps, ls, ms}, v, 1, 0n), d: St.Counts(Lr.Nums.has_host(Lr.Nums{ps, ls, ms}), v, 1, Nu.n16(), p),
  e: St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), Lr.Nums{ps, ls, ms}, v), z: Ce.FlatZero(v, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())))), s1: Gw.SizeBound(v, 1, most), s2: Gw.SizeBound(v, 2, most), one: Li.Le(1n, p)) ->
  Ls.Holds(Env.of(c, ds, top, ps, ls, ms, qs, most), I.St{m, Regs(r, us), p}, v):
  (b1, (+b2, +b3)) = b
  (holds(Lr.Nums{ps, ls, ms}, v, m, r, us, p, Md.Max(most), Nil{}, a, b1, w, d, e), (z, (s1, (s2, (one, regs.fit(r, us, b2, b3))))))

# What ../../Link/proofs/lane_start.bend asks (Stands), but not that the word 1 of control is 0: the model makes a step only when it is, and the state says nothing of it. LEMMA stands of ./lanes_one_holds.bend: with 0 in that word, the buffers stand
def Stood(+ev: I.Env, +st: I.St, +v: Mm.Buffers) -> Data:
  Gc.And(Ls.Slice(I.Env.top(ev), v), Gc.And(Gc.And(S.Control.is(v, 0, 0), Gc.And(S.Control.is(v, 5, 0), {Me.Read(v, 3, 4) == Some{I.Env.two(ev)} : Maybe<&2, U32>})), Ls.Holds(ev, st, v)))

def Quiet.of(+v: Mm.Buffers, +top: Nat, calm: N.Calm(v), r4: {Me.Read(v, 3, 4) == Some{Two(top)} : Maybe<&2, U32>}) -> Gc.And(S.Control.is(v, 0, 0), Gc.And(S.Control.is(v, 5, 0), {Me.Read(v, 3, 4) == Some{U32.from_nat(Nat.double(top))} : Maybe<&2, U32>})):
  (c0, c5) = calm
  (c0, (c5, (%Equal.sym(U32, U32.from_nat(Nat.double(top)), Two(top), Nm.u32.from(Nat.double(top))) : {Me.Read(v, 3, 4) == Some{_} : Maybe<&2, U32>}; r4)))

# LEMMA slice: what ../../Link/proofs/lane_start.bend asks, for the memory m, the registers r of Native with those of the lane behind them, and p pages.
def slice(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +qs: Md.Bytes(), +most: U32, +v: Mm.Buffers, +m: Words(), +r: Gc.Regs, +us: Words(), +p: Nat,
  +sz: {W.Size(v, 0) == Some{Gr.U(Sc.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, +ft: {Nm.fits(Nu.n30(), Sc.Slice.size(Nat.double(top))) == True{} : Bool}, +r4: {Me.Read(v, 3, 4) == Some{Two(top)} : Maybe<&2, U32>}, +calm: N.Calm(v),
  a: St.Words(Gc.Regs.words(r), Lr.Nums{ps, ls, ms}, v, 0, 8n), b: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, Lr.Nums{ps, ls, ms}, v), w: St.Words(m, Lr.Nums{ps, ls, ms}, v, 1, 0n), d: St.Counts(Lr.Nums.has_host(Lr.Nums{ps, ls, ms}), v, 1, Nu.n16(), p),
  e: St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), Lr.Nums{ps, ls, ms}, v), z: Ce.FlatZero(v, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(m, Nt.Flat.at())))), s1: Gw.SizeBound(v, 1, most), s2: Gw.SizeBound(v, 2, most), one: Li.Le(1n, p)) ->
  Stood(Env.of(c, ds, top, ps, ls, ms, qs, most), I.St{m, Regs(r, us), p}, v):
  ((sz, ft), (Quiet.of(v, top, calm, r4), Holds.of(c, ds, top, ps, ls, ms, qs, most, v, m, r, us, p, sz, ft, r4, calm, a, b, w, d, e, z, s1, s2, one)))

# The program
# -----------

# the marks of the link: those of the program, behind the one that says in which function a header is
def Marks(+ms: Lr.Marks()) -> Lr.Marks():
  Con{Lr.Mark.at{Nt.Fn.rt{0n}}, ms}

def marks(+ms: Lr.Marks()) -> Al.Like(ms, Marks(ms)):
  {==}

# the program of a lane is one of the link
def Known(+c: Rp.Source, +top: Nat, +ps: Pl.Places, +ls: Lb.Labels, +ms: Lr.Marks(), +v: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, Nat>, ds => Ic.ProgEnv(c, ds, top, ps, ls, Marks(ms), v))

def Fix.source(x: Ss.Fix) -> Rp.Source:
  match x:
    case Ss.Fix{+y, _, _, +st, +ps}:
      Pr.Source(y, st, ps)

def known(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lr.Marks(), x: Ss.Fix, +v: Mm.Buffers, h: Tu.Prog.has(N.Prog{bs, n, y, top, two, ms}, x, v)) ->
  Gc.And({two == Nat.double(top) : Nat}, Gc.And({n == Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), ms} : Lr.Nums}, Known(Fix.source(x), top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v))):
  match x h:
    case Ss.Fix{+a, +b, +c, +d, +e} Tuple{Tuple{+f, _}, Tuple{Tuple{_, k}, Tuple{Tuple{t, _}, +w}}}:
      %Equal.sym(Rt.Layout, a, y, f) : Gc.And({two == Nat.double(top) : Nat}, Gc.And({n == Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), ms} : Lr.Nums}, Known(Pr.Source(_, d, e), top, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, v)))
      (t, (k, w))

# The first lane
# --------------

# The slice v of the first lane at a call: the environment ev of the link, where the program is, and what ../../Link/proofs/lane_start.bend asks. at_f: where the function of the call is
def Ready(+c: Rp.Source, +ds: List<&2, Nat>, +top: Nat, +n: Lr.Nums, +ms: Lr.Marks(), +qs: Md.Bytes(), +most: U32, +v: Mm.Buffers, +st: I.St, +f: Nt.Fn, +us: Words(), +z: S.Cpu) -> Data:
  Gc.And(Stood(Env.of(c, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms), qs, most), st, v), Gc.And(I.Env.pe(Env.of(c, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms), qs, most), v),
    Hp.Ex(Bool, bank => Hp.Ex(U32, at_f => Gc.And(St.Words(us, Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms)}, v, 0, Fr.Fp(1n, top, bank)), Gc.And(Lr.Place.at(Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms)}, f, at_f),
      {z == S.Cpu{U32.inc(at_f), Gr.U(Fr.Fp(1n, top, bank)), Gr.U(Fr.Alt(1n, top, bank)), 1, 4294967295} : S.Cpu}))))))

def Nums.of(+n: Lr.Nums, +ms: Lr.Marks()) -> Lr.Nums:
  Lr.Nums{Lw.Nums.ps(n), Lw.Nums.ls(n), ms}

# words of the program are words of the link
def words.link(+ws: Words(), +n: Lr.Nums, +ms: Lr.Marks(), +v: Mm.Buffers, +b: U32, +i: Nat, h: St.Words(ws, Nums.of(n, ms), v, b, i)) -> St.Words(ws, Nums.of(n, Marks(ms)), v, b, i):
  Al.words.like(ws, Lw.Nums.ps(n), Lw.Nums.ls(n), ms, Marks(ms), marks(ms), v, b, i, h)

def arrays.link(+w: Nt.Wd, +n: Lr.Nums, +ms: Lr.Marks(), +v: Mm.Buffers, h: St.Arrays(w, Nums.of(n, ms), v)) -> St.Arrays(w, Nums.of(n, Marks(ms)), v):
  (a, b) = h
  (words.link(Nt.Flat.ws(w), n, ms, v, 2, 0n, a), b)

def cpu.of(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +a: U32, +b: U32, +c: U32, p: {pc == a : U32}, q: {fp == b : U32}, r: {alt == c : U32}, s: {sp == 1 : U32}, t: {acc == 4294967295 : U32}) -> {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{a, b, c, 1, 4294967295} : S.Cpu}:
  %p : {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{_, b, c, 1, 4294967295} : S.Cpu}
  %q : {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{pc, _, c, 1, 4294967295} : S.Cpu}
  %r : {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{pc, fp, _, 1, 4294967295} : S.Cpu}
  %s : {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{pc, fp, alt, _, 4294967295} : S.Cpu}
  %t : {S.Cpu{pc, fp, alt, sp, acc} == S.Cpu{pc, fp, alt, sp, _} : S.Cpu}
  {==}

# LEMMA first. host, s1, s2 and one do not come from Stands here: the numbers have a host, the buffers have no more pages than the host of `most` gives, and Native has a page at least
def first(+c: Ss.Call, +ds: List<&2, Nat>, +top: Nat, +n: Lr.Nums, +ms: Lr.Marks(), +qs: Md.Bytes(), +most: U32, +src: Rp.Source, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: Mm.Buffers, +m: Words(), +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ls: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +lay: S.Lay, +us: Words(), +ws: Words(), +pages: Nat, +en: {n == Nums.of(n, ms) : Lr.Nums}, +pe: Ic.ProgEnv(src, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms), v),
  h: N.Call.at(n, ms, top, 0n, c, w, S.Cpu{pc, fp, alt, sp, acc}, v, S.Cells{m, shown, notes, ls}, S.Space{start, lim, base, old, r, lay}),
  wb: Tu.Words.at(N.Prog{Nil{}, n, Rt.Layout{0, 0, 0, 0, 0, 0, 0, 0n}, top, 0n, ms}, S.Cpu{pc, fp, alt, sp, acc}, v, ws), rg: Tu.Regs.fit(Bl.Where{Rg.Places{0n, 0n, 0n}, us, Nil{}, 0n, 0n, None{}}, n, v), bf: Tu.Buffers.fit(0n, Nat.double(top), v, m),
  +host: {Lr.Marks.has_host(ms) == True{} : Bool}, d: St.Counts(True{}, v, 1, Nu.n16(), pages), s1: Gw.SizeBound(v, 1, most), s2: Gw.SizeBound(v, 2, most), one: Li.Le(1n, pages)) ->
  Ready(src, ds, top, n, ms, qs, most, v, I.St{m, Regs(r, us), pages}, Ss.Call.fn(c), ws, S.Cpu{pc, fp, alt, sp, acc}):
  (_, (+at, (_, ((+e1, _), (+pl, (+e2, (_, (_, (mm, ((rr, _), (_, (((fl, _), _), (_, (+e3, (calm, _))))))))))))))) = h
  (+bank, ((+f1, +f2), wx)) = wb
  (b1, (b2, b3)) = rg
  ((sz, ft), (r4, (z0, _))) = bf
  (slice(src, ds, top, Lw.Nums.ps(n), Lw.Nums.ls(n), Marks(ms), qs, most, v, m, r, us, pages, sz, ft, r4, calm,
      words.link(Gc.Regs.words(r), n, ms, v, 0, 8n, (%en : St.Words(Gc.Regs.words(r), _, v, 0, 8n); rr)), (words.link(us, n, ms, v, 0, 16n, (%en : St.Words(us, _, v, 0, 16n); b1)), (b2, b3)), words.link(m, n, ms, v, 1, 0n, mm),
      (%Equal.sym(Bool, Lr.Marks.has_host(ms), True{}, host) : St.Counts(_, v, 1, Nu.n16(), pages); d), arrays.link(Nt.Mem.get(m, Nt.Flat.at()), n, ms, v, (%en : St.Arrays(Nt.Mem.get(m, Nt.Flat.at()), _, v); fl)), z0, s1, s2, one),
    (pe, (bank, (at, (words.link(ws, n, ms, v, 0, Fr.Fp(1n, top, bank), (%en : St.Words(ws, _, v, 0, Fr.Fp(1n, top, bank)); wx)), ((%en : Lr.Place.at(_, Ss.Call.fn(c), at); pl), cpu.of(pc, fp, alt, sp, acc, U32.inc(at), Gr.U(Fr.Fp(1n, top, bank)), Gr.U(Fr.Alt(1n, top, bank)), e2, f1, f2, e1, e3)))))))

# A program has a host
# --------------------

def Host(+ms: Lr.Marks()) -> Data:
  {Lr.Marks.has_host(ms) == True{} : Bool}

def host.words(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Lr.Marks(), +h: Host(r)) -> Host(Lw.Words.marks(ws, c, t, u, gs, r)):
  match ws:
    case Nil{}:
      h
    case Con{Cd.Word32.k{_}, Nil{}}:
      h
    case Con{Cd.Word32.label{_}, Nil{}}:
      h
    case Con{Cd.Word32.high{_, _}, Nil{}}:
      h
    case Con{Cd.Word32.fn{_}, Nil{}}:
      h
    case Con{Cd.Word32.k{_}, Con{Cd.Word32.k{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.k{_}, Con{Cd.Word32.label{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.k{_}, Con{Cd.Word32.high{_, _}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.k{_}, Con{Cd.Word32.fn{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.label{_}, Con{Cd.Word32.k{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.label{_}, Con{Cd.Word32.label{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.label{_}, Con{Cd.Word32.high{_, _}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.label{_}, Con{Cd.Word32.fn{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.high{_, _}, Con{Cd.Word32.k{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.high{_, _}, Con{Cd.Word32.label{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.high{_, _}, Con{Cd.Word32.high{_, _}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.high{_, _}, Con{Cd.Word32.fn{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.k{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.label{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.high{_, _}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)
    case Con{Cd.Word32.fn{_}, Con{Cd.Word32.fn{_}, +rest}}:
      host.words(rest, c, t, u, gs, r, h)

def host.body(ws: List<&2, Cd.Word32>, +c: Nt.Fn, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud(), +gs: List<&2, Nc.Rejoin>, +r: Lr.Marks(), +h: Host(r)) -> Host(Lw.Body.marks(ws, c, t, u, gs, r)):
  match ws:
    case Nil{}:
      h
    case Con{_, +rest}:
      host.words(rest, c, t, u, gs, r, h)

def host.bodies(bs: List<&2, Cd.Body>, +t: Bt.BitTree<Fk.Entry>, +u: Bg.Loud()) -> Host(Lw.Bodies.marks(bs, t, u)):
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{+f, _, _, +ws}, +rest}:
      host.body(ws, f, t, u, Fk.Frames.first(t, f), Lw.Bodies.marks(rest, t, u), host.bodies(rest, t, u))

def host.app(a: Lr.Marks(), +b: Lr.Marks(), h: Host(a), +k: Host(b)) -> Host(List.append(&2, Lr.Mark, a, b)):
  match a h:
    case Nil{} _:
      k
    case Con{Lr.Mark.at{_}, +rest} h0:
      host.app(rest, b, h0, k)
    case Con{Lr.Mark.lane{}, _} h0:
      K.ff(Host(List.append(&2, Lr.Mark, a, b)), h0)
    case Con{Lr.Mark{_, _, _, _}, +rest} h0:
      host.app(rest, b, h0, k)

def host.homes(hs: Bo.Homes()) -> Host(Bo.Homes.marks(hs)):
  match hs:
    case Nil{}:
      {==}
    case Con{Bo.Home{_, +bs, +t, +u}, +rest}:
      host.app(Lw.Bodies.marks(bs, t, u), Bo.Homes.marks(rest), host.bodies(bs, t, u), host.homes(rest))

# LEMMA
def host.program(+y: Rt.Layout, +st: S.Blocks(), +ps: List<&2, Fs.Part>) -> Host(Pr.Marks(y, st, ps)):
  host.homes(Pr.Homes(ps, y, st))

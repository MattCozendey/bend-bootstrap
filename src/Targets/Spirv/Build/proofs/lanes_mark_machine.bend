import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/session.bend as Sn
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../group.bend as Bg
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_whole.bend as Wh
import ./lanes_mark_quit.bend as Qt
import ./lanes_mark_body.bend as Bo
import ../../Link/proofs/valid.bend as Va
import ../../Link/proofs/exp.bend as Ex
import ./lanes_now.bend as N
import ./lanes_bulk_scan.bend as Bsc
import ../../Link/proofs/tests.bend as Ts
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as Ps

# The machine at a mark
# =====================
#
# LEMMA goes: from behind the mark on, the plain code of a marked call makes one round, and the machine is at the mark again, or before the return (Ran of ./lanes_mark_body.bend).

# The words of the memory are words that Native keeps
# ---------------------------------------------------

def is.fit(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Is(n, w, lo, hi)) -> {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  match w h:
    case Nt.Wd.ptr{+t1, +d1, +a1, +u1} h0:
      Ts.whole.fit(n, Nt.Wd.ptr{t1, d1, a1, u1}, lo, hi, h0)
    case Nt.Wd.ctor{+k1} h0:
      Ts.whole.fit(n, Nt.Wd.ctor{k1}, lo, hi, h0)
    case Nt.Wd.odd{+k1} h0:
      Ts.whole.fit(n, Nt.Wd.odd{k1}, lo, hi, h0)
    case Nt.Wd.lab{+k1} h0:
      Ts.whole.fit(n, Nt.Wd.lab{k1}, lo, hi, h0)
    case Nt.Wd.rfl{} h0:
      Ts.whole.fit(n, Nt.Wd.rfl{}, lo, hi, h0)
    case Nt.Wd.opq{} h0:
      Ts.whole.fit(n, Nt.Wd.opq{}, lo, hi, h0)
    case Nt.Wd.nil{} h0:
      Ts.whole.fit(n, Nt.Wd.nil{}, lo, hi, h0)
    case Nt.Wd.nat{+n1} h0:
      Ts.whole.fit(n, Nt.Wd.nat{n1}, lo, hi, h0)
    case Nt.Wd.word{+n1, +w1} h0:
      Ts.whole.fit(n, Nt.Wd.word{n1, w1}, lo, hi, h0)
    case Nt.Wd.u32{+w1} h0:
      Ts.whole.fit(n, Nt.Wd.u32{w1}, lo, hi, h0)
    case Nt.Wd.fun{+f1} h0:
      Ts.whole.fit(n, Nt.Wd.fun{f1}, lo, hi, h0)
    case Nt.Wd.exp{+f1} h0:
      Ts.whole.fit(n, Nt.Wd.exp{f1}, lo, hi, h0)
    case Nt.Wd.none{} h0:
      Ts.whole.fit(n, Nt.Wd.none{}, lo, hi, h0)
    case Nt.Wd.hdr{+n1, +f1} _:
      {==}
    case Nt.Wd.fwd{+a1} h0:
      Ts.whole.fit(n, Nt.Wd.fwd{a1}, lo, hi, h0)
    case Nt.Wd.adr{+a1} h0:
      Ts.whole.fit(n, Nt.Wd.adr{a1}, lo, hi, h0)
    case Nt.Wd.num{+n1} h0:
      Ts.whole.fit(n, Nt.Wd.num{n1}, lo, hi, h0)
    case Nt.Wd.arr{+a1, +s1, +k1, +u1} h0:
      Ts.whole.fit(n, Nt.Wd.arr{a1, s1, k1, u1}, lo, hi, h0)
    case Nt.Wd.flat{+ws1, +pages1} _:
      {==}
    case Nt.Wd.slot{+a1, +n1} h0:
      Ts.whole.fit(n, Nt.Wd.slot{a1, n1}, lo, hi, h0)
    case Nt.Wd.raw{+bs1} _:
      {==}

def fits.at(+n: Re.Nums, ws: Ss.Ws(), i: Nat, +m: Mm.Buffers, +b: U32, +j: Nat, h: Ls.Words(ws, n, m, b, j)) -> {Nt.Wd.fit(Nt.Mem.get(ws, i)) == Some{Nt.Mem.get(ws, i)} : Maybe<&2, Nt.Wd>}:
  match ws i h:
    case Nil{} _ _:
      {==}
    case Con{+w, +rest} 0n Tuple{Tuple{+lo, Tuple{+hi, Tuple{x, _}}}, _}:
      is.fit(n, w, lo, hi, x)
    case Con{+w, +rest} 1n+(+p) Tuple{_, r}:
      fits.at(n, rest, p, m, b, 1n+j, r)

def words.of(+n: Re.Nums, +top: Nat, +two: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, h: Ic.StateInv(n, top, two, m, gs, pg, max, us, cs, bank, v, most)) -> Ls.Words(m, n, v, 1, 0n):
  ((_, (_, ((_, (ws, _)), _))), _) = h
  ws

def fits(+n: Re.Nums, +top: Nat, +two: U32, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, +t: Nat, +h: Ic.StateInv(n, top, two, m, gs, pg, max, us, cs, bank, v, most)) -> @+i: Nat -> Mr.Fits(m, i, t):
  +i => _ =>
    fits.at(n, m, i, v, 1, 0n, words.of(n, top, two, m, gs, pg, max, us, cs, bank, v, most, h))

# One round of Native
# -------------------

def deep(+k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Scan.left(k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> Li.Le(Nat.add(k, 1n+Lf.Hi(gs)), Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg))):
  (+x, (+p, (+pe, (_, ((_, (+hx, +xt)), ((+km, +te), w)))))) = h
  +end = Lf.Words(pg)
  +ht = {K.le.trans(Lf.Hi(gs), x, end, hx, K.le.trans(x, Lf.Tp(gs), end, xt, K.le.trans(Lf.Tp(gs), Bm.Pass.top(p), end, Mr.up(k, Ps.Pass{m, Lf.Tp(gs), x, False{}}, Lf.Lo(gs), Lf.Hi(gs), end, p, w), te))) : Li.Le(Lf.Hi(gs), end)}
  Li.le([k, Lf.Hi(gs), end, Bm.Many(end)], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, (km, (ht, Unit{})), {==})

def rounds(b: Bool, +nr: Ck.Rule, +n: Re.Nums, +top: Nat, +two: U32, +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +k: Nat, +e: Bm.Entry, +fs: List<&2, Nt.Fun>, +rn: Iq.Runs(fs), +cap: Ft.Cap(Gc.Pages.most(), Lf.Words(pg)),
  +hsi: Ic.StateInv(n, top, two, m, gs, pg, Md.Max(most), us, cs, bank, v, most), h: Lf.Left(Nt.Fn.rt{Wa.Num(b)}, k, us, Mr.St(m, gs, pg, Md.Max(most), Nil{}), e), +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(most)), +oks: List<&2, Bool>) ->
  Mr.Round(nr, Wa.Num(b), k, pg, Md.Max(most), oks, e, 2n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Hoc.run(nr, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(most), oks), fs)):
  match b h:
    case True{} +h0:
      Mr.scan(nr, k, us, m, gs, pg, Md.Max(most), oks, fs, e, Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), rn, cap, deep(k, us, m, gs, pg, Md.Max(most), e, h0), h0, my)
    case False{} h0:
      Mr.slide(nr, k, us, m, gs, pg, Md.Max(most), oks, fs, e, Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), rn, cap, h0, my, fits(n, top, two, m, gs, pg, Md.Max(most), us, cs, bank, v, most, Lf.Tp(gs), hsi))

# The code behind the mark
# ------------------------

def Len(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      2n

def len.to(-us: Ss.Ws(), +ws: Ss.Ws(), +l: Nat, e: {us == ws : Ss.Ws()}, +el: {l == Nv.Wds.length(ws) : Nat}) -> {l == Nv.Wds.length(us) : Nat}:
  %Equal.sym(Ss.Ws(), us, ws, e) : {l == Nv.Wds.length(_) : Nat}
  el

def len.is(b: Bool, +k: Nat, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +e: Bm.Entry, h: Lf.Left(Nt.Fn.rt{Wa.Num(b)}, k, us, Mr.St(m, gs, pg, max, Nil{}), e)) -> {Len(b) == Nv.Wds.length(us) : Nat}:
  match b h:
    case True{} Tuple{+x, Tuple{_, Tuple{_, Tuple{Tuple{eu, _}, _}}}}:
      len.to(us, [Nt.Wd.adr{x}], 1n, eu, {==})
    case False{} Tuple{+i, Tuple{+j, Tuple{_, Tuple{Tuple{eu, _}, _}}}}:
      len.to(us, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], 2n, eu, {==})

# the code of the body, with t words
def Code(+ev: I.Env, +c: Nt.Ins, +t: Nat, +m: Mm.Buffers, +pc: U32, +kc: U32, +d: Nat) -> Data:
  +out = Cd.Ins.code(c, t, Cd.Out{0, t, Nil{}})
  K.P2({Va.Ins.is_valid(Re.Nums.has_host(I.Env.n(ev)), c, t, I.Env.fs(ev), I.Env.ds(ev), d) == True{} : Bool},
    K.P2(Li.Le(t, I.Env.top(ev)), K.P2(I.BTop(ev, out), K.P2(I.Iwo(ev, out), I.Blk(ev, out, m, pc, kc)))))

def code.same(+ev: I.Env, +c: Nt.Ins, +t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +d: Nat, +s3: Bl.Same3(m, m2), h: Code(ev, c, t, m, pc, kc, d)) -> Code(ev, c, t, m2, pc, kc, d):
  (a, (b, (c1, (+i, +k)))) = h
  (a, (b, (c1, (i, Bl.block.same3(Ex.Out.xs(Cd.Ins.code(c, t, Cd.Out{0, t, Nil{}})), I.Env.n(ev), m, m2, pc, kc, s3, k)))))

def code.words(+ev: I.Env, +c: Nt.Ins, +t: Nat, +us: Ss.Ws(), +m: Mm.Buffers, +pc: U32, +kc: U32, +d: Nat, +e: {t == Nv.Wds.length(us) : Nat}, +h: Code(ev, c, t, m, pc, kc, d)) -> I.CodeOk(ev, c, Cd.Out{0, Nv.Wds.length(us), Nil{}}, us, m, pc, kc, d):
  (%e : Code(ev, c, _, m, pc, kc, d); h)

# What stays the same for the whole call
# --------------------------------------

def Depth(+ev: I.Env, +b: Bool) -> Nat:
  Nt.Fn.depth(Nt.Fn.rt{Wa.Num(b)}, I.Env.ds(ev))

# of the program, and of the frames
def Told(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cs: List<&2, Fr.Saved>, +m0: Mm.Buffers) -> Data:
  K.P2(K.P2({Md.Has.host(I.Env.most(ev)) == Re.Nums.has_host(I.Env.n(ev)) : Bool}, I.Env.pe(ev, m0)), K.P2(K.P2(Li.Le(Nat.add(Depth(ev, b), 1n+List.length(&2, Fr.Saved, cs)), 15n), Li.Le(1n, List.length(&2, Fr.Saved, cs))), Iq.Ask(nr, I.Env.fs(ev))))

def Fixed(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers) -> Data:
  K.P2(Told(nr, b, ev, cs, m0),
    K.P2(K.P2(Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), Re.Place.at(I.Env.n(ev), Nt.Fn.rt{Wa.Num(b)}, at)),
      K.P2(Sigma<&2, &2, Nat, i => K.P2(K.P2(Li.Le(i, 3n), {Bg.Bulk.number(Nt.Fn.rt{Wa.Num(b)}) == U32.from_nat(i) : U32}), Ly.Skip(i, 4, m0, U32.add(at, 1)))>, Code(ev, Qt.Body(b), Len(b), m0, U32.add(U32.add(at, 1), 4), kc, Depth(ev, b)))))

def clean(b: Bool) -> {Hq.Clean(Qt.Body(b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# One round of the machine
# ------------------------

def goes.at(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +pc: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +bank: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(),
  fa: Told(nr, b, ev, cs, m0), +co: Code(ev, Qt.Body(b), Len(b), m0, pc, kc, Depth(ev, b)), +s3: Bl.Same3(m0, v), +no: N.Scan.none(v, Nat.double(I.Env.top(ev))), +ho: Bsc.Held(I.Env.top(ev), v), +hsi: H.SI(ev, H.Cal{x, cs}, bank, us, I.St{m, gs, pg}, v), +el: {Len(b) == Nv.Wds.length(us) : Nat},
  rd: @+oks: List<&2, Bool> -> Mr.Round(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Hoc.run(nr, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev))),
  at4: H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{c, v, gg}, pc)) ->
  Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Iq.InsBound(0n, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), I.Env.fs(ev)), I.Mch{c, v, gg}):
  ((+hm, +pe), ((+hd, +hl), (+am, +rn))) = fa
  +hr = Sp.inv.room(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank, v, Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, v, I.Env.most(ev), hsi))
  Bo.ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Iq.InsBound(0n, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), I.Env.fs(ev)), Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), us, m, gs, I.Mch{c, v, gg}, rd, Hq.low.deep(H.Cal{x, cs}, Depth(ev, b), hl, hd),
    Hq.exec.none(nr, 0n, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), Cd.Out{0, Nv.Wds.length(us), Nil{}}, ev, H.Cal{x, cs}, bank, us, I.St{m, gs, pg}, I.Mch{c, v, gg}, pc, kc, Depth(ev, b),
      Iq.kins.has(I.Env.fs(ev), rn), ((hm, (Sn.prog_env.same3(I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), I.Env.ms(ev), m0, v, s3, pe), hd)), (Wh.done(I.Env.top(ev), v, hr, ho, no), (am, rn))),
      code.words(ev, Qt.Body(b), Len(b), us, v, pc, kc, Depth(ev, b), el, code.same(ev, Qt.Body(b), Len(b), m0, v, pc, kc, Depth(ev, b), s3, co)),
      hsi, at4, clean(b)))

# LEMMA
def goes(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +bank: Bool, +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(),
  fx: Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +s3: Bl.Same3(m0, v), +no: N.Scan.none(v, Nat.double(I.Env.top(ev))), +ho: Bsc.Held(I.Env.top(ev), v), +hsi: H.SI(ev, H.Cal{x, cs}, bank, us, I.St{m, gs, pg}, v), +el: {Len(b) == Nv.Wds.length(us) : Nat},
  rd: @+oks: List<&2, Bool> -> Mr.Round(nr, Wa.Num(b), k, pg, Md.Max(I.Env.most(ev)), oks, e, 2n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Hoc.run(nr, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), oks), I.Env.fs(ev))),
  at4: H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{c, v, gg}, U32.add(U32.add(at, 1), 4))) ->
  Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Iq.InsBound(0n, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), I.Env.fs(ev)), I.Mch{c, v, gg}):
  (+fa, (_, (_, +co))) = fx
  goes.at(nr, b, ev, x, cs, pg, U32.add(U32.add(at, 1), 4), kc, m0, e, k, v, gg, c, bank, us, m, gs, fa, co, s3, no, ho, hsi, el, rd, at4)

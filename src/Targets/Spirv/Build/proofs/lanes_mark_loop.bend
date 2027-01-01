import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hoc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/rule_mark.bend as Rm
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/layout.bend as Ly
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_keep.bend as Kq
import ../../Link/proofs/ruled_front.bend as Fq
import ../group.bend as Bg
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_whole.bend as Wh
import ./lanes_mark_quit.bend as Qt
import ./lanes_mark_body.bend as Bo
import ../../Machine/proofs/tail.bend as T0
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_bulk_fn.bend as Bf
import ./lanes_mark_machine.bend as Ma0
import ./lanes_mark_held.bend as He
import ./lanes_mark_host.bend as Ho0
import ./lanes_mark_turn.bend as Tu
import ./lanes_mark_chosen.bend as Cho
import ./lanes_mark_step.bend as Ms
import ./lanes_mark_wake.bend as Wk
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ruled_exp.bend as Exq
import ../../Link/proofs/ruled_lead.bend as Ldq
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/u32.bend as Us
import ../../Machine/proofs/host/low.bend as Lo

# A marked call on the machine, from its first word to its return
# ===============================================================
#
# At the mark the machine makes turns with the cells, or turns of the plain code, as the host chooses. Each comes nearer to the end: k rounds are left, and z words of this round. LEMMA loop.

# the most steps of one round of the plain code
def Bound(+b: Bool, +pg: Nat, +fs: List<&2, Nt.Fun>) -> Nat:
  Iq.InsBound(0n, 3n+Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), Qt.Body(b), fs)

# T: no round has as many words left
def Cost(+T: Nat, +B: Nat, +k: Nat, +z: Nat) -> Nat:
  Nat.add(Nat.mul(k, Nat.add(Nat.double(T), 2n+B)), Nat.add(Nat.double(z), 2n+B))

# the machine is at the mark
def Here(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +z: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Bool, bank => K.P2(K.P2(Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v), Bl.Same3(m0, v)), K.P2(K.P2(Bsc.Held(I.Env.top(ev), v), Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev))))), H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{c, v, gg}, U32.add(at, 1))))>

# the machine is before the return, after j steps
def Fin(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +n: Nat, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Mm.Buffers, v2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gg2 => K.P2(K.P2(Li.Le(j, n), Gw.GrantsKept(gg, gg2)), K.P2(K.P2(Bl.Same3(m0, v2), Kq.Done(v2)), Bo.End(nr, b, ev, H.Cal{x, cs}, 0n, pg, e, v2, gg2, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)))))>>>

# or it is at the mark again, with less to do. i: the steps before
def Go(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +i: Nat, +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Nat, z2 => Sigma<&2, &2, Mm.Buffers, v2 => Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gg2 =>
    K.P2(K.P2(K.P2(Li.Le(1n, j), Li.Le(Nat.add(i, Nat.add(j, Cost(T, Bound(b, pg, I.Env.fs(ev)), k2, z2))), Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z))), Gw.GrantsKept(gg, gg2)), Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k2, z2, v2, gg2, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev))))>>>>>

def Next(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +i: Nat, +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Either<&2, &2, Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Nat.sub(2n+Bound(b, pg, I.Env.fs(ev)), i), gg, c), Go(nr, b, ev, x, cs, pg, at, kc, m0, e, T, i, k, z, gg, c)>

# Numbers
# -------

def small(+T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +z: Nat, +f: {Nm.fits(Nms.n29(), z) == True{} : Bool}) -> Li.Le(1n+z, T):
  %Equal.sym(Nat, T, U32.to_nat(1073741824), ht) : Li.Le(1n+z, _)
  K.lt.le(z, U32.to_nat(1073741824), (%Us.to.from(z, Nm.fits.more(Nms.n29(), 3n, z, f)) : {Nat.is_lt(_, U32.to_nat(1073741824)) == True{} : Bool}; Q.lt.nat(U32.from_nat(z), 1073741824, (%Equal.sym(U32, U32.from_nat(z), Gr.U(z), Nm.u32.from(z)) : {U32.is_lt(_, 1073741824) == True{} : Bool}; Fr.lt.pow30(z, Nm.fits.more(Nms.n29(), 1n, z, f))))))

# a round of the plain code with j steps, one before them, and one step more
def cost.round(+T: Nat, +B: Nat, +k: Nat, +z: Nat, +k2: Nat, +z2: Nat, +j: Nat, +lk: Li.Le(1n+k2, k), +lz: Li.Le(1n+z2, T), +lj: Li.Le(j, B)) -> Li.Le(Nat.add(1n, Nat.add(1n+j, Cost(T, B, k2, z2))), Cost(T, B, k, z)):
  +M = Nat.add(Nat.double(T), 2n+B)
  Li.le([Nat.mul(k2, M), Nat.mul(k, M), T, B, z, z2, j], [Li.Two{Li.E.a{Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.a{Li.E.k{2n}, Li.E.v{3n}}}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{5n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{5n}}, Li.E.v{2n}}, Li.Two{Li.E.v{6n}, Li.E.v{3n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{6n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{5n}}, Li.E.a{Li.E.k{2n}, Li.E.v{3n}}}}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.d{Li.E.v{4n}}, Li.E.a{Li.E.k{2n}, Li.E.v{3n}}}},
    (Fr.mul.le.l(1n+k2, k, M, lk), (lz, (lz, (lj, Unit{})))), {==})

# a turn with the cells
def cost.turn(+T: Nat, +B: Nat, +k: Nat, +z: Nat, +k2: Nat, +z2: Nat, +lz: Li.Le(1n+z2, T), h: Bf.Less(k, z, k2, z2)) -> Li.Le(Nat.add(1n, Nat.add(1n, Cost(T, B, k2, z2))), Cost(T, B, k, z)):
  match h:
    case Inl{+lk}:
      cost.round(T, B, k, z, k2, z2, 0n, lk, lz, K.le.add(0n, B))
    case Inr{Tuple{+lk, +ly}}:
      +M = Nat.add(Nat.double(T), 2n+B)
      Li.le([Nat.mul(k2, M), Nat.mul(k, M), B, z, z2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{4n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{4n}}, Li.E.v{3n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{4n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.d{Li.E.v{3n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}},
        (Fr.mul.le.l(k2, k, M, lk), (ly, (ly, Unit{}))), {==})

def grants.then(b: Bool, c: Bool, +d: Bool, h: Bool.pick(Data, b, {c == True{} : Bool}, Unit), g: Bool.pick(Data, c, {d == True{} : Bool}, Unit)) -> Bool.pick(Data, b, {d == True{} : Bool}, Unit):
  match b c h g:
    case True{} True{} _ g0:
      g0
    case True{} False{} h0 _:
      K.ff({d == True{} : Bool}, h0)
    case False{} _ _ _:
      Unit{}

def kept.then(+g1: List<&2, Maybe<&2, Nat>>, +g2: List<&2, Maybe<&2, Nat>>, +g3: List<&2, Maybe<&2, Nat>>, h: Gw.GrantsKept(g1, g2), g: Gw.GrantsKept(g2, g3)) -> Gw.GrantsKept(g1, g3):
  grants.then(Sv.Spirv.grants(g1), Sv.Spirv.grants(g2), Sv.Spirv.grants(g3), h, g)

# What is known at each place
# ---------------------------

def marked(+m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +i: Nat, +k: U32, +e: {k == U32.from_nat(i) : U32}, +s: Bl.Same3(m, v), h: Ly.Skip(i, 4, m, pc)) -> Mt.Marked(v, pc, k):
  (+a, (+b, (+c, +d))) = h
  %Equal.sym(U32, k, U32.from_nat(i), e) : Mt.Marked(v, pc, _)
  ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, pc), Me.Read(m, 3, pc), Some{189}, Bl.same3.read(m, v, pc, s), a), Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 1)), Me.Read(m, 3, U32.add(pc, 1)), Some{U32.from_nat(i)}, Bl.same3.read(m, v, U32.add(pc, 1), s), b)),
    (Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 2)), Me.Read(m, 3, U32.add(pc, 2)), Some{0}, Bl.same3.read(m, v, U32.add(pc, 2), s), c), Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 3)), Me.Read(m, 3, U32.add(pc, 3)), Some{4}, Bl.same3.read(m, v, U32.add(pc, 3), s), d)))

def mark.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +v: Mm.Buffers, +s: Bl.Same3(m0, v), fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Mt.Marked(v, U32.add(at, 1), Bg.Bulk.number(Wa.Fun(b))):
  (_, (_, (sk, _))) = fx
  (+i, ((_, +ei), +hs)) = sk
  marked(m0, v, U32.add(at, 1), i, Bg.Bulk.number(Wa.Fun(b)), ei, s, hs)

def skip.of(+m: Mm.Buffers, +v: Mm.Buffers, +pc: U32, +i: Nat, +s: Bl.Same3(m, v), h: Ly.Skip(i, 4, m, pc)) -> Ly.Skip(i, 4, v, pc):
  (+a, (+b, (+c, +d))) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, pc), Me.Read(m, 3, pc), Some{189}, Bl.same3.read(m, v, pc, s), a), (Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 1)), Me.Read(m, 3, U32.add(pc, 1)), Some{U32.from_nat(i)}, Bl.same3.read(m, v, U32.add(pc, 1), s), b),
    (Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 2)), Me.Read(m, 3, U32.add(pc, 2)), Some{0}, Bl.same3.read(m, v, U32.add(pc, 2), s), c), Equal.trans(Maybe<&2, U32>, Me.Read(v, 3, U32.add(pc, 3)), Me.Read(m, 3, U32.add(pc, 3)), Some{4}, Bl.same3.read(m, v, U32.add(pc, 3), s), d))))

def top.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Li.Le(4n, I.Env.top(ev)):
  (((_, pe), _), _) = fx
  I.prog_env.top4(ev, m0, pe)

def deep.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Li.Le(1n+Fr.Depth(Con{x, cs}), Nms.n16()):
  ((_, ((+hd, _), _)), _) = fx
  Li.le([Ma0.Depth(ev, b), List.length(&2, Fr.Saved, cs)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{15n}}], Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.k{16n}, (hd, Unit{}), {==})

def calm.zero(+m: Mm.Buffers, +two: U32, h: Aw.Calm(m, two)) -> S.Control.is(m, 0, 0):
  (_, (z, _)) = h
  z

def calm.room(+top: Nat, +m: Mm.Buffers, ho: Bsc.Held(top, m), h: Aw.Calm(m, U32.from_nat(Nat.double(top)))) -> Fr.Room(m, top):
  (+z, (+e, (+f, +l))) = ho
  (_, (_, (_, r4))) = h
  ((z, (e, (f, K.le.trans(Nat.double(Fr.Frame.end(top)), Sl.Slice.links(Nat.double(top)), z, (%Cho.links(top) : Li.Le(Nat.double(Fr.Frame.end(top)), _); K.le.refl(Nat.double(Fr.Frame.end(top)))), K.le.trans(Sl.Slice.links(Nat.double(top)), Nat.add(Sl.Slice.links(Nat.double(top)), 100n), z, K.le.add(Sl.Slice.links(Nat.double(top)), 100n), l))))), r4)

def held.same(+top: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(u, 0) == W.Size(m, 0) : Maybe<&2, U32>}, h: Bsc.Held(top, m)) -> Bsc.Held(top, u):
  (+z, (+ez, r)) = h
  (z, (Equal.trans(Maybe<&2, U32>, W.Size(u, 0), W.Size(m, 0), Some{Gr.U(z)}, e, ez), r))

def calm.stays(+nr: Ck.Rule, +m: Mm.Buffers, +u: Mm.Buffers, +two: U32, h: Tu.Stays(nr, m, u), g: Aw.Calm(m, two)) -> Aw.Calm(u, two):
  (_, ((a, (b, _)), (+c, e))) = h
  ((+n, (+en, +ln)), (z, (o, r))) = g
  ((n, (Equal.trans(Maybe<&2, U32>, W.Size(u, 0), W.Size(m, 0), Some{n}, e, en), ln)), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(m, 0, 0), Some{0}, a, z), (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 1), Me.Read(m, 0, 1), Some{0}, b, o), Equal.trans(Maybe<&2, U32>, Me.Read(u, 3, 4), Me.Read(m, 3, 4), Some{two}, Bl.same3.read(m, u, 4, c), r))))

def up.at(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, ts: List<&2, Sv.Spirv.Round>, +gg: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gg, xs, qs})) -> Aw.At(c, m, pc, fp, alt, sp, two, acc, gg, xs, qs):
  (+l, +k) = h
  (True{}, (left, (b, (ts, (l, k)))))

# Behind a round of the plain code
# --------------------------------

def none.of(+n: Re.Nums, +top: Nat, +m: Ss.Ws(), +gs: Ss.Ws(), +pg: Nat, +max: Nat, +us: Ss.Ws(), +cs: List<&2, Fr.Saved>, +bank: Bool, +v: Mm.Buffers, +most: U32, +dn: Kq.Done(v), +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), Nt.State{m, gs, pg, max, Nil{}}, us, cs, bank, v)) -> N.Scan.none(v, Nat.double(top)):
  +two = U32.from_nat(Nat.double(top))
  +hr = Sp.inv.room(n, top, two, Nt.State{m, gs, pg, max, Nil{}}, us, cs, bank, v, hi)
  +r4 = Sp.inv.r4(n, top, two, Nt.State{m, gs, pg, max, Nil{}}, us, cs, bank, v, hi)
  Wh.none(v, Nat.double(top), (%He.num(top, v, hr) : {Mk.Whole(v, _) == True{} : Bool}; Ldq.done.of(two, v, top, r4, hr, dn)))

def at.back(+a: U32, +at: U32, +e: {a == at : U32}, -c: Md.Cfg, +v: Mm.Buffers, +fp: U32, +alt: U32, +sp: U32, +two: U32, +gg: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), h: Aw.At(c, v, U32.add(a, 1), fp, alt, sp, two, 4294967295, gg, xs, qs)) -> Aw.At(c, v, U32.add(at, 1), fp, alt, sp, two, 4294967295, gg, xs, qs):
  %e : Aw.At(c, v, U32.add(_, 1), fp, alt, sp, two, 4294967295, gg, xs, qs)
  h

def start.at(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k2: Nat, +z2: Nat, +v2: Mm.Buffers, +gg2: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg, +bank2: Bool, +s2: Bl.Same3(m0, v2), +ho: Bsc.Held(I.Env.top(ev), v2), +ca: Aw.Calm(v2, U32.from_nat(Nat.double(I.Env.top(ev)))), w: Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank2, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k2, z2, v2), ah: H.AtF(ev, H.Cal{x, cs}, bank2, I.Mch{c, v2, gg2}, U32.add(at, 1))) -> Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k2, z2, v2, gg2, c):
  (bank2, ((w, s2), ((ho, ca), ah)))

def went(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +k: Nat, +z: Nat, +k2: Nat, +lk: Li.Le(1n+k2, k), +j: Nat, +lj: Li.Le(j, Bound(b, pg, I.Env.fs(ev))), +gg: List<&2, Maybe<&2, Nat>>, +gg2: List<&2, Maybe<&2, Nat>>, +kg: Gw.GrantsKept(gg, gg2), +v2: Mm.Buffers, +c: Md.Cfg, +bank2: Bool, +s2: Bl.Same3(m0, v2), +ho: Bsc.Held(I.Env.top(ev), v2), +ca: Aw.Calm(v2, U32.from_nat(Nat.double(I.Env.top(ev)))),
  ah: H.AtF(ev, H.Cal{x, cs}, bank2, I.Mch{Qr.Steps(Iq.Host(nr), 1n+j, c, I.Env.most(ev)), v2, gg2}, U32.add(at, 1)), h: Hp.Ex(Nat, z2 => Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank2, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k2, z2, v2))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  (+z2, +w) = h
  Inr{(1n+j, (k2, (z2, (v2, (gg2, (((K.le.add(1n, j), cost.round(T, Bound(b, pg, I.Env.fs(ev)), k, z, k2, z2, j, lk, small(T, ht, z2, Tu.small(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank2, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k2, z2, v2, w)), lj)), kg), start.at(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k2, z2, v2, gg2, Qr.Steps(Iq.Host(nr), 1n+j, c, I.Env.most(ev)), bank2, s2, ho, ca, w, ah)))))))}

def again(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +k: Nat, +z: Nat, +k2: Nat, +lk: Li.Le(1n+k2, k), +j: Nat, +lj: Li.Le(j, Bound(b, pg, I.Env.fs(ev))), +gg: List<&2, Maybe<&2, Nat>>, +gg2: List<&2, Maybe<&2, Nat>>, +kg: Gw.GrantsKept(gg, gg2), +v2: Mm.Buffers, +c: Md.Cfg, +s2: Bl.Same3(m0, v2), +dn: Kq.Done(v2), +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +lf: Lf.Left(Wa.Fun(b), k2, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))),
  +t4: Li.Le(4n, I.Env.top(ev)), +dp: Li.Le(1n+Fr.Depth(Con{x, cs}), Nms.n16()), +mk: Mt.Marked(v2, U32.add(at, 1), Bg.Bulk.number(Wa.Fun(b))), +pl: Re.Place.at(I.Env.n(ev), Wa.Fun(b), at),
  h: H.Comes(Wa.Fun(b), us, ev, H.Cal{x, cs}, I.St{m, gs, pg}, v2, gg2, Qr.Steps(Iq.Host(nr), 1n+j, c, I.Env.most(ev)))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  (+bank2, (+a2, (+pl2, (+si, +ah)))) = h
  +hi = Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank2, v2, I.Env.most(ev), si)
  +hr = Sp.inv.room(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank2, v2, hi)
  +ca = Sp.inv.calm(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank2, v2, hi)
  +ho = He.held(I.Env.top(ev), v2, hr, dn)
  +no = none.of(I.Env.n(ev), I.Env.top(ev), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank2, v2, I.Env.most(ev), dn, hi)
  went(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, k, z, k2, lk, j, lj, gg, gg2, kg, v2, c, bank2, s2, ho, ca,
    at.back(a2, at, I.place.at.unique(I.Env.n(ev), Wa.Fun(b), a2, at, pl2, pl), Qr.Steps(Iq.Host(nr), 1n+j, c, I.Env.most(ev)), v2, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank2)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank2)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), gg2, I.Env.xs(ev), I.Env.qs(ev), ah),
    Wa.start(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank2, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, v2, k2, K.le.trans(1n, 4n, I.Env.top(ev), {==}, t4), dp, ho, no, calm.zero(v2, U32.from_nat(Nat.double(I.Env.top(ev))), ca), mk, (us, (m, (gs, (si, (lf, my)))))))

def place.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Re.Place.at(I.Env.n(ev), Wa.Fun(b), at):
  (_, ((_, pl), _)) = fx
  pl

# LEMMA
def after(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +s: Bl.Same3(m0, v), +dn: Kq.Done(v), +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), h: Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Bound(b, pg, I.Env.fs(ev)), I.Mch{Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), v, gg})) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  match h:
    case Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{+lj, Tuple{+kg, Tuple{+s3, Inl{Tuple{+us, Tuple{+m, Tuple{+gs, Tuple{+k2, Tuple{Tuple{+lk, Tuple{+lf, +my}}, +cm}}}}}}}}}}}}:
      +s2 = I.same3.trans(m0, v, v2, Kq.code(v, v2, s3), s)
      again(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, k, z, k2, lk, j, lj, gg, gg2, kg, v2, c, s2, Kq.done(v, v2, s3, dn), us, m, gs, lf, my, top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), mark.of(nr, b, ev, x, cs, pg, at, kc, m0, v2, s2, fx), place.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), cm)
    case Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{+lj, Tuple{+kg, Tuple{+s3, Inr{+en}}}}}}}:
      Inl{(1n+j, (v2, (gg2, ((lj, kg), ((I.same3.trans(m0, v, v2, Kq.code(v, v2, s3), s), Kq.done(v, v2, s3, dn)), en)))))}

# A turn with the cells
# ---------------------

def kept.same(+gg: List<&2, Maybe<&2, Nat>>) -> Gw.GrantsKept(gg, gg):
  Gw.grants.kept.same(gg)

def same.of(+nr: Ck.Rule, +v: Mm.Buffers, +u: Mm.Buffers, h: Tu.Stays(nr, v, u)) -> Bl.Same3(v, u):
  (_, (_, (c, _))) = h
  c

def size.of(+nr: Ck.Rule, +v: Mm.Buffers, +u: Mm.Buffers, h: Tu.Stays(nr, v, u)) -> {W.Size(u, 0) == W.Size(v, 0) : Maybe<&2, U32>}:
  (_, (_, (_, c))) = h
  c

def calm.four(+m: Mm.Buffers, +two: U32, h: Aw.Calm(m, two)) -> F.At(m, 3, 4, two):
  (_, (_, (_, r))) = h
  r

def runs.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Iq.Runs(I.Env.fs(ev)):
  ((_, (_, (_, r))), _) = fx
  r

def cap.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)) -> Ft.Cap(Gc.Pages.most(), Lf.Words(pg)):
  (_, ((c, _), _)) = fx
  c

def us.len(b: Bool, +x: Nat, +j: Nat) -> {Ma0.Len(b) == Nv.Wds.length(Qt.Us(b, x, j)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the code ends at once in this state
def halts(+nr: Ck.Rule, +b: Bool, +k: Nat, +pg: Nat, +max: Nat, +fs: List<&2, Nt.Fun>, +e: Bm.Entry, +r: Nat, +x: Nat, +j: Nat, +m: Ss.Ws(), +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +t: Nat, +ur: Ss.Ws(), +pe: Nat, +le: Li.Le(t, x),
  +ee: {e == Bm.Entry{Qt.Us(b, x, j), Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pe, max, Nil{})} : Bm.Entry}, +oks: List<&2, Bool>) -> Mr.Round(nr, Wa.Num(b), k, pg, max, oks, e, 2n+r, Hoc.run(nr, 3n+r, Qt.Body(b), Qt.Us(b, x, j), Mr.St(m, Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), pg, max, oks), fs)):
  Inr{(Qt.Us(b, x, j), (m, (Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur), (pe, (Qt.halt(b, nr, 3n+r, x, j, m, hp, lim, from, to, t, ur, pg, max, oks, fs, le), ee)))))}

def ended(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +u: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +s: Bl.Same3(m0, u), +ho: Bsc.Held(I.Env.top(ev), u), +no: N.Scan.none(u, Nat.double(I.Env.top(ev))), +ah: H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), u, gg}, U32.add(U32.add(at, 1), 4)),
  q: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), en: Tu.End(I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), pg, Md.Max(I.Env.most(ev)), e, u)) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  match q:
    case Tuple{Qt.Last{+y, +j, +m, +hp, +lim, +from, +to, +t, +ur, +pe}, Tuple{+ee, +le}}:
      +gs = Mr.Gs(hp, lim, from, to, Nt.Wd.adr{t}, ur)
      +us = Qt.Us(b, y, j)
      +si = {(%ee : Tu.End(I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), pg, Md.Max(I.Env.most(ev)), _, u); en) : H.SI(ev, H.Cal{x, cs}, bank, us, I.St{m, gs, pg}, u)}
      +hr = Sp.inv.room(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank, u, Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, u, I.Env.most(ev), si))
      after(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, k, z, gg, u, c, s, Wh.done(I.Env.top(ev), u, hr, ho, no), fx,
        Ma0.goes(nr, b, ev, x, cs, pg, at, kc, m0, e, k, u, gg, Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), bank, us, m, gs, fx, s, no, ho, si, us.len(b, y, j), +oks => halts(nr, b, k, pg, Md.Max(I.Env.most(ev)), I.Env.fs(ev), e, Nat.add(Bm.Many(Lf.Words(pg)), 1n+Lf.Words(pg)), y, j, m, hp, lim, from, to, t, ur, pe, le, ee, oks), ah))

def chosen.of(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +left: U32, +bb: Nat, +ts: List<&2, Sv.Spirv.Round>, +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +ca: Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev)))),
  h: Cho.Chosen(Iq.Host(nr), b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, c, v, left, bb, Md.Rest{ts, gg, I.Env.xs(ev), I.Env.qs(ev)})) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  match h:
    case Tuple{+d1, Tuple{+u, Tuple{+up, Tuple{Inl{Tuple{+ed, Tuple{+k2, Tuple{+z2, Tuple{+ls, +w}}}}}, +sy}}}}:
      +s2 = {I.same3.trans(m0, v, u, same.of(nr, v, u, sy), s) : Bl.Same3(m0, u)}
      Inr{(1n, (k2, (z2, (u, (gg, ((({==}, cost.turn(T, Bound(b, pg, I.Env.fs(ev)), k, z, k2, z2, small(T, ht, z2, Tu.small(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k2, z2, u, w)), ls)), kept.same(gg)),
        start.at(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k2, z2, u, gg, Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), bank, s2, held.same(I.Env.top(ev), v, u, size.of(nr, v, u, sy), ho), calm.stays(nr, v, u, U32.from_nat(Nat.double(I.Env.top(ev))), sy, ca), w,
          up.at(Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), u, left, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sv.Spirv.rest(Sv.Spirv.Round, ts), gg, I.Env.xs(ev), I.Env.qs(ev),
            (%ed : Ms.Up(Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), u, left, _, U32.from_nat(Nat.double(I.Env.top(ev))), bb, Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gg, I.Env.xs(ev), I.Env.qs(ev)}); up)))))))))}
    case Tuple{+d1, Tuple{+u, Tuple{+up, Tuple{Inr{Tuple{+ed, Tuple{+no, +en}}}, +sy}}}}:
      +s2 = {I.same3.trans(m0, v, u, same.of(nr, v, u, sy), s) : Bl.Same3(m0, u)}
      ended(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, k, z, gg, u, c, bank, s2, held.same(I.Env.top(ev), v, u, size.of(nr, v, u, sy), ho), no,
        up.at(Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), u, left, U32.add(U32.add(at, 1), 4), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sv.Spirv.rest(Sv.Spirv.Round, ts), gg, I.Env.xs(ev), I.Env.qs(ev),
          (%ed : Ms.Up(Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), u, left, _, U32.from_nat(Nat.double(I.Env.top(ev))), bb, Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gg, I.Env.xs(ev), I.Env.qs(ev)}); up)), qz, en)

# A turn of the plain code
# ------------------------

def is.mark(-x: Maybe<&2, U32>, -y: Maybe<&2, U32>, +k: U32, a: {x == Some{189} : Maybe<&2, U32>}, c: {y == Some{k} : Maybe<&2, U32>}, +h: {(U32.is_eq(k, 1) || U32.is_eq(k, 2)) == True{} : Bool}) -> {Mk.Is.mark(x, y) == True{} : Bool}:
  %Equal.sym(Maybe<&2, U32>, x, Some{189}, a) : {Mk.Is.mark(_, y) == True{} : Bool}
  %Equal.sym(Maybe<&2, U32>, y, Some{k}, c) : {Mk.Is.mark(Some{189}, _) == True{} : Bool}
  h

def number.is(b: Bool) -> {(U32.is_eq(Bg.Bulk.number(Wa.Fun(b)), 1) || U32.is_eq(Bg.Bulk.number(Wa.Fun(b)), 2)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mark.at(+b: Bool, +v: Mm.Buffers, +pc: U32, h: Mt.Marked(v, pc, Bg.Bulk.number(Wa.Fun(b)))) -> {Mk.At(v, pc) == True{} : Bool}:
  ((+a, +c), _) = h
  is.mark(Me.Read(v, 3, pc), Me.Read(v, 3, U32.add(pc, 1)), Bg.Bulk.number(Wa.Fun(b)), a, c, number.is(b))

def drop(a: Bool, +x: Bool, +e: {a == True{} : Bool}, h: {(a && x) == False{} : Bool}) -> {x == False{} : Bool}:
  match a e h:
    case True{} _ h0:
      h0
    case False{} e0 _:
      K.ff({x == False{} : Bool}, e0)

def plain.of(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, o: Lv.Other, +e: {c == Md.Cfg.on{Lv.Vars(T0.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o), m, b, r} : Md.Cfg}, +k: {Mk.At(m, pc) == True{} : Bool}, +n: {Mk.Cfg.mark(c) == False{} : Bool}) -> Rm.Plain(m, two, r):
  match o e:
    case Lv.Other{+next, +code, +pe, +pa, +pb, +pd, +xl, +xh, +yl, +yh, +rl, +rh, +many, +to, +ok, +u, +w, +fs, +fe, +fm} e0:
      drop(Mk.At(m, pc), Mk.Flag(r) || Bool.not(Mk.Whole(m, U32.to_nat(two))), k, (%e0 : {Mk.Cfg.mark(_) == False{} : Bool}; n))

def whole.of(a: Bool, w: Bool, h: {(a || Bool.not(w)) == False{} : Bool}) -> {w == True{} : Bool}:
  match a w h:
    case True{} _ h0:
      K.ft({w == True{} : Bool}, h0)
    case False{} True{} _:
      {==}
    case False{} False{} h0:
      K.ft({False{} == True{} : Bool}, h0)

def plain.up(+c: Md.Cfg, +m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, +k: {Mk.At(m, pc) == True{} : Bool}, +n: {Mk.Cfg.mark(c) == False{} : Bool}, h: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, r)) -> Rm.Plain(m, two, r):
  ((+o, +e), _) = h
  plain.of(c, m, left, pc, fp, alt, sp, two, acc, b, r, o, e, k, n)

def front.at(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +left: U32, +bb: Nat, +ts: List<&2, Sv.Spirv.Round>, +s: Bl.Same3(m0, v), +t4: Li.Le(4n, I.Env.top(ev)), +dp: Li.Le(1n+Fr.Depth(Con{x, cs}), Nms.n16()), +hr: Fr.Room(v, I.Env.top(ev)), +r4: F.At(v, 3, 4, U32.from_nat(Nat.double(I.Env.top(ev)))), +pl: Rm.Plain(v, U32.from_nat(Nat.double(I.Env.top(ev))), Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)})), +su: {Mk.Whole(v, U32.to_nat(U32.from_nat(Nat.double(I.Env.top(ev))))) == True{} : Bool},
  fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), up: Aw.Up(c, v, left, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}))) -> H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), v, gg}, U32.add(U32.add(at, 1), 4)):
  (_, (_, (sk, _))) = fx
  (+i, ((+li, _), +hs)) = sk
  Fq.front(Iq.Host(nr), i, 4, c, v, I.Env.top(ev), 1n+List.length(&2, Fr.Saved, cs), bank, U32.from_nat(Nat.double(I.Env.top(ev))), U32.add(at, 1), 4294967295, left, bb, ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), K.le.trans(1n+i, 4n, I.Env.top(ev), li, t4), r4, hr, dp, skip.of(m0, v, U32.add(at, 1), i, s, hs), Wh.sure(v, U32.to_nat(U32.from_nat(Nat.double(I.Env.top(ev)))), U32.add(at, 1), su), pl, up)

def plain.at(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +no: N.Scan.none(v, Nat.double(I.Env.top(ev))), +dn: Kq.Done(v), +ah: H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), v, gg}, U32.add(U32.add(at, 1), 4)),
  h: Wa.Place(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), pg, Md.Max(I.Env.most(ev)), e, k, v)) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  (+us, (+m, (+gs, (+si, (+lf, +my))))) = h
  after(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, k, z, gg, v, c, s, dn, fx,
    Ma0.goes(nr, b, ev, x, cs, pg, at, kc, m0, e, k, v, gg, Qr.Steps(Iq.Host(nr), 1n, c, I.Env.most(ev)), bank, us, m, gs, fx, s, no, ho, si, Ma0.len.is(b, k, us, m, gs, pg, Md.Max(I.Env.most(ev)), e, lf),
      +oks => Ma0.rounds(b, nr, I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Con{x, cs}, bank, v, I.Env.most(ev), us, m, gs, pg, k, e, I.Env.fs(ev), runs.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), cap.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), si, lf, my, oks), ah))

def plain(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +left: U32, +bb: Nat, +ts: List<&2, Sv.Spirv.Round>, +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +ca: Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev)))), +w: Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v), +n: {Mk.Cfg.mark(c) == False{} : Bool},
  +up: Aw.Up(c, v, left, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  +pl = plain.up(c, v, left, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}), mark.at(b, v, U32.add(at, 1), mark.of(nr, b, ev, x, cs, pg, at, kc, m0, v, s, fx)), n, up)
  +wh = whole.of(Mk.Flag(Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)})), Mk.Whole(v, U32.to_nat(U32.from_nat(Nat.double(I.Env.top(ev))))), pl)
  +hr = calm.room(I.Env.top(ev), v, ho, ca)
  +no = {Wh.none(v, Nat.double(I.Env.top(ev)), (%He.num(I.Env.top(ev), v, hr) : {Mk.Whole(v, _) == True{} : Bool}; wh)) : N.Scan.none(v, Nat.double(I.Env.top(ev)))}
  plain.at(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, k, z, gg, v, c, bank, s, ho, no, Wh.done(I.Env.top(ev), v, hr, ho, no),
    front.at(nr, b, ev, x, cs, pg, at, kc, m0, gg, v, c, bank, left, bb, ts, s, top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), hr, calm.four(v, U32.from_nat(Nat.double(I.Env.top(ev))), ca), pl, wh, fx, up),
    Wa.place(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v, no, w))

# The loop
# --------

def choose(r: Bool, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +left: U32, +bb: Nat, +ts: List<&2, Sv.Spirv.Round>, +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +ca: Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev)))), +w: Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v), +n: {Mk.Cfg.mark(c) == r : Bool},
  +up: Aw.Up(c, v, left, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, bb, Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, c):
  match r:
    case True{}:
      chosen.of(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k, z, gg, v, c, bank, left, bb, ts, s, ho, ca,
        Cho.step(Iq.Host(nr), b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, c, v, left, bb, Sp.Rest(ts, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}), top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), ho, He.num(I.Env.top(ev), v, calm.room(I.Env.top(ev), v, ho, ca)), mark.of(nr, b, ev, x, cs, pg, at, kc, m0, v, s, fx), calm.zero(v, U32.from_nat(Nat.double(I.Env.top(ev))), ca), n, w, up))
    case False{}:
      plain(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, k, z, gg, v, c, bank, left, bb, ts, s, ho, ca, w, n, up)

def steps.then(+nr: Ck.Rule, +i: Nat, +j: Nat, +c: Md.Cfg, +most: U32, +d: Md.Cfg, +e: {d == Qr.Steps(Iq.Host(nr), i, c, most) : Md.Cfg}) -> {Qr.Steps(Iq.Host(nr), j, d, most) == Qr.Steps(Iq.Host(nr), Nat.add(i, j), c, most) : Md.Cfg}:
  %Equal.sym(Md.Cfg, d, Qr.Steps(Iq.Host(nr), i, c, most), e) : {Qr.Steps(Iq.Host(nr), j, _, most) == Qr.Steps(Iq.Host(nr), Nat.add(i, j), c, most) : Md.Cfg}
  Equal.sym(Md.Cfg, Qr.Steps(Iq.Host(nr), Nat.add(i, j), c, most), Qr.Steps(Iq.Host(nr), j, Qr.Steps(Iq.Host(nr), i, c, most), most), Exq.steps.add(Iq.Host(nr), i, j, c, most))

# i steps before, at most one
def sooner(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +i: Nat, +li: Li.Le(i, 1n), +c: Md.Cfg, h: Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 1n, k, z, gg, Qr.Steps(Iq.Host(nr), i, c, I.Env.most(ev)))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 0n, k, z, gg, c):
  match h:
    case Inl{Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{Tuple{+lj, +kg}, Tuple{+s, +en}}}}}}:
      +es = steps.then(nr, i, j, c, I.Env.most(ev), Qr.Steps(Iq.Host(nr), i, c, I.Env.most(ev)), {==})
      Inl{(Nat.add(i, j), (v2, (gg2, ((Li.le([i, j, Bound(b, pg, I.Env.fs(ev))], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}, (li, (lj, Unit{})), {==}), kg), (s, (%es : Bo.End(nr, b, ev, H.Cal{x, cs}, 0n, pg, e, v2, gg2, _); en))))))}
    case Inr{Tuple{+j, Tuple{+k2, Tuple{+z2, Tuple{+v2, Tuple{+gg2, Tuple{Tuple{Tuple{+lo, +lc}, +kg}, +he}}}}}}}:
      +es = steps.then(nr, i, j, c, I.Env.most(ev), Qr.Steps(Iq.Host(nr), i, c, I.Env.most(ev)), {==})
      Inr{(Nat.add(i, j), (k2, (z2, (v2, (gg2, (((K.le.trans(1n, j, Nat.add(i, j), lo, K.le.right(i, j)),
        Li.le([i, j, Cost(T, Bound(b, pg, I.Env.fs(ev)), k2, z2), Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}, (li, (lc, Unit{})), {==})), kg), (%es : Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k2, z2, v2, gg2, _); he)))))))}

def once.at(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +bank: Bool, +w: Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v), +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +ca: Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev)))),
  h: Wk.Woke(Iq.Host(nr), c, v, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev))) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 0n, k, z, gg, c):
  (+i, (+v1, (+ls, (+left, (+bb, (+ts, (+li, ((+few, +lows), (+ca1, (+r5, +up)))))))))) = h
  +w1 = {Ho0.host(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, ls, v, v1, lows, ca1, r5, few, K.le.trans(2n, 4n, I.Env.top(ev), {==}, top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx)), deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), calm.zero(v, U32.from_nat(Nat.double(I.Env.top(ev))), ca), ho, w) : Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v1)}
  sooner(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, gg, i, li, c, choose(Mk.Cfg.mark(Qr.Steps(Iq.Host(nr), i, c, I.Env.most(ev))), nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k, z, gg, v1, Qr.Steps(Iq.Host(nr), i, c, I.Env.most(ev)), bank, left, bb, ts, I.same3.trans(m0, v, v1, Bl.same3.low(ls, v, v1, lows), s), held.same(I.Env.top(ev), v, v1, Lo.size(ls, v, v1, 0, lows), ho), ca1, w1, {==}, up))

def once(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c)) -> Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 0n, k, z, gg, c):
  (+bank, ((+w, +s), ((+ho, +ca), +ah))) = h
  once.at(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k, z, gg, v, c, bank, w, s, ho, ca,
    Wk.wake(Iq.Host(nr), c, v, U32.add(at, 1), U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), 4294967295, Sp.Streams{gg, I.Env.xs(ev), I.Env.qs(ev)}, I.Env.most(ev), ca, Fr.fp.ne0(v, 1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank, calm.room(I.Env.top(ev), v, ho, ca), deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), K.le.trans(1n, 4n, I.Env.top(ev), {==}, top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx))), ah))

def done.first(+T: Nat, +B: Nat, +k: Nat, +z: Nat, +j: Nat, +l: Li.Le(j, 2n+B)) -> Li.Le(j, Cost(T, B, k, z)):
  Li.le([j, B, z, Nat.mul(k, Nat.add(Nat.double(T), 2n+B))], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}], Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}}, (l, Unit{}), {==})

def no.fuel(+T: Nat, +B: Nat, +k: Nat, +z: Nat, -G: Type, h: Li.Le(Cost(T, B, k, z), 0n)) -> G:
  K.ff(G, K.le.trans(1n, Cost(T, B, k, z), 0n, done.first(T, B, k, z, 1n, {==}), h))

def later(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +n: Nat, +gg: List<&2, Maybe<&2, Nat>>, +gg2: List<&2, Maybe<&2, Nat>>, +j: Nat, +n2: Nat, +kg: Gw.GrantsKept(gg, gg2), +l: Li.Le(Nat.add(j, n2), n), +c: Md.Cfg, h: Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, n2, gg2, Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)))) -> Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, n, gg, c):
  (+j2, (+v2, (+gg3, ((+lj, +kh), (+s, +en))))) = h
  (Nat.add(j, j2), (v2, (gg3, ((Li.le([j, j2, n2, n], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}, (lj, (l, Unit{})), {==}), kept.then(gg, gg2, gg3, kg, kh)), (s,
    (%steps.then(nr, j, j2, c, I.Env.most(ev), Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)), {==}) : Bo.End(nr, b, ev, H.Cal{x, cs}, 0n, pg, e, v2, gg3, _); en))))))

def Later(+g: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat) -> Type:
  @+k: Nat -> @+z: Nat -> @+gg: List<&2, Maybe<&2, Nat>> -> @+v: Mm.Buffers -> @+c: Md.Cfg -> @+l: Li.Le(Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), g) -> @+h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c) -> Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), gg, c)

def fuel(+g: Nat, +j: Nat, +a: Nat, +b: Nat, +lo: Li.Le(1n, j), +l: Li.Le(Nat.add(j, a), b), +lf: Li.Le(b, 1n+g)) -> Li.Le(a, g):
  Li.le([j, a, b, g], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.v{3n}}}], Li.E.v{1n}, Li.E.v{3n}, (lo, (l, (lf, Unit{}))), {==})

def turn(+g: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +lf: Li.Le(Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), 1n+g), h: Next(nr, b, ev, x, cs, pg, at, kc, m0, e, T, 0n, k, z, gg, c), ih: Later(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T)) -> Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), gg, c):
  match h:
    case Inl{Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{Tuple{+lj, +kg}, +r}}}}}:
      (j, (v2, (gg2, ((done.first(T, Bound(b, pg, I.Env.fs(ev)), k, z, j, lj), kg), r))))
    case Inr{Tuple{+j, Tuple{+k2, Tuple{+z2, Tuple{+v2, Tuple{+gg2, Tuple{Tuple{Tuple{+lo, +lc}, +kg}, +he}}}}}}}:
      later(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), gg, gg2, j, Cost(T, Bound(b, pg, I.Env.fs(ev)), k2, z2), kg, lc, c, ih(k2)(z2)(gg2)(v2)(Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)))(fuel(g, j, Cost(T, Bound(b, pg, I.Env.fs(ev)), k2, z2), Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), lo, lc, lf))(he))

# LEMMA
def loop(f: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +z: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +lf: Li.Le(Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), f), +h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c)) -> Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), gg, c):
  match f:
    case 0n:
      no.fuel(T, Bound(b, pg, I.Env.fs(ev)), k, z, Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Cost(T, Bound(b, pg, I.Env.fs(ev)), k, z), gg, c), lf)
    case 1n+(+g):
      turn(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, gg, c, lf, once(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k, z, gg, v, c, h), +k2 => +z2 => +gg2 => +v2 => +c2 => +l2 => +h2 => loop(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k2, z2, gg2, v2, c2, l2, h2))

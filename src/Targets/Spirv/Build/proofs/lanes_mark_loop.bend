import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/marked_turn.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/rule.bend as Qr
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
import ../group.bend as Bg
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_whole.bend as Wh
import ./lanes_mark_quit.bend as Qt
import ./lanes_mark_body.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_bulk_fn.bend as Bf
import ./lanes_mark_machine.bend as Ma0
import ./lanes_mark_held.bend as He
import ./lanes_mark_turn.bend as Tu
import ./lanes_mark_chosen.bend as Cho
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ruled_lead.bend as Ldq
import ../../Model/impl.bend as Sv
import ../../../../Shared/proofs/u32.bend as Us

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
  ((_, (+hd, _)), _) = fx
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

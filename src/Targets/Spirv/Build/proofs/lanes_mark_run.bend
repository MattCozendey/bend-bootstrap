import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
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
import ../../Link/proofs/ruled_keep.bend as Kq
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_quit.bend as Qt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_bulk_scan.bend as Bsc
import ./lanes_mark_machine.bend as Ma0
import ./lanes_mark_held.bend as He
import ./lanes_mark_turn.bend as Tu
import ./lanes_mark_loop.bend as Lo1
import ./lanes_mark_plain.bend as Pl0

# A marked call from its first word
# =================================
#
# The machine is at the first word of Rt.scan or Rt.slide. LEMMA run: it comes to the return with what the mark gives. With the instruction for the collector this is the loop of ./lanes_mark_loop.bend, and without it the loop of ./lanes_mark_plain.bend.

# what the program says: the place, and the code behind the instruction
def Placed(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +to: U32) -> Data:
  K.P2(K.P2(Ma0.Told(nr, b, ev, cs, m0), K.P2(Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), Re.Place.at(I.Env.n(ev), Wa.Fun(b), at))), K.P2(Ly.Lead(Wa.Fun(b), m0, at, to), Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(to, 1), kc, Ma0.Depth(ev, b))))

# z: the words of the first round
def Came(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  Hp.Ex(Nat, z => K.P2(Li.Le(1n+z, T), Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), gg, c)))

def four(+at: U32) -> {U32.add(U32.add(at, 4), 1) == U32.add(U32.add(at, 1), 4) : U32}:
  Gr.eq([], [at], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{1}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{4}}, {==})

def begin.way(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +bank: Bool, +s: Bl.Same3(m0, v), +ho: Bsc.Held(I.Env.top(ev), v), +ca: Aw.Calm(v, U32.from_nat(Nat.double(I.Env.top(ev)))), +ah: H.AtF(ev, H.Cal{x, cs}, bank, I.Mch{c, v, gg}, U32.add(at, 1)), h: Hp.Ex(Nat, z => Wa.Way(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v))) -> Hp.Ex(Nat, z => K.P2(Li.Le(1n+z, T), Lo1.Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c))):
  (+z, +w) = h
  (z, (Lo1.small(T, ht, z, Tu.small(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, k, z, v, w)), Lo1.start.at(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c, bank, s, ho, ca, w, ah)))

def begin(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +s: Bl.Same3(m0, v), +dn: Kq.Done(v), +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +lf: Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))),
  h: H.Comes(Wa.Fun(b), us, ev, H.Cal{x, cs}, I.St{m, gs, pg}, v, gg, c)) -> Hp.Ex(Nat, z => K.P2(Li.Le(1n+z, T), Lo1.Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c))):
  (+bank, (+a2, (+pl2, (+si, +ah)))) = h
  +hi = Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, v, I.Env.most(ev), si)
  +hr = Sp.inv.room(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank, v, hi)
  +ca = Sp.inv.calm(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank, v, hi)
  +ho = He.held(I.Env.top(ev), v, hr, dn)
  +no = Lo1.none.of(I.Env.n(ev), I.Env.top(ev), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, v, I.Env.most(ev), dn, hi)
  begin.way(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, k, v, gg, c, bank, s, ho, ca,
    Lo1.at.back(a2, at, I.place.at.unique(I.Env.n(ev), Wa.Fun(b), a2, at, pl2, Lo1.place.of(nr, b, ev, x, cs, pg, at, kc, m0, fx)), c, v, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), gg, I.Env.xs(ev), I.Env.qs(ev), ah),
    Wa.start(nr, b, I.Env.n(ev), I.Env.top(ev), Con{x, cs}, bank, I.Env.most(ev), U32.add(at, 1), 4294967295, pg, Md.Max(I.Env.most(ev)), e, v, k, K.le.trans(1n, 4n, I.Env.top(ev), {==}, Lo1.top.of(nr, b, ev, x, cs, pg, at, kc, m0, fx)), Lo1.deep.of(nr, b, ev, x, cs, pg, at, kc, m0, fx), ho, no, Lo1.calm.zero(v, U32.from_nat(Nat.double(I.Env.top(ev))), ca), Lo1.mark.of(nr, b, ev, x, cs, pg, at, kc, m0, v, s, fx), (us, (m, (gs, (si, (lf, my)))))))

def looped(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +fx: Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +qz: Qt.Quits(b, Md.Max(I.Env.most(ev)), e), +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, h: Hp.Ex(Nat, z => K.P2(Li.Le(1n+z, T), Lo1.Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, z, v, gg, c)))) -> Came(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, gg, c):
  (+z, (+lz, +he)) = h
  (z, (lz, Lo1.loop(Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z), nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, qz, k, z, gg, v, c, K.le.refl(Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, z)), he)))

# LEMMA
def run(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +ht: {T == U32.to_nat(1073741824) : Nat}, +one: Li.Le(1n, T), +to: U32, +k: Nat, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +dn: Kq.Done(m0), +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +lf: Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))),
  p: Placed(nr, b, ev, x, cs, pg, at, kc, m0, to), +h: H.Comes(Wa.Fun(b), us, ev, H.Cal{x, cs}, I.St{m, gs, pg}, m0, gg, c)) -> Came(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, gg, c):
  match p:
    case Tuple{Tuple{+fa, Tuple{+cap, +pl}}, Tuple{Inl{+et}, +co}}:
      +co2 = {(%et : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(_, 1), kc, Ma0.Depth(ev, b)); co) : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(at, 1), kc, Ma0.Depth(ev, b))}
      (0n, (one, Pl0.loop(1n+k, nr, b, ev, x, cs, pg, at, kc, m0, e, T, one, (fa, ((cap, pl), co2)), k, gg, m0, c, K.le.refl(1n+k), (({==}, dn), (us, (m, (gs, ((lf, my), h))))))))
    case Tuple{Tuple{+fa, Tuple{+cap, +pl}}, Tuple{Inr{Inl{Tuple{+d, _}}}, +co}}:
      K.ff(Came(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, gg, c), d)
    case Tuple{Tuple{+fa, Tuple{+cap, +pl}}, Tuple{Inr{Inr{Tuple{+i, Tuple{+ki, Tuple{_, Tuple{+sk, +et}}}}}}, +co}}:
      +co2 = {(%et : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(_, 1), kc, Ma0.Depth(ev, b)); co) : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(U32.add(at, 4), 1), kc, Ma0.Depth(ev, b))}
      +co3 = {(%four(at) : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, _, kc, Ma0.Depth(ev, b)); co2) : Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(U32.add(at, 1), 4), kc, Ma0.Depth(ev, b))}
      +fx = {(fa, ((cap, pl), ((i, (ki, sk)), co3))) : Ma0.Fixed(nr, b, ev, x, cs, pg, at, kc, m0)}
      looped(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, Qt.quits(b, k, us, m, gs, pg, Md.Max(I.Env.most(ev)), e, lf), k, m0, gg, c, begin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, ht, fx, k, m0, gg, c, {==}, dn, us, m, gs, lf, my, h))

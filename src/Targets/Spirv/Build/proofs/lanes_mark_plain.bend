import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/bulk_mark.bend as Bm
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Link/proofs/rel.bend as Re
import ../../Link/proofs/step.bend as Sp
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/block.bend as Bl
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/scan_state.bend as Ss
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_keep.bend as Kq
import ./lanes_bulk_left.bend as Lf
import ./lanes_mark_rounds.bend as Mr
import ./lanes_mark_walk.bend as Wa
import ./lanes_mark_quit.bend as Qt
import ./lanes_mark_body.bend as Bo
import ./lanes_mark_machine.bend as Ma0
import ./lanes_mark_held.bend as He
import ./lanes_mark_loop.bend as Lo1

# A marked call of a program without the mark
# ===========================================
#
# A program for one lane has Rt.scan and Rt.slide without the instruction for the collector (Lead of ../../Link/proofs/layout.bend, first case). Then each round is one of the plain code. LEMMA loop: what ./lanes_mark_loop.bend says of its loop.

# what stays the same
def Fixed(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers) -> Data:
  K.P2(Ma0.Told(nr, b, ev, cs, m0), K.P2(K.P2(Ft.Cap(Gc.Pages.most(), Lf.Words(pg)), Re.Place.at(I.Env.n(ev), Wa.Fun(b), at)), Ma0.Code(ev, Qt.Body(b), Ma0.Len(b), m0, U32.add(at, 1), kc, Ma0.Depth(ev, b))))

# at the first word, with k rounds to go
def Here(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, -c: Md.Cfg) -> Data:
  K.P2(K.P2(Bl.Same3(m0, v), Kq.Done(v)), Sigma<&2, &2, Ss.Ws(), us => Sigma<&2, &2, Ss.Ws(), m => Sigma<&2, &2, Ss.Ws(), gs => K.P2(K.P2(Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev)))), H.Comes(Wa.Fun(b), us, ev, H.Cal{x, cs}, I.St{m, gs, pg}, v, gg, c))>>>)

def told.runs(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +cs: List<&2, Fr.Saved>, +m0: Mm.Buffers, h: Ma0.Told(nr, b, ev, cs, m0)) -> Iq.Runs(I.Env.fs(ev)):
  (_, (_, (_, r))) = h
  r

def ran(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +s: Bl.Same3(m0, v), +dn: Kq.Done(v), +us: Ss.Ws(), +m: Ss.Ws(), +gs: Ss.Ws(), +lf: Lf.Left(Wa.Fun(b), k, us, Mr.St(m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}), e), +my: Mr.May(nr, Wa.Num(b), us, m, gs, pg, Md.Max(I.Env.most(ev))),
  fx: Fixed(nr, b, ev, x, cs, pg, at, kc, m0), h: H.Comes(Wa.Fun(b), us, ev, H.Cal{x, cs}, I.St{m, gs, pg}, v, gg, c)) -> Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Lo1.Bound(b, pg, I.Env.fs(ev)), I.Mch{c, v, gg}):
  (+fa, ((+cap, +pl), +co)) = fx
  (+bank, (+a2, (+pl2, (+si, +ah)))) = h
  +hi = Ic.state_inv.inv(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, v, I.Env.most(ev), si)
  +hr = Sp.inv.room(I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Nt.State{m, gs, pg, Md.Max(I.Env.most(ev)), Nil{}}, us, Con{x, cs}, bank, v, hi)
  +ho = He.held(I.Env.top(ev), v, hr, dn)
  +no = Lo1.none.of(I.Env.n(ev), I.Env.top(ev), m, gs, pg, Md.Max(I.Env.most(ev)), us, Con{x, cs}, bank, v, I.Env.most(ev), dn, hi)
  Ma0.goes.at(nr, b, ev, x, cs, pg, U32.add(at, 1), kc, m0, e, k, v, gg, c, bank, us, m, gs, fa, co, s, no, ho, si, Ma0.len.is(b, k, us, m, gs, pg, Md.Max(I.Env.most(ev)), e, lf),
    +oks => Ma0.rounds(b, nr, I.Env.n(ev), I.Env.top(ev), U32.from_nat(Nat.double(I.Env.top(ev))), Con{x, cs}, bank, v, I.Env.most(ev), us, m, gs, pg, k, e, I.Env.fs(ev), told.runs(nr, b, ev, cs, m0, fa), cap, si, lf, my, oks),
    Lo1.at.back(a2, at, I.place.at.unique(I.Env.n(ev), Wa.Fun(b), a2, at, pl2, pl), c, v, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), I.Env.top(ev), bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(I.Env.top(ev))), gg, I.Env.xs(ev), I.Env.qs(ev), ah))

def Later(+g: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat) -> Type:
  @+k: Nat -> @+gg: List<&2, Maybe<&2, Nat>> -> @+v: Mm.Buffers -> @+c: Md.Cfg -> @+l: Li.Le(1n+k, g) -> @+h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, v, gg, c) -> Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, c)

def short(+k2: Nat, +k: Nat, +g: Nat, +a: Li.Le(1n+k2, k), +l: Li.Le(1n+k, 1n+g)) -> Li.Le(1n+k2, g):
  Li.le([k2, k, g], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (a, (l, Unit{})), {==})

def less(+j: Nat, +a: Nat, +b: Nat, +h: Li.Le(1n+Nat.add(1n+j, a), b)) -> Li.Le(Nat.add(j, a), b):
  Li.le([j, a, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, (h, Unit{}), {==})

def turn(+g: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +one: Li.Le(1n, T), +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +lf: Li.Le(1n+k, 1n+g), +s: Bl.Same3(m0, v), +dn: Kq.Done(v), h: Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Lo1.Bound(b, pg, I.Env.fs(ev)), I.Mch{c, v, gg}), ih: Later(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T)) -> Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, c):
  match h:
    case Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{+lj, Tuple{+kg, Tuple{+s3, Inl{Tuple{+us, Tuple{+m, Tuple{+gs, Tuple{+k2, Tuple{Tuple{+lk, Tuple{+lw, +my}}, +cm}}}}}}}}}}}}:
      Lo1.later(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, gg2, j, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k2, 0n), kg, less(j, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k2, 0n), Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), Lo1.cost.round(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n, k2, 0n, j, lk, one, lj)), c,
        ih(k2)(gg2)(v2)(Qr.Steps(Iq.Host(nr), j, c, I.Env.most(ev)))(short(k2, k, g, lk, lf))(((I.same3.trans(m0, v, v2, Kq.code(v, v2, s3), s), Kq.done(v, v2, s3, dn)), (us, (m, (gs, ((lw, my), cm)))))))
    case Tuple{+j, Tuple{+v2, Tuple{+gg2, Tuple{+lj, Tuple{+kg, Tuple{+s3, Inr{+en}}}}}}}:
      (j, (v2, (gg2, ((Lo1.done.first(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n, j, K.le.trans(j, Lo1.Bound(b, pg, I.Env.fs(ev)), 2n+Lo1.Bound(b, pg, I.Env.fs(ev)), lj, K.le.right(2n, Lo1.Bound(b, pg, I.Env.fs(ev))))), kg), ((I.same3.trans(m0, v, v2, Kq.code(v, v2, s3), s), Kq.done(v, v2, s3, dn)), en)))))

def once(+nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +fx: Fixed(nr, b, ev, x, cs, pg, at, kc, m0), h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, v, gg, c)) -> K.P2(K.P2(Bl.Same3(m0, v), Kq.Done(v)), Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Lo1.Bound(b, pg, I.Env.fs(ev)), I.Mch{c, v, gg})):
  ((+s, +dn), (+us, (+m, (+gs, ((+lw, +my), +cm))))) = h
  ((s, dn), ran(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, v, gg, c, s, dn, us, m, gs, lw, my, fx, cm))

def turn.of(+g: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +one: Li.Le(1n, T), +k: Nat, +v: Mm.Buffers, +gg: List<&2, Maybe<&2, Nat>>, +c: Md.Cfg, +lf: Li.Le(1n+k, 1n+g), h: K.P2(K.P2(Bl.Same3(m0, v), Kq.Done(v)), Bo.Ran(nr, b, ev, H.Cal{x, cs}, k, pg, e, Lo1.Bound(b, pg, I.Env.fs(ev)), I.Mch{c, v, gg})), ih: Later(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T)) -> Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, c):
  ((+s, +dn), +r) = h
  turn(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T, one, k, v, gg, c, lf, s, dn, r, ih)

# LEMMA
def loop(f: Nat, +nr: Ck.Rule, +b: Bool, +ev: I.Env, +x: Fr.Saved, +cs: List<&2, Fr.Saved>, +pg: Nat, +at: U32, +kc: U32, +m0: Mm.Buffers, +e: Bm.Entry, +T: Nat, +one: Li.Le(1n, T), +fx: Fixed(nr, b, ev, x, cs, pg, at, kc, m0), +k: Nat, +gg: List<&2, Maybe<&2, Nat>>, +v: Mm.Buffers, +c: Md.Cfg, +lf: Li.Le(1n+k, f), +h: Here(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, v, gg, c)) -> Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, c):
  match f:
    case 0n:
      K.ff(Lo1.Fin(nr, b, ev, x, cs, pg, at, kc, m0, e, T, Lo1.Cost(T, Lo1.Bound(b, pg, I.Env.fs(ev)), k, 0n), gg, c), lf)
    case 1n+(+g):
      turn.of(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T, one, k, v, gg, c, lf, once(nr, b, ev, x, cs, pg, at, kc, m0, e, T, k, v, gg, c, fx, h), +k2 => +gg2 => +v2 => +c2 => +l2 => +h2 => loop(g, nr, b, ev, x, cs, pg, at, kc, m0, e, T, one, fx, k2, gg2, v2, c2, l2, h2))

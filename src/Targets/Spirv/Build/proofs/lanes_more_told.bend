# The new cells of a lane are told by the buffers
# ===============================================
#
#   told   LEMMA: Told.new of ./lanes_rest_all.bend, for a lane that has js shown and ns noted cells more, from the state of its task behind the turn

import Base
import Base
import ./lanes_rest_all.bend as Al
import ./lanes_apart.bend as Ap
import ./lanes_back_state.bend as Bks
import ./lanes_back_memory.bend as Bm
import ./lanes_rest_cells_told.bend as Ct
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_kept.bend as Kpt
import ./lanes_lane_call.bend as Lc
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_stand.bend as Msd
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_sees.bend as Se
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_rest_told_only.bend as To
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Spots() -> Data:
  H.Spots()

def Bs() -> Data:
  Mm.Buffers

def one(+v: Bs(), +w: Bs(), +l: Nat, +two: Nat, h: S.View.of(w, l, two, v)) -> Sc.Buffer.same(v, w, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

# the places that are real end in the memory
def ends(+y: Rt.Layout, +w: Bs(), +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(w, q), +m: H.Mem(), +js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, h: N.Cells.real(y, w, S.Cells{m, Ap.app(js, shown), Ap.app(ns, notes), ss})) -> Gc.And(Bm.Ends(q, js), Bm.Ends(q, ns)):
  match h:
    case Tuple{_, Tuple{+n, Tuple{+z, +wi}}}:
      +c = U32.mul(U32.from_nat(q), 16384)
      +hi = U32.to_nat(U32.shrn(n, 1n))
      +en = {K.some.inj(U32, c, n, Equal.trans(Maybe<&2, U32>, Some{c}, W.Size(w, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(w, 1), Some{c}, pg), z)) : {c == n : U32}}
      +ps = Ap.app(Ap.app(ns, notes), S.Spaces.spans(ss, y))
      +eh = {Equal.trans(Nat, hi, U32.to_nat(U32.shrn(c, 1n)), Mn.T(13n, q), Equal.cong(U32, Nat, x => U32.to_nat(U32.shrn(x, 1n)), n, c, Equal.sym(U32, c, n, en)), Kpt.pages(q, fq)) : {hi == Mn.T(13n, q) : Nat}}
      (Bks.ends.of(js, q, (%eh : Ap.Within(js, 0n, _); Kpt.left(js, shown, 0n, hi, Kpt.left(Ap.app(js, shown), ps, 0n, hi, wi)))),
        Bks.ends.of(ns, q, (%eh : Ap.Within(ns, 0n, _); Kpt.left(ns, notes, 0n, hi, Kpt.left(Ap.app(ns, notes), S.Spaces.spans(ss, y), 0n, hi, Kpt.right(Ap.app(js, shown), ps, 0n, hi, wi))))))

def stay.same(ps: Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(ps, a, b)) -> Hp.Spots.same(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x0, +k}, +rest} Tuple{x, t}:
      (Equal.sym(H.Mem(), Hp.Mem.words(k, a, x0), Hp.Mem.words(k, b, x0), x), stay.same(rest, a, b, t))

def part(+ps: Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +k: H.Mem(), +v: Bs(), +w: Bs(), +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(w, q), +e: Sc.Buffer.same(v, w, 1), +h: Lw.Words(m, n, ms, v, 1, 0n), en: Bm.Ends(q, ps), st: N.Stay(ps, m, k)) -> Se.Spots.told(ps, n, ms, k, w):
  Bks.spots.mem(ps, n, ms, m, k, w, q, fq, pg, en, stay.same(ps, m, k, st), Se.spots.told(ps, n, ms, m, v, w, e, h))

def stay.left(ps: Spots(), +qs: Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(Ap.app(ps, qs), a, b)) -> Gc.And(N.Stay(ps, a, b), N.Stay(qs, a, b)):
  match ps h:
    case Nil{} h:
      (Unit{}, h)
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{+e, t}:
      +r = {stay.left(rest, qs, a, b, t) : Gc.And(N.Stay(rest, a, b), N.Stay(qs, a, b))}
      ((e, Wa.fst(N.Stay(rest, a, b), N.Stay(qs, a, b), r)), Wa.snd(N.Stay(rest, a, b), N.Stay(qs, a, b), r))

def both(+js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +m: H.Mem(), +k: H.Mem(), h: N.Stay(Con{Se.Bottom(), Ap.app(Ap.app(js, shown), Ap.app(ns, notes))}, m, k)) -> Gc.And(N.Stay(js, m, k), N.Stay(ns, m, k)):
  match h:
    case Tuple{_, t}:
      +r = {stay.left(Ap.app(js, shown), Ap.app(ns, notes), m, k, t) : Gc.And(N.Stay(Ap.app(js, shown), m, k), N.Stay(Ap.app(ns, notes), m, k))}
      (Wa.fst(N.Stay(js, m, k), N.Stay(shown, m, k), stay.left(js, shown, m, k, Wa.fst(N.Stay(Ap.app(js, shown), m, k), N.Stay(Ap.app(ns, notes), m, k), r))),
        Wa.fst(N.Stay(ns, m, k), N.Stay(notes, m, k), stay.left(ns, notes, m, k, Wa.snd(N.Stay(Ap.app(js, shown), m, k), N.Stay(Ap.app(ns, notes), m, k), r))))

def words(+n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +l: Nat, +c: Ssp.Call, +w: Nt.Wd, x: S.Cpu, +u: Bs(), +m: H.Mem(), +shown: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Call.at(n, ms, top, l, c, w, x, u, S.Cells{m, shown, notes, ss}, s)) -> Lw.Words(m, n, ms, u, 1, 0n):
  Wa.fst(Lw.Words(m, n, ms, u, 1, 0n), Gc.And(S.Space.at(n, u, s), Gc.And(S.Space.is_tight(s), Gc.And(S.Arrays.at(l, n, u, m, s), N.Ground.frame(l, n, top, u)))), Msd.parts(n, ms, top, l, c, w, x, u, m, shown, notes, ss, s, h))

# the memory m that the task stands in, and the buffer that has it
def Has(+n: Lr.Nums, +ms: Lw.Marks(), +js: Spots(), +ns: Spots(), +k: H.Mem(), +w: Bs()) -> Data:
  Hp.Ex(H.Mem(), m => Hp.Ex(Bs(), v => Gc.And(Gc.And(N.Stay(js, m, k), N.Stay(ns, m, k)), Gc.And(Sc.Buffer.same(v, w, 1), Lw.Words(m, n, ms, v, 1, 0n)))))

def has.in(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +k: H.Mem(), +js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +m: H.Mem(), +kw: Nt.Wd, +x: S.Cpu, +u: Bs(), +v: Bs(), +w: Bs(), +vw: S.View.of(w, l, two, v),
  st: N.Stay(Se.Open(S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}), m, k), h: Nc.At.start(N.Prog{bp, n, y, top, two, ms}, l, own, e, es, xs, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}, s, m, Ap.app(js, shown), kw, x, u, v)) -> Has(n, ms, js, ns, k, w):
  ((_, (_, ((+e1, _), _))), (+ca, _)) = h
  (m, (u, (both(js, shown, ns, notes, m, k, st), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(w, 1), e1, one(v, w, l, two, vw)),
    words(n, ms, top, l, e, kw, x, u, m, Ap.app(js, shown), Ap.app(ns, notes), ss, s, ca)))))

def has(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +k: H.Mem(), +js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +w: Bs(), h: Lc.Start.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}, w, l, own, e, es)) -> Has(n, ms, js, ns, k, w):
  match h:
    case Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+s, Tuple{_, Tuple{+m, Tuple{+st, Tuple{+xs, Tuple{+kw, Tuple{+x, Tuple{+u, +a}}}}}}}}}}}}}:
      has.in(bp, n, y, top, two, ms, l, own, e, es, xs, k, js, shown, ns, notes, ss, s, m, kw, x, u, v, w, vw, st, a)

def join(+n: Lr.Nums, +ms: Lw.Marks(), +js: Spots(), +ns: Spots(), +k: H.Mem(), +w: Bs(), +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(w, q), en: Gc.And(Bm.Ends(q, js), Bm.Ends(q, ns)), h: Has(n, ms, js, ns, k, w)) -> Se.Spots.told(Ap.app(js, ns), n, ms, k, w):
  match en h:
    case Tuple{e1, e2} Tuple{+m, Tuple{+v, Tuple{Tuple{s1, s2}, Tuple{+e, +wd}}}}:
      Ct.told.app(js, ns, n, ms, k, w, part(js, n, ms, m, k, v, w, q, fq, pg, e, wd, e1, s1), part(ns, n, ms, m, k, v, w, q, fq, pg, e, wd, e2, s2))

# LEMMA
def told(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +m0: H.Mem(), +ss0: List<&2, S.Lane>, +k: H.Mem(), +js: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +w: Bs(), +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(w, q), +re: N.Cells.real(y, w, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}),
  h: Lc.Start.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}, w, l, own, e, es)) -> Al.Told.new(N.Prog{bp, n, y, top, two, ms}, Nil{}, S.Cells{m0, shown, notes, ss0}, S.Cells{k, Ap.app(js, shown), Ap.app(ns, notes), ss}, w):
  (js, (ns, (notes, (({==}, ({==}, To.had.self(notes))),
    (%Equal.sym(Spots(), Ap.app(Ap.app(js, ns), Nil{}), Ap.app(js, ns), To.nil.app(Ap.app(js, ns))) : Se.Spots.told(_, n, ms, k, w); join(n, ms, js, ns, k, w, q, fq, pg, ends(y, w, q, fq, pg, k, js, shown, ns, notes, ss, re), has(bp, n, y, top, two, ms, ep, said, l, own, e, es, k, js, shown, ns, notes, ss, w, h)))))))

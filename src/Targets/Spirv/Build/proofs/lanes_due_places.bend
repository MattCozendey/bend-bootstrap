# The places of a lane that gets an offer
# =======================================
#
# What the pass of ./lanes_enter_whole.bend asks of places, from S.Cells.fine, N.Cells.real and N.Spaces.order: the memory has q pages, the record is a note, and the piece of the lane is another one.

import Base
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/frames.bend as Fm
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/top_text.bend as Tt
import ../../Machine/proofs/work_over_text.bend as O
import ../../Machine/proofs/writes.bend as W
import ../../tuning.bend as Tune
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ar
import ./lanes_enter_numbers.bend as En
import ./lanes_links.bend as Ln
import ./lanes_make_memory.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_watch.bend as Wa

def Spots() -> Data:
  List<&2, Gc.Spot>

def Lanes() -> Data:
  List<&2, S.Lane>

# the words of a memory of q pages
def Total(+q: Nat) -> Nat:
  Q.times2(13n, q)

def Small(+q: Nat) -> Data:
  {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}

def small.fits(+q: Nat, +h: Small(q)) -> Wa.Fits16(q):
  Nu.fits.le(Nm.n16(), q, U32.to_nat(65535), K.lt.le(q, Nm.n65536(), h), {==})

def total(+q: Nat) -> {Mn.W(q) == Total(q) : Nat}:
  Fm.mul.times2(13n, q)

# All places are in the memory
# ----------------------------

def within.right(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(Ap.app(ps, qs), lo, hi)) -> Ap.Within(qs, lo, hi):
  match ps h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r}:
      within.right(rest, qs, lo, hi, r)

def inside.of(+ps: Spots(), +bs: Mm.Buffers, +q: Nat, +lq: Small(q), +pg: Wa.Pages(bs, q), h: Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Ap.Within(ps, 0n, U32.to_nat(U32.shrn(n, 1n)))))) -> Ap.Within(ps, 0n, Total(q)):
  (+n, (+e, +w)) = h
  +z = U32.mul(U32.from_nat(q), 16384)
  +s = {K.some.inj(U32, n, z, Equal.trans(Maybe<&2, U32>, Some{n}, W.Size(bs, 1), Some{z}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, e), pg)) : {n == z : U32}}
  %total(q) : Ap.Within(ps, 0n, _)
  %Mk.half.size(q, lq) : Ap.Within(ps, 0n, _)
  %s : Ap.Within(ps, 0n, U32.to_nat(U32.shrn(_, 1n)))
  w

# the old space of the first lane ends in the memory
def third(+a: Nat, +n: Nat, +b: Nat, +m: Nat, +old: Nat, +k: Nat, +rest: Spots(), +t: Nat, h: Ap.Within(Con{Gc.Spot{a, n}, Con{Gc.Spot{b, m}, Con{Gc.Spot{old, k}, rest}}}, 0n, t)) -> Gc.Le(old, t):
  (_, (_, ((_, x), _))) = h
  K.le.trans(old, Nat.add(k, old), t, K.le.right(k, old), x)

def top.le(+y: Rt.Layout, +shown: Spots(), +notes: Spots(), ss: Lanes(), +t: Nat, h: Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, t)) -> Gc.Le(Ar.Top(ss), t):
  match ss:
    case Nil{}:
      K.le.of_zero(t)
    case Con{S.Lane{_, S.Space{+start, +lim, +base, +old, +r, +la}}, +rest}:
      +sp = {S.Spaces.spans(Con{S.Lane{0n, S.Space{start, lim, base, old, r, la}}, rest}, y) : Spots()}
      third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start), old, Nat.sub(Gc.Regs.end(r), old), S.Spaces.spans(rest, y), t, within.right(notes, sp, 0n, t, within.right(shown, Ap.app(notes, sp), 0n, t, h)))

def fits8(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(a, Total(q))) -> Ar.Fits(a):
  %Equal.sym(Nat, Nat.mul(8n, a), Mn.T(3n, a), Mn.eight(a)) : {Nu.fits(Nm.n32(), _) == True{} : Bool}
  D0.fits.times2(3n, Nm.n29(), a, Nu.fits.le(Nm.n29(), a, Total(q), le, D0.fits.times2(13n, Nm.n16(), q, fq)))

# LEMMA: what the laws of ./lanes_areas.bend ask, and that nothing is behind the memory
def Stands(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +q: Nat) -> Data:
  Gc.And(Ar.Stands(y, m, shown, notes, ss), Gc.And(Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, Total(q)), Gc.Le(Ar.Top(ss), Total(q))))

def stands.of(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +q: Nat, +fq: Wa.Fits16(q), f: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), od: N.Spaces.order(ss, y), re: N.Places.real(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))), +w: Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, Total(q))) -> Stands(y, m, shown, notes, ss, q):
  +t = {top.le(y, shown, notes, ss, Total(q), w) : Gc.Le(Ar.Top(ss), Total(q))}
  ((f, (re, (od, fits8(Ar.Top(ss), q, fq, t)))), (w, t))

def stands(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +bs: Mm.Buffers, +q: Nat, +lq: Small(q), +pg: Wa.Pages(bs, q), f: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), r: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss}), od: N.Spaces.order(ss, y)) -> Stands(y, m, shown, notes, ss, q):
  (re, w) = r
  stands.of(y, m, shown, notes, ss, q, small.fits(q, lq), f, od, re, inside.of(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), bs, q, lq, pg, w))

# The piece
# ---------

# a place that is a note
def Note(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +q: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), Total(q)))

def note(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: Spots(), +notes: Spots(), +ss: Lanes(), +q: Nat, +a: Nat, +n: Nat, st: Stands(y, m, shown, notes, ss, q), +h: Gc.Spots.has(notes, a, n)) -> Note(y, m, shown, notes, ss, q, a, n):
  (+s, (_, +t)) = st
  +k = {Ar.note.known(y, m, shown, notes, ss, s, a, n, h) : Ar.Known(ss, a, n)}
  (K.p2.fst(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), Ar.Top(ss)), k), K.le.trans(Nat.add(n, a), Ar.Top(ss), Total(q), K.p2.snd(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), Ar.Top(ss)), k), t))

def inner(+a: Nat, +n: Nat, +b: Nat, +k: Nat, +t: Nat, +h: Gc.Le(Nat.add(n, a), t), +le: Gc.Le(Nat.add(k, b), n)) -> Gc.Le(Nat.add(k, Nat.add(b, a)), t):
  K.le.trans(Nat.add(k, Nat.add(b, a)), Nat.add(n, a), t, Li.le([a, n, b, k], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, (le, Unit{}), {==}), h)

# a word of the piece is none of the record
def beside(+id: Nat, +a: Nat, +n: Nat, +k: Nat, +lt: Gc.Le(1n+k, n), h: Gc.Alt(Gc.Le(Nat.add(6n, id), a), Gc.Le(Nat.add(n, a), id))) -> Gc.Alt(Gc.Le(6n+id, Nat.add(k, a)), Gc.Le(1n+Nat.add(k, a), id)):
  match h:
    case Inl{+e}:
      Inl{K.le.trans(6n+id, a, Nat.add(k, a), e, K.le.right(k, a))}
    case Inr{+e}:
      Inr{K.le.trans(1n+Nat.add(k, a), Nat.add(n, a), id, Li.le([a, n, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, (lt, Unit{}), {==}), e)}

def record.areas(+two: Nat, +id: Nat, +q: Nat, +fq: Wa.Fits16(q), +sm: Sw.Small(two), h: Gc.And(Gc.Le(4n, id), Gc.Le(Nat.add(6n, id), Total(q)))) -> A.Areas.fine(O.Areas(Ln.Halves(two), id)):
  (+lo, +hi) = h
  (({==}, {==}), ((Ar.slice.apart(two, sm), ({==}, Unit{})), ((Ar.slice.fits(two, sm), {==}), (({==}, Unit{}), (Ar.mem.fits(id, 6n, 12, Total(q), {==}, hi, lo, fits8(Total(q), q, fq, K.le.refl(Total(q)))), (Unit{}, Unit{}))))))

def watch.areas(+two: Nat, +a: Nat, +q: Nat, +fq: Wa.Fits16(q), +sm: Sw.Small(two), +lo: Gc.Le(4n, a), +hi: Gc.Le(Nat.add(960n, a), Total(q))) -> A.Areas.fine(Tt.Areas(Ln.Halves(two), a)):
  (({==}, {==}), ((Ar.slice.apart(two, sm), ({==}, Unit{})), ((Ar.slice.fits(two, sm), {==}), (({==}, Unit{}), (Ar.mem.fits(a, 960n, 1920, Total(q), {==}, hi, lo, fits8(Total(q), q, fq, K.le.refl(Total(q)))), (Unit{}, Unit{}))))))

# an address that is not 0
def not.zero.if(q: Bool, +x: Nat, +f: {Nu.fits(Nm.n32(), x) == True{} : Bool}, +lo: Gc.Le(1n, x), +e: {U32.is_eq(Gr.U(x), 0) == q : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +z = {Equal.trans(Nat, x, U32.to_nat(Gr.U(x)), 0n, Equal.sym(Nat, U32.to_nat(Gr.U(x)), x, Nu.fits.eq(Nm.n32(), x, f)), Equal.cong(U32, Nat, v => U32.to_nat(v), Gr.U(x), 0, Q.eq.of(Gr.U(x), 0, e))) : {x == 0n : Nat}}
      K.ff({True{} == False{} : Bool}, (%z : Gc.Le(1n, _); lo))

def address(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +lo: Gc.Le(1n, a), +hi: Gc.Le(a, Total(q))) -> {U32.is_ne(Cd.Low8(a), 0) == True{} : Bool}:
  %En.low8(a) : {U32.is_ne(_, 0) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(S.Bytes(a), 0), False{}, not.zero.if(U32.is_eq(S.Bytes(a), 0), Nat.mul(8n, a), fits8(a, q, fq, hi), K.le.trans(1n, a, Nat.mul(8n, a), lo, K.le.add(a, Nat.mul(7n, a))), {==})) : {Bool.not(_) == True{} : Bool}
  {==}

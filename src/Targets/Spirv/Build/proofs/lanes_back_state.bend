# What the state says of the first lane that is away, for the way back
# ===================================================================
#
# Seen of ./lanes_back_arrives.bend from the clauses of N.Root.parks, S.Cells.fine, N.Cells.real and Se.Cells.told. bs: the buffers of now, v: the view of the slice of the first lane; m, ks: the memory of the parked place and the shown
# cells that the lane may see; u: the buffers of the lane as it parked; w: those behind its jump, for which the state says that all of m is there.
# NAMED PREMISES: u and w have the same cells, as a jump writes none; and the word of the arrays of m is one of the arrays (Flat.told).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/park_among.bend as Am
import ../../Machine/proofs/park_away.bend as Aw
import ../../Machine/proofs/park_back.bend as Bk
import ../../Machine/proofs/park_home.bend as Ho
import ../../Machine/proofs/park_kept.bend as Pt
import ../../Machine/proofs/park_out.bend as Po
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/park_regs.bend as Re
import ../../Machine/proofs/park_round.bend as Ro
import ../../Machine/proofs/park_rows.bend as Pr
import ../../Machine/proofs/park_show.bend as Sw
import ../../Machine/proofs/park_top.bend as Tq
import ../../Machine/proofs/park_turn.bend as Tu
import ../../Machine/proofs/park_twin.bend as Tw
import ../../Machine/proofs/park_whole.bend as Pk
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/passes_step.bend as Ps
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_stack.bend as Sk
import ./lanes_clean_code.bend as Cc
import ./lanes_atop.bend as At
import ./lanes_back_last.bend as La
import ./lanes_back_clean.bend as Cn
import ./lanes_back_place.bend as Bp
import ./lanes_enter_control.bend as Ec
import ./lanes_top.bend as Tp
import ./lanes_steps.bend as T
import ./lanes_now.bend as Nw
import ./lanes_places.bend as Pl
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_sees.bend as Se
import ./lanes_topped.bend as Td2
import ./lanes_back_memory.bend as Bm
import ./lanes_waiting.bend as Wt
import ./lanes_back_top.bend as Tb
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Link/proofs/state.bend as Ls
import ./lanes_back_waits.bend as Bw
import ./lanes_looks.bend as Lk
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_back_arrives.bend as Av
import ./lanes_kept.bend as Ke
import ../../Machine/proofs/slice.bend as Sc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../tuning.bend as Tune

def MU() -> Data:
  Maybe<&2, U32>

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

# The end of a list of places
# ---------------------------

def ends.of(ks: H.Spots(), +q: Nat, h: A.Within(ks, 0n, P(q))) -> Bm.Ends(q, ks):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, l}, more}:
      (l, ends.of(rest, q, more))

def apart.end(js: H.Spots(), +ks: H.Spots(), +ls: H.Spots(), h: A.Apart(List.append(&2, Gc.Spot, js, ks), ls)) -> A.Apart(ks, ls):
  match js h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, more}:
      apart.end(rest, ks, ls, more)

def told.end(js: H.Spots(), +ks: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, h: Se.Spots.told(List.append(&2, Gc.Spot, js, ks), n, ms, m, v)) -> Se.Spots.told(ks, n, ms, m, v):
  match js h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, more}:
      told.end(rest, ks, n, ms, m, v, more)

def told.start(js: H.Spots(), +ks: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, h: Se.Spots.told(List.append(&2, Gc.Spot, js, ks), n, ms, m, v)) -> Se.Spots.told(js, n, ms, m, v):
  match js h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, more}:
      (x, told.start(rest, ks, n, ms, m, v, more))

# The words of a place in two memories and two buffers
# ----------------------------------------------------

def word.same(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Se.Word.told(q, n, ms, u, a)) -> Se.Word.told(q, n, ms, v, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w} h:
      Se.has.same(Lw.Marked(n, ms), w, u, v, a, e, h)

def words.same(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(u, v, 1), h: Se.Words.told(k, n, ms, m, u, a)) -> Se.Words.told(k, n, ms, m, v, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, more}:
      (word.same(Nt.Wds.get(m, a), n, ms, u, v, a, e, x), words.same(p, n, ms, m, u, v, 1n+a, e, more))

def spots.same(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +v: Mm.Buffers, +e: Sc.Buffer.same(u, v, 1), h: Se.Spots.told(ps, n, ms, m, u)) -> Se.Spots.told(ps, n, ms, m, v):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{x, more}:
      (words.same(k, n, ms, m, u, v, a, e, x), spots.same(rest, n, ms, m, u, v, e, more))

# from what a word is, with the blank word where the memory has none, back to the clause
def told.back(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +a: Nat, h: Lw.Has(n, ms, Maybe.default(&2, Nt.Wd, q, Nt.Wd.raw{Nil{}}), v, 1, a)) -> Se.Word.told(q, n, ms, v, a):
  match q h:
    case None{} _:
      Unit{}
    case Some{_} h:
      h

def word.mem(+n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +m: H.Mem(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +a: Nat, le: Gc.Le(1n+a, P(q)), +e: {Nt.Mem.get(m, a) == Nt.Mem.get(m0, a) : Nt.Wd}, h: Se.Word.told(Nt.Wds.get(m0, a), n, ms, v, a)) -> Se.Word.told(Nt.Wds.get(m, a), n, ms, v, a):
  told.back(Nt.Wds.get(m, a), n, ms, v, a, (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(m0, a), e) : Lw.Has(n, ms, _, v, 1, a); Lk.told.word(Nt.Wds.get(m0, a), n, ms, v, a, Wa.blank(n, ms, v, q, a, fq, pg, le), h)))

def con.head(+x: Nt.Wd, +y: Nt.Wd, +xs: H.Mem(), +ys: H.Mem(), h: {Con{x, xs} == Con{y, ys} : H.Mem()}) -> {x == y : Nt.Wd}:
  Equal.cong(H.Mem(), Nt.Wd, z => Maybe.default(&2, Nt.Wd, Nt.Wds.get(z, 0n), Nt.Wd.raw{Nil{}}), Con{x, xs}, Con{y, ys}, h)

def Tail(xs: H.Mem()) -> H.Mem():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

def words.mem(k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +m: H.Mem(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +a: Nat, +le: Gc.Le(Nat.add(k, a), P(q)), +e: {Hp.Mem.words(k, m, a) == Hp.Mem.words(k, m0, a) : H.Mem()}, h: Se.Words.told(k, n, ms, m0, v, a)) -> Se.Words.told(k, n, ms, m, v, a):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{x, more}:
      +t1 = {Hp.Mem.words(p, m, 1n+a) : H.Mem()}
      +t2 = {Hp.Mem.words(p, m0, 1n+a) : H.Mem()}
      +w1 = {Nt.Mem.get(m, a) : Nt.Wd}
      +w2 = {Nt.Mem.get(m0, a) : Nt.Wd}
      (word.mem(n, ms, m0, m, v, q, fq, pg, a, K.le.trans(1n+a, 1n+Nat.add(p, a), P(q), K.le.right(p, a), le), con.head(w1, w2, t1, t2, e), x),
        words.mem(p, n, ms, m0, m, v, q, fq, pg, 1n+a, Wa.up(z => Gc.Le(z, P(q)), p, a, le), Equal.cong(H.Mem(), H.Mem(), z => Tail(z), Con{w1, t1}, Con{w2, t2}, e), more))

# LEMMA: m has the words of m0 at the places ps
def spots.mem(ps: H.Spots(), +n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +m: H.Mem(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), en: Bm.Ends(q, ps), e: Hp.Spots.same(ps, m0, m), h: Se.Spots.told(ps, n, ms, m0, v)) -> Se.Spots.told(ps, n, ms, m, v):
  match ps en e h:
    case Nil{} _ _ _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{+l, ls} Tuple{+x, xs} Tuple{y, ys}:
      (words.mem(k, n, ms, m0, m, v, q, fq, pg, a, l, x, y), spots.mem(rest, n, ms, m0, m, v, q, fq, pg, ls, xs, ys))

# The list of the lane
# --------------------

# all words of m are in the cells of w: so those of the list are in u
def list.told(+k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +w: Mm.Buffers, +u: Mm.Buffers, +a: Nat, +e: Sc.Buffer.same(w, u, 1), +h: Lw.Words(m, n, ms, w, 1, 0n)) -> Se.Words.told(k, n, ms, m, u, a):
  Se.words.told(k, n, ms, m, w, u, a, e, h)

def watched(xs: List<&2, S.Frames()>, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: Nw.Watched.at(xs, m, y, shown, a, w, n)) -> S.Watched.at(xs, m, y, shown, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{x, _}, more}:
      (x, watched(rest, m, y, shown, 1n+a, w, n, more))

# the high halves, where the state says them
def High.now(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +v: Mm.Buffers) -> Data:
  +s = {S.Space{start, lim, Nat.add(960n, b), old, r, y} : S.Space}
  Gc.And({Me.Read(v, 1, U32.add(Ls.At(Nat.sub(S.Space.watch(s, 0n), 1n)), 1)) == Some{0} : MU()}, {Me.Read(v, 1, U32.add(Ls.At(S.Space.watch(s, 958n)), 1)) == Some{0} : MU()})

def highs(+start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +v: Mm.Buffers, h: High.now(start, lim, b, old, r, y, v)) -> Gc.And(Bm.High(v, b), Bm.High(v, Td2.Late(b))):
  (e, f) = h
  ((%At.spot.count(b) : Bm.High(v, _); e), (%At.spot.late(b) : Bm.High(v, _); f))

# The shown cells
# ---------------

# all shown cells are apart from the list of the lane. js: those that came since it parked
def shown.apart(+y: Rt.Layout, +m0: H.Mem(), +js: H.Spots(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss})) -> A.Apart(ks, Wa.Area(s)):
  +shown = {List.append(&2, Gc.Spot, js, ks) : H.Spots()}
  +all = S.Spaces.spans(ss, y)
  +r = A.are.app(shown, A.app(notes, all), A.places.are(y, m0, shown, notes, ss, fine))
  +ba = Wa.snd(A.Apart(shown, notes), A.Apart(shown, all), A.apart.right(shown, notes, all, Wa.snd(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r)))
  apart.end(js, ks, Wa.Area(s), Wa.first(y, shown, s, A.spans.of(ss, y, l, s, shown, e, ba)))

# LEMMA inside: the shown cells end before the buffer does
def inside(+shown: H.Spots(), +more: H.Spots(), +bs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +e: Sc.Buffer.same(v, bs, 1), h: Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : MU()}, A.Within(A.app(shown, more), 0n, U32.to_nat(U32.shrn(n, 1n)))))) -> A.Within(shown, 0n, P(q)):
  (+n, (+z, w)) = h
  +c = U32.mul(U32.from_nat(q), 16384)
  +en = {K.some.inj(U32, c, n, Equal.trans(MU(), Some{c}, W.Size(v, 1), Some{n}, Equal.sym(MU(), W.Size(v, 1), Some{c}, pg), Equal.trans(MU(), W.Size(v, 1), W.Size(bs, 1), Some{n}, Ke.size.same(bs, v, e), z))) : {c == n : U32}}
  %Ke.pages(q, fq) : A.Within(shown, 0n, _)
  %Equal.sym(U32, c, n, en) : A.Within(shown, 0n, U32.to_nat(U32.shrn(_, 1n)))
  Ke.left(shown, more, 0n, U32.to_nat(U32.shrn(n, 1n)), w)

def within.end(js: H.Spots(), +ks: H.Spots(), +lo: Nat, +hi: Nat, h: A.Within(List.append(&2, Gc.Spot, js, ks), lo, hi)) -> A.Within(ks, lo, hi):
  match js h:
    case Nil{} h:
      h
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, more}:
      within.end(rest, ks, lo, hi, more)

def real.of(+y: Rt.Layout, +bs: Mm.Buffers, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, h: Nw.Cells.real(y, bs, S.Cells{m0, shown, notes, ss})) -> Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : MU()}, A.Within(A.app(shown, A.app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(n, 1n))))):
  (_, x) = h
  x

# what is told of the bottom frame and of the shown cells
def seen.told(+n: Lr.Nums, +ms: Lw.Marks(), +m0: H.Mem(), +m: H.Mem(), +js: H.Spots(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +en: Bm.Ends(q, Con{Se.Bottom(), ks}), +e: Sc.Buffer.same(bs, v, 1), +sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m0, m),
  h: Se.Cells.told(n, ms, bs, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss})) -> Se.Spots.told(Con{Se.Bottom(), ks}, n, ms, m, v):
  (t, more) = h
  spots.mem(Con{Se.Bottom(), ks}, n, ms, m0, m, v, q, fq, pg, en, sm, spots.same(Con{Se.Bottom(), ks}, n, ms, m0, bs, v, e, (t, told.end(js, ks, n, ms, m0, bs, told.start(List.append(&2, Gc.Spot, js, ks), notes, n, ms, m0, bs, more)))))

def paired(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +v: Mm.Buffers, +ks: H.Spots(), f: Se.Words.told(1n, n, ms, m, v, 1n), h: Se.Spots.told(Con{Se.Bottom(), ks}, n, ms, m, v)) -> Se.Spots.told(Con{Bm.Flat.spot(), Con{Se.Bottom(), ks}}, n, ms, m, v):
  (f, h)

# LEMMA seen
def seen(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +m0: H.Mem(), +m: H.Mem(), +js: H.Spots(), +ks: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +ly: S.Lay, +bs: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +q: Nat, +wd: Nt.Wd, +deep: Nat,
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +l4: Gc.Le(4n, P(q)), +e1: Sc.Buffer.same(v, bs, 1), +of: A.Of(ss, 0n, S.Space{start, lim, Nat.add(960n, b), old, r, ly}), +fine: S.Cells.fine(y, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}), +real: Nw.Cells.real(y, bs, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}), +ct: Se.Cells.told(n, ms, bs, S.Cells{m0, List.append(&2, Gc.Spot, js, ks), notes, ss}),
  +hi: High.now(start, lim, b, old, r, ly, v), +sm: Hp.Spots.same(Con{Se.Bottom(), ks}, m0, m), +wa: Nw.Waits.at(u, two, None{}, es, id), +hw: Lw.Words(m, n, ms, w, 1, 0n), +ew: Sc.Buffer.same(w, u, 1), +fl: Se.Words.told(1n, n, ms, m, v, 1n), +wt: Nw.Watched.at(Bw.Frames(es, gs), m, Bm.Empty.lay(), ks, 1n+b, wd, deep)) ->
  Av.Seen(es, id, gs, two, b, q, u, v, n, ms, ks, m):
  +shown = {List.append(&2, Gc.Spot, js, ks) : H.Spots()}
  +en = {ends.of(ks, q, within.end(js, ks, 0n, P(q), inside(shown, A.app(notes, S.Spaces.spans(ss, y)), bs, v, q, fq, pg, e1, real.of(y, bs, m0, shown, notes, ss, real)))) : Bm.Ends(q, ks)}
  +ap = {(%Nl.sub.none(b) : A.Apart(ks, [Gc.Spot{_, S.Watch.words()}]); shown.apart(y, m0, js, ks, notes, ss, 0n, S.Space{start, lim, Nat.add(960n, b), old, r, ly}, of, fine)) : A.Apart(ks, [Gc.Spot{b, 960n}])}
  (highs(start, lim, b, old, r, ly, v, hi), ((paired(n, ms, m, v, ks, fl, seen.told(n, ms, m0, m, js, ks, notes, ss, bs, v, q, fq, pg, (l4, en), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e1), sm, ct)), list.told(1n+Bw.Len(es), n, ms, m, w, u, 1n+b, ew, hw)),
    ((en, ap), (watched(Bw.Frames(es, gs), m, Bm.Empty.lay(), ks, 1n+b, wd, deep, wt), wa))))

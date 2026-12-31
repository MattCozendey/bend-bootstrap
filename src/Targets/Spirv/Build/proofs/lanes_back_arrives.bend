# From the parked place to the call beside
# =========================================
#
# The whole last pass of the way back, from the words that the state gives: what the lane sees of the memory of now (Se.Spots.told at the shown cells ks), what it had in its own words when it parked (u), and the words of the place.
# LEMMA arrives: the pass ends, and the lane is Waiting on the buffers of now.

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

def Vals() -> Data:
  List<&2, U32>

def MU() -> Data:
  Maybe<&2, U32>

def P(+q: Nat) -> Nat:
  Q.times2(13n, q)

# What the pass leaves in the cells
# ---------------------------------

# LEMMA cells: a word outside of the list of the lane is as before
def cells(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +x: Nat, +fx: Pc.Fits(x), o: Ho.Beside(Sk.Slots(b), x)) -> {Me.Read(Tb.Cleaned(p, two, a, b, start, lim, old, v), 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}:
  +g = Tb.Placed(p, two, a, b, v)
  Equal.trans(MU(), Me.Read(Tb.Cleaned(p, two, a, b, start, lim, old, v), 1, Gr.U(x)), Me.Read(g, 1, Gr.U(x)), Me.Read(v, 1, Gr.U(x)),
    St.kept(Cn.Stores(two, start, lim, old), g, 1, Gr.U(x), Cn.there(two, start, lim, old, g, Tb.room0(p, two, a, b, v, hm)), {==}), La.mem(p, two, a, Sk.Slots(b), v, hm, x, fx, o))

def returned.list(+two: Nat, +a: Nat, +r: Nat, +xs: Le.Sets(), +u: Mm.Buffers, +m: Mm.Buffers, h: Ho.Returned(two, a, r, xs, u, m)) -> Am.Both(16n, m, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r):
  (_, (x, _)) = h
  x

def cleaned.list(j: Nat, +two: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +g: Mm.Buffers, +sl: Po.Slice(two, g)) -> Am.Both(j, Cn.Cleaned(two, start, lim, old, g), 1, Sk.Slots(b), g, 1, Sk.Slots(b)):
  match j:
    case 0n:
      Unit{}
    case 1n+(+i):
      (St.kept(Cn.Stores(two, start, lim, old), g, 1, Gr.U(Nat.add(Sk.Slots(b), i)), Cn.there(two, start, lim, old, g, sl), {==}), cleaned.list(i, two, b, start, lim, old, g, sl))

# LEMMA list: the list of the lane is the one that it had
def list(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +start: Nat, +lim: Nat, +old: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v), +pl: Aw.Place(two, a, Sk.Slots(b), Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), u, v), +en: Ro.Ends(p, two)) ->
  Am.Both(16n, Tb.Cleaned(p, two, a, b, start, lim, old, v), 1, Sk.Slots(b), u, 1, Sk.Slots(b)):
  +r = Sk.Slots(b)
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), r, v, gd) : Pk.Memory(two, a, r, v)}
  +m = La.Framed(p, two, a, v)
  +mm = {La.framed.memory(p, two, a, r, v, hm) : Pk.Memory(two, a, r, m)}
  +g = Tb.Placed(p, two, a, b, v)
  +xs = {Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc) : Le.Sets()}
  +rt = {Ho.returned(p, two, a, r, xs, u, v, m, Pk.eight.fill(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), La.rooms(two, a, r, v, hm), La.size.of(two, a, r, v, hm), en, pl, Am.near.refl(two, a, m)) : Ho.Returned(two, a, r, xs, u, m)}
  Am.both.trans(16n, Tb.Cleaned(p, two, a, b, start, lim, old, v), 1, r, g, 1, r, u, 1, r, cleaned.list(16n, two, b, start, lim, old, g, Tb.room0(p, two, a, b, v, hm)),
    Am.both.trans(16n, g, 1, r, m, 1, Nat.add(Pr.Note1(two, a), 16n), u, 1, r, Ho.again.roots(16n, two, a, r, m, mm, Ho.away.of(two, a, Nat.add(960n, b), r, Ho.ground.note(two, a, Nat.add(960n, b), r, v, gd)), {==}), returned.list(two, a, r, xs, u, m, rt)))

# The words of 64 bits
# --------------------

# all cells but the list are the same in v and c
def Same(+b: Nat, +v: Mm.Buffers, +c: Mm.Buffers) -> Type:
  @+x: Nat -> @+fx: Pc.Fits(x) -> Ho.Beside(Sk.Slots(b), x) -> {Me.Read(c, 1, Gr.U(x)) == Me.Read(v, 1, Gr.U(x)) : MU()}

# the word i of 64 bits has the same halves
def Both(+v: Mm.Buffers, +c: Mm.Buffers, +i: Nat) -> Data:
  K.P2({Me.Read(c, 1, Gr.U(Nat.double(i))) == Me.Read(v, 1, Gr.U(Nat.double(i))) : MU()}, {Me.Read(c, 1, Gr.U(1n+Nat.double(i))) == Me.Read(v, 1, Gr.U(1n+Nat.double(i))) : MU()})

def high.is(+i: Nat) -> {U32.add(Ls.At(i), 1) == Gr.U(1n+Nat.double(i)) : U32}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.add(_, 1) == Gr.U(1n+Nat.double(i)) : U32}
  Gr.eq([Nat.double(i)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.k{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def low.eq(+v: Mm.Buffers, +c: Mm.Buffers, +i: Nat, +x: U32, h: Both(v, c, i), a: {Me.Read(v, 1, Ls.At(i)) == Some{x} : MU()}) -> {Me.Read(c, 1, Ls.At(i)) == Some{x} : MU()}:
  (e, _) = h
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(c, 1, _) == Some{x} : MU()}
  Equal.trans(MU(), Me.Read(c, 1, Gr.U(Nat.double(i))), Me.Read(v, 1, Gr.U(Nat.double(i))), Some{x}, e, (%Ls.at.u(i) : {Me.Read(v, 1, _) == Some{x} : MU()}; a))

def high.eq(+v: Mm.Buffers, +c: Mm.Buffers, +i: Nat, +x: U32, h: Both(v, c, i), a: {Me.Read(v, 1, U32.add(Ls.At(i), 1)) == Some{x} : MU()}) -> {Me.Read(c, 1, U32.add(Ls.At(i), 1)) == Some{x} : MU()}:
  (_, e) = h
  %Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), high.is(i)) : {Me.Read(c, 1, _) == Some{x} : MU()}
  Equal.trans(MU(), Me.Read(c, 1, Gr.U(1n+Nat.double(i))), Me.Read(v, 1, Gr.U(1n+Nat.double(i))), Some{x}, e, (%high.is(i) : {Me.Read(v, 1, _) == Some{x} : MU()}; a))

def word(q: Maybe<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +c: Mm.Buffers, +i: Nat, +e: Both(v, c, i), h: Se.Word.told(q, n, ms, v, i)) -> Se.Word.told(q, n, ms, c, i):
  match q h:
    case None{} _:
      Unit{}
    case Some{+w} Tuple{+lo, Tuple{+hi, Tuple{z, Tuple{x, y}}}}:
      (lo, (hi, (z, (low.eq(v, c, i, lo, e, x), high.eq(v, c, i, hi, e, y)))))

# Fits
def fits(+q: Nat, +i: Nat, +fq: Wa.Fits16(q), le: Gc.Le(1n+i, P(q))) -> K.P2(Pc.Fits(Nat.double(i)), Pc.Fits(1n+Nat.double(i))):
  +f = {D0.fits.times2(1n, Nu.n31(), 1n+i, Wa.fits31(1n+i, q, fq, le)) : Pc.Fits(Nat.double(1n+i))}
  (N.fits.le(Nu.n32(), Nat.double(i), Nat.double(1n+i), Li.le([i], [], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), f), N.fits.le(Nu.n32(), 1n+Nat.double(i), Nat.double(1n+i), Li.le([i], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Unit{}, {==}), f))

# the n words from a on are none of the eight of the list
def Off(+b: Nat, +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(n, a), 1n+b), Gc.Le(9n+b, a))

def beside.low(+b: Nat, +i: Nat, +x: Nat, +l: Gc.Le(1n+i, 1n+b), +e: Gc.Le(x, 1n+Nat.double(i))) -> Ho.Beside(Sk.Slots(b), x):
  %Bp.twice(1n+b) : Gc.Alt(Gc.Le(1n+x, _), Gc.Le(Nat.add(_, 16n), x))
  Inl{K.le.trans(1n+x, 2n+Nat.double(i), Nat.double(1n+b), e, Li.le([i, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, (l, (l, Unit{})), {==}))}

def beside.high(+b: Nat, +i: Nat, +x: Nat, +l: Gc.Le(9n+b, i), +e: Gc.Le(Nat.double(i), x)) -> Ho.Beside(Sk.Slots(b), x):
  %Bp.twice(1n+b) : Gc.Alt(Gc.Le(1n+x, _), Gc.Le(Nat.add(_, 16n), x))
  Inr{K.le.trans(Nat.add(Nat.double(1n+b), 16n), Nat.double(i), x, Li.le([i, b], [Li.Two{Li.E.a{Li.E.k{9n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{9n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{16n}}, Li.E.d{Li.E.v{0n}}, (l, (l, Unit{})), {==}), e)}

def beside(+b: Nat, +i: Nat, h: Off(b, i, 1n)) -> K.P2(Ho.Beside(Sk.Slots(b), Nat.double(i)), Ho.Beside(Sk.Slots(b), 1n+Nat.double(i))):
  match h:
    case Inl{+l}:
      (beside.low(b, i, Nat.double(i), l, K.le.succ(Nat.double(i), Nat.double(i), K.le.refl(Nat.double(i)))), beside.low(b, i, 1n+Nat.double(i), l, K.le.refl(1n+Nat.double(i))))
    case Inr{+l}:
      (beside.high(b, i, Nat.double(i), l, K.le.refl(Nat.double(i))), beside.high(b, i, 1n+Nat.double(i), l, K.le.succ(Nat.double(i), Nat.double(i), K.le.refl(Nat.double(i)))))

def both.of(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +i: Nat, f: K.P2(Pc.Fits(Nat.double(i)), Pc.Fits(1n+Nat.double(i))), o: K.P2(Ho.Beside(Sk.Slots(b), Nat.double(i)), Ho.Beside(Sk.Slots(b), 1n+Nat.double(i)))) ->
  Both(v, Tb.Cleaned(p, two, a, b, start, lim, old, v), i):
  (+f0, +f1) = f
  (o0, o1) = o
  (cells(p, two, a, b, start, lim, old, v, hm, Nat.double(i), f0, o0), cells(p, two, a, b, start, lim, old, v, hm, 1n+Nat.double(i), f1, o1))

# LEMMA both
def both(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +q: Nat, +i: Nat, +fq: Wa.Fits16(q), le: Gc.Le(1n+i, P(q)), o: Off(b, i, 1n)) -> Both(v, Tb.Cleaned(p, two, a, b, start, lim, old, v), i):
  both.of(p, two, a, b, start, lim, old, v, hm, i, fits(q, i, fq, le), beside(b, i, o))

def off.first(+b: Nat, +a: Nat, +n: Nat, h: Off(b, a, 1n+n)) -> Off(b, a, 1n):
  match h:
    case Inl{l}:
      Inl{K.le.trans(1n+a, 1n+Nat.add(n, a), 1n+b, K.le.right(n, a), l)}
    case Inr{l}:
      Inr{l}

def off.rest(+b: Nat, +a: Nat, +n: Nat, h: Off(b, a, 1n+n)) -> Off(b, 1n+a, n):
  match h:
    case Inl{l}:
      Inl{Wa.up(z => Gc.Le(z, 1n+b), n, a, l)}
    case Inr{l}:
      Inr{K.le.succ(9n+b, a, l)}

def words(k: Nat, +p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +q: Nat, +fq: Wa.Fits16(q), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +i: Nat, +le: Gc.Le(Nat.add(k, i), P(q)), +o: Off(b, i, k), h: Se.Words.told(k, n, ms, m, v, i)) ->
  Se.Words.told(k, n, ms, m, Tb.Cleaned(p, two, a, b, start, lim, old, v), i):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+j) Tuple{x, more}:
      (word(Nt.Wds.get(m, i), n, ms, v, Tb.Cleaned(p, two, a, b, start, lim, old, v), i, both(p, two, a, b, start, lim, old, v, hm, q, i, fq, K.le.trans(1n+i, 1n+Nat.add(j, i), P(q), K.le.right(j, i), le), off.first(b, i, j, o)), x),
        words(j, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m, 1n+i, Wa.up(z => Gc.Le(z, P(q)), j, i, le), off.rest(b, i, j, o), more))

def Offs(+b: Nat, ks: H.Spots()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Off(b, a, n), Offs(b, rest))

# LEMMA spots: what the lane sees of the cells is as before
def spots(ks: H.Spots(), +p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +q: Nat, +fq: Wa.Fits16(q), +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), le: Bm.Ends(q, ks), o: Offs(b, ks), h: Se.Spots.told(ks, n, ms, m, v)) ->
  Se.Spots.told(ks, n, ms, m, Tb.Cleaned(p, two, a, b, start, lim, old, v)):
  match ks le o h:
    case Nil{} _ _ _:
      Unit{}
    case Con{Gc.Spot{+i, +k}, +rest} Tuple{+l, ls} Tuple{+f, fs} Tuple{x, xs}:
      (words(k, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m, i, l, f, x), spots(rest, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m, ls, fs, xs))

# the shown cells are apart from the 960 words of the lane
def off.area(+b: Nat, +a: Nat, +n: Nat, h: Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(960n+b, a))) -> Off(b, a, n):
  match h:
    case Inl{l}:
      Inl{K.le.succ(Nat.add(n, a), b, l)}
    case Inr{l}:
      Inr{K.le.trans(9n+b, 960n+b, a, Li.le([b], [], Li.E.a{Li.E.k{9n}, Li.E.v{0n}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, Unit{}, {==}), l)}

def offs.go(ks: H.Spots(), +b: Nat, h: A.Apart(ks, [Gc.Spot{b, 960n}])) -> Offs(b, ks):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{x, _}, more}:
      (off.area(b, a, n, x), offs.go(rest, b, more))

def offs(+ks: H.Spots(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, h: A.Apart(ks, Wa.Area(Bw.Mid(start, lim, b, old, r)))) -> Offs(b, ks):
  offs.go(ks, b, (%Nl.sub.none(b) : A.Apart(ks, [Gc.Spot{_, S.Watch.words()}]); h))

# The words of the list
# ---------------------

def slot(+b: Nat, +j: Nat, +s: Nat) -> {Nat.add(Sk.Slots(b), Nat.add(s, Nat.double(j))) == Nat.add(s, Nat.double(Nat.add(j, 1n+b))) : Nat}:
  +e = Nat.add(j, 1n+b)
  %Equal.sym(Nat, Nat.double(j), Nat.mul(2n, j), Bp.twice(j)) : {Nat.add(Sk.Slots(b), Nat.add(s, _)) == Nat.add(s, Nat.double(e)) : Nat}
  %Equal.sym(Nat, Nat.double(e), Nat.mul(2n, e), Bp.twice(e)) : {Nat.add(Sk.Slots(b), Nat.add(s, Nat.mul(2n, j))) == Nat.add(s, _) : Nat}
  Li.lineq([b, j, s], Li.Ex.add{Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}}, {==})

def Row(+b: Nat, +u: Mm.Buffers, +c: Mm.Buffers) -> Data:
  Am.Both(16n, c, 1, Sk.Slots(b), u, 1, Sk.Slots(b))

def list.half(+b: Nat, +j: Nat, +s: Nat, +u: Mm.Buffers, +c: Mm.Buffers, +l: Gc.Le(1n+Nat.add(s, Nat.double(j)), 16n), h: Row(b, u, c)) -> {Me.Read(c, 1, Gr.U(Nat.add(s, Nat.double(Nat.add(j, 1n+b))))) == Me.Read(u, 1, Gr.U(Nat.add(s, Nat.double(Nat.add(j, 1n+b))))) : MU()}:
  %slot(b, j, s) : {Me.Read(c, 1, Gr.U(_)) == Me.Read(u, 1, Gr.U(_)) : MU()}
  Am.both.at(16n, Nat.add(s, Nat.double(j)), c, 1, Sk.Slots(b), u, 1, Sk.Slots(b), h, l)

def half.few(+j: Nat, +l: Gc.Le(1n+j, 8n)) -> Gc.Le(2n+Nat.double(j), 16n):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{16n}, (l, (l, Unit{})), {==})

# LEMMA told: the first words of the list, from the ones that the lane had
def told(k: Nat, +j: Nat, +b: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +u: Mm.Buffers, +c: Mm.Buffers, +l: Gc.Le(Nat.add(k, j), 8n), +w: Row(b, u, c), h: Se.Words.told(k, n, ms, m, u, Nat.add(j, 1n+b))) -> Se.Words.told(k, n, ms, m, c, Nat.add(j, 1n+b)):
  match k h:
    case 0n _:
      Unit{}
    case 1n+(+i) Tuple{x, more}:
      +l1 = {half.few(j, K.le.trans(1n+j, 1n+Nat.add(i, j), 8n, K.le.right(i, j), l)) : Gc.Le(2n+Nat.double(j), 16n)}
      +a = Nat.add(j, 1n+b)
      (word(Nt.Wds.get(m, a), n, ms, u, c, a, (list.half(b, j, 0n, u, c, Wa.before(1n+Nat.double(j), 16n, l1), w), list.half(b, j, 1n, u, c, l1, w)), x), told(i, 1n+j, b, n, ms, m, u, c, Wa.up(z => Gc.Le(z, 8n), i, j, l), w, more))

# LEMMA high: the two high halves are as before, as neither word is in the list
def high(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +q: Nat, +fq: Wa.Fits16(q), +i: Nat, le: Gc.Le(1n+i, P(q)), o: Off(b, i, 1n), h: Bm.High(v, i)) -> Bm.High(Tb.Cleaned(p, two, a, b, start, lim, old, v), i):
  high.eq(v, Tb.Cleaned(p, two, a, b, start, lim, old, v), i, 0, both(p, two, a, b, start, lim, old, v, hm, q, i, fq, le, o), h)

# LEMMA places: all that the memory of ./lanes_back_memory.bend needs of the cells behind Clean. m1 is a memory of now
def places(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +j: Nat, +start: Nat, +lim: Nat, +old: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +hm: Pk.Memory(two, a, Sk.Slots(b), v), +q: Nat, +fq: Wa.Fits16(q), +n: Lr.Nums, +ms: Lw.Marks(), +m1: H.Mem(), +ks: H.Spots(), +hb: Gc.Le(64n, b), +l4: Gc.Le(4n, P(q)), +lj: Gc.Le(1n+j, 8n),
  +w: Row(b, u, Tb.Cleaned(p, two, a, b, start, lim, old, v)), +en: Bm.Ends(q, ks), +os: Offs(b, ks), t: Se.Spots.told(Con{Bm.Flat.spot(), Con{Se.Bottom(), ks}}, n, ms, m1, v), l: Se.Words.told(1n+j, n, ms, m1, u, 1n+b)) -> Se.Spots.told(Bm.Places(b, 1n+j, ks), n, ms, m1, Tb.Cleaned(p, two, a, b, start, lim, old, v)):
  (t1, (t2, t3)) = t
  +o4 = {Inl{K.le.trans(2n, 64n, 1n+b, {==}, K.le.succ(64n, b, hb))} : Off(b, 1n, 1n)}
  (words(1n, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m1, 1n, K.le.trans(2n, 4n, P(q), {==}, l4), o4, t1),
    (words(2n, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m1, 2n, l4, {Inl{K.le.trans(4n, 64n, 1n+b, {==}, K.le.succ(64n, b, hb))} : Off(b, 2n, 2n)}, t2),
      (told(1n+j, 0n, b, n, ms, m1, u, Tb.Cleaned(p, two, a, b, start, lim, old, v), (%Equal.sym(Nat, Nat.add(1n+j, 0n), 1n+j, K.add.zero(1n+j)) : Gc.Le(_, 8n); lj), w, l),
        spots(ks, p, two, a, b, start, lim, old, v, hm, q, fq, n, ms, m1, en, os, t3))))

# LEMMA arrives
# -------------

# the variables that the last pass finds, behind the registers and behind Clean
def Mids(+p: Nat, +two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +ws: Vals()) -> Vals():
  La.Vars(p, two, k, rs, fp, al, ac, pc, ws)

def Homes(+two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vm: Vals()) -> Data:
  K.P2(Le.Room(vm), K.P2(Le.Has.all(Tq.Four(Gr.U(k), Gr.U(k), Gr.U(k), rs), vm), Le.Has.all(Ho.Back.vars(two, k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), vm)))

def knew(+j: Nat, +two: Nat, +old: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vm: Vals(), h: Homes(two, 1n+j, rs, fp, al, ac, pc, vm), ho: S.Vars.has(vm, G.On(), 1)) -> Bw.Knew(j, two, Cn.Vars(two, old, vm)):
  (+rv, ((e, (_, (r, _))), (_, (_, (_, (_, (_, (jo, _)))))))) = h
  +zs = {Cc.Frozen.vars(Cd.Low8(old), Cc.Known(Cn.Rel(two))) : Le.Sets()}
  (Le.room.puts(zs, vm, rv), (Le.knows(zs, vm, G.Rel(), Cn.Rel(two), rv, {==}, {==}), (Le.knows(zs, vm, G.On(), 1, rv, {==}, ho), (Le.knows(zs, vm, G.Ent(), Gr.U(1n+j), rv, {==}, e), (Le.knows(zs, vm, G.Join(), 1, rv, {==}, jo), Le.knows(zs, vm, G.Ripe(), Gr.U(1n+j), rv, {==}, r))))))

# the memory that the lane has then
def Memory(+q: Nat, +b: Nat, +k: Nat, +xs: Vals(), +ks: H.Spots(), +m1: H.Mem()) -> H.Mem():
  Bm.Now(q, b, k, At.Keep(xs), ks, m1)

def Arrived(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +ws: Vals(), +w: Mm.Buffers, +xs: Vals(), +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Nat, +q: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space) -> Data:
  Hp.Ex(Vals(), zs => Hp.Ex(Mm.Buffers, d => Gc.And({Me.Code.run(G.Park.pass(), 0, 0, 0, ws, w) == Some{Me.St{zs, d}} : Maybe<&2, Me.St>}, Wt.Waiting(None{}, es, id, gs, zs, d, n, ms, two, S.Cells{Memory(q, b, 1n+Bw.Len(es), xs, ks, m1), ks, notes, ss}, s))))

def joined(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +u: Mm.Buffers, +v: Mm.Buffers, +ws: Vals(), +w: Mm.Buffers, +xs: Vals(), +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  h: Tb.Ended(p, two, a, b, Bw.Len(es), start, lim, old, Bw.Mid(start, lim, b, old, r), n, v, ws, w, xs), kn: Bw.Knew(Bw.Len(es), two, xs), +en: Bw.Same(two, u, Tb.Cleaned(p, two, a, b, start, lim, old, v)), +wa: Nw.Waits.at(u, two, None{}, es, id), +lj: Gc.Le(1n+Bw.Len(es), 8n),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(Tb.Cleaned(p, two, a, b, start, lim, old, v), q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +e: Bm.High(Tb.Cleaned(p, two, a, b, start, lim, old, v), b), +f: Bm.High(Tb.Cleaned(p, two, a, b, start, lim, old, v), Td2.Late(b)),
  +t: Se.Spots.told(Bm.Places(b, 1n+Bw.Len(es), ks), n, ms, m1, Tb.Cleaned(p, two, a, b, start, lim, old, v)), +ends: Bm.Ends(q, ks), +ap: A.Apart(ks, Wa.Area(Bw.Mid(start, lim, b, old, r))), +wt: S.Watched.at(Bw.Frames(es, gs), m1, Bm.Empty.lay(), ks, 1n+b)) ->
  Arrived(es, id, gs, ws, w, xs, n, ms, two, b, q, ks, m1, notes, ss, Bw.Mid(start, lim, b, old, r)):
  (+us, (+run, ((+ok, +of), (((+fc, +rp), +la), +sp)))) = h
  +c = Tb.Cleaned(p, two, a, b, start, lim, old, v)
  +k = {1n+Bw.Len(es) : Nat}
  +ew = {Equal.cong(St.Stores(), Mm.Buffers, z => St.After(z, c), At.Cs(xs, b, k), Td2.Cs(b, k, At.Keep(xs)), At.cs(xs, b, k)) : {St.After(At.Cs(xs, b, k), c) == St.After(Td2.Cs(b, k, At.Keep(xs)), c) : Mm.Buffers}}
  (Le.Puts(us, xs), (St.After(At.Cs(xs, b, k), c), (run, Bw.waiting(es, id, gs, us, xs, c, St.After(At.Cs(xs, b, k), c), u, n, ms, two, start, lim, b, old, r, q, ks, m1, notes, ss, ew, kn, ok, of, fc, rp, la, sp, en, wa, lj, fq, pg, le, hb, e, f, t, ends, ap, wt))))

# WHAT THE STATE SAYS of the cells that the lane may see. v: the buffers of now, u: those of the lane as it parked, m1: a memory of now
def Seen(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +two: Nat, +b: Nat, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +ks: H.Spots(), +m1: H.Mem()) -> Data:
  Gc.And(Gc.And(Bm.High(v, b), Bm.High(v, Td2.Late(b))), Gc.And(Gc.And(Se.Spots.told(Con{Bm.Flat.spot(), Con{Se.Bottom(), ks}}, n, ms, m1, v), Se.Words.told(1n+Bw.Len(es), n, ms, m1, u, 1n+b)),
    Gc.And(Gc.And(Bm.Ends(q, ks), A.Apart(ks, [Gc.Spot{b, 960n}])), Gc.And(S.Watched.at(Bw.Frames(es, gs), m1, Bm.Empty.lay(), ks, 1n+b), Nw.Waits.at(u, two, None{}, es, id)))))

def Regs(+k0: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd) -> Gc.Regs:
  Tb.Fresh(k0, start, lim, old, end, next)

# what a run of Clean gives beside its end: the entries
def ents(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +vm: Vals(), +start: Nat, +lim: Nat, +old: Nat, +n: Lr.Nums, +s: S.Space, +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v), +pl: Aw.Place(two, a, Sk.Slots(b), Pk.Eight(k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), u, v), +en: Ro.Ends(p, two), +hs: Sw.Slice(two, vm, Tb.Placed(p, two, a, b, v)),
  h: K.P2({Me.Code.run(G.Clean(), 0, 0, 0, vm, Tb.Placed(p, two, a, b, v)) == Some{Me.St{Cn.Vars(two, old, vm), Tb.Cleaned(p, two, a, b, start, lim, old, v)}} : Maybe<&2, Me.St>}, S.Space.at(n, Tb.Cleaned(p, two, a, b, start, lim, old, v), s))) -> Bw.Same(two, u, Tb.Cleaned(p, two, a, b, start, lim, old, v)):
  (cl, _) = h
  Tb.entries(p, two, a, b, k, rs, fp, al, ac, pc, u, v, gd, pl, en, vm, Cn.Vars(two, old, vm), Tb.Cleaned(p, two, a, b, start, lim, old, v), hs, cl)

def rel.of(+two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vm: Vals(), h: Homes(two, k, rs, fp, al, ac, pc, vm)) -> S.Vars.has(vm, G.Rel(), Cn.Rel(two)):
  (_, (_, x)) = h
  Ho.rel.back(two, k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, vm, x)

def room.of(+two: Nat, +k: Nat, +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +vm: Vals(), h: Homes(two, k, rs, fp, al, ac, pc, vm)) -> Le.Room(vm):
  (x, _) = h
  x

def of.seen(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +v: Mm.Buffers, +vm: Vals(), +ws: Vals(), +w: Mm.Buffers, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  h: Tb.Ended(p, two, a, b, Bw.Len(es), start, lim, old, Bw.Mid(start, lim, b, old, r), n, v, ws, w, Cn.Vars(two, old, vm)), kn: Bw.Knew(Bw.Len(es), two, Cn.Vars(two, old, vm)), +en: Bw.Same(two, u, Tb.Cleaned(p, two, a, b, start, lim, old, v)), +row: Row(b, u, Tb.Cleaned(p, two, a, b, start, lim, old, v)), +hm: Pk.Memory(two, a, Sk.Slots(b), v), +lj: Gc.Le(1n+Bw.Len(es), 8n),
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), se: Seen(es, id, gs, two, b, q, u, v, n, ms, ks, m1)) -> Arrived(es, id, gs, ws, w, Cn.Vars(two, old, vm), n, ms, two, b, q, ks, m1, notes, ss, Bw.Mid(start, lim, b, old, r)):
  ((e, f), ((t, l), ((+ends, +ap), (+wt, +wa)))) = se
  +ll = {At.long(b, q, le) : Td2.Long(b, q)}
  +lb = {Td2.long.low(b, q, ll) : Gc.Le(1n+b, P(q))}
  +sl = {Tb.room0(p, two, a, b, v, hm) : Po.Slice(two, Tb.Placed(p, two, a, b, v))}
  +l4 = {K.le.trans(4n, 64n, P(q), {==}, K.le.trans(64n, b, P(q), hb, Wa.before(b, P(q), lb))) : Gc.Le(4n, P(q))}
  joined(p, two, a, b, es, id, gs, u, v, ws, w, Cn.Vars(two, old, vm), start, lim, old, r, n, ms, q, ks, m1, notes, ss, h, kn, en, wa, lj, fq, Tb.pages(p, two, a, b, start, lim, old, v, q, hm, sl, pg), le, hb,
    high(p, two, a, b, start, lim, old, v, hm, q, fq, b, lb, {Inl{K.le.refl(1n+b)} : Off(b, b, 1n)}, e), high(p, two, a, b, start, lim, old, v, hm, q, fq, Td2.Late(b), ll, {Inr{Li.le([b], [], Li.E.a{Li.E.k{9n}, Li.E.v{0n}}, Li.E.a{Li.E.k{959n}, Li.E.v{0n}}, Unit{}, {==})} : Off(b, Td2.Late(b), 1n)}, f),
    places(p, two, a, b, Bw.Len(es), start, lim, old, u, v, hm, q, fq, n, ms, m1, ks, hb, l4, lj, row, ends, offs.go(ks, b, ap), t, l), ends, (%Equal.sym(Nat, Nat.sub(b, 0n), b, Nl.sub.none(b)) : A.Apart(ks, [Gc.Spot{_, S.Watch.words()}]); ap), wt)

def slices(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +v: Mm.Buffers, +vm: Vals(), +gd: Ho.Ground(two, a, Nat.add(960n, b), Sk.Slots(b), v), +rv: Le.Room(vm), +hr: S.Vars.has(vm, G.Rel(), Cn.Rel(two))) -> Sw.Slice(two, vm, Tb.Placed(p, two, a, b, v)):
  Tb.slice(two, vm, Tb.Placed(p, two, a, b, v), rv, hr, Tb.room0(p, two, a, b, v, Ho.ground.memory(two, a, Nat.add(960n, b), Sk.Slots(b), v, gd)), Tb.table(p, two, a, b, v, gd))

def five(+es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +two: Nat, +b: Nat, +q: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +ks: H.Spots(), +m1: H.Mem(), h: Seen(es, id, gs, two, b, q, u, v, n, ms, ks, m1)) -> S.Link.is(u, two, Gr.U(Nat.add(65n, Nat.double(Bw.Len(es)))), 5):
  (_, (_, (_, (_, wa)))) = h
  Bw.phase5(es, id, two, u, wa)

# LEMMA arrives. The last pass begins with ws and w (Begins)
def arrives(+p: Nat, +two: Nat, +a: Nat, +b: Nat, +es: List<&2, S.Entry>, +id: Nat, +gs: S.Frames(), +rs: U32, +fp: U32, +al: U32, +ac: U32, +pc: U32, +u: Mm.Buffers, +vs: Vals(), +v: Mm.Buffers, +us: Le.Sets(), +c1: Nat, +ws: Vals(), +w: Mm.Buffers, +k0: Nat, +start: Nat, +lim: Nat, +old: Nat, +end: Nat, +next: Nt.Wd, +n: Lr.Nums, +ms: Lw.Marks(), +q: Nat, +ks: H.Spots(), +m1: H.Mem(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Nl.Long(b, q), +hb: Gc.Le(64n, b), +lj: Gc.Le(1n+Bw.Len(es), 8n), +h: La.Back(p, two, a, Nat.add(960n, b), Sk.Slots(b), 1n+Bw.Len(es), rs, fp, al, ac, pc, u, vs, v), +t: Tb.Begins(p, two, a, us, v, c1, ws, w), +ho: S.Vars.has(ws, G.On(), 1),
  +ek: {Cd.Low8(k0) == Cc.Slack8() : U32}, +ls: Cc.Lows(k0, start, lim, Nat.add(960n, b), old, end), +idl: Cc.Idle(n, v, start, lim, Nat.add(960n, b), old, end, next), +se: Seen(es, id, gs, two, b, q, u, v, n, ms, ks, m1)) ->
  Arrived(es, id, gs, ws, w, Tb.Vars(p, two, 1n+Bw.Len(es), rs, fp, al, ac, pc, old, ws), n, ms, two, b, q, ks, m1, notes, ss, Tb.Space(k0, start, lim, b, old, end, next)):
  (_, ((+pl, _), (+gd, (_, +en)))) = h
  (_, (_, (+hu, +rw))) = t
  +j = Bw.Len(es)
  +k = {1n+j : Nat}
  +r = Sk.Slots(b)
  +hm = {Ho.ground.memory(two, a, Nat.add(960n, b), r, v, gd) : Pk.Memory(two, a, r, v)}
  +vm = Mids(p, two, k, rs, fp, al, ac, pc, ws)
  +hv = {Ho.home.vars(two, Ro.Words(p), k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc, ws, rw, hu) : Homes(two, k, rs, fp, al, ac, pc, vm)}
  +rv = {room.of(two, k, rs, fp, al, ac, pc, vm, hv) : Le.Room(vm)}
  +hr = {rel.of(two, k, rs, fp, al, ac, pc, vm, hv) : S.Vars.has(vm, G.Rel(), Cn.Rel(two))}
  +hon = {Le.knows(Ho.Home.sets(Ro.Words(p), k, Gr.U(k), Gr.U(k), rs, fp, al, ac, pc), ws, G.On(), 1, rw, {==}, ho) : S.Vars.has(vm, G.On(), 1)}
  +cl = Cn.clean(n, two, k0, vm, Tb.Placed(p, two, a, b, v), start, lim, Nat.add(960n, b), old, end, next, rv, hr, Tb.room0(p, two, a, b, v, hm), ek, ls, Cn.idle(p, two, a, r, v, hm, n, start, lim, Nat.add(960n, b), old, end, next, idl))
  of.seen(p, two, a, b, es, id, gs, rs, fp, al, ac, pc, u, v, vm, ws, w, start, lim, old, Regs(k0, start, lim, old, end, next), n, ms, q, ks, m1, notes, ss,
    Tb.ended(p, two, a, b, j, rs, fp, al, ac, pc, u, vs, v, us, c1, ws, w, k0, start, lim, old, end, next, n, q, fq, pg, le, lj, h, t, five(es, id, gs, two, b, q, u, v, n, ms, ks, m1, se), ek, ls, idl),
    knew(j, two, old, rs, fp, al, ac, pc, vm, hv, hon), ents(p, two, a, b, k, rs, fp, al, ac, pc, u, v, vm, start, lim, old, n, Tb.Space(k0, start, lim, b, old, end, next), gd, pl, en, slices(p, two, a, b, v, vm, gd, rv, hr), cl), list(p, two, a, b, k, rs, fp, al, ac, pc, start, lim, old, u, v, gd, pl, en), hm, lj, fq, pg, le, hb, se)

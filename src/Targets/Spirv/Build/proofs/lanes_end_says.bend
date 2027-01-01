# The board that Report leaves, in the words of the state
# =======================================================
#
# r has the numbers that Report reads (./lanes_end_report.bend). In the buffers after it the board of the lane is one of the state, when its offers, its bit for a full piece and its pages are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_boards.bend as Bo
import ./lanes_report.bend as Lr
import ./lanes_end_bits.bend as Bi
import ./lanes_end_lead.bend as Le
import ./lanes_end_offers.bend as Of
import ./lanes_end_pages.bend as Pg
import ./lanes_end_piece.bend as Pi
import ./lanes_end_report.bend as Er
import ./lanes_end_shown.bend as Sh

def Areas(+two: Nat) -> Ar.Areas():
  Ln.Areas(Ln.Halves(two))

# The numbers
# -----------

def Rep.pages(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, +me, _, _, _, _, +lo, +w, _, _, +ep, +old, _, _, _, _, _, _}:
      Y.Pages(me, Y.Rec(w, 11n), ep, old, lo)

def Rep.full(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, +me, _, _, _, _, _, _, _, +fl, _, _, _, _, _, _, _, _}:
      Y.Full(me, fl)

def Rep.epoch(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, _, _, _, _, _, _, _, ep, _, _, _, _, _, _, _}:
      ep

def few.pages(+q: U32, +h: Gc.Le(U32.to_nat(q), 64n)) -> Lr.Less.pages(q):
  %Equal.sym(Bool, U32.is_lt(q, 2048), Nat.is_lt(U32.to_nat(q), 2048n), Nt.lt.to(q, 2048)) : {_ == True{} : Bool}
  K.le.lt(U32.to_nat(q), 2048n, K.le.trans(1n+U32.to_nat(q), 65n, 2048n, h, {==}))

# the word of the board of the lane l in the bank c
def Head(+cs: Mm.Buffers, +two: Nat, +l: Nat, +c: Bool, +x: U32) -> Data:
  N.Lane.link(cs, two, l, U32.add(109, U32.mul(5, Me.Bit(c))), x)

# The board of a lane that the state knows
# ----------------------------------------

def After(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers) -> Data:
  V.All(R.State.ps(Er.Rep.after(r)), Areas(two), Ln.Start(l, two), cs)

# LEMMA
def board(r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +ts: Sh.Tasks(), +fb: Bool, +sm: Sw.Small(two), +hf: {Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Rep.pages(r)), 64n), t: Sh.Tells(Sh.Rep.sees(r), ts, l), +al: After(r, l, two, cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> N.Board.now(cs, two, Me.Bit(Bool.not(Er.Rep.bank(r))), Rep.epoch(r), ts, l):
  match r hf hq t al:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +hf +hq Tuple{Tuple{+ids, Tuple{Tuple{+ho, Tuple{+re, +h4}}, +st}}, +fr} +al:
      Lr.viewed(cs, Nil{}, cs, two, l, Ln.Halves(two), 0, b, me, as, rp, k, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, 0, ids, fb, ts, cs, Ln.halves(two), sm, hf, few.pages(Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), hq), ho, re, ((h4, st), fr), al, s)

# The word alone
# --------------

# at most 4 offers, whatever the words are
def Four(+t: U32) -> Data:
  Hp.Ex(Nat, n => Gc.And({t == U32.from_nat(n) : U32}, Gc.Le(n, 4n)))

def four.least(b: Bool, +x: U32, +e: {U32.is_lt(x, 4) == b : Bool}) -> Four(Bool.pick(U32, b, x, 4)):
  match b:
    case True{}:
      (U32.to_nat(x), (Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Nt.from.to(x)), K.lt.weak(U32.to_nat(x), 4n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 4n), U32.is_lt(x, 4), True{}, Equal.sym(Bool, U32.is_lt(x, 4), Nat.is_lt(U32.to_nat(x), 4n), Nt.lt.to(x, 4)), e))))
    case False{}:
      (4n, ({==}, {==}))

def four.cut(b: Bool, +i: Nat, +t: U32, +hi: Gc.Le(i, 4n), h: Four(t)) -> Four(Bool.pick(U32, b, U32.from_nat(i), t)):
  match b:
    case True{}:
      (i, ({==}, hi))
    case False{}:
      h

def four.cuts(n: Nat, +w: Y.Recs, +k: Nat, +t: U32, +hn: Gc.Le(n, 4n), h: Four(t)) -> Four(Y.Cuts(n, w, k, t)):
  match n:
    case 0n:
      h
    case 1n+(+m):
      +c = Y.Cuts(m, w, k, t)
      +hm = {K.le.trans(m, 1n+m, 4n, K.le.succ(m, m, K.le.refl(m)), hn) : Gc.Le(m, 4n)}
      four.cut(U32.is_lt(U32.from_nat(m), c) && U32.is_eq(Y.Rec(w, Nat.add(m, k)), 0), m, c, hm, four.cuts(m, w, k, t, hm, h))

def Rep.offers(r: Er.Rep) -> U32:
  match r:
    case Er.Rep{_, _, _, +rp, +k, +sp, _, +w, _, _, _, _, _, _, _, _, _, _}:
      Y.Offers(w, Y.Skip(w, k, rp), rp, sp)

def four(r: Er.Rep) -> Four(Rep.offers(r)):
  match r:
    case Er.Rep{_, _, _, +rp, +k, +sp, _, +w, _, _, _, _, _, _, _, _, _, _}:
      +f = Y.Skip(w, k, rp)
      +x = Y.Open(rp, f, sp)
      four.cuts(4n, w, f, Y.Least(x, 4), {==}, four.least(U32.is_lt(x, 4), x, {==}))

def Word.of(+r: Er.Rep, +fb: Bool, +n: Nat) -> U32:
  Bo.Low(Sh.Is.free(Sh.Rep.sees(r)), fb, n, U32.and(2047, Rep.pages(r)), Rep.epoch(r))

def seen(r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +fb: Bool, +n: Nat, +sm: Sw.Small(two), +hf: {Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Rep.pages(r)), 64n), +ho: {Rep.offers(r) == U32.from_nat(n) : U32}, +hn: Gc.Le(n, 4n), +al: After(r, l, two, cs), s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Head(cs, two, l, Bool.not(Er.Rep.bank(r)), Word.of(r, fb, n)):
  match r hf hq ho al s:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +hf +hq +ho +al Tuple{+u, +vw}:
      +f = Y.Skip(w, k, rp)
      +pg = Y.Pages(me, Y.Rec(w, 11n), ep, old, lo)
      +t = Y.Offers(w, f, rp, sp)
      +free = Y.Free(me, as, wk, fl, p)
      +e = {Lr.pages(pg, few.pages(pg, hq)) : Lr.Few.pages(pg)}
      +x = Y.Said(free, t, Y.Full(me, fl), pg, ep)
      +g = {(%Equal.sym(U32, t, U32.from_nat(n), ho) : {Y.Said(free, _, Y.Full(me, fl), pg, ep) == Bo.Low(free, fb, n, U32.and(2047, pg), ep) : U32}; %Equal.sym(U32, Y.Full(me, fl), Me.Bit(fb), hf) : {Y.Said(free, U32.from_nat(n), _, pg, ep) == Bo.Low(free, fb, n, U32.and(2047, pg), ep) : U32};
        %e : {Y.Said(free, U32.from_nat(n), Me.Bit(fb), _, ep) == Bo.Low(free, fb, n, U32.and(2047, pg), ep) : U32}; K.p2.fst({Y.Said(free, U32.from_nat(n), Me.Bit(fb), U32.and(2047, pg), ep) == Bo.Low(free, fb, n, U32.and(2047, pg), ep) : U32}, {U32.shrn(Bo.Low(free, fb, n, U32.and(2047, pg), ep), 16n) == U32.and(65535, ep) : U32}, Lr.is.word(free, fb, n, pg, ep, hn))) : {x == Bo.Low(free, fb, n, U32.and(2047, pg), ep) : U32}}
      (u, (vw, (%g : S.Link.is(u, two, U32.add(109, U32.mul(5, Me.Bit(Bool.not(b)))), _); Lr.first(b, cs, two, l, Ln.Halves(two), u, w, wk, fl, ep, old, o1, o2, o3, o4, x, f, Ln.halves(two), sm, vw, t, al))))

def epoch(+r: Er.Rep, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n)) -> N.Board.epoch(Word.of(r, fb, n), Rep.epoch(r)):
  +e = Rep.epoch(r)
  +fr = Sh.Is.free(Sh.Rep.sees(r))
  +pg = Rep.pages(r)
  %Lr.flip(65535, e) : {U32.shrn(Word.of(r, fb, n), 16n) == _ : U32}
  K.p2.snd({Y.Said(fr, U32.from_nat(n), Me.Bit(fb), U32.and(2047, pg), e) == Bo.Low(fr, fb, n, U32.and(2047, pg), e) : U32}, {U32.shrn(Bo.Low(fr, fb, n, U32.and(2047, pg), e), 16n) == U32.and(65535, e) : U32}, Lr.is.word(fr, fb, n, pg, e, hn))

# the board is one of the epoch of the lane
def Known(+cs: Mm.Buffers, +two: Nat, +l: Nat, +c: Bool, +e: U32) -> Data:
  Hp.Ex(U32, x => Gc.And(Head(cs, two, l, c, x), N.Board.epoch(x, e)))

# the first word of the board, for the bank c, in any buffers
def Headed(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +c: Bool, +fb: Bool) -> Data:
  Hp.Ex(Nat, n => Gc.And({Rep.offers(r) == U32.from_nat(n) : U32}, Gc.And(Gc.Le(n, 4n), Head(cs, two, l, c, Word.of(r, fb, n)))))

def headed.of(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +fb: Bool, +sm: Sw.Small(two), +hf: {Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Rep.pages(r)), 64n), +al: After(r, l, two, cs), +s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>, h: Four(Rep.offers(r))) -> Headed(r, l, two, cs, Bool.not(Er.Rep.bank(r)), fb):
  match h:
    case (+n, (+ho, +hn)):
      (n, (ho, (hn, seen(r, l, two, cs, fb, n, sm, hf, hq, ho, hn, al, s))))

# LEMMA
def headed(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +fb: Bool, +sm: Sw.Small(two), +hf: {Rep.full(r) == Me.Bit(fb) : U32}, +hq: Gc.Le(U32.to_nat(Rep.pages(r)), 64n), +al: After(r, l, two, cs), +s: Sigma<&2, &2, Mm.Buffers, u => S.View.of(cs, l, two, u)>) -> Headed(r, l, two, cs, Bool.not(Er.Rep.bank(r)), fb):
  headed.of(r, l, two, cs, fb, sm, hf, hq, al, s, four(r))

# LEMMA
def known(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +c: Bool, +fb: Bool, h: Headed(r, l, two, cs, c, fb)) -> Known(cs, two, l, c, Rep.epoch(r)):
  match h:
    case (+n, (_, (+hn, a))):
      (Word.of(r, fb, n), (a, epoch(r, fb, n, hn)))

# the lane is not free, and offers nothing
def quiet.word(+r: Er.Rep, +fb: Bool, +fr: {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}) -> {U32.and(Word.of(r, fb, 0n), 29) == 0 : U32}:
  +pg = Rep.pages(r)
  +e = Rep.epoch(r)
  %Equal.sym(Bool, Sh.Is.free(Sh.Rep.sees(r)), False{}, fr) : {U32.and(Bo.Low(_, fb, 0n, U32.and(2047, pg), e), 29) == 0 : U32}
  %Lr.flip(29, Bo.Low(False{}, fb, 0n, U32.and(2047, pg), e)) : {_ == 0 : U32}
  Bi.quiet(fb, pg, e)

def quiet.of(+cs: Mm.Buffers, +two: Nat, +l: Nat, +c: Bool, +e: U32, +x: U32, h: Head(cs, two, l, c, x), +a: N.Board.epoch(x, e), +b: {U32.and(x, 29) == 0 : U32}) -> N.Board.quiet(cs, two, Me.Bit(c), e, l):
  match h:
    case (+v, (+vw, +i)):
      (v, (vw, (x, (i, Inr{(a, b)}))))

# LEMMA
def quiet(+r: Er.Rep, +l: Nat, +two: Nat, +cs: Mm.Buffers, +c: Bool, +fb: Bool, +fr: {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, +no: {Rep.offers(r) == 0 : U32}, h: Headed(r, l, two, cs, c, fb)) -> N.Board.quiet(cs, two, Me.Bit(c), Rep.epoch(r), l):
  match h:
    case (+n, (+ho, (+hn, a))):
      +e = {Of.same(n, 0n, K.le.trans(n, 4n, 9n, hn, {==}), {==}, Equal.trans(U32, U32.from_nat(n), Rep.offers(r), 0, Equal.sym(U32, Rep.offers(r), U32.from_nat(n), ho), no)) : {n == 0n : Nat}}
      quiet.of(cs, two, l, c, Rep.epoch(r), Word.of(r, fb, 0n), (%e : Head(cs, two, l, c, Word.of(r, fb, _)); a), epoch(r, fb, 0n, {==}), quiet.word(r, fb, fr))

# The pages, and whether there is a piece
# ---------------------------------------

def pages.word(+r: Er.Rep, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n), +hq: Gc.Le(U32.to_nat(Rep.pages(r)), 64n)) -> {U32.and(U32.shrn(Word.of(r, fb, n), 5n), 2047) == Rep.pages(r) : U32}:
  +pg = Rep.pages(r)
  %Lr.flip(2047, U32.shrn(Word.of(r, fb, n), 5n)) : {_ == pg : U32}
  Equal.trans(U32, U32.and(2047, U32.shrn(Word.of(r, fb, n), 5n)), U32.and(2047, pg), pg, Bi.paged(Sh.Is.free(Sh.Rep.sees(r)), fb, n, pg, Rep.epoch(r), hn), Lr.pages(pg, few.pages(pg, hq)))

def busy.word(+r: Er.Rep, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n), +fr: {Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}) -> {U32.and(Word.of(r, fb, n), 1) == 0 : U32}:
  +pg = Rep.pages(r)
  +e = Rep.epoch(r)
  %Equal.sym(Bool, Sh.Is.free(Sh.Rep.sees(r)), False{}, fr) : {U32.and(Bo.Low(_, fb, n, U32.and(2047, pg), e), 1) == 0 : U32}
  %Lr.flip(1, Bo.Low(False{}, fb, n, U32.and(2047, pg), e)) : {_ == 0 : U32}
  Bi.busy(fb, n, pg, e, hn)

def right.word(+q: U32, +x: U32, +ks: S.Cells, +i: Nat, +p: U32, +c: U32, +e: {U32.and(U32.shrn(x, 5n), 2047) == q : U32}, h: Pg.Right(q, ks, i, p, c)) -> Gc.And(Gc.Le(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(U32.and(U32.shrn(x, 5n), 2047)), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c)))))))):
  %Equal.sym(U32, U32.and(U32.shrn(x, 5n), 2047), q, e) : Gc.And(Gc.Le(U32.to_nat(_), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(_), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c))))))))
  K.p2.snd(Gc.Le(U32.to_nat(q), 64n), Gc.And(Gc.Le(U32.to_nat(q), N.Piece.pages(c)), Gc.Alt({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == None{} : Maybe<&2, S.Space>}, Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 1n+i) == Some{s} : Maybe<&2, S.Space>}, Gc.Le(N.Space.old(s), Nat.add(Nat.mul(U32.to_nat(q), N.Page.words()), N.Spot.start(N.Piece.spot(i, p, c)))))))), h)

def free.word(+r: Er.Rep, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n), -A: Data, +e: {U32.and(U32.shrn(Word.of(r, fb, n), 5n), 2047) == Rep.pages(r) : U32}, h: Gc.Alt(A, Gc.And({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, {Rep.pages(r) == 0 : U32}))) -> Gc.Alt(A, Gc.And({U32.and(Word.of(r, fb, n), 1) == 0 : U32}, {U32.and(U32.shrn(Word.of(r, fb, n), 5n), 2047) == 0 : U32})):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Tuple{+b, +z}}:
      Inr{(busy.word(r, fb, n, hn, b), Equal.trans(U32, U32.and(U32.shrn(Word.of(r, fb, n), 5n), 2047), Rep.pages(r), 0, e, z))}

def right.few(+q: U32, +ks: S.Cells, +i: Nat, +p: U32, +c: U32, h: Pg.Right(q, ks, i, p, c)) -> Gc.Le(U32.to_nat(q), 64n):
  match h:
    case (a, _):
      a

# LEMMA
def pages(+r: Er.Rep, +i: Nat, +two: Nat, +cs: Mm.Buffers, +cb: Bool, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +fb: Bool, +hq: Pg.Right(Rep.pages(r), ks, i, p, c), fr: Gc.Alt(Gc.Le(1n+i, U32.to_nat(k)), Gc.And({Sh.Is.free(Sh.Rep.sees(r)) == False{} : Bool}, {Rep.pages(r) == 0 : U32})), h: Headed(r, 1n+i, two, cs, cb, fb)) -> N.Board.pages(cs, two, Me.Bit(cb), Rep.epoch(r), ks, p, k, c, i):
  match h:
    case (+n, (_, (+hn, a))):
      +x = {Word.of(r, fb, n) : U32}
      +e = {pages.word(r, fb, n, hn, right.few(Rep.pages(r), ks, i, p, c, hq)) : {U32.and(U32.shrn(x, 5n), 2047) == Rep.pages(r) : U32}}
      (x, (a, Inr{((epoch(r, fb, n, hn), free.word(r, fb, n, hn, Gc.Le(1n+i, U32.to_nat(k)), e, fr)), right.word(Rep.pages(r), x, ks, i, p, c, e, hq))}))

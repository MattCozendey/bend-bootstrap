# The way into a stop: what Halt decides
# ======================================
#
# Where a stop starts to collect, where the cells go, and how many gaps there are (Means of lanes_halt_regs.bend). A stop that is not the last one of a turn collects behind the checkpoint, which ends at b. The last one collects
# all that one lane has, at once, or first what is behind the checkpoint and then all.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Machine/group.bend as G
import ../../Link/proofs/frames.bend as Fm
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_regs.bend as Hg
import ./lanes_halt_numbers.bend as Hn

# The layout
# ----------

# the constants of the code are the places of the layout
def Lays(+y: Rt.Layout) -> Data:
  Gc.And({G.Start.bytes() == S.Bytes(Rt.Layout.start(y)) : U32}, Gc.And({G.Old.bytes() == S.Bytes(Rt.Layout.old(y)) : U32}, {U32.sub(G.Old.bytes(), G.Start.bytes()) == S.Bytes(Rt.Layout.nursery(y)) : U32}))

def bytes.of(+x: U32) -> {S.Bytes(U32.to_nat(x)) == O.Left(x, 3n) : U32}:
  %Equal.sym(U32, S.Bytes(U32.to_nat(x)), Gr.U(Mn.T(3n, U32.to_nat(x))), Mn.bytes(U32.to_nat(x))) : {_ == O.Left(x, 3n) : U32}
  %Mn.left(3n, U32.to_nat(x)) : {_ == O.Left(x, 3n) : U32}
  %Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Pc.u.to(x)) : {O.Left(_, 3n) == O.Left(x, 3n) : U32}
  {==}

# LEMMA: so it is with the layout of the tuning
def lays() -> Lays(Tu.layout()):
  +a = Equal.sym(U32, S.Bytes(U32.to_nat(1024)), G.Start.bytes(), bytes.of(1024))
  +b = Equal.sym(U32, S.Bytes(U32.to_nat(262144)), U32.shln(G.Nursery(), 3n), bytes.of(262144))
  (a, ((%Mn.bytes.add(U32.to_nat(262144), U32.to_nat(1024)) : {G.Old.bytes() == _ : U32}; %b : {G.Old.bytes() == U32.add(_, S.Bytes(U32.to_nat(1024))) : U32}; %a : {G.Old.bytes() == U32.add(U32.shln(G.Nursery(), 3n), _) : U32}; {==}), b))

# What is known
# -------------

# the numbers of the state that Halt reads: the checkpoint ends at b, the hole has hn words, the pieces are of the class c, and us are their used pages
def Known(q: Hr.Vals, +m: U32, +pc: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32) -> Data:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Gc.And(Hg.Vals.are(Hr.Vals{la, gd, ho, many, ud, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st}, hp, l, top, start, lim), Gc.And(Gc.And({gd == S.Bytes(b) : U32}, {U32.is_ne(gd, 0) == True{} : Bool}), Gc.And({ho == S.Bytes(hn) : U32}, Gc.And(Gc.And({cl == c : U32}, {pc == Pt.Piece.of(c) : U32}),
        Gc.And(Mn.Class(c), Gc.And(Hn.Few(us, N.Piece.pages(c)), Hn.Told(U32.is_eq(m, G.Mode.many()), us, many, c, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c)), ud))))))))

def Near.all(+hp: Nat, +l: Nat, +start: Nat, +lim: Nat) -> Data:
  Gc.And(Mn.Near(hp), Gc.And(Mn.Near(l), Gc.And(Mn.Near(start), Mn.Near(lim))))

# the gaps with fn words of the first nursery
def Gaps(+fn: Nat, +hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32) -> Nat:
  Hn.Count(fn, hn, Nat.sub(lim, Hs.Free.of(Hi.Eq(l, lim), hp, start)), us, c)

# The two ways
# ------------

# with a checkpoint that stays
def grounded(+gd: U32, +x: U32, +e: {U32.is_ne(gd, 0) == True{} : Bool}, +f: {U32.is_eq(x, 1) == False{} : Bool}) -> {Ht.Grounded(gd, x) == 1 : U32}:
  %Equal.sym(Bool, U32.is_ne(gd, 0), True{}, e) : {U32.and(Me.Bit(_), Me.Bit(U32.is_ne(x, 1))) == 1 : U32}
  %Equal.sym(Bool, U32.is_eq(x, 1), False{}, f) : {U32.and(1, Me.Bit(Bool.not(_))) == 1 : U32}
  {==}

def and.zero(b: Bool) -> {U32.and(Me.Bit(b), 0) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def To.of(+k: U32, +gd: U32, +cl: U32) -> U32:
  Me.Pick(k, U32.add(gd, Ht.Nursery(0, cl)), G.Old.bytes())

# the gaps, for a hole of fn + hn words
def gone(q: Hr.Vals, +h: U32, +m: U32, +pc: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, +fn: Nat, +eh: {h == S.Bytes(Nat.add(fn, hn)) : U32}, kn: Known(q, m, pc, hp, l, top, start, lim, b, hn, us, c), ne: Near.all(hp, l, start, lim), +all: Mn.Near(Gaps(fn, hp, l, start, lim, hn, us, c))) ->
  {Hg.Gone(q, h, m, pc) == Gr.U(Gaps(fn, hp, l, start, lim, hn, us, c)) : U32}:
  match q kn ne:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{Tuple{+e1, Tuple{+e2, Tuple{_, Tuple{+e4, +e5}}}}, Tuple{_, Tuple{_, Tuple{Tuple{_, +ep}, Tuple{_, Tuple{+few, +told}}}}}} Tuple{+n1, Tuple{+n2, Tuple{+n3, +n4}}}:
      +g = {Gr.U(Gaps(fn, hp, l, start, lim, hn, us, c)) : U32}
      %Equal.sym(U32, h, S.Bytes(Nat.add(fn, hn)), eh) : {O.Right(Ht.Gaps(_, many, ud, aw, r16, r18, sa, li, m, pc), 3n) == g : U32}
      %Equal.sym(U32, pc, Pt.Piece.of(c), ep) : {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, ud, aw, r16, r18, sa, li, m, _), 3n) == g : U32}
      %Equal.sym(U32, r16, S.Bytes(hp), e1) : {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, ud, aw, _, r18, sa, li, m, Pt.Piece.of(c)), 3n) == g : U32}
      %Equal.sym(U32, r18, S.Bytes(l), e2) : {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, ud, aw, S.Bytes(hp), _, sa, li, m, Pt.Piece.of(c)), 3n) == g : U32}
      %Equal.sym(U32, sa, S.Bytes(start), e4) : {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, ud, aw, S.Bytes(hp), S.Bytes(l), _, li, m, Pt.Piece.of(c)), 3n) == g : U32}
      %Equal.sym(U32, li, S.Bytes(lim), e5) : {O.Right(Ht.Gaps(S.Bytes(Nat.add(fn, hn)), many, ud, aw, S.Bytes(hp), S.Bytes(l), S.Bytes(start), _, m, Pt.Piece.of(c)), 3n) == g : U32}
      Hn.gaps(fn, hn, hp, l, start, lim, us, many, c, ud, aw, m, few, told, n1, n2, n3, n4, all)

def nursery(+c: U32, +h: Mn.Class(c)) -> {Pt.Nb(c) == S.Bytes(N.Nursery.words(c)) : U32}:
  %Equal.sym(U32, Pt.Nb(c), O.Left(Gr.U(Mn.Nursery.pages(c)), 16n), Mn.nursery.bytes(c, h)) : {_ == S.Bytes(N.Nursery.words(c)) : U32}
  %Mn.page(Mn.Nursery.pages(c)) : {_ == S.Bytes(N.Nursery.words(c)) : U32}
  Equal.cong(Nat, U32, n => S.Bytes(n), Mn.W(Mn.Nursery.pages(c)), N.Nursery.words(c), Equal.trans(Nat, Mn.W(Mn.Nursery.pages(c)), Mn.T(13n, Mn.Nursery.pages(c)), N.Nursery.words(c), Fm.mul.times2(13n, Mn.Nursery.pages(c)), Equal.sym(Nat, N.Nursery.words(c), Mn.T(13n, Mn.Nursery.pages(c)), Mn.nursery.words(c, h))))

# a stop that keeps the checkpoint
def keeps(q: Hr.Vals, +x: U32, +f: {U32.is_eq(x, 1) == False{} : Bool}, +m: U32, +pc: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, kn: Known(q, m, pc, hp, l, top, start, lim, b, hn, us, c)) ->
  Gc.And({Hg.From(q, x) == S.Bytes(b) : U32}, {Hg.To(q, x, 0) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32}):
  match q kn:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{_, Tuple{Tuple{+eg, +ez}, Tuple{_, Tuple{Tuple{+ec, _}, Tuple{+hc, _}}}}}:
      +k = {Equal.sym(U32, Ht.Grounded(gd, x), 1, grounded(gd, x, ez, f)) : {1 == Ht.Grounded(gd, x) : U32}}
      ((%k : {Me.Pick(_, gd, G.Start.bytes()) == S.Bytes(b) : U32}; eg),
        (%k : {To.of(_, gd, cl) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32};
          %Equal.sym(U32, gd, S.Bytes(b), eg) : {U32.add(_, Ht.Nursery(0, cl)) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32};
          %Equal.sym(U32, cl, c, ec) : {U32.add(S.Bytes(b), Pt.Nb(_)) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32};
          %Equal.sym(U32, Pt.Nb(c), S.Bytes(N.Nursery.words(c)), nursery(c, hc)) : {U32.add(S.Bytes(b), _) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32};
          Mn.bytes.add(b, N.Nursery.words(c))))

# the last one
def drops(q: Hr.Vals, +y: Rt.Layout, la: Lays(y)) -> Gc.And({Hg.From(q, 1) == S.Bytes(Rt.Layout.start(y)) : U32}, {Hg.To(q, 1, 0) == S.Bytes(Rt.Layout.old(y)) : U32}):
  match q la:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{ea, Tuple{eb, _}}:
      +k = {Equal.sym(U32, Ht.Grounded(gd, 1), 0, and.zero(U32.is_ne(gd, 0))) : {0 == Ht.Grounded(gd, 1) : U32}}
      ((%k : {Me.Pick(_, gd, G.Start.bytes()) == S.Bytes(Rt.Layout.start(y)) : U32}; ea), (%k : {To.of(_, gd, cl) == S.Bytes(Rt.Layout.old(y)) : U32}; eb))

# How it collects
# ---------------

# the hole and the way together. A stop collects at once, or it leaves the checkpoint
def Ways(+x: U32, +h: U32, +ho: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(x, 1) == False{} : Bool}, {h == ho : U32}), Gc.And({x == 1 : U32}, {h == U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())) : U32}))

def ways.of(p: Bool, k: Bool, +la: U32, +ho: U32, +f: {U32.is_eq(la, 1) == False{} : Bool}) -> Ways(Ht.Last(p, k, la), Ht.Hole(p, k, ho), ho):
  match p k:
    case True{} True{}:
      Inr{({==}, {==})}
    case True{} False{}:
      Inl{({==}, {==})}
    case False{} _:
      Inl{(f, {==})}

# the word of the last stop: At.last before it
def Last.is(q: Hr.Vals) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      la

def Hole.is(q: Hr.Vals) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      ho

# LEMMA: how a stop collects. la: what the word says before, 0, or 2 in the second one of two
def ways(q: Hr.Vals, +m: U32, +pc: U32, +wi: U32, +f: {U32.is_eq(Last.is(q), 1) == False{} : Bool}) -> Ways(Hg.Way(q, 0, m, pc, wi), Hg.Hole(q, 0, m, pc, wi), Hole.is(q)):
  match q f:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +f0:
      ways.of(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, 0, m, pc, wi), la, ho, f0)

# What Halt decides
# -----------------

def Decides(+y: Rt.Layout, +q: Hr.Vals, +m: U32, +pc: U32, +wi: U32, +hp: Nat, +l: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32) -> Data:
  Gc.Alt(Gc.And({U32.is_eq(Hg.Way(q, 0, m, pc, wi), 1) == False{} : Bool}, Hg.Means(q, 0, m, pc, wi, b, Nat.add(N.Nursery.words(c), b), Gaps(0n, hp, l, start, lim, hn, us, c))),
    Gc.And({Hg.Way(q, 0, m, pc, wi) == 1 : U32}, Hg.Means(q, 0, m, pc, wi, Rt.Layout.start(y), Rt.Layout.old(y), Gaps(Rt.Layout.nursery(y), hp, l, start, lim, hn, us, c))))

def hole.known(q: Hr.Vals, +m: U32, +pc: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, kn: Known(q, m, pc, hp, l, top, start, lim, b, hn, us, c)) -> {Hole.is(q) == S.Bytes(hn) : U32}:
  match q kn:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{_, Tuple{_, Tuple{e, _}}}:
      e

# all of it, with the first nursery
def hole.all(+y: Rt.Layout, la: Lays(y), +h: U32, +ho: U32, +hn: Nat, e: {h == U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())) : U32}, +eh: {ho == S.Bytes(hn) : U32}) -> {h == S.Bytes(Nat.add(Rt.Layout.nursery(y), hn)) : U32}:
  (_, (_, +en)) = la
  Equal.trans(U32, h, U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())), S.Bytes(Nat.add(Rt.Layout.nursery(y), hn)), e,
    (%Equal.sym(U32, ho, S.Bytes(hn), eh) : {U32.add(_, U32.sub(G.Old.bytes(), G.Start.bytes())) == S.Bytes(Nat.add(Rt.Layout.nursery(y), hn)) : U32};
     %Equal.sym(U32, U32.sub(G.Old.bytes(), G.Start.bytes()), S.Bytes(Rt.Layout.nursery(y)), en) : {U32.add(S.Bytes(hn), _) == S.Bytes(Nat.add(Rt.Layout.nursery(y), hn)) : U32};
     Mn.bytes.add(hn, Rt.Layout.nursery(y))))

def decides.go(+y: Rt.Layout, +la: Lays(y), +q: Hr.Vals, +m: U32, +pc: U32, +wi: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, +kn: Known(q, m, pc, hp, l, top, start, lim, b, hn, us, c), +ne: Near.all(hp, l, start, lim),
  +n0: Mn.Near(Gaps(0n, hp, l, start, lim, hn, us, c)), +n1: Mn.Near(Gaps(Rt.Layout.nursery(y), hp, l, start, lim, hn, us, c)), +eh: {Hole.is(q) == S.Bytes(hn) : U32}, w: Ways(Hg.Way(q, 0, m, pc, wi), Hg.Hole(q, 0, m, pc, wi), Hole.is(q))) -> Decides(y, q, m, pc, wi, hp, l, start, lim, b, hn, us, c):
  match w:
    case Inl{Tuple{+f, +e}}:
      +k = keeps(q, Hg.Way(q, 0, m, pc, wi), f, m, pc, hp, l, top, start, lim, b, hn, us, c, kn)
      +x = Hg.Way(q, 0, m, pc, wi)
      Inl{(f, (L.fst({Hg.From(q, x) == S.Bytes(b) : U32}, {Hg.To(q, x, 0) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32}, k), (L.snd({Hg.From(q, x) == S.Bytes(b) : U32}, {Hg.To(q, x, 0) == S.Bytes(Nat.add(N.Nursery.words(c), b)) : U32}, k),
        gone(q, Hg.Hole(q, 0, m, pc, wi), m, pc, hp, l, top, start, lim, b, hn, us, c, 0n, Equal.trans(U32, Hg.Hole(q, 0, m, pc, wi), Hole.is(q), S.Bytes(hn), e, eh), kn, ne, n0))))}
    case Inr{Tuple{+one, +e}}:
      +k = drops(q, y, la)
      +i = {Equal.sym(U32, Hg.Way(q, 0, m, pc, wi), 1, one) : {1 == Hg.Way(q, 0, m, pc, wi) : U32}}
      Inr{(one, ((%i : {Hg.From(q, _) == S.Bytes(Rt.Layout.start(y)) : U32}; L.fst({Hg.From(q, 1) == S.Bytes(Rt.Layout.start(y)) : U32}, {Hg.To(q, 1, 0) == S.Bytes(Rt.Layout.old(y)) : U32}, k)), ((%i : {Hg.To(q, _, 0) == S.Bytes(Rt.Layout.old(y)) : U32}; L.snd({Hg.From(q, 1) == S.Bytes(Rt.Layout.start(y)) : U32}, {Hg.To(q, 1, 0) == S.Bytes(Rt.Layout.old(y)) : U32}, k)),
        gone(q, Hg.Hole(q, 0, m, pc, wi), m, pc, hp, l, top, start, lim, b, hn, us, c, Rt.Layout.nursery(y), hole.all(y, la, Hg.Hole(q, 0, m, pc, wi), Hole.is(q), hn, e, eh), kn, ne, n1))))}

# LEMMA: what Halt decides, in the words of the state
def decides(+y: Rt.Layout, +la: Lays(y), +q: Hr.Vals, +m: U32, +pc: U32, +wi: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +b: Nat, +hn: Nat, +us: List<&2, Nat>, +c: U32, +kn: Known(q, m, pc, hp, l, top, start, lim, b, hn, us, c), +ne: Near.all(hp, l, start, lim),
  +n0: Mn.Near(Gaps(0n, hp, l, start, lim, hn, us, c)), +n1: Mn.Near(Gaps(Rt.Layout.nursery(y), hp, l, start, lim, hn, us, c)), +f: {U32.is_eq(Last.is(q), 1) == False{} : Bool}) -> Decides(y, q, m, pc, wi, hp, l, start, lim, b, hn, us, c):
  decides.go(y, la, q, m, pc, wi, hp, l, top, start, lim, b, hn, us, c, kn, ne, n0, n1, hole.known(q, m, pc, hp, l, top, start, lim, b, hn, us, c, kn), ways(q, m, pc, wi, f))

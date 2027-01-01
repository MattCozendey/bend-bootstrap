# lanes: a lane that showed is at a call with room
# ================================================
#
# S.Space.is_tight after a turn that shows: the free memory of the lane starts before the limit of its nursery. The lane shows only when it has room (Roomy of ../../Machine/group.bend): a quarter of a nursery is
# free, or the memory has room for a new one. The records take 48 words of it at the most.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/floats/numbers.bend as Lt
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/exp.bend as Ex
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_make_places.bend as Mp
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_code.bend as Sc
import ./lanes_show_space.bend as Ss
import ./lanes_show_room.bend as Rm
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_clean.bend as Cl

# A quarter of a nursery
# ----------------------

def Quarter(+nb: U32, +np: Nat) -> Data:
  K.P2({O.Right(nb, 2n) == S.Bytes(Mn.T(11n, np)) : U32}, Gc.And(Gc.Le(1n, np), Gc.Le(np, 32n)))

def quarter.of(+nb: U32, +np: Nat, a: {O.Right(nb, 2n) == O.Left(Gr.U(np), 14n) : U32}, b: Gc.Le(1n, np), c: Gc.Le(np, 32n)) -> Quarter(nb, np):
  (Equal.trans(U32, O.Right(nb, 2n), O.Left(Gr.U(np), 14n), S.Bytes(Mn.T(11n, np)), a, Equal.trans(U32, O.Left(Gr.U(np), 14n), Gr.U(Mn.T(14n, np)), S.Bytes(Mn.T(11n, np)), Mn.left(14n, np),
    (%Mn.twice.up(3n, 11n, np) : {Gr.U(_) == S.Bytes(Mn.T(11n, np)) : U32}; Equal.sym(U32, S.Bytes(Mn.T(11n, np)), Gr.U(Mn.T(3n, Mn.T(11n, np))), Mn.bytes(Mn.T(11n, np)))))), (b, c))

def class(+cl: U32, h: Mn.Class(cl)) -> Quarter(Pt.Nb(cl), Mn.Nursery.pages(cl)):
  match h:
    case Inl{e}:
      %Equal.sym(U32, cl, 0, e) : Quarter(Pt.Nb(_), Mn.Nursery.pages(_))
      quarter.of(Pt.Nb(0), Mn.Nursery.pages(0), {==}, {==}, {==})
    case Inr{Inl{e}}:
      %Equal.sym(U32, cl, 1, e) : Quarter(Pt.Nb(_), Mn.Nursery.pages(_))
      quarter.of(Pt.Nb(1), Mn.Nursery.pages(1), {==}, {==}, {==})
    case Inr{Inr{Inl{e}}}:
      %Equal.sym(U32, cl, 2, e) : Quarter(Pt.Nb(_), Mn.Nursery.pages(_))
      quarter.of(Pt.Nb(2), Mn.Nursery.pages(2), {==}, {==}, {==})
    case Inr{Inr{Inr{e}}}:
      %Equal.sym(U32, cl, 3, e) : Quarter(Pt.Nb(_), Mn.Nursery.pages(_))
      quarter.of(Pt.Nb(3), Mn.Nursery.pages(3), {==}, {==}, {==})

def quarter.if(b: Bool, +cl: U32, h: Mn.Class(cl)) -> Quarter(Bool.pick(U32, b, U32.shln(G.Helper.nursery(), 3n), Pt.Nb(cl)), Bool.pick(Nat, b, 4n, Mn.Nursery.pages(cl))):
  match b:
    case True{}:
      quarter.of(U32.shln(G.Helper.nursery(), 3n), 4n, {==}, {==}, {==})
    case False{}:
      class(cl, h)

def quarter(+me: U32, +cl: U32, h: Mn.Class(cl)) -> Quarter(Sc.Bytes(me, Pt.Nb(cl)), Rm.Pages(me, cl)):
  quarter.if(U32.is_ne(me, 0), cl, h)

def one(+nb: U32, +np: Nat, k: Quarter(nb, np)) -> Gc.Le(1n, np):
  (_, (a, _)) = k
  a

def big.near() -> Mn.Near(Nat.add(64n, Mn.T(11n, 32n))):
  K.le.trans(Nat.add(64n, Mn.T(11n, 32n)), Mn.T(13n, 16n), Mn.T(13n, U32.to_nat(65535)), {==}, Dou.times2.le(13n, 16n, U32.to_nat(65535), {==}))

# the room that the code counts, with the 64 spare words, and what it asks for
def ask.near(+np: Nat, +h: Gc.Le(np, 32n)) -> Mn.Near(Nat.add(64n, Mn.T(11n, np))):
  K.le.trans(Nat.add(64n, Mn.T(11n, np)), Nat.add(64n, Mn.T(11n, 32n)), Mn.T(13n, U32.to_nat(65535)), Li.le([Mn.T(11n, np), Mn.T(11n, 32n)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (Dou.times2.le(11n, np, 32n, h), Unit{}), {==}), big.near())

# from a on a quarter is free
def free(+lm: Nat, +a: Nat, +nb: U32, +np: Nat, k: Quarter(nb, np), +hl: Mn.Near(lm), +a6: Gc.Le(64n, a), +al: Gc.Le(a, Nat.add(64n, lm)), h: {Sc.Tight(S.Bytes(lm), S.Bytes(a), nb) == False{} : Bool}) -> Gc.Le(Nat.add(Mn.T(11n, np), a), lm):
  (+e, (_, +n2)) = k
  +q = Mn.T(11n, np)
  +t = Nat.add(64n, q)
  +c = Nat.add(64n, lm)
  +d = Nat.sub(c, a)
  +dl = {Li.le([a, d, lm], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}}, Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.v{1n}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(a, d), c, K.le.sub(a, c, al)) : Gc.Le(_, c); K.le.refl(c)), (a6, Unit{})), {==}) : Gc.Le(d, lm)}
  +l = K.lt.not(d, t, Rm.bytes.lt(d, t, K.le.trans(d, lm, Mn.T(13n, U32.to_nat(65535)), dl, hl), ask.near(np, n2), False{}, (%Rm.bytes.sub(c, a, al) : {U32.is_lt(_, S.Bytes(t)) == False{} : Bool}; %Mn.bytes.add(lm, 64n) : {U32.is_lt(U32.sub(_, S.Bytes(a)), S.Bytes(t)) == False{} : Bool};
    %Mn.bytes.add(q, 64n) : {U32.is_lt(U32.sub(U32.add(S.Bytes(lm), S.Bytes(64n)), S.Bytes(a)), _) == False{} : Bool}; %e : {U32.is_lt(U32.sub(U32.add(S.Bytes(lm), S.Bytes(64n)), S.Bytes(a)), U32.add(_, S.Bytes(64n))) == False{} : Bool}; h)))
  Li.le([q, a, d, lm], [Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{3n}, (l, ((%Equal.sym(Nat, Nat.add(a, d), c, K.le.sub(a, c, al)) : Gc.Le(_, c); K.le.refl(c)), Unit{})), {==})

def few(+np: Nat, +h: Gc.Le(1n, np)) -> Gc.Le(48n, Mn.T(11n, np)):
  K.le.trans(48n, Mn.T(11n, 1n), Mn.T(11n, np), {==}, Dou.times2.le(11n, 1n, np, h))

# The records
# -----------

def next.most(e: Rs.One, +a: Nat) -> Gc.Le(Rs.Next(e, a), Nat.add(6n, a)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      K.le.refl(Nat.add(6n, a))
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      K.le.right(6n, a)
    case Rs.One{False{}, _, _, _, _, _, _}:
      K.le.right(6n, a)

def end.most(es: Rs.Ones(), +a: Nat) -> Gc.Le(Rs.All.end(es, a), Nat.add(Nat.mul(Rl.Count(es), 6n), a)):
  match es:
    case Nil{}:
      K.le.refl(a)
    case Con{+e, +rest}:
      +k = Nat.mul(Rl.Count(rest), 6n)
      +b = Rs.Next(e, a)
      K.le.trans(Rs.All.end(rest, b), Nat.add(k, b), Nat.add(Nat.add(6n, k), a), end.most(rest, b), Li.le([k, b, a], [Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{6n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, (next.most(e, a), Unit{}), {==}))

# Tight
# -----

# a: the free memory before the records, and e after them
def stays.if(t: Bool, f: Bool, +lm: Nat, +a: Nat, +e: Nat, +nb: U32, +np: Nat, +k: Quarter(nb, np), +hl: Mn.Near(lm), +a6: Gc.Le(64n, a), +al: Gc.Le(a, lm), +ae: Gc.Le(a, e), +le: Gc.Le(e, Nat.add(48n, a)),
  et: {Sc.Tight(S.Bytes(lm), S.Bytes(a), nb) == t : Bool}, r: {Bool.or(Bool.not(t), f) == True{} : Bool}, q: {Bool.and(Sc.Tight(S.Bytes(lm), S.Bytes(e), nb), f) == False{} : Bool}) -> Gc.Le(e, lm):
  match t f:
    case False{} _:
      +n = one(nb, np, k)
      Li.le([e, a, Mn.T(11n, np), lm], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.Two{Li.E.k{48n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.v{0n}, Li.E.v{3n}, (le, (few(np, n), (free(lm, a, nb, np, k, hl, a6, K.le.trans(a, lm, Nat.add(64n, lm), al, K.le.right(64n, lm)), et), Unit{}))), {==})
    case True{} True{}:
      +x = Sc.Tight(S.Bytes(lm), S.Bytes(e), nb)
      K.le.trans(e, Nat.add(Mn.T(11n, np), e), lm, K.le.right(Mn.T(11n, np), e), free(lm, e, nb, np, k, hl, K.le.trans(64n, a, e, a6, ae), Li.le([e, a, lm], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{48n}, Li.E.v{1n}}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}, (le, (al, Unit{})), {==}), (%K.and.t(x) : {_ == False{} : Bool}; q)))
    case True{} False{}:
      K.ff(Gc.Le(e, lm), r)

# the start of a new nursery is before its limit
def new(+o: Nat, +np: Nat, +n: Gc.Le(1n, np)) -> Gc.Le(o, Nat.sub(Ss.Far(np, o), 64n)):
  +w = {(%Equal.sym(Nat, Mn.W(np), Mn.T(13n, np), Fm.mul.times2(13n, np)) : Gc.Le(64n, _); K.le.trans(64n, Mn.T(13n, 1n), Mn.T(13n, np), {==}, Dou.times2.le(13n, 1n, np, n))) : Gc.Le(64n, Mn.W(np))}
  Cl.le.cancel(64n, o, Ss.Far(np, o), Li.le([Mn.W(np), o], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (w, Unit{}), {==}))

# o, o2: the end of the old space, as Roomy asks it and as Show does
def stays.at(+me: U32, +a: Nat, +e: Nat, +lm: Nat, +o: U32, +o2: U32, +en: U32, +nd: U32, +al: U32, +nb: U32, +np: Nat, +k: Quarter(nb, np), +hl: Mn.Near(lm), +a6: Gc.Le(64n, a), +ax: Gc.Le(a, lm), +ae: Gc.Le(a, e), +le: Gc.Le(e, Nat.add(48n, a)), +eo: {o2 == o : U32},
  rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), S.Bytes(a), nb)), Sc.Fits(me, o, en, nd, al, nb)) == True{} : Bool}, eq: {Sc.Takes(me, S.Bytes(e), S.Bytes(lm), o2, en, nd, al, nb) == False{} : Bool}) -> Gc.Le(e, lm):
  stays.if(Sc.Tight(S.Bytes(lm), S.Bytes(a), nb), Sc.Fits(me, o, en, nd, al, nb), lm, a, e, nb, np, k, hl, a6, ax, ae, le, {==}, rm, (%eo : {Sc.Takes(me, S.Bytes(e), S.Bytes(lm), _, en, nd, al, nb) == False{} : Bool}; eq))

# where the lane stands before its records: in its nursery the free memory is before the limit; in a room at the end of its old space the nursery starts before it
def Inn(b: Bool, +a: Nat, +st: Nat, +lm: Nat) -> Data:
  match b:
    case True{}:
      Gc.Le(a, lm)
    case False{}:
      Gc.Le(st, lm)

def tight.of(b: Bool, q: Bool, +me: U32, +a: Nat, +e: Nat, +st: Nat, +lm: Nat, +tp: Nat, +en: U32, +nd: U32, +al8: U32, +nb: U32, +np: Nat, +k: Quarter(nb, np), +hl: Mn.Near(lm), +a6: Gc.Le(64n, a), +ae: Gc.Le(a, e), +le: Gc.Le(e, Nat.add(48n, a)), inn: Inn(b, a, st, lm),
  rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), Sc.Free(b, S.Bytes(a), S.Bytes(st)), nb)), Sc.Fits(me, S.Bytes(tp), en, nd, al8, nb)) == True{} : Bool},
  eq: {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(Ss.At(b, tp, e)), en, nd, al8, nb) == q : Bool}) -> Gc.Le(Ss.Start(b, q, e, st, tp), Ss.Lim(b, q, e, tp, lm, np)):
  match b q inn:
    case True{} True{} _:
      new(tp, np, one(nb, np, k))
    case False{} True{} _:
      new(e, np, one(nb, np, k))
    case False{} False{} inn:
      inn
    case True{} False{} al:
      stays.at(me, a, e, lm, S.Bytes(tp), S.Bytes(Ss.At(True{}, tp, e)), en, nd, al8, nb, np, k, hl, a6, al, ae, le, {==}, rm, eq)

# LAW: b: whether the lane is in its nursery; q: whether it takes a new one; a: its free memory before the records, and e after them. rm: Roomy. in: a nursery starts before its limit
def tight(+b: Bool, +q: Bool, +me: U32, +a: Nat, +e: Nat, +st: Nat, +lm: Nat, +tp: Nat, +en: U32, +nd: U32, +al8: U32, +nb: U32, +np: Nat, +k: Quarter(nb, np), +hl: Mn.Near(lm), +a6: Gc.Le(64n, a), +ae: Gc.Le(a, e), +le: Gc.Le(e, Nat.add(48n, a)), +inn: Inn(b, a, st, lm),
  +rm: {Bool.or(Bool.not(Sc.Tight(S.Bytes(lm), Sc.Free(b, S.Bytes(a), S.Bytes(st)), nb)), Sc.Fits(me, S.Bytes(tp), en, nd, al8, nb)) == True{} : Bool},
  +eq: {Sc.Takes(me, Sc.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(Ss.At(b, tp, e)), en, nd, al8, nb) == q : Bool}) -> Gc.And(Gc.Le(Ss.Start(b, q, e, st, tp), Ss.Lim(b, q, e, tp, lm, np)), Gc.Le(Ss.Start(b, q, e, st, tp), Ss.Lim(b, q, e, tp, lm, np))):
  +a1 = {tight.of(b, q, me, a, e, st, lm, tp, en, nd, al8, nb, np, k, hl, a6, ae, le, inn, rm, eq) : Gc.Le(Ss.Start(b, q, e, st, tp), Ss.Lim(b, q, e, tp, lm, np))}
  (a1, a1)

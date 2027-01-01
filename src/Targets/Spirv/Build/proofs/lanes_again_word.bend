# The results of the entries before the last one
# ==============================================
#
# As ./lanes_waits_ready.bend, for a lane that hears the value of its last entry: then the word of the results has the bit of this entry. Cut by the mask of the entries before it, the word is right for them. LEMMA now.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_heard.bend as He
import ./lanes_make_numbers.bend as Mn
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ./lanes_taken.bend as T
import ./lanes_takes_on.bend as Tk
import ../../Machine/proofs/top_text.bend as To
import ./lanes_more_count.bend as Mo
import ./lanes_boots_decide.bend as Bd
import ./lanes_waits_ready.bend as Wr

def Seen8() -> Data:
  List<&2, D.Seen>

# the bits of the entries es, from i on, and nothing of those behind
def Bits(es: T.Entries(), +i: Nat, +rs: U32, +said: T.Nats()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Gc.And({As.Bit(i, rs) == False{} : Bool}, Bits(rest, 1n+i, rs, said))
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Gc.Alt({As.Bit(i, rs) == False{} : Bool}, S.Yes(S.Nats.has(said, id))), Bits(rest, 1n+i, rs, said))

def less(es: T.Entries(), +i: Nat, +rs: U32, +said: T.Nats(), h: N.Ready.bits(es, i, rs, said)) -> Bits(es, i, rs, said):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, b}:
      (a, less(rest, 1n+i, rs, said, b))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{a, b}:
      (a, less(rest, 1n+i, rs, said, b))

# A mask
# ------

def both(es: T.Entries(), +i: Nat, +rs: U32, +m: U32, +said: T.Nats(), h: Bits(es, i, rs, said)) -> Bits(es, i, U32.and(rs, m), said):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{x, t}:
      (Mo.bit(i, rs, m, x), both(rest, 1n+i, rs, m, said, t))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{Inl{x}, t}:
      (Inl{Mo.bit(i, rs, m, x)}, both(rest, 1n+i, rs, m, said, t))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{Inr{x}, t}:
      (Inr{x}, both(rest, 1n+i, rs, m, said, t))

def high(i: Nat, h: Gc.Le(i, 8n)) -> {U32.shrn(To.Mask(i), i) == 0 : U32}:
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+(+p):
      K.ff({U32.shrn(To.Mask(9n+p), 9n+p) == 0 : U32}, h)

# the mask of all entries of es: nothing is behind them
def cut(es: T.Entries(), +i: Nat, +m: Nat, +rs: U32, +said: T.Nats(), +em: {Nat.add(He.Len(es), i) == m : Nat}, +h8: Gc.Le(m, 8n), h: Bits(es, i, rs, said)) -> N.Ready.bits(es, i, U32.and(rs, To.Mask(m)), said):
  match es em h:
    case Nil{} em _:
      %em : {U32.shrn(U32.and(rs, To.Mask(_)), i) == 0 : U32}
      %Equal.sym(U32, U32.shrn(U32.and(rs, To.Mask(i)), i), U32.and(U32.shrn(rs, i), U32.shrn(To.Mask(i), i)), Mo.shrn(i, rs, To.Mask(i))) : {_ == 0 : U32}
      %Equal.sym(U32, U32.shrn(To.Mask(i), i), 0, high(i, (%Equal.sym(Nat, i, m, em) : Gc.Le(_, 8n); h8))) : {U32.and(U32.shrn(rs, i), _) == 0 : U32}
      Bd.and.none(U32.shrn(rs, i))
    case Con{S.Entry.closed{_, _}, +rest} em Tuple{x, t}:
      (Mo.bit(i, rs, To.Mask(m), x), cut(rest, 1n+i, m, rs, said, Equal.trans(Nat, Nat.add(He.Len(rest), 1n+i), 1n+Nat.add(He.Len(rest), i), m, K.add.succ(He.Len(rest), i), em), h8, t))
    case Con{S.Entry{_, _, _, _}, +rest} em Tuple{Inl{x}, t}:
      (Inl{Mo.bit(i, rs, To.Mask(m), x)}, cut(rest, 1n+i, m, rs, said, Equal.trans(Nat, Nat.add(He.Len(rest), 1n+i), 1n+Nat.add(He.Len(rest), i), m, K.add.succ(He.Len(rest), i), em), h8, t))
    case Con{S.Entry{_, _, _, _}, +rest} em Tuple{Inr{x}, t}:
      (Inr{x}, cut(rest, 1n+i, m, rs, said, Equal.trans(Nat, Nat.add(He.Len(rest), 1n+i), 1n+Nat.add(He.Len(rest), i), m, K.add.succ(He.Len(rest), i), em), h8, t))

# What the lane has read of the entries es
# ----------------------------------------

def later(es: T.Entries(), +k: Nat, +j: Nat, +x: U32, +vs: T.Nats(), +h8: Gc.Le(Nat.add(He.Len(es), k), 8n), +lt: Gc.Le(1n+j, k), h: Bits(es, k, x, vs)) -> Bits(es, k, U32.or(x, D.Bit(j)), vs):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, b}:
      +hk = {He.here(He.Len(rest), k, h8) : Gc.Le(1n+k, 8n)}
      (Equal.trans(Bool, As.Bit(k, U32.or(x, D.Bit(j))), As.Bit(k, x), False{}, He.bit.other(k, j, x, hk, K.le.trans(1n+j, k, 8n, lt, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), hk)), He.ne.lt(k, j, lt)), a), later(rest, 1n+k, j, x, vs, He.up.next(He.Len(rest), k, h8), K.le.succ(1n+j, k, lt), b))
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{a, b}:
      +hk = {He.here(He.Len(rest), k, h8) : Gc.Le(1n+k, 8n)}
      (He.bit.alt(k, x, U32.or(x, D.Bit(j)), S.Yes(S.Nats.has(vs, id)), He.bit.other(k, j, x, hk, K.le.trans(1n+j, k, 8n, lt, K.le.trans(k, 1n+k, 8n, K.le.succ(k, k, K.le.refl(k)), hk)), He.ne.lt(k, j, lt)), a), later(rest, 1n+k, j, x, vs, He.up.next(He.Len(rest), k, h8), K.le.succ(1n+j, k, lt), b))

def pick.later(z: Bool, +es: T.Entries(), +i: Nat, +rd: U32, +vs: T.Nats(), +h8: Gc.Le(Nat.add(He.Len(es), 1n+i), 8n), h: Bits(es, 1n+i, rd, vs)) -> Bits(es, 1n+i, He.Pick(z, i, rd), vs):
  match z:
    case True{}:
      later(es, 1n+i, i, rd, vs, h8, K.le.refl(1n+i), h)
    case False{}:
      h

def Reads(xs: List<&2, D.Seen>, es: T.Entries(), +i: Nat, +fc: U32, +vs: T.Nats()) -> Data:
  match xs es:
    case Nil{} _:
      Unit
    case Con{_, _} Nil{}:
      Unit
    case Con{x, more} Con{e, rest}:
      Gc.And(He.Fits(e, He.Hits(i, fc, x), vs), Reads(more, rest, 1n+i, fc, vs))

# LEMMA
def readies(n: Nat, xs: List<&2, D.Seen>, es: T.Entries(), +i: Nat, +fc: U32, +rd: U32, +vs: T.Nats(), +hn: Gc.Le(Nat.add(n, i), 8n), +he: Gc.Le(Nat.add(He.Len(es), i), 8n), r: Reads(xs, es, i, fc, vs), h: Bits(es, i, rd, vs)) -> Bits(es, i, D.Readies(n, i, xs, fc, rd), vs):
  match n xs es r h:
    case 0n _ _ _ h0:
      h0
    case 1n+(+m) Nil{} _ _ h0:
      h0
    case 1n+(+m) Con{+x, +more} Nil{} _ _:
      Unit{}
    case 1n+(+m) Con{+x, +more} Con{S.Entry.closed{_, _}, +rest} Tuple{f, r1} Tuple{a, b}:
      +z = He.Hits(i, fc, x)
      +rd1 = He.Pick(z, i, rd)
      %Equal.sym(U32, D.One(i, fc, x, rd), rd1, He.one.is(i, fc, x, rd)) : Gc.And({As.Bit(i, D.Readies(m, 1n+i, more, fc, _)) == False{} : Bool}, Bits(rest, 1n+i, D.Readies(m, 1n+i, more, fc, _), vs))
      (He.closed.bit(z, i, rd, D.Readies(m, 1n+i, more, fc, rd1), He.before(m, more, 1n+i, i, fc, rd1, He.up.next(m, i, hn), K.le.refl(1n+i)), f, a),
        readies(m, more, rest, 1n+i, fc, rd1, vs, He.up.next(m, i, hn), He.up.next(He.Len(rest), i, he), r1, pick.later(z, rest, i, rd, vs, He.up.next(He.Len(rest), i, he), b)))
    case 1n+(+m) Con{+x, +more} Con{S.Entry{+id, _, _, _}, +rest} Tuple{f, r1} Tuple{a, b}:
      +z = He.Hits(i, fc, x)
      +rd1 = He.Pick(z, i, rd)
      %Equal.sym(U32, D.One(i, fc, x, rd), rd1, He.one.is(i, fc, x, rd)) : Gc.And(Gc.Alt({As.Bit(i, D.Readies(m, 1n+i, more, fc, _)) == False{} : Bool}, S.Yes(S.Nats.has(vs, id))), Bits(rest, 1n+i, D.Readies(m, 1n+i, more, fc, _), vs))
      (He.entry.bit(z, i, rd, D.Readies(m, 1n+i, more, fc, rd1), S.Yes(S.Nats.has(vs, id)), He.before(m, more, 1n+i, i, fc, rd1, He.up.next(m, i, hn), K.le.refl(1n+i)), f, a),
        readies(m, more, rest, 1n+i, fc, rd1, vs, He.up.next(m, i, hn), He.up.next(He.Len(rest), i, he), r1, pick.later(z, rest, i, rd, vs, He.up.next(He.Len(rest), i, he), b)))

def reads(k: Nat, es: T.Entries(), +j: Nat, xs: Seen8(), +m: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +vs: T.Nats(), +h8: Gc.Le(Nat.add(k, j), 8n), +sf: Se.Small(1n+m), h: Sn.Seens(k, j, xs, bs, two, l, b, Gr.U(1n+m)), g: Mk.Held(es, j, bs, two, l), kn: Sn.Knowns(es, bs, vs)) -> Reads(xs, es, j, Gr.U(1n+m), vs):
  match k es xs h g kn:
    case _ +es0 Nil{} _ _ _:
      Unit{}
    case 0n +es0 Con{+x, +more} h0 _ _:
      Empty.absurd(Reads(Con{x, more}, es0, j, Gr.U(1n+m), vs), h0)
    case 1n+(+p) Nil{} Con{_, _} _ _ _:
      Unit{}
    case 1n+(+p) Con{S.Entry.closed{+z, +fs}, +rest} Con{D.Seen{+r, +q, +v}, +more} Tuple{Tuple{+a, _}, h1} Tuple{Tuple{+c, _}, g1} kn0:
      +e = {Wr.one(bs, two, l, Mk.Rec(j), 0, r, c, a) : {0 == r : U32}}
      ((%e : {He.Hits(j, Gr.U(1n+m), D.Seen{_, q, v}) == False{} : Bool}; Sn.not.taken(j, Gr.U(1n+m), 0, q, v, Sn.no.record(j, Gr.U(1n+m), q))),
        reads(p, rest, 1n+j, more, m, bs, two, l, b, vs, He.up.next(p, j, h8), sf, h1, g1, kn0))
    case 1n+(+p) Con{S.Entry{+i, +o, +ph, +fs}, +rest} Con{D.Seen{+r, +q, +v}, +more} Tuple{Tuple{+a, Tuple{_, +t}}, h1} Tuple{Tuple{+c, _}, g1} Tuple{Tuple{+nr, Tuple{_, +kq}}, kn1}:
      +e = {Wr.one(bs, two, l, Mk.Rec(j), S.Bytes(i), r, c, a) : {S.Bytes(i) == r : U32}}
      ((%e : Gc.Alt({He.Hits(j, Gr.U(1n+m), D.Seen{_, q, v}) == False{} : Bool}, S.Yes(S.Nats.has(vs, i))); Wr.entry(j, Gr.U(1n+m), q, v, b, bs, i, vs, nr, kq, Wr.told.as(bs, b, Gr.U(1n+m), j, r, S.Bytes(i), q, v, Equal.sym(U32, S.Bytes(i), r, e), t))),
        reads(p, rest, 1n+j, more, m, bs, two, l, b, vs, He.up.next(p, j, h8), sf, h1, g1, kn1))

# the word of the results, then cut for es and the last entry, and then for es
def Low(+rs: U32, +es: T.Entries(), +vs: T.Nats()) -> Data:
  Gc.And({As.Bit(0n, rs) == False{} : Bool}, Bits(es, 1n, rs, vs))

def low(+es: T.Entries(), +m: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +b: Bool, +vs: T.Nats(), +rd: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +em: {Nat.add(He.Len(es), 1n) == m : Nat}, +h8: Gc.Le(1n+m, 8n), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +ho: Bt.Slot.is(bs, two, l, 65n, 3),
  +hs: Mk.Held(es, 1n, bs, two, l), +kn: Sn.Knowns(es, bs, vs), +t: Wr.Tolds(v, two, bs, b, Gr.U(1n+m), v0, v1, v2, v3, v4, v5, v6, v7), h: N.Ready.now(rd, 1n, es, vs)) -> Low(D.Readies(8n, 0n, Wr.Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(1n+m), rd), es, vs):
  match h:
    case Tuple{+b0, +bt}:
      +fc = {Gr.U(1n+m) : U32}
      +sf = {K.le.trans(1n+m, 8n, 448n, h8, {==}) : Se.Small(1n+m)}
      +rest = {K.p2.snd(Gc.And(Bt.Slot.is(bs, two, l, 64n, Tk.Val(v, two, 64)), Gc.And(Bt.Slot.is(bs, two, l, 65n, Tk.Val(v, two, 65)), D.Told(bs, b, fc, 0n, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0))), Sn.Seens(7n, 1n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), bs, two, l, b, fc), Wr.eight(bs, two, l, v, b, fc, v0, v1, v2, v3, v4, v5, v6, v7, sm, vw, t)) : Sn.Seens(7n, 1n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), bs, two, l, b, fc)}
      %Equal.sym(U32, D.One(0n, fc, D.Seen{Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0}, rd), rd, Wr.own(bs, two, l, fc, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0, rd, Wr.slot(bs, two, l, v, 65n, {==}, sm, vw), ho)) : Low(D.Readies(7n, 1n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), fc, _), es, vs)
      (Equal.trans(Bool, As.Bit(0n, D.Readies(7n, 1n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), fc, rd)), As.Bit(0n, rd), False{}, He.before(7n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), 1n, 0n, fc, rd, {==}, {==}), b0),
        readies(7n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), es, 1n, fc, rd, vs, {==}, (%Equal.sym(Nat, Nat.add(He.Len(es), 1n), m, em) : Gc.Le(_, 8n); K.le.trans(m, 1n+m, 8n, K.le.succ(m, m, K.le.refl(m)), h8)),
          reads(7n, es, 1n, Wr.Seven(v, two, v1, v2, v3, v4, v5, v6, v7), m, bs, two, l, b, vs, {==}, sf, rest, hs, kn), less(es, 1n, rd, vs, bt)))

# LEMMA. m: the mask that the pass puts, and j the one of the cut
def now(+es: T.Entries(), +j: Nat, +m: U32, +rs: U32, +vs: T.Nats(), +em: {Nat.add(He.Len(es), 1n) == j : Nat}, +h8: Gc.Le(j, 8n), h: Low(rs, es, vs)) -> N.Ready.now(U32.and(U32.and(rs, m), To.Mask(j)), 1n, es, vs):
  (a, b) = h
  (Mo.bit(0n, U32.and(rs, m), To.Mask(j), Mo.bit(0n, rs, m, a)), cut(es, 1n, j, U32.and(rs, m), vs, em, h8, both(es, 1n, rs, m, vs, b)))

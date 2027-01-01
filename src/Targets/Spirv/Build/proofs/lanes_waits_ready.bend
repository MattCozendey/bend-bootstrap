# The results that a lane that waits on has heard
# ===============================================
#
# The lane 1 + k waits for the result of its last entry, and its pass finds none there. For the other entries it hears again what their records say: a new bit is of an offer with a value. LEMMA now: so the word of the results is right for
# its task (N.Ready.now). The entries are in the places from 1 on, behind the own work; the place m has the record that it waits for.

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

def Seen8() -> Data:
  List<&2, D.Seen>

def Mu() -> Data:
  Maybe<&2, U32>

def one(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, +y: U32, a: Bt.Slot.is(bs, two, l, i, x), b: Bt.Slot.is(bs, two, l, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Bt.Slot(bs, two, l, i), Some{y}, Equal.sym(Mu(), Bt.Slot(bs, two, l, i), Some{x}, a), b))

# behind the entries of the task
# ------------------------------

def beyond(k: Nat, +j: Nat, xs: Seen8(), +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +vs: T.Nats(), +h8: Gc.Le(Nat.add(k, j), 8n), +sf: Se.Small(f), +hf: Gc.Le(f, j), h: Sn.Seens(k, j, xs, bs, two, l, b, Gr.U(f))) -> He.Reads(xs, Nil{}, j, Gr.U(f), vs):
  match k xs h:
    case _ Nil{} _:
      Unit{}
    case 0n Con{+x, +more} h0:
      Empty.absurd(He.Reads(Con{x, more}, Nil{}, j, Gr.U(f), vs), h0)
    case 1n+(+p) Con{D.Seen{+r, +q, +v}, +more} Tuple{_, g}:
      (Sn.not.taken(j, Gr.U(f), r, q, v, Sn.and.first(U32.is_lt(U32.from_nat(j), Gr.U(f)), U32.is_ne(r, 0) && U32.is_ne(q, 3), Sn.far(j, f, Sn.small(j, He.here(p, j, h8)), sf, hf))),
        beyond(p, 1n+j, more, f, bs, two, l, b, vs, He.up.next(p, j, h8), sf, K.le.succ(f, j, hf), g))

# What the record of an entry says
# --------------------------------

# as the lane has read it
def heard(+b: Bool, +bs: Mm.Buffers, +id: Nat, +v: U32, +nr: Mn.Near(id), h: {Me.Read(bs, 1, U32.add(O.Right(S.Bytes(id), 2n), U32.add(2, Me.Bit(b)))) == Some{v} : Mu()}) -> {Me.Read(bs, 1, Gr.U(Sn.At(id, Sn.Told.at(b)))) == Some{v} : Mu()}:
  %Sn.told(b, id, nr) : {Me.Read(bs, 1, _) == Some{v} : Mu()}
  h

def entry(+j: Nat, +fc: U32, +q: U32, +v: U32, +b: Bool, +bs: Mm.Buffers, +id: Nat, +vs: T.Nats(), +nr: Mn.Near(id), +kn: Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)), h: D.Told(bs, b, fc, j, S.Bytes(id), q, v)) -> Gc.Alt({He.Hits(j, fc, D.Seen{S.Bytes(id), q, v}) == False{} : Bool}, S.Yes(S.Nats.has(vs, id))):
  match h:
    case Inl{+a}:
      Inl{Sn.not.taken(j, fc, S.Bytes(id), q, v, a)}
    case Inr{+a}:
      Sn.hit(j, fc, S.Bytes(id), q, v, S.Yes(S.Nats.has(vs, id)), Sn.value(b, bs, id, vs, v, heard(b, bs, id, v, nr, a), kn))

# the word that it waits for
def Silent(+b: Bool, +bs: Mm.Buffers, +id: Nat) -> Data:
  {Me.Read(bs, 1, Gr.U(Sn.At(id, Sn.Told.at(b)))) == Some{0} : Mu()}

def silent(+j: Nat, +fc: U32, +q: U32, +v: U32, +b: Bool, +bs: Mm.Buffers, +id: Nat, +nr: Mn.Near(id), +si: Silent(b, bs, id), h: D.Told(bs, b, fc, j, S.Bytes(id), q, v)) -> {He.Hits(j, fc, D.Seen{S.Bytes(id), q, v}) == False{} : Bool}:
  match h:
    case Inl{+a}:
      Sn.not.taken(j, fc, S.Bytes(id), q, v, a)
    case Inr{+a}:
      +e = {K.some.inj(U32, 0, v, Equal.trans(Mu(), Some{0}, Me.Read(bs, 1, Gr.U(Sn.At(id, Sn.Told.at(b)))), Some{v}, Equal.sym(Mu(), Me.Read(bs, 1, Gr.U(Sn.At(id, Sn.Told.at(b)))), Some{0}, si), heard(b, bs, id, v, nr, a))) : {0 == v : U32}}
      %e : {He.Hits(j, fc, D.Seen{S.Bytes(id), q, _}) == False{} : Bool}
      Sn.and.none(D.Taken(U32.from_nat(j), fc, S.Bytes(id), q))

def told.as(+bs: Mm.Buffers, +b: Bool, +fc: U32, +j: Nat, +r: U32, +r2: U32, +q: U32, +v: U32, +e: {r == r2 : U32}, h: D.Told(bs, b, fc, j, r, q, v)) -> D.Told(bs, b, fc, j, r2, q, v):
  %e : D.Told(bs, b, fc, j, _, q, v)
  h

# All places
# ----------

# the place m is the one behind the entries es, and has the record id
def Last(+m: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Gc.And(Bt.Slot.is(bs, two, l, Mk.Rec(m), S.Bytes(id)), Gc.And(Mn.Near(id), Silent(b, bs, id)))

def last(+m: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +r: U32, +q: U32, +v: U32, +fc: U32, +e: {j == m : Nat}, +a: Bt.Slot.is(bs, two, l, Mk.Rec(j), r), +t: D.Told(bs, b, fc, j, r, q, v), h: Last(m, id, b, bs, two, l)) -> {He.Hits(j, fc, D.Seen{r, q, v}) == False{} : Bool}:
  match h:
    case Tuple{+c, Tuple{+nr, +si}}:
      +d = {(%Equal.sym(Nat, j, m, e) : Bt.Slot.is(bs, two, l, Mk.Rec(_), S.Bytes(id)); c) : Bt.Slot.is(bs, two, l, Mk.Rec(j), S.Bytes(id))}
      +er = {one(bs, two, l, Mk.Rec(j), r, S.Bytes(id), a, d) : {r == S.Bytes(id) : U32}}
      %Equal.sym(U32, r, S.Bytes(id), er) : {He.Hits(j, fc, D.Seen{_, q, v}) == False{} : Bool}
      silent(j, fc, q, v, b, bs, id, nr, si, told.as(bs, b, fc, j, r, S.Bytes(id), q, v, er, t))

def reads(k: Nat, es: T.Entries(), +j: Nat, xs: Seen8(), +m: Nat, +id: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +vs: T.Nats(), +em: {Nat.add(He.Len(es), j) == m : Nat}, +h8: Gc.Le(Nat.add(k, j), 8n), +sf: Se.Small(1n+m), +la: Last(m, id, b, bs, two, l), h: Sn.Seens(k, j, xs, bs, two, l, b, Gr.U(1n+m)), g: Mk.Held(es, j, bs, two, l), kn: Sn.Knowns(es, bs, vs)) -> He.Reads(xs, es, j, Gr.U(1n+m), vs):
  match k es xs h g kn:
    case _ +es0 Nil{} _ _ _:
      Unit{}
    case 0n +es0 Con{+x, +more} h0 _ _:
      Empty.absurd(He.Reads(Con{x, more}, es0, j, Gr.U(1n+m), vs), h0)
    case 1n+(+p) Nil{} Con{D.Seen{+r, +q, +v}, +more} Tuple{Tuple{+a, Tuple{_, +t}}, h1} _ _:
      (last(m, j, id, b, bs, two, l, r, q, v, Gr.U(1n+m), em, a, t, la), beyond(p, 1n+j, more, 1n+m, bs, two, l, b, vs, He.up.next(p, j, h8), sf, (%em : Gc.Le(1n+_, 1n+j); K.le.refl(1n+j)), h1))
    case 1n+(+p) Con{S.Entry.closed{+z, +fs}, +rest} Con{D.Seen{+r, +q, +v}, +more} Tuple{Tuple{+a, _}, h1} Tuple{Tuple{+c, _}, g1} kn0:
      +e = {one(bs, two, l, Mk.Rec(j), 0, r, c, a) : {0 == r : U32}}
      ((%e : {He.Hits(j, Gr.U(1n+m), D.Seen{_, q, v}) == False{} : Bool}; Sn.not.taken(j, Gr.U(1n+m), 0, q, v, Sn.no.record(j, Gr.U(1n+m), q))),
        reads(p, rest, 1n+j, more, m, id, bs, two, l, b, vs, Equal.trans(Nat, Nat.add(He.Len(rest), 1n+j), 1n+Nat.add(He.Len(rest), j), m, K.add.succ(He.Len(rest), j), em), He.up.next(p, j, h8), sf, la, h1, g1, kn0))
    case 1n+(+p) Con{S.Entry{+i, +o, +ph, +fs}, +rest} Con{D.Seen{+r, +q, +v}, +more} Tuple{Tuple{+a, Tuple{_, +t}}, h1} Tuple{Tuple{+c, _}, g1} Tuple{Tuple{+nr, Tuple{_, +kq}}, kn1}:
      +e = {one(bs, two, l, Mk.Rec(j), S.Bytes(i), r, c, a) : {S.Bytes(i) == r : U32}}
      ((%e : Gc.Alt({He.Hits(j, Gr.U(1n+m), D.Seen{_, q, v}) == False{} : Bool}, S.Yes(S.Nats.has(vs, i))); entry(j, Gr.U(1n+m), q, v, b, bs, i, vs, nr, kq, told.as(bs, b, Gr.U(1n+m), j, r, S.Bytes(i), q, v, Equal.sym(U32, S.Bytes(i), r, e), t))),
        reads(p, rest, 1n+j, more, m, id, bs, two, l, b, vs, Equal.trans(Nat, Nat.add(He.Len(rest), 1n+j), 1n+Nat.add(He.Len(rest), j), m, K.add.succ(He.Len(rest), j), em), He.up.next(p, j, h8), sf, la, h1, g1, kn1))

# The word of the results
# -----------------------

# the eight places as ./lanes_left_found.bend reads them. v: what the lane sees
def Seven(+v: Mm.Buffers, +two: Nat, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Seen8():
  [D.Seen{Tk.Val(v, two, 66), Tk.Val(v, two, 67), v1}, D.Seen{Tk.Val(v, two, 68), Tk.Val(v, two, 69), v2}, D.Seen{Tk.Val(v, two, 70), Tk.Val(v, two, 71), v3}, D.Seen{Tk.Val(v, two, 72), Tk.Val(v, two, 73), v4},
    D.Seen{Tk.Val(v, two, 74), Tk.Val(v, two, 75), v5}, D.Seen{Tk.Val(v, two, 76), Tk.Val(v, two, 77), v6}, D.Seen{Tk.Val(v, two, 78), Tk.Val(v, two, 79), v7}]

def Eight(+v: Mm.Buffers, +two: Nat, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Seen8():
  Con{D.Seen{Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0}, Seven(v, two, v1, v2, v3, v4, v5, v6, v7)}

def slot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +hi: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v)) -> Bt.Slot.is(bs, two, l, i, Tk.Val(v, two, Gr.U(i))):
  Mk.link.of(bs, l, two, v, i, Gr.U(i), Tk.Val(v, two, Gr.U(i)), sm, vw, {==}, Tk.val(bs, two, l, v, i, hi, sm, vw))

def Tolds(+v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +fc: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Data:
  Gc.And(D.Told(bs, b, fc, 0n, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0), Gc.And(D.Told(bs, b, fc, 1n, Tk.Val(v, two, 66), Tk.Val(v, two, 67), v1), Gc.And(D.Told(bs, b, fc, 2n, Tk.Val(v, two, 68), Tk.Val(v, two, 69), v2), Gc.And(D.Told(bs, b, fc, 3n, Tk.Val(v, two, 70), Tk.Val(v, two, 71), v3),
    Gc.And(D.Told(bs, b, fc, 4n, Tk.Val(v, two, 72), Tk.Val(v, two, 73), v4), Gc.And(D.Told(bs, b, fc, 5n, Tk.Val(v, two, 74), Tk.Val(v, two, 75), v5), Gc.And(D.Told(bs, b, fc, 6n, Tk.Val(v, two, 76), Tk.Val(v, two, 77), v6), D.Told(bs, b, fc, 7n, Tk.Val(v, two, 78), Tk.Val(v, two, 79), v7))))))))

def eight(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +b: Bool, +fc: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: Tolds(v, two, bs, b, fc, v0, v1, v2, v3, v4, v5, v6, v7)) -> Sn.Seens(8n, 0n, Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), bs, two, l, b, fc):
  match h:
    case Tuple{+t0, Tuple{+t1, Tuple{+t2, Tuple{+t3, Tuple{+t4, Tuple{+t5, Tuple{+t6, +t7}}}}}}}:
      ((slot(bs, two, l, v, 64n, {==}, sm, vw), (slot(bs, two, l, v, 65n, {==}, sm, vw), t0)), ((slot(bs, two, l, v, 66n, {==}, sm, vw), (slot(bs, two, l, v, 67n, {==}, sm, vw), t1)), ((slot(bs, two, l, v, 68n, {==}, sm, vw), (slot(bs, two, l, v, 69n, {==}, sm, vw), t2)), ((slot(bs, two, l, v, 70n, {==}, sm, vw), (slot(bs, two, l, v, 71n, {==}, sm, vw), t3)),
        ((slot(bs, two, l, v, 72n, {==}, sm, vw), (slot(bs, two, l, v, 73n, {==}, sm, vw), t4)), ((slot(bs, two, l, v, 74n, {==}, sm, vw), (slot(bs, two, l, v, 75n, {==}, sm, vw), t5)), ((slot(bs, two, l, v, 76n, {==}, sm, vw), (slot(bs, two, l, v, 77n, {==}, sm, vw), t6)), ((slot(bs, two, l, v, 78n, {==}, sm, vw), (slot(bs, two, l, v, 79n, {==}, sm, vw), t7)), Unit{}))))))))

# the place of the own work gives no bit
def own.no(a: Bool, b: Bool, +c: Bool, +x: U32, +y: U32) -> {Bool.pick(U32, (a && (b && False{})) && c, x, y) == y : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +fc: U32, +r: U32, +q: U32, +v: U32, +rd: U32, +a: Bt.Slot.is(bs, two, l, 65n, q), +c: Bt.Slot.is(bs, two, l, 65n, 3)) -> {D.One(0n, fc, D.Seen{r, q, v}, rd) == rd : U32}:
  %one(bs, two, l, 65n, 3, q, c, a) : {D.One(0n, fc, D.Seen{r, _, v}, rd) == rd : U32}
  own.no(U32.is_lt(0, fc), U32.is_ne(r, 0), U32.is_eq(v, 2), U32.or(rd, D.Bit(0n)), rd)

# LEMMA. id: the offer that the task waits for. rd: the results before the pass
def now(+es: T.Entries(), +m: Nat, +id: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +b: Bool, +vs: T.Nats(), +rd: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +em: {Nat.add(He.Len(es), 1n) == m : Nat}, +h8: Gc.Le(1n+m, 8n), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +la: Last(m, id, b, bs, two, l), +ho: Bt.Slot.is(bs, two, l, 65n, 3),
  +hs: Mk.Held(es, 1n, bs, two, l), +kn: Sn.Knowns(es, bs, vs), +t: Tolds(v, two, bs, b, Gr.U(1n+m), v0, v1, v2, v3, v4, v5, v6, v7), h: N.Ready.now(rd, 1n, es, vs)) -> N.Ready.now(D.Readies(8n, 0n, Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(1n+m), rd), 1n, es, vs):
  match h:
    case Tuple{+b0, +bt}:
      +fc = {Gr.U(1n+m) : U32}
      +sf = {K.le.trans(1n+m, 8n, 448n, h8, {==}) : Se.Small(1n+m)}
      +rest = {K.p2.snd(Gc.And(Bt.Slot.is(bs, two, l, 64n, Tk.Val(v, two, 64)), Gc.And(Bt.Slot.is(bs, two, l, 65n, Tk.Val(v, two, 65)), D.Told(bs, b, fc, 0n, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0))), Sn.Seens(7n, 1n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), bs, two, l, b, fc), eight(bs, two, l, v, b, fc, v0, v1, v2, v3, v4, v5, v6, v7, sm, vw, t)) : Sn.Seens(7n, 1n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), bs, two, l, b, fc)}
      %Equal.sym(U32, D.One(0n, fc, D.Seen{Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0}, rd), rd, own(bs, two, l, fc, Tk.Val(v, two, 64), Tk.Val(v, two, 65), v0, rd, slot(bs, two, l, v, 65n, {==}, sm, vw), ho)) : N.Ready.now(D.Readies(7n, 1n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), fc, _), 1n, es, vs)
      (Equal.trans(Bool, As.Bit(0n, D.Readies(7n, 1n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), fc, rd)), As.Bit(0n, rd), False{}, He.before(7n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), 1n, 0n, fc, rd, {==}, {==}), b0),
        He.readies(7n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), es, 1n, fc, rd, vs, {==}, (%Equal.sym(Nat, Nat.add(He.Len(es), 1n), m, em) : Gc.Le(_, 8n); K.le.trans(m, 1n+m, 8n, K.le.succ(m, m, K.le.refl(m)), h8)),
          reads(7n, es, 1n, Seven(v, two, v1, v2, v3, v4, v5, v6, v7), m, id, bs, two, l, b, vs, em, {==}, sf, la, rest, hs, kn), bt))

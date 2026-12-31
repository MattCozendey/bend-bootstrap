# The records of the entries
# =========================
#
# The slice has the record of each entry of a lane, and no record is at the word 0: it is a place in the memory, and all places are above the first words. So Reads of ./lanes_end_lead.bend holds for the words that Report
# reads.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Na
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Machine/proofs/report_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Aa
import ./lanes_main.bend as M
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_memory.bend as Me
import ./lanes_make_ready.bend as Mr
import ./lanes_still_lane.bend as L0
import ./lanes_end_lead.bend as Le

def Spots() -> Data:
  List<&2, Gc.Spot>

# A place of the memory
# ---------------------

# the bytes of a place of the memory are no 0
def Some(+id: Nat) -> Data:
  {U32.is_eq(S.Bytes(id), 0) == False{} : Bool}

# half of the words of whole pages
def half.pages(+n: U32, h: Up.Paged(n)) -> Mn.Near(U32.to_nat(U32.shrn(n, 1n))):
  match h:
    case (+a, +e):
      +d = U32.div(n, 16384)
      +q = {U32.to_nat(d) : Nat}
      +l = {(%K.most.number() : {Nat.is_lt(q, _) == True{} : Bool}; Equal.trans(Bool, Nat.is_lt(q, U32.to_nat(65536)), U32.is_lt(d, 65536), True{}, Equal.sym(Bool, U32.is_lt(d, 65536), Nat.is_lt(q, U32.to_nat(65536)), Nt.lt.to(d, 65536)), a)) : {Nat.is_lt(q, Nm.n65536()) == True{} : Bool}}
      %e : Mn.Near(U32.to_nat(U32.shrn(_, 1n)))
      %Nt.from.to(d) : Mn.Near(U32.to_nat(U32.shrn(U32.mul(_, 16384), 1n)))
      %Equal.sym(Nat, U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)), Mn.W(q), Me.half.size(q, l)) : Mn.Near(_)
      Mn.whole.near(q, Me.q.most(q, l))

def has.in(ps: Spots(), +a: Nat, +n: Nat, +hi: Nat, r: N.Places.real(ps), w: Ap.Within(ps, 0n, hi), h: Gc.Spots.has(ps, a, n)) -> Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), hi)):
  match ps r w h:
    case Nil{} _ _ e:
      Empty.absurd(Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), hi)), e)
    case Con{Gc.Spot{+b, +m}, _} Tuple{x, _} Tuple{Tuple{_, y}, _} Inl{Tuple{e1, e2}}:
      %e1 : Gc.And(Gc.Le(4n, _), Gc.Le(Nat.add(n, _), hi))
      %e2 : Gc.And(Gc.Le(4n, b), Gc.Le(Nat.add(_, b), hi))
      (x, y)
    case Con{Gc.Spot{_, _}, rest} Tuple{_, r} Tuple{_, w} Inr{h}:
      has.in(rest, a, n, hi, r, w, h)

def some.at(+a: Nat, +n: Nat, +hi: Nat, +ne: Mn.Near(hi), h: Gc.And(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), hi))) -> Some(a):
  match h:
    case (+x, +y):
      Mr.bytes.some(a, K.le.trans(a, hi, Mn.T(13n, U32.to_nat(65535)), K.le.trans(a, Nat.add(n, a), hi, K.le.right(n, a), y), ne), K.le.trans(1n, 4n, a, {==}, x))

# the notes of the state, in a memory of whole pages
def some.notes(+shown: Spots(), +notes: Spots(), +sp: Spots(), +a: Nat, +k: Nat, +n: U32, +pg: Up.Paged(n), +r: N.Places.real(Ap.app(shown, Ap.app(notes, sp))), +w: Ap.Within(Ap.app(shown, Ap.app(notes, sp)), 0n, U32.to_nat(U32.shrn(n, 1n))), h: Gc.Spots.has(notes, a, k)) -> Some(a):
  +hi = {U32.to_nat(U32.shrn(n, 1n)) : Nat}
  +r1 = {K.p2.snd(N.Places.real(shown), N.Places.real(Ap.app(notes, sp)), Aa.real.app(shown, Ap.app(notes, sp), r)) : N.Places.real(Ap.app(notes, sp))}
  +w1 = {K.p2.snd(Ap.Within(shown, 0n, hi), Ap.Within(Ap.app(notes, sp), 0n, hi), Me.within.split(shown, Ap.app(notes, sp), 0n, hi, w)) : Ap.Within(Ap.app(notes, sp), 0n, hi)}
  some.at(a, k, hi, half.pages(n, pg), has.in(notes, a, k, hi, K.p2.fst(N.Places.real(notes), N.Places.real(sp), Aa.real.app(notes, sp, r1)), K.p2.fst(Ap.Within(notes, 0n, hi), Ap.Within(sp, 0n, hi), Me.within.split(notes, sp, 0n, hi, w1)), h))

# all notes of the cells
def Notes.some(+notes: Spots()) -> Data:
  Hp.Ex(Spots(), shown => Hp.Ex(Spots(), sp => Hp.Ex(U32, n => Gc.And(Up.Paged(n), Gc.And(N.Places.real(Ap.app(shown, Ap.app(notes, sp))), Ap.Within(Ap.app(shown, Ap.app(notes, sp)), 0n, U32.to_nat(U32.shrn(n, 1n))))))))

def size.one(+bs: Mm.Buffers, +n: U32, +p: U32, a: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, b: {W.Size(bs, 1) == Some{p} : Maybe<&2, U32>}) -> {n == p : U32}:
  K.some.inj(U32, n, p, Equal.trans(Maybe<&2, U32>, Some{n}, W.Size(bs, 1), Some{p}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{n}, a), b))

def notes.some(+y: Rt.Layout, +bs: Mm.Buffers, c: S.Cells, w: M.Whole(bs, 1), h: N.Cells.real(y, bs, c)) -> Notes.some(N.Cells.notes(c)):
  match c w h:
    case S.Cells{+m, +shown, +notes, +ss} Tuple{+n, Tuple{+a, +pg}} Tuple{+r, Tuple{+p, Tuple{b, +wi}}}:
      (shown, (S.Spaces.spans(ss, y), (n, (pg, (r, (%Equal.sym(U32, n, p, size.one(bs, n, p, a, b)) : Ap.Within(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y))), 0n, U32.to_nat(U32.shrn(_, 1n))); wi))))))

def some.of(+notes: Spots(), +a: Nat, +k: Nat, s: Notes.some(notes), h: Gc.Spots.has(notes, a, k)) -> Some(a):
  match s:
    case (+shown, (+sp, (+n, (+pg, (+r, +w))))):
      some.notes(shown, notes, sp, a, k, n, pg, r, w, h)

# the record of an offer
def record.some(c: S.Cells, +id: Nat, +f: Fl.Frame, +fs: S.Frames(), s: Notes.some(N.Cells.notes(c)), h: S.Record.at(c, id, f, fs)) -> Some(id):
  match c h:
    case S.Cells{_, _, +notes, _} Tuple{a, _}:
      some.of(notes, id, S.Record.words(), s, a)

# The words of the entries
# ------------------------

# w has the words 64, 66 .. 78 of the slice v
def Eight(+v: Mm.Buffers, +two: Nat, +w: Y.Recs) -> Data:
  Gc.And(S.Link.is(v, two, Gr.U(64n), Y.Rec(w, 0n)), Gc.And(S.Link.is(v, two, Gr.U(66n), Y.Rec(w, 1n)), Gc.And(S.Link.is(v, two, Gr.U(68n), Y.Rec(w, 2n)), Gc.And(S.Link.is(v, two, Gr.U(70n), Y.Rec(w, 3n)), Gc.And(S.Link.is(v, two, Gr.U(72n), Y.Rec(w, 4n)), Gc.And(S.Link.is(v, two, Gr.U(74n), Y.Rec(w, 5n)), Gc.And(S.Link.is(v, two, Gr.U(76n), Y.Rec(w, 6n)), S.Link.is(v, two, Gr.U(78n), Y.Rec(w, 7n)))))))))

def eight.at(k: Nat, +v: Mm.Buffers, +two: Nat, +w: Y.Recs, hk: Gc.Le(1n+k, 8n), h: Eight(v, two, w)) -> S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Y.Rec(w, k)):
  match k h:
    case 0n Tuple{a, _}:
      a
    case 1n Tuple{_, Tuple{a, _}}:
      a
    case 2n Tuple{_, Tuple{_, Tuple{a, _}}}:
      a
    case 3n Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}:
      a
    case 4n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}:
      a
    case 5n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}:
      a
    case 6n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}}:
      a
    case 7n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}}:
      a
    case 8n+(+p) _:
      K.ff(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(8n+p))), Y.Rec(w, 8n+p)), hk)

def link.one(+v: Mm.Buffers, +two: Nat, +i: U32, +x: U32, +y: U32, a: S.Link.is(v, two, i, x), b: S.Link.is(v, two, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, S.Link(v, two, i), Some{y}, Equal.sym(Maybe<&2, U32>, S.Link(v, two, i), Some{x}, a), b))

def zero.as(+w: Y.Recs, +k: Nat, +x: U32, +b: Bool, e: {Y.Rec(w, k) == x : U32}, z: {U32.is_eq(x, 0) == b : Bool}) -> {Le.Zero(w, k) == b : Bool}:
  %Equal.sym(U32, Y.Rec(w, k), x, e) : {U32.is_eq(_, 0) == b : Bool}
  z

def later(+k: Nat, +n: Nat, h: Gc.Le(Nat.add(k, 1n+n), 8n)) -> Gc.Le(Nat.add(1n+k, n), 8n):
  %K.add.succ(k, n) : Gc.Le(_, 8n)
  h

def here(+k: Nat, +n: Nat, +h: Gc.Le(Nat.add(k, 1n+n), 8n)) -> Gc.Le(1n+k, 8n):
  K.le.trans(1n+k, Nat.add(1n+k, n), 8n, K.le.add(1n+k, n), later(k, n, h))

# LEMMA: what the slice says of its entries is what Report reads
def reads(es: Le.Es(), +k: Nat, +c: S.Cells, +v: Mm.Buffers, +two: Nat, +w: Y.Recs, +hk: Gc.Le(Nat.add(k, L0.Len(es)), 8n), +s: Notes.some(N.Cells.notes(c)), +e: Eight(v, two, w), r: S.Records.at(es, c), h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(k))))) -> Le.Reads(es, w, k):
  match es hk r h:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} +hk r Tuple{Tuple{a, _}, more}:
      +q = {eight.at(k, v, two, w, here(k, L0.Len(rest), hk), e) : S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Y.Rec(w, k))}
      (zero.as(w, k, 0, True{}, link.one(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Y.Rec(w, k), 0, q, a), {==}), reads(rest, 1n+k, c, v, two, w, later(k, L0.Len(rest), hk), s, e, r, L0.offers.next(rest, v, two, Nat.double(k), more)))
    case Con{S.Entry{+id, +o, _, +fs}, +rest} +hk Tuple{g, r} Tuple{Tuple{a, _}, more}:
      +q = {eight.at(k, v, two, w, here(k, L0.Len(rest), hk), e) : S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Y.Rec(w, k))}
      +x = {link.one(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Y.Rec(w, k), S.Bytes(id), q, a) : {Y.Rec(w, k) == S.Bytes(id) : U32}}
      ((x, zero.as(w, k, S.Bytes(id), False{}, x, record.some(c, id, S.Offer.frame(o), fs, s, g))), reads(rest, 1n+k, c, v, two, w, later(k, L0.Len(rest), hk), s, e, r, L0.offers.next(rest, v, two, Nat.double(k), more)))

# those behind the first ones
def drop(ds: Le.Es(), +os: Le.Es(), +w: Y.Recs, +k: Nat, h: Le.Reads(List.append(&2, S.Entry, ds, os), w, k)) -> Le.Reads(os, w, Nat.add(k, L0.Len(ds))):
  match ds h:
    case Nil{} h:
      %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Le.Reads(os, w, _)
      h
    case Con{S.Entry.closed{_, _}, +rest} Tuple{_, h}:
      %Equal.sym(Nat, Nat.add(k, 1n+L0.Len(rest)), Nat.add(1n+k, L0.Len(rest)), K.add.succ(k, L0.Len(rest))) : Le.Reads(os, w, _)
      drop(rest, os, w, 1n+k, h)
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{_, h}:
      %Equal.sym(Nat, Nat.add(k, 1n+L0.Len(rest)), Nat.add(1n+k, L0.Len(rest)), K.add.succ(k, L0.Len(rest))) : Le.Reads(os, w, _)
      drop(rest, os, w, 1n+k, h)

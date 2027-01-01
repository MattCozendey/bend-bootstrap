# The words of its own board, at the end of a lane
# ===============================================
#
# The board that a lane writes at its end shows the records of its entries from word 44 on, each of them is not 0, and a lane that says that it is free has nothing. LEMMA lined: so N.Lined holds for the lane that ends.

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
import ../../../../Shared/proofs/numop.bend as No
import ../../../shared/proofs/word.bend as Wp
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_still.bend as Q
import ./lanes_still_first.bend as F
import ./lanes_still_state.bend as St
import ./lanes_end_board.bend as Bd
import ./lanes_end_code.bend as Cc
import ./lanes_end_ids.bend as Id
import ./lanes_end_one.bend as On
import ./lanes_end_other.bend as Ot
import ./lanes_solo_grown.bend as Sg
import ./lanes_end_says.bend as Sa

# The numbers
# -----------

def weak(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> Gc.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), h)

def cut.at(+p: U32, +t: U32, +x: U32, b: Bool, z: Bool, eb: {U32.is_lt(p, t) == b : Bool}, ez: {U32.is_eq(x, 0) == z : Bool}, h: {U32.is_lt(p, Bool.pick(U32, b && z, p, t)) == True{} : Bool}) -> {U32.is_eq(x, 0) == False{} : Bool}:
  match b z eb ez h:
    case True{} True{} _ _ +h:
      K.ft({U32.is_eq(x, 0) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(p, p), False{}, Equal.sym(Bool, U32.is_lt(p, p), True{}, h), No.lt.not(p, p, h)))
    case False{} True{} eb _ h:
      K.ft({U32.is_eq(x, 0) == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(p, t), False{}, Equal.sym(Bool, U32.is_lt(p, t), True{}, h), eb))
    case _ False{} _ ez _:
      ez

def cut.below(+j: U32, +p: U32, +t: U32, b: Bool, z: Bool, eb: {U32.is_lt(p, t) == b : Bool}, h: {U32.is_lt(j, Bool.pick(U32, b && z, p, t)) == True{} : Bool}) -> {U32.is_lt(j, t) == True{} : Bool}:
  match b z eb h:
    case True{} True{} eb h:
      No.lt.trans(j, p, t, h, eb)
    case True{} False{} _ h:
      h
    case False{} _ _ h:
      h

# the entry j is before the first one without a record
def full(d: Nat, +j: Nat, +w: Y.Recs, +k: Nat, +t: U32, h: {U32.is_lt(U32.from_nat(j), Y.Cuts(Nat.add(d, 1n+j), w, k, t)) == True{} : Bool}) -> {U32.is_eq(Y.Rec(w, Nat.add(j, k)), 0) == False{} : Bool}:
  match d h:
    case 0n h:
      +c = Y.Cuts(j, w, k, t)
      cut.at(U32.from_nat(j), c, Y.Rec(w, Nat.add(j, k)), U32.is_lt(U32.from_nat(j), c), U32.is_eq(Y.Rec(w, Nat.add(j, k)), 0), {==}, {==}, h)
    case 1n++e h:
      +p = Nat.add(e, 1n+j)
      +c = Y.Cuts(p, w, k, t)
      full(e, j, w, k, t, cut.below(U32.from_nat(j), U32.from_nat(p), c, U32.is_lt(U32.from_nat(p), c), U32.is_eq(Y.Rec(w, Nat.add(p, k)), 0), {==}, h))

def full.four(j: Nat, +w: Y.Recs, +k: Nat, +t: U32, hj: Gc.Le(1n+j, 4n), h: {U32.is_lt(U32.from_nat(j), Y.Cuts(4n, w, k, t)) == True{} : Bool}) -> {U32.is_eq(Y.Rec(w, Nat.add(j, k)), 0) == False{} : Bool}:
  match j hj h:
    case 0n _ h:
      full(3n, 0n, w, k, t, h)
    case 1n _ h:
      full(2n, 1n, w, k, t, h)
    case 2n _ h:
      full(1n, 2n, w, k, t, h)
    case 3n _ h:
      full(0n, 3n, w, k, t, h)
    case 4n++p hj _:
      K.ff({U32.is_eq(Y.Rec(w, Nat.add(4n+p, k)), 0) == False{} : Bool}, hj)

def under(n: Nat, +j: U32, +w: Y.Recs, +k: Nat, +t: U32, h: {U32.is_lt(j, Y.Cuts(n, w, k, t)) == True{} : Bool}) -> {U32.is_lt(j, t) == True{} : Bool}:
  match n h:
    case 0n h:
      h
    case 1n++p h:
      +c = Y.Cuts(p, w, k, t)
      under(p, j, w, k, t, cut.below(j, U32.from_nat(p), c, U32.is_lt(U32.from_nat(p), c), U32.is_eq(Y.Rec(w, Nat.add(p, k)), 0), {==}, h))

def least(b: Bool, +x: U32, +y: U32, e: {U32.is_lt(x, y) == b : Bool}) -> Gc.And(Gc.Le(U32.to_nat(Bool.pick(U32, b, x, y)), U32.to_nat(x)), Gc.Le(U32.to_nat(Bool.pick(U32, b, x, y)), U32.to_nat(y))):
  match b e:
    case True{} e:
      (K.le.refl(U32.to_nat(x)), weak(U32.to_nat(x), U32.to_nat(y), K.lt.le(U32.to_nat(x), U32.to_nat(y), No.lt.nat(x, y, e))))
    case False{} e:
      (Sg.le.of(x, y, e), K.le.refl(U32.to_nat(y)))

def add.sub(+a: Nat, k: Nat, m: Nat, h: Gc.Le(1n+a, Nat.sub(m, k))) -> Gc.Le(1n+Nat.add(a, k), m):
  match k m h:
    case 0n +m h:
      %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Gc.Le(1n+_, m)
      %K.sub.zero(m) : Gc.Le(1n+a, _)
      h
    case 1n+_ 0n h:
      K.ff(Gc.Le(1n+Nat.add(a, k), 0n), h)
    case 1n++q 1n++m h:
      %Equal.sym(Nat, Nat.add(a, 1n+q), 1n+Nat.add(a, q), K.add.succ(a, q)) : Gc.Le(_, m)
      add.sub(a, q, m, h)

# the entries that a lane may offer are before the entry 8
def opened(+j: Nat, +k: U32, +m: U32, b: Bool, c: Bool, eb: {U32.is_lt(k, m) == b : Bool}, h: Gc.Le(1n+j, U32.to_nat(Bool.pick(U32, b && c, U32.sub(m, k), 0)))) -> Gc.Le(1n+Nat.add(j, U32.to_nat(k)), U32.to_nat(m)):
  match b c eb h:
    case True{} True{} eb h:
      add.sub(j, U32.to_nat(k), U32.to_nat(m), (%Wp.u32.sub.to_nat(m, k, Wp.u32.lt.le(k, m, eb)) : Gc.Le(1n+j, _); h))
    case True{} False{} _ h:
      K.ff(Gc.Le(1n+Nat.add(j, U32.to_nat(k)), U32.to_nat(m)), h)
    case False{} _ _ h:
      K.ff(Gc.Le(1n+Nat.add(j, U32.to_nat(k)), U32.to_nat(m)), h)

def less(+j: Nat, +n: Nat, +hj: Gc.Le(1n+j, n), +hn: Gc.Le(n, 4n)) -> {U32.is_lt(U32.from_nat(j), U32.from_nat(n)) == True{} : Bool}:
  +h9 = {K.le.trans(n, 4n, 9n, hn, {==}) : Gc.Le(n, 9n)}
  Wp.nat.lt.u32(U32.from_nat(j), U32.from_nat(n), (%Equal.sym(Nat, U32.to_nat(U32.from_nat(j)), j, Of.back(j, K.le.trans(j, n, 9n, weak(j, n, hj), h9))) : {Nat.is_lt(_, U32.to_nat(U32.from_nat(n))) == True{} : Bool};
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, Of.back(n, h9)) : {Nat.is_lt(j, _) == True{} : Bool}; K.le.lt(j, n, hj)))

def place(+j: Nat, +w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +hk: Gc.Le(k, 9n), +h9: Gc.Le(j, 9n), +h: {U32.is_lt(U32.from_nat(j), Y.Offers(w, k, rp, sp)) == True{} : Bool}) -> Gc.Le(1n+Nat.add(j, k), 8n):
  +o = Y.Open(rp, k, sp)
  +m = Y.Least(rp, 8)
  +a = {(%Of.back(j, h9) : Gc.Le(1n+_, U32.to_nat(Y.Least(o, 4))); K.lt.le(U32.to_nat(U32.from_nat(j)), U32.to_nat(Y.Least(o, 4)), No.lt.nat(U32.from_nat(j), Y.Least(o, 4), under(4n, U32.from_nat(j), w, k, Y.Least(o, 4), h)))) : Gc.Le(1n+j, U32.to_nat(Y.Least(o, 4)))}
  +b = {K.le.trans(1n+j, U32.to_nat(Y.Least(o, 4)), U32.to_nat(o), a, K.p2.fst(Gc.Le(U32.to_nat(Y.Least(o, 4)), U32.to_nat(o)), Gc.Le(U32.to_nat(Y.Least(o, 4)), U32.to_nat(4)), least(U32.is_lt(o, 4), o, 4, {==}))) : Gc.Le(1n+j, U32.to_nat(o))}
  +c = {opened(j, U32.from_nat(k), m, U32.is_lt(U32.from_nat(k), m), U32.is_eq(sp, 0), {==}, b) : Gc.Le(1n+Nat.add(j, U32.to_nat(U32.from_nat(k))), U32.to_nat(m))}
  K.le.trans(1n+Nat.add(j, k), U32.to_nat(m), 8n, (%Of.back(k, hk) : Gc.Le(1n+Nat.add(j, _), U32.to_nat(m)); c), K.p2.snd(Gc.Le(U32.to_nat(m), U32.to_nat(rp)), Gc.Le(U32.to_nat(m), U32.to_nat(8)), least(U32.is_lt(rp, 8), rp, 8, {==})))

def Entry(+j: Nat, +w: Y.Recs, +k: Nat) -> Data:
  Gc.And({U32.is_eq(Y.Rec(w, Nat.add(j, k)), 0) == False{} : Bool}, Gc.Le(1n+Nat.add(j, k), 8n))

def entry(+j: Nat, +n: Nat, +w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +hk: Gc.Le(k, 9n), +hj: Gc.Le(1n+j, n), +hn: Gc.Le(n, 4n), +ho: {Y.Offers(w, k, rp, sp) == U32.from_nat(n) : U32}) -> Entry(j, w, k):
  +h = {(%Equal.sym(U32, Y.Offers(w, k, rp, sp), U32.from_nat(n), ho) : {U32.is_lt(U32.from_nat(j), _) == True{} : Bool}; less(j, n, hj, hn)) : {U32.is_lt(U32.from_nat(j), Y.Offers(w, k, rp, sp)) == True{} : Bool}}
  +h4 = {K.le.trans(1n+j, n, 4n, hj, hn) : Gc.Le(1n+j, 4n)}
  (full.four(j, w, k, Y.Least(Y.Open(rp, k, sp), 4), h4, h), place(j, w, k, rp, sp, hk, weak(j, 9n, K.le.trans(1n+j, 4n, 9n, h4, {==})), h))

# The entries and the offers
# --------------------------

def eight.at(m: Nat, +v: Mm.Buffers, +two: Nat, +w: Y.Recs, h: Id.Eight(v, two, w), hm: Gc.Le(1n+m, 8n)) -> S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(m))), Y.Rec(w, m)):
  match m h hm:
    case 0n Tuple{a, _} _:
      a
    case 1n Tuple{_, Tuple{a, _}} _:
      a
    case 2n Tuple{_, Tuple{_, Tuple{a, _}}} _:
      a
    case 3n Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}} _:
      a
    case 4n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}} _:
      a
    case 5n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}} _:
      a
    case 6n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}}} _:
      a
    case 7n Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, a}}}}}}} _:
      a
    case 8n++p _ hm:
      K.ff(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(8n+p))), Y.Rec(w, 8n+p)), hm)

def eight(r: Bool, +b: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +w: Y.Recs, +s: Q.Sim(b, r, two, v, u), h: Id.Eight(v, two, w)) -> Id.Eight(u, two, w):
  match r s h:
    case True{} +s Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}}:
      (Q.link(b, True{}, two, v, u, 64n, Y.Rec(w, 0n), s, {==}, {==}, a0), (Q.link(b, True{}, two, v, u, 66n, Y.Rec(w, 1n), s, {==}, {==}, a1), (Q.link(b, True{}, two, v, u, 68n, Y.Rec(w, 2n), s, {==}, {==}, a2), (Q.link(b, True{}, two, v, u, 70n, Y.Rec(w, 3n), s, {==}, {==}, a3), (Q.link(b, True{}, two, v, u, 72n, Y.Rec(w, 4n), s, {==}, {==}, a4), (Q.link(b, True{}, two, v, u, 74n, Y.Rec(w, 5n), s, {==}, {==}, a5), (Q.link(b, True{}, two, v, u, 76n, Y.Rec(w, 6n), s, {==}, {==}, a6), Q.link(b, True{}, two, v, u, 78n, Y.Rec(w, 7n), s, {==}, {==}, a7))))))))
    case False{} +s Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, a7}}}}}}}:
      (Q.link(b, False{}, two, v, u, 64n, Y.Rec(w, 0n), s, {==}, {==}, a0), (Q.link(b, False{}, two, v, u, 66n, Y.Rec(w, 1n), s, {==}, {==}, a1), (Q.link(b, False{}, two, v, u, 68n, Y.Rec(w, 2n), s, {==}, {==}, a2), (Q.link(b, False{}, two, v, u, 70n, Y.Rec(w, 3n), s, {==}, {==}, a3), (Q.link(b, False{}, two, v, u, 72n, Y.Rec(w, 4n), s, {==}, {==}, a4), (Q.link(b, False{}, two, v, u, 74n, Y.Rec(w, 5n), s, {==}, {==}, a5), (Q.link(b, False{}, two, v, u, 76n, Y.Rec(w, 6n), s, {==}, {==}, a6), Q.link(b, False{}, two, v, u, 78n, Y.Rec(w, 7n), s, {==}, {==}, a7))))))))

def row(+j: Nat, +k: Nat, +w: Y.Recs, +two: Nat, +c: Bool, +u: Mm.Buffers, +id: Nat, +e8: Id.Eight(u, two, w), +a: {Y.Rec(w, Nat.add(j, k)) == S.Bytes(id) : U32}, b: S.Link.is(u, two, Gr.U(Bt.Place(c, 1n+j)), S.Bytes(id)), en: Entry(j, w, k)) ->
    Hp.Ex(U32, x => Gc.And(S.Link.is(u, two, Gr.U(Nat.add(64n, Nat.double(Nat.add(j, k)))), x), Gc.And(S.Link.is(u, two, Gr.U(Bt.Place(c, 1n+j)), x), Gc.And({U32.is_eq(x, 0) == False{} : Bool}, Gc.Le(1n+Nat.add(j, k), N.Offers.most()))))):
  match en:
    case (nz, +lt):
      (Y.Rec(w, Nat.add(j, k)), (eight.at(Nat.add(j, k), u, two, w, e8, lt), ((%Equal.sym(U32, Y.Rec(w, Nat.add(j, k)), S.Bytes(id), a) : S.Link.is(u, two, Gr.U(Bt.Place(c, 1n+j)), _); b), (nz, lt))))

def rows(ids: List<&2, Nat>, +j: Nat, +n: Nat, +w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +two: Nat, +c: Bool, +u: Mm.Buffers, +e8: Id.Eight(u, two, w), +hk: Gc.Le(k, 9n), +hn: Gc.Le(n, 4n), +ho: {Y.Offers(w, k, rp, sp) == U32.from_nat(n) : U32}, +hj: Gc.Le(Nat.add(j, List.length(&2, Nat, ids)), n), re: Lr.Records.are(ids, w, Nat.add(j, k)),
  bo: S.Board.records(ids, u, two, Gr.U(Bt.Place(c, 1n+j)))) -> N.Rows(List.length(&2, Nat, ids), j, k, u, two, c):
  match ids hj re bo:
    case Nil{} _ _ _:
      Unit{}
    case Con{+id, +rest} +hj Tuple{a, more} Tuple{b, last}:
      +m = {List.length(&2, Nat, rest) : Nat}
      +hs = {(%K.add.succ(j, m) : Gc.Le(_, n); hj) : Gc.Le(1n+Nat.add(j, m), n)}
      (row(j, k, w, two, c, u, id, e8, a, b, entry(j, n, w, k, rp, sp, hk, K.le.trans(1n+j, 1n+Nat.add(j, m), n, K.le.add(j, m), hs), hn, ho)),
        rows(rest, 1n+j, n, w, k, rp, sp, two, c, u, e8, hk, hn, ho, hs, more, (%F.inc(c, j) : S.Board.records(rest, u, two, _); last)))

# The lane that ends
# ------------------

def twice(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Shown(q: Er.Rep, +ids: List<&2, Nat>) -> Data:
  match q:
    case Er.Rep{_, _, _, +rp, +k, _, _, +w, _, _, _, _, _, _, _, _, _, _}:
      Lr.Records.are(ids, w, Y.Skip(w, k, rp))

def Gives(+q: Er.Rep, +ids: List<&2, Nat>) -> Data:
  Gc.And({Sa.Rep.offers(q) == U32.from_nat(List.length(&2, Nat, ids)) : U32}, Gc.And(Shown(q, ids), Gc.Le(List.length(&2, Nat, ids), 4n)))

def given(q: Er.Rep, +xs: List<&2, Nat>, h: Sh.Gives(Sh.Rep.sees(q), xs)) -> Hp.Ex(List<&2, Nat>, ids => Gc.And(Gives(q, ids), S.Nats.start(ids, xs))):
  match q h:
    case Er.Rep{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _} h:
      h

def loose(r: Bool) -> {Q.Is.link(r, 44n) == False{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def records(q: Er.Rep, +l: Nat, +two: Nat, +ids: List<&2, Nat>, +cs: Mm.Buffers, +x: Mm.Buffers, +sm: Sw.Small(two), +vx: S.View.of(cs, l, two, x), +hn: Gc.Le(List.length(&2, Nat, ids), 4n), +ho: {Sa.Rep.offers(q) == U32.from_nat(List.length(&2, Nat, ids)) : U32}, re: Shown(q, ids), al: Sa.After(q, l, two, cs)) -> S.Board.records(ids, x, two, U32.add(110, U32.mul(5, Me.Bit(Bool.not(Er.Rep.bank(q)))))):
  match q ho re al:
    case Er.Rep{+b, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +ho re al:
      +f = Y.Skip(w, k, rp)
      +n = U32.from_nat(List.length(&2, Nat, ids))
      +wd = Y.Said(Y.Free(me, as, wk, fl, p), n, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep)
      Lr.records(b, ids, cs, two, l, Ln.Halves(two), x, w, wk, fl, ep, old, o1, o2, o3, o4, wd, f, Ln.halves(two), sm, vx, hn, re,
        (%ho : V.All(Y.Words(b, w, wk, fl, ep, old, Y.Said(Y.Free(me, as, wk, fl, p), _, Y.Full(me, fl), Y.Pages(me, Y.Rec(w, 11n), ep, old, lo), ep), Y.Put(0, _, Y.Rec(w, f), o1), Y.Put(1, _, Y.Rec(w, 1n+f), o2), Y.Put(2, _, Y.Rec(w, 2n+f), o3), Y.Put(3, _, Y.Rec(w, 3n+f), o4)), Y.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), cs); al))

def Queue(+q: Er.Rep, +two: Nat, +u: Mm.Buffers, +c: Bool) -> Data:
  Hp.Ex(Nat, n => Gc.And({Sa.Rep.offers(q) == U32.from_nat(n) : U32}, Gc.And(Gc.Le(n, 4n), Hp.Ex(Nat, f => Gc.And(S.Link.is(u, two, 44, Gr.U(f)), N.Rows(n, 0n, f, u, two, c))))))

def queue.of(q: Er.Rep, +two: Nat, +ids: List<&2, Nat>, +b: Bool, +r: Bool, +c: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), +hn: Gc.Le(List.length(&2, Nat, ids), 4n), +ho: {Sa.Rep.offers(q) == U32.from_nat(List.length(&2, Nat, ids)) : U32}, re: Shown(q, ids), hs: Sh.Has(v, two, Sh.Rep.sees(q)), bo: S.Board.records(ids, u, two, Gr.U(Bt.Place(c, 1n)))) -> Queue(q, two, u, c):
  match q ho re hs:
    case Er.Rep{+b0, +me, +as, +rp, +k, +sp, +lo, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +ho re Tuple{Tuple{+hk, e8}, Tuple{_, Tuple{_, Tuple{+a, _}}}}:
      +f = Y.Skip(w, k, rp)
      +n = List.length(&2, Nat, ids)
      (n, (ho, (hn, (f, ((%Nu.u32.from(f) : S.Link.is(u, two, 44, _); Q.link(b, r, two, v, u, 44n, U32.from_nat(f), s, {==}, loose(r), a)),
        rows(ids, 0n, n, w, f, rp, sp, two, c, u, eight(r, b, two, v, u, w, s, e8), hk, hn, ho, K.le.refl(n), re, bo))))))

def queue(+q: Er.Rep, +l: Nat, +two: Nat, +xs: List<&2, Nat>, +b: Bool, +r: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +sm: Sw.Small(two), +vx: S.View.of(cs, l, two, x), +uw: S.View.of(z, l, two, u), +m: Cc.Five(5n, l, two, Bool.not(Er.Rep.bank(q)), cs, z), al: Sa.After(q, l, two, cs), hs: Sh.Has(v, two, Sh.Rep.sees(q)), s: Q.Sim(b, r, two, v, u), g: Hp.Ex(List<&2, Nat>, ids => Gc.And(Gives(q, ids), S.Nats.start(ids, xs)))) -> Queue(q, two, u, Bool.not(Er.Rep.bank(q))):
  match g:
    case (+ids, ((+ho, (+re, +hn)), _)):
      +c = Bool.not(Er.Rep.bank(q))
      queue.of(q, two, ids, b, r, c, v, u, s, hn, ho, re, hs, (%Bo.place.one(c) : S.Board.records(ids, u, two, _); Bd.records.one(ids, l, two, c, cs, z, x, u, sm, vx, uw, m, hn, records(q, l, two, ids, cs, x, sm, vx, hn, ho, re, al))))

# it says that it is free
def Zero(+v: Mm.Buffers, +two: Nat) -> Data:
  Gc.And(S.Link.is(v, two, 17, 0), Gc.And(S.Link.is(v, two, 44, 0), S.Link.is(v, two, 45, 0)))

def still(l: Nat, +u: Mm.Buffers, +two: Nat, h: Zero(u, two)) -> N.Lane.still(l, u, two):
  match l h:
    case 0n Tuple{a, Tuple{b, c}}:
      (a, (0, (0, (b, (c, ({==}, {==}))))))
    case 1n+_ h:
      h

def zero(r: Bool, +b: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +s: Q.Sim(b, r, two, v, u), h: Zero(v, two)) -> Zero(u, two):
  match r s h:
    case True{} +s Tuple{x, Tuple{y, z}}:
      (Q.link(b, True{}, two, v, u, 17n, 0, s, {==}, {==}, x), (Q.link(b, True{}, two, v, u, 44n, 0, s, {==}, {==}, y), Q.link(b, True{}, two, v, u, 45n, 0, s, {==}, {==}, z)))
    case False{} +s Tuple{x, Tuple{y, z}}:
      (Q.link(b, False{}, two, v, u, 17n, 0, s, {==}, {==}, x), (Q.link(b, False{}, two, v, u, 44n, 0, s, {==}, {==}, y), Q.link(b, False{}, two, v, u, 45n, 0, s, {==}, {==}, z)))

# a lane without a task says that it is not free, or it has nothing
def Rests(+q: Er.Rep, +l: Nat, +two: Nat, +v: Mm.Buffers, +ts: Sh.Tasks()) -> Data:
  Gc.Alt(S.Yes(S.Nats.has(S.Tasks.lanes(ts), l)), Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Zero(v, two)))

def rests(+q: Er.Rep, +l: Nat, +two: Nat, +v: Mm.Buffers, +ts: Sh.Tasks(), h: Rests(q, l, two, v, ts), t: Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, S.Yes(Bool.not(S.Nats.has(S.Tasks.lanes(ts), l))))) -> Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Zero(v, two)):
  match h t:
    case Inr{x} _:
      x
    case _ Inl{x}:
      Inl{x}
    case Inl{x} Inr{y}:
      K.ff(Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Zero(v, two)), (%x : {Bool.not(_) == True{} : Bool}; y))

def frees(+q: Er.Rep, +l: Nat, +two: Nat, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n), +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, s: Q.Sim(b, r, two, v, u), h: Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Zero(v, two))) -> Gc.Alt({As.Free(Sa.Word.of(q, fb, n)) == False{} : Bool}, N.Lane.still(l, u, two)):
  match h:
    case Inl{x}:
      Inl{Equal.trans(Bool, As.Free(Sa.Word.of(q, fb, n)), Sh.Is.free(Sh.Rep.sees(q)), False{}, K.p2.fst({As.Free(Sa.Word.of(q, fb, n)) == Sh.Is.free(Sh.Rep.sees(q)) : Bool}, {As.Open(Sa.Word.of(q, fb, n)) == n : Nat}, Bo.lows(Sh.Is.free(Sh.Rep.sees(q)), fb, n, U32.and(2047, Sa.Rep.pages(q)), Sa.Rep.epoch(q), hn)), x)}
    case Inr{x}:
      Inr{still(l, u, two, zero(r, b, two, v, u, s, x))}

def first.pages(l: Nat, +q: Er.Rep, +fb: Bool, +n: Nat, +hn: Gc.Le(n, 4n), +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), h: Gc.Alt(Gc.Le(1n, l), {Sa.Rep.pages(q) == 0 : U32})) -> N.First.pages(l, Sa.Word.of(q, fb, n)):
  match l h:
    case 0n Inl{x}:
      K.ff({U32.and(U32.shrn(Sa.Word.of(q, fb, n), 5n), 2047) == 0 : U32}, x)
    case 0n Inr{x}:
      Equal.trans(U32, U32.and(U32.shrn(Sa.Word.of(q, fb, n), 5n), 2047), Sa.Rep.pages(q), 0, Sa.pages.word(q, fb, n, hn, hq), x)
    case 1n+_ _:
      Unit{}

def done(c: Bool, +l: Nat, +two: Nat, +z: Mm.Buffers, +u: Mm.Buffers, +e: U32, +w: U32, uw: S.View.of(z, l, two, u), a: S.Link.is(u, two, Gr.U(Bt.Place(c, 0n)), w), b: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(l, u, two)), d: Hp.Ex(Nat, f => Gc.And(S.Link.is(u, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, u, two, c))), h: N.First.pages(l, w)) -> N.Lined(z, two, Me.Bit(c), e, l):
  match c a d:
    case True{} a d:
      (u, (uw, (w, (a, Inr{(b, (d, h))}))))
    case False{} a d:
      (u, (uw, (w, (a, Inr{(b, (d, h))}))))

def head(+l: Nat, +two: Nat, +z: Mm.Buffers, +u: Mm.Buffers, +c: Bool, +x: U32, +sm: Sw.Small(two), +uw: S.View.of(z, l, two, u), h: Sa.Head(z, two, l, c, x)) -> S.Link.is(u, two, Gr.U(Bt.Place(c, 0n)), x):
  match h:
    case (+y, (yw, a)):
      Ot.link.move(z, l, two, y, u, Bt.Place(c, 0n), x, sm, Cc.low(c, 0n, {==}), yw, uw, (%Bo.place.zero(c) : S.Link.is(y, two, _, x); a))

def joined(+q: Er.Rep, +l: Nat, +two: Nat, +fb: Bool, +b: Bool, +r: Bool, +z: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +uw: S.View.of(z, l, two, u), +s: Q.Sim(b, r, two, v, u), +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), fp: Gc.Alt(Gc.Le(1n, l), {Sa.Rep.pages(q) == 0 : U32}), fr: Gc.Alt({Sh.Is.free(Sh.Rep.sees(q)) == False{} : Bool}, Zero(v, two)),
  g: Queue(q, two, u, Bool.not(Er.Rep.bank(q))), hd: Sa.Headed(q, l, two, z, Bool.not(Er.Rep.bank(q)), fb)) -> N.Lined(z, two, Me.Bit(Bool.not(Er.Rep.bank(q))), Sa.Rep.epoch(q), l):
  match g hd:
    case Tuple{+m, Tuple{+ho, Tuple{+hm, Tuple{+f, Tuple{a, rw}}}}} Tuple{+n, Tuple{+h1, Tuple{+hn, hl}}}:
      +c = Bool.not(Er.Rep.bank(q))
      +w = Sa.Word.of(q, fb, n)
      +em = {Of.same(m, n, K.le.trans(m, 4n, 9n, hm, {==}), K.le.trans(n, 4n, 9n, hn, {==}), (%Nu.u32.from(n) : {U32.from_nat(m) == _ : U32}; Equal.trans(U32, U32.from_nat(m), Sa.Rep.offers(q), U32.from_nat(n), Equal.sym(U32, Sa.Rep.offers(q), U32.from_nat(m), ho), h1))) : {m == n : Nat}}
      +eo = {K.p2.snd({As.Free(w) == Sh.Is.free(Sh.Rep.sees(q)) : Bool}, {As.Open(w) == n : Nat}, Bo.lows(Sh.Is.free(Sh.Rep.sees(q)), fb, n, U32.and(2047, Sa.Rep.pages(q)), Sa.Rep.epoch(q), hn)) : {As.Open(w) == n : Nat}}
      done(c, l, two, z, u, Sa.Rep.epoch(q), w, uw, head(l, two, z, u, c, w, sm, uw, hl), frees(q, l, two, fb, n, hn, b, r, v, u, s, fr), (f, (a, (%Equal.sym(Nat, As.Open(w), n, eo) : N.Rows(_, 0n, f, u, two, c); %em : N.Rows(_, 0n, f, u, two, c); rw))), first.pages(l, q, fb, n, hn, hq, fp))

def lined.of(+q: Er.Rep, +l: Nat, +two: Nat, +ts: Sh.Tasks(), +fb: Bool, +r: Bool, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), fp: Gc.Alt(Gc.Le(1n, l), {Sa.Rep.pages(q) == 0 : U32}), al: Sa.After(q, l, two, cs), m: On.Moves(l, two, Bool.not(Er.Rep.bank(q)), cs, z), hs: Sh.Has(v, two, Sh.Rep.sees(q)), t: Sh.Tells(Sh.Rep.sees(q), ts, l), re: Rests(q, l, two, v, ts), hd: Sa.Headed(q, l, two, z, Bool.not(Er.Rep.bank(q)), fb),
  sn: Q.Seen(True{}, r, l, two, v, z)) -> N.Lined(z, two, Me.Bit(Bool.not(Er.Rep.bank(q))), Sa.Rep.epoch(q), l):
  match m t sn:
    case Tuple{_, Tuple{+fv, Tuple{+x, +vx}}} Tuple{g, +no} Tuple{+u, Tuple{+uw, +s}}:
      joined(q, l, two, fb, True{}, r, z, v, u, sm, uw, s, hq, fp, rests(q, l, two, v, ts, re, no), queue(q, l, two, S.Tasks.offers(ts, l), True{}, r, cs, z, v, u, x, sm, vx, uw, fv, al, hs, s, given(q, S.Tasks.offers(ts, l), g)), hd)

def self(+l: Nat, +r: Bool, +two: Nat, +v: Mm.Buffers, +yb: Mm.Buffers, +z: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +an: St.Ended(l, r, two, yb, z), +vw: S.View.of(yb, l, two, v)) -> Q.Seen(True{}, r, l, two, v, z):
  (%K.eq.refl(l) : Q.Seen(_, r, l, two, v, z); St.seen(l, r, two, yb, z, an, l, v, K.le.lt(l, 64n, hl), vw))

# LEMMA
def lined(+q: Er.Rep, +l: Nat, +two: Nat, +ts: Sh.Tasks(), +e: U32, +fb: Bool, +r: Bool, +yb: Mm.Buffers, +cs: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +sm: Sw.Small(two), +eb: {Er.Rep.bank(q) == Bool.not(r) : Bool}, +ee: {Sa.Rep.epoch(q) == e : U32}, +hq: Gc.Le(U32.to_nat(Sa.Rep.pages(q)), 64n), fp: Gc.Alt(Gc.Le(1n, l), {Sa.Rep.pages(q) == 0 : U32}), al: Sa.After(q, l, two, cs), m: On.Moves(l, two, Bool.not(Bool.not(r)), cs, z), +an: St.Ended(l, r, two, yb, z), +vw: S.View.of(yb, l, two, v), hs: Sh.Has(v, two, Sh.Rep.sees(q)),
  t: Sh.Tells(Sh.Rep.sees(q), ts, l), re: Rests(q, l, two, v, ts), hd: Sa.Headed(q, l, two, z, r, fb)) -> N.Lined(z, two, Me.Bit(r), e, l):
  +er = {Equal.trans(Bool, Bool.not(Er.Rep.bank(q)), Bool.not(Bool.not(r)), r, (%eb : {Bool.not(Er.Rep.bank(q)) == Bool.not(_) : Bool}; {==}), twice(r)) : {Bool.not(Er.Rep.bank(q)) == r : Bool}}
  %ee : N.Lined(z, two, Me.Bit(r), _, l)
  %er : N.Lined(z, two, Me.Bit(_), Sa.Rep.epoch(q), l)
  lined.of(q, l, two, ts, fb, r, cs, z, v, sm, hq, fp, al, (%Equal.sym(Bool, Er.Rep.bank(q), Bool.not(r), eb) : On.Moves(l, two, Bool.not(_), cs, z); m), hs, t, re, (%Equal.sym(Bool, Bool.not(Er.Rep.bank(q)), r, er) : Sa.Headed(q, l, two, z, _, fb); hd), self(l, r, two, v, yb, z, hl, an, vw))

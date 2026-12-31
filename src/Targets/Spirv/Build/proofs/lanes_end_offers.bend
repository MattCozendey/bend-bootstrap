# The offers on the board are those of the state
# ==============================================
#
# From the words 44, 45 and 22 and the records, Report finds how many offers it shows. They are the first open ones of the task that the lane has.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/report_text.bend as Y
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_report.bend as Lr
import ./lanes_still_lane.bend as L0
import ./lanes_end_lead.bend as Le
import ./lanes_end_ids.bend as Id

# Report shows the offers ids. k: the first entry that can be one
def Shows(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +ids: Le.Ids()) -> Data:
  Gc.And({Y.Offers(w, k, rp, sp) == U32.from_nat(List.length(&2, Nat, ids)) : U32}, Gc.And(Lr.Records.are(ids, w, k), Gc.Le(List.length(&2, Nat, ids), 4n)))

def shows.none(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +e: {Le.Opens(rp, k, sp) == 0 : U32}) -> Shows(w, k, rp, sp, Nil{}):
  (Le.none(w, k, rp, sp, e), (Unit{}, {==}))

# Small numbers
# -------------

def fits(+k: Nat, +h: Gc.Le(k, 9n)) -> {Nu.fits(Nm.n32(), k) == True{} : Bool}:
  Nu.fits.le(Nm.n32(), k, 9n, h, {==})

def back(+k: Nat, +h: Gc.Le(k, 9n)) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  Ut.to.from(k, fits(k, h))

def same(+a: Nat, +b: Nat, +ha: Gc.Le(a, 9n), +hb: Gc.Le(b, 9n), +e: {U32.from_nat(a) == Gr.U(b) : U32}) -> {a == b : Nat}:
  Equal.trans(Nat, a, U32.to_nat(U32.from_nat(a)), b, Equal.sym(Nat, U32.to_nat(U32.from_nat(a)), a, back(a, ha)),
    Equal.trans(Nat, U32.to_nat(U32.from_nat(a)), U32.to_nat(U32.from_nat(b)), b, (%Equal.sym(U32, U32.from_nat(b), Gr.U(b), Nu.u32.from(b)) : {U32.to_nat(U32.from_nat(a)) == U32.to_nat(_) : Nat}; Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(a), Gr.U(b), e)), back(b, hb)))

def not.less(+k: Nat, +x: U32, +h9: Gc.Le(k, 9n), +h: Gc.Le(U32.to_nat(x), k)) -> {U32.is_lt(U32.from_nat(k), x) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(k), x), Nat.is_lt(U32.to_nat(U32.from_nat(k)), U32.to_nat(x)), Nt.lt.to(U32.from_nat(k), x)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), k, back(k, h9)) : {Nat.is_lt(_, U32.to_nat(x)) == False{} : Bool}
  Ut.lt.no(k, U32.to_nat(x), h)

def least.of(b: Bool, +x: U32, +k: Nat, +h: Gc.Le(U32.to_nat(x), k), +e: {U32.is_lt(x, 8) == b : Bool}) -> Gc.Le(U32.to_nat(Bool.pick(U32, b, x, 8)), k):
  match b:
    case True{}:
      h
    case False{}:
      K.le.trans(8n, U32.to_nat(x), k, K.lt.not(U32.to_nat(x), 8n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), 8n), U32.is_lt(x, 8), False{}, Equal.sym(Bool, U32.is_lt(x, 8), Nat.is_lt(U32.to_nat(x), 8n), Nt.lt.to(x, 8)), e)), h)

# A lane that offers nothing
# --------------------------

def none.at(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +x: U32, +y: U32, +hk: Gc.Le(k, 9n), +e: {U32.from_nat(k) == x : U32}, +f: {rp == y : U32}, h: Gc.Le(U32.to_nat(y), U32.to_nat(x))) -> Shows(w, k, rp, sp, Nil{}):
  +g = {(%back(k, hk) : Gc.Le(U32.to_nat(rp), _); %Equal.sym(U32, U32.from_nat(k), x, e) : Gc.Le(U32.to_nat(rp), U32.to_nat(_)); %Equal.sym(U32, rp, y, f) : Gc.Le(U32.to_nat(_), U32.to_nat(x)); h) : Gc.Le(U32.to_nat(rp), k)}
  shows.none(w, k, rp, sp, Le.past(rp, k, sp, not.less(k, Y.Least(rp, 8), hk, least.of(U32.is_lt(rp, 8), rp, k, g, {==}))))

def none(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +v: Mm.Buffers, +two: Nat, +hk: Gc.Le(k, 9n), +a: S.Link.is(v, two, 44, U32.from_nat(k)), +b: S.Link.is(v, two, 45, rp), h: N.Offers.none(two, v)) -> Shows(w, k, rp, sp, Nil{}):
  match h:
    case (+x, (+y, (hx, (hy, (l, _))))):
      none.at(w, k, rp, sp, x, y, hk, Id.link.one(v, two, 44, U32.from_nat(k), x, a, hx), Id.link.one(v, two, 45, rp, y, b, hy), l)

# A lane with entries
# -------------------

def Open(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +es: Le.Es()) -> Data:
  Hp.Ex(Le.Ids(), ids => Gc.And(Shows(w, k, rp, sp, ids), S.Nats.start(ids, S.Entries.open(es))))

def counted(+os: Le.Es(), +w: Y.Recs, +k: Nat, +rp: U32, +wt: N.Entries.wait(os), +rd: Le.Reads(os, w, k), +e: {Le.Opens(rp, k, 0) == Gr.U(Le.Four(L0.Len(os))) : U32}) -> Shows(w, k, rp, 0, Le.Lead(4n, os)):
  +n = {List.length(&2, Nat, Le.Lead(4n, os)) : Nat}
  ((%Equal.sym(U32, Le.Opens(rp, k, 0), Gr.U(Le.Four(L0.Len(os))), e) : {Y.Cuts(4n, w, k, _) == U32.from_nat(n) : U32}; %Equal.sym(U32, U32.from_nat(n), Gr.U(n), Nu.u32.from(n)) : {Y.Cuts(4n, w, k, Gr.U(Le.Four(L0.Len(os)))) == _ : U32}; Le.count(os, w, k, wt, rd)),
    (Le.records(4n, os, w, k, rd), Le.few(4n, os)))

# x: the end of the entries. They are k + n, or 8 and more
def opens(+k: Nat, +n: Nat, +x: U32, +h: Gc.Le(Nat.add(k, n), 8n), c: Gc.Alt({x == Gr.U(Nat.add(k, n)) : U32}, Gc.And({Nat.add(k, n) == 8n : Nat}, {U32.is_lt(x, 8) == False{} : Bool}))) -> {Le.Opens(x, k, 0) == Gr.U(Le.Four(n)) : U32}:
  match c:
    case Inl{e}:
      %Equal.sym(U32, x, Gr.U(Nat.add(k, n)), e) : {Le.Opens(_, k, 0) == Gr.U(Le.Four(n)) : U32}
      Le.open.small(k, n, h)
    case Inr{Tuple{e, l}}:
      Equal.trans(U32, Le.Opens(x, k, 0), Le.Opens(8, k, 0), Gr.U(Le.Four(n)), Le.open.over(x, k, 0, l), (%e : {Le.Opens(Gr.U(_), k, 0) == Gr.U(Le.Four(n)) : U32}; Le.open.small(k, n, h)))

def alone.if(b: Bool, +w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +es: Le.Es(), +os: Le.Es(), +e: {U32.is_eq(sp, 0) == b : Bool}, +st: S.Nats.start(Le.Lead(4n, os), S.Entries.open(es)), +sh: Shows(w, k, rp, 0, Le.Lead(4n, os))) -> Open(w, k, rp, sp, es):
  match b:
    case True{}:
      %Equal.sym(U32, sp, 0, Ut.u32.eq(sp, 0, e)) : Open(w, k, rp, _, es)
      (Le.Lead(4n, os), (sh, st))
    case False{}:
      (Nil{}, (shows.none(w, k, rp, sp, Le.alone(rp, k, sp, e)), (S.Entries.open(es), {==})))

def is.nil(xs: Le.Ids()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def nil.con(-G: Type, +x: Nat, +xs: Le.Ids(), h: {Con{x, xs} == Nil{} : Le.Ids()}) -> G:
  K.ff(G, Equal.cong(Le.Ids(), Bool, z => is.nil(z), Con{x, xs}, Nil{}, h))

def open.app(ds: Le.Es(), +os: Le.Es(), h: {S.Entries.open(ds) == Nil{} : Le.Ids()}) -> {S.Entries.open(List.append(&2, S.Entry, ds, os)) == S.Entries.open(os) : Le.Ids()}:
  match ds h:
    case Nil{} _:
      {==}
    case Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest} h:
      nil.con({S.Entries.open(List.append(&2, S.Entry, Con{S.Entry{id, o, S.Phase.open{}, fs}, rest}, os)) == S.Entries.open(os) : Le.Ids()}, id, S.Entries.open(rest), h)
    case Con{S.Entry{_, _, S.Phase.given{}, _}, rest} h:
      open.app(rest, os, h)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, rest} h:
      open.app(rest, os, h)
    case Con{S.Entry.closed{_, _}, rest} h:
      open.app(rest, os, h)

def split(+o: Nat, +ds: Le.Es(), +os: Le.Es()) -> {Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os))) == Nat.add(Nat.add(o, L0.Len(ds)), L0.Len(os)) : Nat}:
  %Equal.sym(Nat, L0.Len(List.append(&2, S.Entry, ds, os)), Nat.add(L0.Len(ds), L0.Len(os)), K.len.app(S.Entry, ds, os)) : {Nat.add(o, _) == Nat.add(Nat.add(o, L0.Len(ds)), L0.Len(os)) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(o, L0.Len(ds)), L0.Len(os)), Nat.add(o, Nat.add(L0.Len(ds), L0.Len(os))), K.add.assoc(o, L0.Len(ds), L0.Len(os)))

# the word 45, as N.Entries.count says it
def end.of(+m: Nat, +v: Mm.Buffers, +two: Nat, +x: U32, h: Gc.Alt({x == Gr.U(m) : U32}, Gc.And({m == 8n : Nat}, Hp.Ex(U32, y => Gc.And(S.Link.is(v, two, 20, y), Gc.And(S.Yes(U32.is_le(8, x)), S.Yes(U32.is_le(x, y)))))))) -> Gc.Alt({x == Gr.U(m) : U32}, Gc.And({m == 8n : Nat}, {U32.is_lt(x, 8) == False{} : Bool})):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{e, Tuple{_, Tuple{_, Tuple{l, _}}}}}:
      Inr{(e, No.le.not(8, x, l))}

def entries.at(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +o: Nat, +ds: Le.Es(), +os: Le.Es(), +ek: {k == Nat.add(o, L0.Len(ds)) : Nat}, +op: {S.Entries.open(ds) == Nil{} : Le.Ids()}, +wt: N.Entries.wait(os), +h8: Gc.Le(Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os))), 8n), +rd: Le.Reads(List.append(&2, S.Entry, ds, os), w, o),
  c: Gc.Alt({rp == Gr.U(Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os)))) : U32}, Gc.And({Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os))) == 8n : Nat}, {U32.is_lt(rp, 8) == False{} : Bool}))) -> Open(w, k, rp, sp, List.append(&2, S.Entry, ds, os)):
  +es = {List.append(&2, S.Entry, ds, os) : Le.Es()}
  +m = {Nat.add(o, L0.Len(ds)) : Nat}
  +n = {L0.Len(os) : Nat}
  +e = {split(o, ds, os) : {Nat.add(o, L0.Len(es)) == Nat.add(m, n) : Nat}}
  %Equal.sym(Nat, k, m, ek) : Open(w, _, rp, sp, es)
  alone.if(U32.is_eq(sp, 0), w, m, rp, sp, es, os, {==}, (%Equal.sym(Le.Ids(), S.Entries.open(es), S.Entries.open(os), open.app(ds, os, op)) : S.Nats.start(Le.Lead(4n, os), _); Le.start(4n, os)),
    counted(os, w, m, rp, wt, Id.drop(ds, os, w, o, rd), opens(m, n, rp, (%e : Gc.Le(_, 8n); h8), (%e : Gc.Alt({rp == Gr.U(_) : U32}, Gc.And({_ == 8n : Nat}, {U32.is_lt(rp, 8) == False{} : Bool})); c))))

def low(+o: Nat, +ds: Le.Es(), +os: Le.Es(), +h: Gc.Le(Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os))), 8n)) -> Gc.Le(Nat.add(o, L0.Len(ds)), 9n):
  +m = {Nat.add(o, L0.Len(ds)) : Nat}
  K.le.trans(m, Nat.add(m, L0.Len(os)), 9n, K.le.add(m, L0.Len(os)), K.le.trans(Nat.add(m, L0.Len(os)), 8n, 9n, (%split(o, ds, os) : Gc.Le(_, 8n); h), {==}))

# THE BOARD OF A LANE WITH ENTRIES: the words 44 and 45 are those of N.Entries.count
def entries(+w: Y.Recs, +k: Nat, +rp: U32, +sp: U32, +v: Mm.Buffers, +two: Nat, +o: Nat, +es: Le.Es(), +hk: Gc.Le(k, 9n), +a: S.Link.is(v, two, 44, U32.from_nat(k)), +b: S.Link.is(v, two, 45, rp), +rd: Le.Reads(es, w, o), h: N.Entries.count(v, two, o, es)) -> Open(w, k, rp, sp, es):
  match h:
    case (+ds, (+os, (+e, (+op, (+wt, (+h8, (hx, (+y, (+hy, c))))))))):
      +g = {(%e : Gc.Le(Nat.add(o, L0.Len(_)), 8n); h8) : Gc.Le(Nat.add(o, L0.Len(List.append(&2, S.Entry, ds, os))), 8n)}
      +q = {Id.link.one(v, two, 45, rp, y, b, hy) : {rp == y : U32}}
      %Equal.sym(Le.Es(), es, List.append(&2, S.Entry, ds, os), e) : Open(w, k, rp, sp, _)
      entries.at(w, k, rp, sp, o, ds, os, same(k, Nat.add(o, L0.Len(ds)), hk, low(o, ds, os, g), Id.link.one(v, two, 44, U32.from_nat(k), Gr.U(Nat.add(o, L0.Len(ds))), a, hx)), op, wt, g, (%e : Le.Reads(_, w, o); rd),
        (%e : Gc.Alt({rp == Gr.U(Nat.add(o, L0.Len(_))) : U32}, Gc.And({Nat.add(o, L0.Len(_)) == 8n : Nat}, {U32.is_lt(rp, 8) == False{} : Bool})); %Equal.sym(U32, rp, y, q) : Gc.Alt({_ == Gr.U(Nat.add(o, L0.Len(es))) : U32}, Gc.And({Nat.add(o, L0.Len(es)) == 8n : Nat}, {U32.is_lt(_, 8) == False{} : Bool})); end.of(Nat.add(o, L0.Len(es)), v, two, y, c)))

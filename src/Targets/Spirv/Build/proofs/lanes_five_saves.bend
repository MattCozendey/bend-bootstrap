import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nb
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_failed.bend as Fd
import ./lanes_fails.bend as F
import ./lanes_gives_back.bend as B
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_leave.bend as Lv
import ./lanes_now.bend as N
import ./lanes_places.bend as P
import ./lanes_saves.bend as Sv
import ./lanes_saves_writes.bend as Ws
import ./lanes_say.bend as Sy
import ./lanes_state.bend as S

# A lane that leaves gives its own work up: the save
# ==================================================
#
# As Saves.law of ./lanes_saves_writes.bend, for a lane that waits for the offer id1: its last entry has the phase 5, which no entry of a task that runs has. The save asks only if a phase is 3, so it does what it does for an entry that
# somebody has (Last).

def Es() -> Data:
  List<&2, S.Entry>

def Last(+id1: Nat, +o1: S.Offer, +f1: S.Frames()) -> S.Entry:
  S.Entry{id1, o1, S.Phase.given{}, f1}

def Put(+es: Es(), +e: S.Entry) -> Es():
  List.append(&2, S.Entry, es, [e])

def Five(+id1: Nat) -> Lv.One:
  Lv.One{0, 0, S.Bytes(id1), 5}

# The places
# ----------

def stores.same(es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +ds: Lv.Ones(), +i: U32, +b: U32, +fc: U32, +ready: U32, +cs: St.Stores()) ->
  {D.Stores(P.Slots.of(Fd.Cat(es, Con{Five(id1), ds})), i, b, 0, fc, ready, cs) == D.Stores(P.Slots.of(Fd.Cat(Put(es, Last(id1, o1, f1)), ds)), i, b, 0, fc, ready, cs) : St.Stores()}:
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry.closed{_, _}, +rest}:
      stores.same(rest, id1, o1, f1, ds, U32.inc(i), b, fc, ready, D.Grow(D.Is.dropped(D.Slot{0, 4}, i, 0, fc, ready), 0, b, cs))
    case Con{S.Entry{+id, _, +p, _}, +rest}:
      stores.same(rest, id1, o1, f1, ds, U32.inc(i), b, fc, ready, D.Grow(D.Is.dropped(D.Slot{S.Bytes(id), S.Phase.number(p)}, i, 0, fc, ready), S.Bytes(id), b, cs))

def rooms.same(es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +ds: Lv.Ones(), +i: U32, +b: U32, +fc: U32, +ready: U32, +v: Mm.Buffers, h: D.Rooms(P.Slots.of(Fd.Cat(Put(es, Last(id1, o1, f1)), ds)), i, b, 0, fc, ready, v)) -> D.Rooms(P.Slots.of(Fd.Cat(es, Con{Five(id1), ds})), i, b, 0, fc, ready, v):
  match es h:
    case Nil{} h:
      h
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, h}:
      (a, rooms.same(rest, id1, o1, f1, ds, U32.inc(i), b, fc, ready, v, h))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{a, h}:
      (a, rooms.same(rest, id1, o1, f1, ds, U32.inc(i), b, fc, ready, v, h))

def count.same(es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +ds: Lv.Ones()) -> {P.Count(Fd.Cat(es, Con{Five(id1), ds})) == P.Count(Fd.Cat(Put(es, Last(id1, o1, f1)), ds)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, P.Count(Fd.Cat(rest, Con{Five(id1), ds})), P.Count(Fd.Cat(Put(rest, Last(id1, o1, f1)), ds)), count.same(rest, id1, o1, f1, ds))

def length(es: Es(), +e: S.Entry) -> {List.length(&2, S.Entry, Put(es, e)) == 1n+List.length(&2, S.Entry, es) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, S.Entry, Put(rest, e)), 1n+List.length(&2, S.Entry, rest), length(rest, e))

def turn(es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, +v: Mm.Buffers, +h: Fd.Records.in([Last(id1, o1, f1)], b, v), g: Fd.Records.in(es, b, v)) -> Fd.Records.in(Put(es, Last(id1, o1, f1)), b, v):
  match es g:
    case Nil{} _:
      h
    case Con{S.Entry.closed{_, _}, +rest} g:
      turn(rest, id1, o1, f1, b, v, h, g)
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{a, g}:
      (a, turn(rest, id1, o1, f1, b, v, h, g))

def turned(+es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, +v: Mm.Buffers, h: Fd.Records.in(Con{Last(id1, o1, f1), es}, b, v)) -> Fd.Records.in(Put(es, Last(id1, o1, f1)), b, v):
  match h:
    case Tuple{a, g}:
      turn(es, id1, o1, f1, b, v, (a, Unit{}), g)

# The words that it writes, in the other order
# --------------------------------------------

def Ks() -> Data:
  List<&2, U32>

def On(+xs: Ks(), +ys: Ks()) -> Ks():
  List.append(&2, U32, xs, ys)

def in.skip(+xs: Ks(), +x: U32, +y: U32, +ys: Ks(), +i: U32, h: Gc.Alt({i == y : U32}, J.Word.in(On(xs, ys), i))) -> Gc.Alt({i == y : U32}, J.Word.in(Con{x, On(xs, ys)}, i)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{r}:
      Inr{Inr{r}}

def in.turn(es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, +ys: Ks(), +i: U32, h: J.Word.in(On(Fd.Places(Put(es, Last(id1, o1, f1)), b), ys), i)) -> Gc.Alt({i == D.Place(S.Bytes(id1), b) : U32}, J.Word.in(On(Fd.Places(es, b), ys), i)):
  match es h:
    case Nil{} h:
      h
    case Con{S.Entry.closed{_, _}, +rest} h:
      in.turn(rest, id1, o1, f1, b, ys, i, h)
    case Con{S.Entry{+id, _, _, _}, +rest} Inl{e}:
      Inr{Inl{e}}
    case Con{S.Entry{+id, _, _, _}, +rest} Inr{h}:
      in.skip(Fd.Places(rest, b), D.Place(S.Bytes(id), b), D.Place(S.Bytes(id1), b), ys, i, in.turn(rest, id1, o1, f1, b, ys, i, h))

def one.turn(+es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +q: U32, +b: U32, +id: Nat, +js: Ks(), +i: U32, h: Gc.Alt(Gc.And({q == 0 : U32}, J.Word.in(js, i)), Gc.And({q == 1 : U32}, J.Word.in(Ws.Notes(Put(es, Last(id1, o1, f1)), b, id), i)))) ->
  Gc.Alt(Gc.And({q == 0 : U32}, J.Word.in(js, i)), Gc.And({q == 1 : U32}, J.Word.in(Ws.Notes(Con{Last(id1, o1, f1), es}, b, id), i))):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{a, x}}:
      Inr{(a, in.turn(es, id1, o1, f1, b, [Sy.Note.at(id, b)], i, x))}

def stores.turn(cs: St.Stores(), +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, +id: Nat, +js: Ks(), h: J.Stores.in(cs, js, Ws.Notes(Put(es, Last(id1, o1, f1)), b, id))) -> J.Stores.in(cs, js, Ws.Notes(Con{Last(id1, o1, f1), es}, b, id)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+q, +i, _}, +rest} Tuple{a, h}:
      (one.turn(es, id1, o1, f1, q, b, id, js, i, a), stores.turn(rest, es, id1, o1, f1, b, id, js, h))

def left.turn(+js: Ks(), +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, h: Ws.Left(js, v, y, two, id, Put(es, Last(id1, o1, f1)), b)) -> Ws.Left(js, v, y, two, id, Con{Last(id1, o1, f1), es}, b):
  match h:
    case Tuple{g, Tuple{Tuple{+cs, Tuple{e, Tuple{t, i}}}, n}}:
      (g, ((cs, (e, (t, stores.turn(cs, es, id1, o1, f1, b, id, Ws.Words(js, two), i)))), n))

def ends.turn(+js: Ks(), +c: Sh.Code, +vs: Ks(), +v0: Mm.Buffers, +ws: Ks(), +v: Mm.Buffers, +two: Nat, +id: Nat, +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +b: U32, h: Ws.Ends(js, c, vs, v0, ws, v, two, id, Put(es, Last(id1, o1, f1)), b)) -> Ws.Ends(js, c, vs, v0, ws, v, two, id, Con{Last(id1, o1, f1), es}, b):
  match h:
    case Tuple{+y, Tuple{e, l}}:
      (y, (e, left.turn(js, v, y, two, id, es, id1, o1, f1, b, l)))

# The run
# -------

def Rl(+two: Nat) -> U32:
  Gr.U(Sl.Slice.links(two))

# the places of the lane, with the phase 5
def Slots(+id: Nat, +es: Es(), +id1: Nat, +ds: Lv.Ones()) -> D.Slots():
  Con{D.Slot{S.Bytes(id), 3}, P.Slots.of(Fd.Cat(es, Con{Five(id1), ds}))}

def after.same(+es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +ds: Lv.Ones(), +rl: U32, +id: Nat, +b: U32, +fc: U32, +ready: U32, +m: Mm.Buffers) -> {F.After(Slots(id, es, id1, ds), rl, id, b, fc, ready, m) == F.After(Fd.Slots(id, Put(es, Last(id1, o1, f1)), ds), rl, id, b, fc, ready, m) : Mm.Buffers}:
  +c0 = D.Grow(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, fc, ready), S.Bytes(id), b, Nil{})
  Equal.cong(St.Stores(), Mm.Buffers, cs => St.After(Sy.All(rl, id, b, 3), St.After(cs, m)), D.Stores(P.Slots.of(Fd.Cat(es, Con{Five(id1), ds})), U32.inc(0), b, 0, fc, ready, c0), D.Stores(P.Slots.of(Fd.Cat(Put(es, Last(id1, o1, f1)), ds)), U32.inc(0), b, 0, fc, ready, c0), stores.same(es, id1, o1, f1, ds, U32.inc(0), b, fc, ready, c0))

def Filled(+own: Maybe<&2, S.Own>, +es: Es(), +id1: Nat, +v: Mm.Buffers, +two: Nat) -> Data:
  Hp.Ex(Lv.Ones(), ds => Gc.And({P.Count(List.append(&2, Lv.One, P.Ones(own, es), Con{Five(id1), ds})) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, P.Ones(own, es), Con{Five(id1), ds}), v, two, 0n)))

# as places of ./lanes_saves_writes.bend
def places(+vs: Ks(), +v: Mm.Buffers, +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +k: Nat, +b: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +end: U32, +f: {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(vs), +kn: F.Known(vs, Rl(two), b, Gr.U(k), ready, fail, me, aside), +hc: S.Control.is(v, 0, end),
    +ho: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +n8: Gc.Le(1n+List.length(&2, S.Entry, Put(es, Last(id1, o1, f1))), 8n), +le: Gc.Le(k, 1n+List.length(&2, S.Entry, Put(es, Last(id1, o1, f1)))), +rm: Fd.Records.in(Put(es, Last(id1, o1, f1)), b, v), +hi: {Nb.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}, +w: F.Own.room(Rl(two), id, b, v), +ca: {B.Is.wrong(me, aside, end) == False{} : Bool},
    h: Filled(Some{S.Own{id, o, fs}}, es, id1, v, two)) -> Ws.Fails(True{}, vs, v, two, id, Put(es, Last(id1, o1, f1)), k, b, ready, me, aside, end):
  match h:
    case Tuple{+ds, Tuple{+c5, +at}}:
      +q = B.Is.wrong(me, aside, end)
      +e2 = {Put(es, Last(id1, o1, f1)) : Es()}
      +ws = {Con{Lv.One{0, 0, S.Bytes(id), 3}, Fd.Cat(es, Con{Five(id1), ds})} : Lv.Ones()}
      +s5 = Slots(id, es, id1, ds)
      +ss = Fd.Slots(id, e2, ds)
      +c = {(%count.same(es, id1, o1, f1, ds) : {1n+_ == 8n : Nat}; c5) : {1n+P.Count(Fd.Cat(e2, ds)) == 8n : Nat}}
      +i = B.in.first(v, end, hc)
      +n = List.length(&2, S.Entry, e2)
      +hk = K.le.trans(k, 1n+n, 8n, le, n8)
      +le1 = {(%Equal.sym(Nat, Nat.add(n, 1n), 1n+n, K.add.comm(n, 1n)) : Li.Le(k, _); le) : Li.Le(k, Nat.add(n, 1n))}
      +hn = {(%Equal.sym(Nat, Nat.add(P.Count(ds), Nat.add(n, 1n)), 8n, Fd.cat.len(e2, ds, c)) : Li.Le(_, 8n); {==}) : Li.Le(Nat.add(P.Count(ds), Nat.add(n, 1n)), 8n)}
      +r0 = {Fd.give.no(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, Gr.U(k), ready), v, D.Place(S.Bytes(id), b), Fd.own.stays(id, 0, Gr.U(k), ready)) : D.When.in(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, Gr.U(k), ready), v, D.Place(S.Bytes(id), b))}
      +rr = {Fd.rooms.es(e2, ds, 1n, b, Gr.U(k), ready, v, rm, Fd.rooms.rest(ds, Nat.add(n, 1n), k, b, ready, v, hk, le1, hn)) : D.Rooms(P.Slots.of(Fd.Cat(e2, ds)), 1, b, 0, Gr.U(k), ready, v)}
      +ro = {(r0, rr) : D.Rooms(ss, 0, b, 0, Gr.U(k), ready, v)}
      +r5 = {(r0, rooms.same(es, id1, o1, f1, ds, 1, b, Gr.U(k), ready, v, rr)) : D.Rooms(s5, 0, b, 0, Gr.U(k), ready, v)}
      +r2 = {B.rooms(ss, 0, q, v, b, Gr.U(k), ready, i, ro) : D.Rooms(ss, 0, b, 0, Gr.U(k), ready, B.Mem(q, v))}
      +w2 = {B.own(q, v, Rl(two), id, b, i, w) : F.Own.room(Rl(two), id, b, B.Mem(q, v))}
      (F.After(ss, Rl(two), id, b, Gr.U(k), ready, B.Mem(q, v)),
        ((%after.same(es, id1, o1, f1, ds, Rl(two), id, b, Gr.U(k), ready, B.Mem(q, v)) : {R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), B.Vars(q, vs)), _) : R.End()};
          B.gives.back.of(Sv.Rest())(vs)(v)(two)(id)(b)(Gr.U(k))(ready)(fail)(me)(aside)(end)(s5)(f)(sm)(r)(kn)(hc)(Equal.trans(Nat, List.length(&2, D.Slot, s5), P.Count(ws), 8n, P.slots.count(ws), c5))(P.slots(ws, v, two, Fd.is.eight(P.Count(ws), c5), at))(r5)(Fd.own.link(id, o, fs, v, two, ho))(Fd.bytes(id, hi))(w)),
          (Fd.finish(v, q, end, two, sm, hc, id, e2, ds, k, b, ready, hk, le1, hn, i, hi, rm, r2, w2), Ws.writes(True{}, v, q, two, id, e2, ds, k, b, ready, hk, le1, hn, i, Inr{ca}, r2, w2))))

# What the state says of the places
# ---------------------------------

def cat(xs: Lv.Ones(), +x: Lv.One, +ds: Lv.Ones()) -> {List.append(&2, Lv.One, List.append(&2, Lv.One, xs, [x]), ds) == List.append(&2, Lv.One, xs, Con{x, ds}) : Lv.Ones()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Equal.cong(Lv.Ones(), Lv.Ones(), l => Con{y, l}, List.append(&2, Lv.One, List.append(&2, Lv.One, rest, [x]), ds), List.append(&2, Lv.One, rest, Con{x, ds}), cat(rest, x, ds))

def filled.of(+own: Maybe<&2, S.Own>, +es: Es(), +id1: Nat, +v: Mm.Buffers, +two: Nat, h: Hp.Ex(Lv.Ones(), ds => Gc.And({P.Count(List.append(&2, Lv.One, List.append(&2, Lv.One, P.Ones(own, es), [Five(id1)]), ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, List.append(&2, Lv.One, P.Ones(own, es), [Five(id1)]), ds), v, two, 0n)))) -> Filled(own, es, id1, v, two):
  match h:
    case Tuple{+ds, +x}:
      (ds, (%cat(P.Ones(own, es), Five(id1), ds) : Gc.And({P.Count(_) == 8n : Nat}, Lv.Entries.at(_, v, two, 0n)); x))

def last(+v: Mm.Buffers, +two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +id1: Nat, a: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))))), S.Bytes(id1)), c: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(Nat.add(S.Own.count(own), List.length(&2, S.Entry, es))))), 5)) ->
  Lv.Entries.at([Five(id1)], v, two, Nat.add(Nat.double(P.Count(P.Ones(own, es))), 0n)):
  %Equal.sym(Nat, Nat.add(Nat.double(P.Count(P.Ones(own, es))), 0n), Nat.double(P.Count(P.Ones(own, es))), K.add.zero(Nat.double(P.Count(P.Ones(own, es))))) : Lv.Entries.at([Five(id1)], v, two, _)
  %Equal.sym(Nat, P.Count(P.Ones(own, es)), Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), P.count(own, es)) : Lv.Entries.at([Five(id1)], v, two, Nat.double(_))
  ((a, c), Unit{})

def many(+own: Maybe<&2, S.Own>, +es: Es(), +id1: Nat) -> {P.Count(List.append(&2, Lv.One, P.Ones(own, es), [Five(id1)])) == 1n+Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)) : Nat}:
  Equal.trans(Nat, P.Count(List.append(&2, Lv.One, P.Ones(own, es), [Five(id1)])), Nat.add(P.Count(P.Ones(own, es)), 1n), 1n+Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), P.cat.count(P.Ones(own, es), [Five(id1)]),
    Equal.trans(Nat, Nat.add(P.Count(P.Ones(own, es)), 1n), 1n+P.Count(P.Ones(own, es)), 1n+Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), K.add.comm(P.Count(P.Ones(own, es)), 1n),
      Equal.cong(Nat, Nat, m => 1n+m, P.Count(P.Ones(own, es)), Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), P.count(own, es))))

def filled(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +own: Maybe<&2, S.Own>, +es: Es(), +id1: Nat, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: N.Waits.at(v, two, own, es, id1)) -> Filled(own, es, id1, v, two):
  match h:
    case Tuple{Tuple{+le, _}, Tuple{ho, Tuple{hs, Tuple{a, c}}}}:
      +ws = {List.append(&2, Lv.One, P.Ones(own, es), [Five(id1)]) : Lv.Ones()}
      filled.of(own, es, id1, v, two, P.of.view(bs, two, l, v, ws, sm, vw, P.cat(P.Ones(own, es), [Five(id1)], v, two, 0n, P.all(own, es, v, two, ho, hs), last(v, two, own, es, id1, a, c)),
        P.some.more(P.Count(ws), 8n, (%Equal.sym(Nat, P.Count(ws), 1n+Nat.add(S.Own.count(own), List.length(&2, S.Entry, es)), many(own, es, id1)) : Li.Le(_, 8n); le))))

# LEMMA. No jump was wrong, as there was none. k: the word 44
def saves(+vs: Ks(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: Es(), +id1: Nat, +o1: S.Offer, +f1: S.Frames(), +k: Nat, +b: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +end: U32,
    +f: {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(vs), +kn: F.Known(vs, Rl(two), b, Gr.U(k), ready, fail, me, aside), +vw: S.View.of(bs, l, two, v), +hc: S.Control.is(v, 0, end), +ho: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +wt: N.Waits.at(v, two, Some{S.Own{id, o, fs}}, es, id1),
    +n8: Gc.Le(2n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 2n+List.length(&2, S.Entry, es)), +rm: Fd.Records.in(Con{Last(id1, o1, f1), es}, b, v), +hi: {Nb.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}, +wn: W.In(v, 1, Sy.Note.at(id, b)), +lo: Sv.Low.room(v), +up: Sv.Up.room(Rl(two), v), +ca: {B.Is.wrong(me, aside, end) == False{} : Bool}) ->
      Ws.Ends(Ws.Calm(two), L.Save.code(), vs, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), v, two, id, Con{Last(id1, o1, f1), es}, b):
  +q = B.Is.wrong(me, aside, end)
  +e2 = {Put(es, Last(id1, o1, f1)) : Es()}
  +ln = length(es, Last(id1, o1, f1))
  +n2 = {(%Equal.sym(Nat, List.length(&2, S.Entry, e2), 1n+List.length(&2, S.Entry, es), ln) : Gc.Le(1n+_, 8n); n8) : Gc.Le(1n+List.length(&2, S.Entry, e2), 8n)}
  +l2 = {(%Equal.sym(Nat, List.length(&2, S.Entry, e2), 1n+List.length(&2, S.Entry, es), ln) : Gc.Le(k, 1n+_); le) : Gc.Le(k, 1n+List.length(&2, S.Entry, e2))}
  ends.turn(Ws.Calm(two), L.Save.code(), vs, v, Le.Puts(F.Vars(), B.Vars(q, vs)), v, two, id, es, id1, o1, f1, b,
    Ws.joined(Ws.Calm(two), vs, B.Vars(q, vs), v, q, end, two, id, e2, b, Gr.U(k), ready, sm, B.room(q, vs, r), Sv.rel(B.Vars(q, vs), Fd.Rl(two), b, Gr.U(k), ready, B.Fail(q, fail), me, aside, B.known(q, vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside, r, kn)), lo, up,
      places(vs, v, two, id, o, fs, es, id1, o1, f1, k, b, ready, fail, me, aside, end, f, sm, r, kn, hc, ho, n2, l2, turned(es, id1, o1, f1, b, v, rm), hi, Fd.own.room(bs, two, l, v, id, b, sm, vw, wn), ca, filled(bs, two, l, v, Some{S.Own{id, o, fs}}, es, id1, sm, vw, wt))))

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_failed.bend as Fd
import ./lanes_gives_back.bend as B
import ./lanes_fails.bend as F
import ./lanes_given_up.bend as Gu
import ./lanes_lane.bend as L
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ./lanes_say.bend as Sy
import ./lanes_state.bend as S
import ./lanes_saves.bend as Sv
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_places.bend as P
import ./lanes_leave.bend as Lv
import ../../Machine/proofs/drops.bend as D
import ../../Link/proofs/state.bend as Ls
import ../../Shader/impl.bend as Sh

# A lane that failed saves its words: where it writes
# ===================================================
#
# As Saves.law of ./lanes_saves.bend, with one more thing: each write of Save.code is to one of these words of the lane, or to one of these words of the memory. So the zones of the turn are known (./lanes_like.bend).

def Rel(+two: Nat) -> U32:
  Fd.Rl(two)

# of its slice: the first word, 0 to say that the host does not hear of a wrong jump; the machine; what it still says; what it does; and what it keeps
def Ups(+r: U32) -> List<&2, U32>:
  [U32.add(r, 45), U32.add(r, 20), U32.add(r, 21), U32.add(r, 22), U32.add(r, 44), U32.add(r, G.At.ready())]

def Lows() -> List<&2, U32>:
  [6, 7, 8, 9, 10]

def Says(+two: Nat) -> List<&2, U32>:
  [0, J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)]

# the same without the first word, when no jump was wrong
def Calm(+two: Nat) -> List<&2, U32>:
  [J.Link.word(two, G.At.echo()), J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17)]

# js: Says or Calm
def Words(+js: List<&2, U32>, +two: Nat) -> List<&2, U32>:
  List.append(&2, U32, List.append(&2, U32, js, Lows()), Ups(Rel(two)))

# of the memory: that nobody needs the value of an entry, and 3 of its own work
def Notes(+es: List<&2, S.Entry>, +b: U32, +id: Nat) -> List<&2, U32>:
  List.append(&2, U32, Fd.Places(es, b), [Sy.Note.at(id, b)])

def none(xs: List<&2, U32>) -> {List.append(&2, U32, xs, Nil{}) == xs : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{x, l}, List.append(&2, U32, rest, Nil{}), rest, none(rest))

def low(+vs: List<&2, U32>, +u: Mm.Buffers, t: St.There(Sv.Low(vs), u)) -> J.Writes(u, St.After(Sv.Low(vs), u), Lows(), Nil{}):
  (Sv.Low(vs), ({==}, (t, (Inl{({==}, Inr{Inr{Inr{Inr{Inl{{==}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inl{{==}}}}})}, (Inl{({==}, Inr{Inr{Inl{{==}}}})}, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, Unit{}))))))))

def up(+vs: List<&2, U32>, +r: U32, +u: Mm.Buffers, t: St.There(Sv.Up(r, vs), u)) -> J.Writes(u, St.After(Sv.Up(r, vs), u), Ups(r), Nil{}):
  (Sv.Up(r, vs), ({==}, (t, (Inl{({==}, Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inr{Inl{{==}}}}}})}, (Inl{({==}, Inr{Inr{Inr{Inl{{==}}}}})}, (Inl{({==}, Inr{Inr{Inl{{==}}}})}, (Inl{({==}, Inr{Inl{{==}}})}, (Inl{({==}, Inl{{==}})}, Unit{})))))))))

def all(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +ks: List<&2, U32>, +tl: St.There(Sv.Low(vs), u), +tu: St.There(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), h: J.Writes(v, u, js, ks)) -> J.Writes(v, St.After(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), Words(js, two), ks):
  +m = St.After(Sv.Low(vs), u)
  +w1 = {T.writes.then(v, u, m, js, ks, Lows(), Nil{}, h, low(vs, u, tl)) : J.Writes(v, m, List.append(&2, U32, js, Lows()), List.append(&2, U32, ks, Nil{}))}
  +w2 = {T.writes.then(v, m, St.After(Sv.Up(Rel(two), vs), m), List.append(&2, U32, js, Lows()), List.append(&2, U32, ks, Nil{}), Ups(Rel(two)), Nil{}, w1, up(vs, Rel(two), m, tu)) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(js, two), List.append(&2, U32, List.append(&2, U32, ks, Nil{}), Nil{}))}
  %none(ks) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(js, two), _)
  %none(List.append(&2, U32, ks, Nil{})) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(js, two), _)
  w2

# What the lane leaves
# --------------------

def Left(+js: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32) -> Data:
  Gc.And(Gu.Gone(v, y, two, id, b), Gc.And(J.Writes(v, y, Words(js, two), Notes(es, b, id)), S.Note.is(y, id, U32.add(2, J.Other(b)), 3)))

def note(+vs: List<&2, U32>, +u: Mm.Buffers, +r: U32, +a: U32, +tl: St.There(Sv.Low(vs), u), tu: St.There(Sv.Up(r, vs), St.After(Sv.Low(vs), u)), h: {Me.Read(u, 1, a) == Some{3} : Maybe<&2, U32>}) -> {Me.Read(St.After(Sv.Up(r, vs), St.After(Sv.Low(vs), u)), 1, a) == Some{3} : Maybe<&2, U32>}:
  +m = St.After(Sv.Low(vs), u)
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Sv.Up(r, vs), m), 1, a), Me.Read(m, 1, a), Some{3}, St.kept(Sv.Up(r, vs), m, 1, a, tu, {==}), Equal.trans(Maybe<&2, U32>, Me.Read(m, 1, a), Me.Read(u, 1, a), Some{3}, St.kept(Sv.Low(vs), u, 1, a, tl, {==}), h))

def Ends(+js: List<&2, U32>, +c: Sh.Code, +vs: List<&2, U32>, +v0: Mm.Buffers, +ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32) -> Data:
  Hp.Ex(Mm.Buffers, y => Gc.And({R.Run(c, 0, 0, vs, v0) == Some{Me.St{ws, y}} : R.End()}, Left(js, v, y, two, id, es, b)))

# as saves of ./lanes_saves.bend
def saves(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Rel(two)), +lo: Sv.Low.room(v), +up: Sv.Up.room(Rel(two), v), fd: Fd.Failed(v, u, q, end, two, id, es, b, fc, ready), +wr: J.Writes(v, u, js, Notes(es, b, id))) ->
  Ends(js, Sv.Rest(), Le.Puts(F.Vars(), vs), u, Le.Puts(F.Vars(), vs), v, two, id, es, b):
  match fd:
    case (_, ((+n3, (+a, (+c, +d))), ((_, +nv), _))):
      (+cs, (+e, (+t, _))) = nv
      +lu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Sv.Low.room(_); Sv.low.after(cs, v, t, lo)) : Sv.Low.room(u)}
      +pu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Sv.Up.room(Rel(two), _); Sv.up.after(Rel(two), cs, v, t, up)) : Sv.Up.room(Rel(two), u)}
      +tl = {Sv.low.there(vs, u, lu) : St.There(Sv.Low(vs), u)}
      +tu = {Sv.up.there(Rel(two), vs, St.After(Sv.Low(vs), u), Sv.up.after(Rel(two), Sv.Low(vs), u, tl, pu)) : St.There(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u))}
      (St.After(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), (Sv.rests(vs, u, Rel(two), ro, hr, lu, pu),
        (Sv.gone(vs, v, u, two, id, b, sm, tl, tu, nv, a, c, d), (all(js, vs, v, u, two, Notes(es, b, id), tl, tu, wr), note(vs, u, Rel(two), U32.add(Ls.At(id), U32.add(2, J.Other(b))), tl, tu, n3)))))

def next(+js: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +e: {R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()},
  h: Ends(js, Sv.Rest(), Le.Puts(F.Vars(), ws), u, Le.Puts(F.Vars(), ws), v, two, id, es, b)) -> Ends(js, L.Save.code(), vs, v, Le.Puts(F.Vars(), ws), v, two, id, es, b):
  match h:
    case (+y, (+f, g)):
      (y, (Equal.trans(R.End(), R.Run(L.Save.code(), 0, 0, vs, v), R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u), Some{Me.St{Le.Puts(F.Vars(), ws), y}}, e, f), g))

def joined(+js: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +v: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(ws), +hr: S.Vars.has(ws, G.Rel(), Rel(two)), +lo: Sv.Low.room(v), +up: Sv.Up.room(Rel(two), v),
  h: Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()}, Gc.And(Fd.Failed(v, u, q, end, two, id, es, b, fc, ready), J.Writes(v, u, js, Notes(es, b, id)))))) -> Ends(js, L.Save.code(), vs, v, Le.Puts(F.Vars(), ws), v, two, id, es, b):
  match h:
    case (+u, (+e, (fd, wr))):
      next(js, vs, ws, v, u, two, id, es, b, e, saves(js, ws, v, u, q, end, two, id, es, b, fc, ready, sm, ro, hr, lo, up, fd, wr))

# js are the words of its slice for what it says: all of Says, or Calm when no jump was wrong
def Of(+calm: Bool, +me: U32, +aside: U32, +end: U32) -> Data:
  match calm:
    case True{}:
      {B.Is.wrong(me, aside, end) == False{} : Bool}
    case False{}:
      Unit

def Js(calm: Bool, +two: Nat) -> List<&2, U32>:
  match calm:
    case True{}:
      Calm(two)
    case False{}:
      Says(two)

# STATEMENT, as Saves.law of ./lanes_saves.bend. calm: no jump was wrong, so the first word stays
def Saves.law(+calm: Bool) -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+es: List<&2, S.Entry> -> @+k: Nat -> @+b: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 ->
    {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(vs) -> F.Known(vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) ->
      S.Own.at(Some{S.Own{id, o, fs}}, v, two) -> S.Offers.at(es, v, two, Gr.U(66n)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n) -> Gc.Le(k, 1n+List.length(&2, S.Entry, es)) -> Fd.Records.in(es, b, v) -> {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool} -> W.In(v, 1, Sy.Note.at(id, b)) ->
        Sv.Low.room(v) -> Sv.Up.room(Fd.Rl(two), v) -> Of(calm, me, aside, end) -> Ends(Js(calm, two), L.Save.code(), vs, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), v, two, id, es, b)

def wrong.writes(q: Bool, +calm: Bool, +v: Mm.Buffers, +i: W.In(v, 0, 0), h: Gc.Alt({calm == False{} : Bool}, {q == False{} : Bool})) -> J.Writes(v, B.Mem(q, v), Bool.pick(List<&2, U32>, calm, Nil{}, [0]), Nil{}):
  match q calm h:
    case False{} +calm _:
      T.writes.none(v, Bool.pick(List<&2, U32>, calm, Nil{}, [0]), Nil{})
    case True{} False{} _:
      Fd.wrong.writes(True{}, v, i)
    case True{} True{} Inl{e}:
      K.ft(J.Writes(v, B.Mem(True{}, v), Nil{}, Nil{}), e)
    case True{} True{} Inr{e}:
      K.ft(J.Writes(v, B.Mem(True{}, v), Nil{}, Nil{}), e)

def said(calm: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +ks: List<&2, U32>, h: J.Writes(v, u, List.append(&2, U32, Bool.pick(List<&2, U32>, calm, Nil{}, [0]), Calm(two)), ks)) -> J.Writes(v, u, Js(calm, two), ks):
  match calm:
    case True{}:
      h
    case False{}:
      h

# where it writes
def writes(+calm: Bool, +v: Mm.Buffers, +q: Bool, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +ds: Lv.Ones(), +k: Nat, +b: U32, +ready: U32, +hk: Li.Le(k, 8n), +le: Li.Le(k, Nat.add(List.length(&2, S.Entry, es), 1n)), +hn: Li.Le(Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n), +i: W.In(v, 0, 0), +h: Gc.Alt({calm == False{} : Bool}, {q == False{} : Bool}),
    +ro: D.Rooms(Fd.Slots(id, es, ds), 0, b, 0, Gr.U(k), ready, B.Mem(q, v)), +w: F.Own.room(Rel(two), id, b, B.Mem(q, v))) -> J.Writes(v, F.After(Fd.Slots(id, es, ds), Rel(two), id, b, Gr.U(k), ready, B.Mem(q, v)), Js(calm, two), Notes(es, b, id)):
  +m = B.Mem(q, v)
  +fc = Gr.U(k)
  +cs = F.Dropped(Fd.Slots(id, es, ds), b, fc, ready)
  +c0 = D.Grow(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, fc, ready), S.Bytes(id), b, Nil{})
  +t = F.there(Fd.Slots(id, es, ds), 0, Nil{}, m, b, 0, fc, ready, Unit{}, ro)
  +ta = F.own.there(Rel(two), id, b, cs, m, t, w)
  +in = {Fd.stores.es(es, ds, 1n, k, b, ready, c0, Fd.Places(es, b), hk, le, hn, Fd.sub(es, b), Fd.grow.no(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, fc, ready), S.Bytes(id), b, Nil{}, Fd.Places(es, b), Fd.own.stays(id, 0, fc, ready), Unit{})) : J.Stores.in(cs, Nil{}, Fd.Places(es, b))}
  +js = Bool.pick(List<&2, U32>, calm, Nil{}, [0])
  +w1 = {T.writes.then(v, m, St.After(cs, m), js, Nil{}, Nil{}, Fd.Places(es, b), wrong.writes(q, calm, v, i, h), (cs, ({==}, (t, in)))) : J.Writes(v, St.After(cs, m), List.append(&2, U32, js, Nil{}), Fd.Places(es, b))}
  +w2 = {(%none(js) : J.Writes(v, St.After(cs, m), _, Fd.Places(es, b)); w1) : J.Writes(v, St.After(cs, m), js, Fd.Places(es, b))}
  said(calm, two, v, St.After(Sy.All(Rel(two), id, b, 3), St.After(cs, m)), Notes(es, b, id), T.writes.then(v, St.After(cs, m), St.After(Sy.All(Rel(two), id, b, 3), St.After(cs, m)), js, Fd.Places(es, b), Calm(two), [Sy.Note.at(id, b)], w2, Fd.own.writes(St.After(cs, m), two, id, b, ta)))

def Fails(+calm: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +me: U32, +aside: U32, +end: U32) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), u) : R.End()}, Gc.And(Fd.Failed(v, u, B.Is.wrong(me, aside, end), end, two, id, es, b, Gr.U(k), ready), J.Writes(v, u, Js(calm, two), Notes(es, b, id)))))

# as with.places of ./lanes_failed.bend
def places(+calm: Bool, +vs: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +es: List<&2, S.Entry>, +k: Nat, +b: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +end: U32, +f: {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool}, +sm: Sw.Small(two), +r: Le.Room(vs), +kn: F.Known(vs, Rel(two), b, Gr.U(k), ready, fail, me, aside), +hc: S.Control.is(v, 0, end),
    +ho: S.Own.at(Some{S.Own{id, o, fs}}, v, two), +n8: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), +le: Gc.Le(k, 1n+List.length(&2, S.Entry, es)), +rm: Fd.Records.in(es, b, v), +hi: {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool}, +w: F.Own.room(Rel(two), id, b, v), +ca: Gc.Alt({calm == False{} : Bool}, {B.Is.wrong(me, aside, end) == False{} : Bool}),
    h: Hp.Ex(Lv.Ones(), ds => Gc.And({P.Count(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds)) == 8n : Nat}, Lv.Entries.at(List.append(&2, Lv.One, P.Ones(Some{S.Own{id, o, fs}}, es), ds), v, two, 0n)))) -> Fails(calm, vs, v, two, id, es, k, b, ready, me, aside, end):
  match h:
    case (+ds, (+c, +at)):
      +q = B.Is.wrong(me, aside, end)
      +ws = {Con{Lv.One{0, 0, S.Bytes(id), 3}, Fd.Cat(es, ds)} : Lv.Ones()}
      +ss = Fd.Slots(id, es, ds)
      +i = B.in.first(v, end, hc)
      +hk = K.le.trans(k, 1n+List.length(&2, S.Entry, es), 8n, le, n8)
      +le1 = {(%Equal.sym(Nat, Nat.add(List.length(&2, S.Entry, es), 1n), 1n+List.length(&2, S.Entry, es), K.add.comm(List.length(&2, S.Entry, es), 1n)) : Li.Le(k, _); le) : Li.Le(k, Nat.add(List.length(&2, S.Entry, es), 1n))}
      +hn = {(%Equal.sym(Nat, Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n, Fd.cat.len(es, ds, c)) : Li.Le(_, 8n); {==}) : Li.Le(Nat.add(P.Count(ds), Nat.add(List.length(&2, S.Entry, es), 1n)), 8n)}
      +ro = {(Fd.give.no(D.Is.dropped(D.Slot{S.Bytes(id), 3}, 0, 0, Gr.U(k), ready), v, D.Place(S.Bytes(id), b), Fd.own.stays(id, 0, Gr.U(k), ready)), Fd.rooms.es(es, ds, 1n, b, Gr.U(k), ready, v, rm, Fd.rooms.rest(ds, Nat.add(List.length(&2, S.Entry, es), 1n), k, b, ready, v, hk, le1, hn))) : D.Rooms(ss, 0, b, 0, Gr.U(k), ready, v)}
      +r2 = {B.rooms(ss, 0, q, v, b, Gr.U(k), ready, i, ro) : D.Rooms(ss, 0, b, 0, Gr.U(k), ready, B.Mem(q, v))}
      +w2 = {B.own(q, v, Rel(two), id, b, i, w) : F.Own.room(Rel(two), id, b, B.Mem(q, v))}
      (F.After(ss, Rel(two), id, b, Gr.U(k), ready, B.Mem(q, v)),
        (B.gives.back.of(Sv.Rest())(vs)(v)(two)(id)(b)(Gr.U(k))(ready)(fail)(me)(aside)(end)(ss)(f)(sm)(r)(kn)(hc)(Equal.trans(Nat, List.length(&2, D.Slot, ss), P.Count(ws), 8n, P.slots.count(ws), c))(P.slots(ws, v, two, Fd.is.eight(P.Count(ws), c), at))(ro)(Fd.own.link(id, o, fs, v, two, ho))(Fd.bytes(id, hi))(w),
          (Fd.finish(v, q, end, two, sm, hc, id, es, ds, k, b, ready, hk, le1, hn, i, hi, rm, r2, w2), writes(calm, v, q, two, id, es, ds, k, b, ready, hk, le1, hn, i, ca, r2, w2))))

def calmed(calm: Bool, +me: U32, +aside: U32, +end: U32, h: Of(calm, me, aside, end)) -> Gc.Alt({calm == False{} : Bool}, {B.Is.wrong(me, aside, end) == False{} : Bool}):
  match calm h:
    case True{} e:
      Inr{e}
    case False{} _:
      Inl{{==}}

# LAW
def saves.law(+calm: Bool) -> Saves.law(calm):
  +vs => +bs => +v => +two => +l => +id => +o => +fs => +es => +k => +b => +ready => +fail => +me => +aside => +end => +f => +sm => +r => +kn => +vw => +hc => +ho => +hs => +n8 => +le => +rm => +hi => +wn => +lo => +up => +ca =>
    +q = B.Is.wrong(me, aside, end)
    joined(Js(calm, two), vs, B.Vars(q, vs), v, q, end, two, id, es, b, Gr.U(k), ready, sm, B.room(q, vs, r), Sv.rel(B.Vars(q, vs), Fd.Rl(two), b, Gr.U(k), ready, B.Fail(q, fail), me, aside, B.known(q, vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside, r, kn)), lo, up,
      places(calm, vs, v, two, id, o, fs, es, k, b, ready, fail, me, aside, end, f, sm, r, kn, hc, ho, n8, le, rm, hi, Fd.own.room(bs, two, l, v, id, b, sm, vw, wn), calmed(calm, me, aside, end, ca), P.places()(bs)(two)(l)(v)(Some{S.Own{id, o, fs}})(es)(sm)(vw)(ho)(hs)(n8)))

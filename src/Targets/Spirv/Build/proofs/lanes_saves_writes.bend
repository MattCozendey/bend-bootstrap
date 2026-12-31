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

def Words(+two: Nat) -> List<&2, U32>:
  List.append(&2, U32, List.append(&2, U32, Says(two), Lows()), Ups(Rel(two)))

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

def all(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +ks: List<&2, U32>, +tl: St.There(Sv.Low(vs), u), +tu: St.There(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), h: J.Writes(v, u, Says(two), ks)) -> J.Writes(v, St.After(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), Words(two), ks):
  +m = St.After(Sv.Low(vs), u)
  +w1 = {T.writes.then(v, u, m, Says(two), ks, Lows(), Nil{}, h, low(vs, u, tl)) : J.Writes(v, m, List.append(&2, U32, Says(two), Lows()), List.append(&2, U32, ks, Nil{}))}
  +w2 = {T.writes.then(v, m, St.After(Sv.Up(Rel(two), vs), m), List.append(&2, U32, Says(two), Lows()), List.append(&2, U32, ks, Nil{}), Ups(Rel(two)), Nil{}, w1, up(vs, Rel(two), m, tu)) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(two), List.append(&2, U32, List.append(&2, U32, ks, Nil{}), Nil{}))}
  %none(ks) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(two), _)
  %none(List.append(&2, U32, ks, Nil{})) : J.Writes(v, St.After(Sv.Up(Rel(two), vs), m), Words(two), _)
  w2

# What the lane leaves
# --------------------

def Left(+v: Mm.Buffers, +y: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32) -> Data:
  Gc.And(Gu.Gone(v, y, two, id, b), Gc.And(J.Writes(v, y, Words(two), Notes(es, b, id)), S.Note.is(y, id, U32.add(2, J.Other(b)), 3)))

def note(+vs: List<&2, U32>, +u: Mm.Buffers, +r: U32, +a: U32, +tl: St.There(Sv.Low(vs), u), tu: St.There(Sv.Up(r, vs), St.After(Sv.Low(vs), u)), h: {Me.Read(u, 1, a) == Some{3} : Maybe<&2, U32>}) -> {Me.Read(St.After(Sv.Up(r, vs), St.After(Sv.Low(vs), u)), 1, a) == Some{3} : Maybe<&2, U32>}:
  +m = St.After(Sv.Low(vs), u)
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(Sv.Up(r, vs), m), 1, a), Me.Read(m, 1, a), Some{3}, St.kept(Sv.Up(r, vs), m, 1, a, tu, {==}), Equal.trans(Maybe<&2, U32>, Me.Read(m, 1, a), Me.Read(u, 1, a), Some{3}, St.kept(Sv.Low(vs), u, 1, a, tl, {==}), h))

def Ends(+c: Sh.Code, +vs: List<&2, U32>, +v0: Mm.Buffers, +ws: List<&2, U32>, +v: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32) -> Data:
  Hp.Ex(Mm.Buffers, y => Gc.And({R.Run(c, 0, 0, vs, v0) == Some{Me.St{ws, y}} : R.End()}, Left(v, y, two, id, es, b)))

# as saves of ./lanes_saves.bend
def saves(+vs: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Rel(two)), +lo: Sv.Low.room(v), +up: Sv.Up.room(Rel(two), v), fd: Fd.Failed(v, u, q, end, two, id, es, b, fc, ready)) ->
  Ends(Sv.Rest(), Le.Puts(F.Vars(), vs), u, Le.Puts(F.Vars(), vs), v, two, id, es, b):
  match fd:
    case (_, ((+n3, (+a, (+c, +d))), ((_, +nv), +wr))):
      (+cs, (+e, (+t, _))) = nv
      +lu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Sv.Low.room(_); Sv.low.after(cs, v, t, lo)) : Sv.Low.room(u)}
      +pu = {(%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Sv.Up.room(Rel(two), _); Sv.up.after(Rel(two), cs, v, t, up)) : Sv.Up.room(Rel(two), u)}
      +tl = {Sv.low.there(vs, u, lu) : St.There(Sv.Low(vs), u)}
      +tu = {Sv.up.there(Rel(two), vs, St.After(Sv.Low(vs), u), Sv.up.after(Rel(two), Sv.Low(vs), u, tl, pu)) : St.There(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u))}
      (St.After(Sv.Up(Rel(two), vs), St.After(Sv.Low(vs), u)), (Sv.rests(vs, u, Rel(two), ro, hr, lu, pu),
        (Sv.gone(vs, v, u, two, id, b, sm, tl, tu, nv, a, c, d), (all(vs, v, u, two, Notes(es, b, id), tl, tu, wr), note(vs, u, Rel(two), U32.add(Ls.At(id), U32.add(2, J.Other(b))), tl, tu, n3)))))

def next(+vs: List<&2, U32>, +ws: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +e: {R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()},
  h: Ends(Sv.Rest(), Le.Puts(F.Vars(), ws), u, Le.Puts(F.Vars(), ws), v, two, id, es, b)) -> Ends(L.Save.code(), vs, v, Le.Puts(F.Vars(), ws), v, two, id, es, b):
  match h:
    case (+y, (+f, g)):
      (y, (Equal.trans(R.End(), R.Run(L.Save.code(), 0, 0, vs, v), R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u), Some{Me.St{Le.Puts(F.Vars(), ws), y}}, e, f), g))

def joined(+vs: List<&2, U32>, +ws: List<&2, U32>, +v: Mm.Buffers, +q: Bool, +end: U32, +two: Nat, +id: Nat, +es: List<&2, S.Entry>, +b: U32, +fc: U32, +ready: U32, +sm: Sw.Small(two), +ro: Le.Room(ws), +hr: S.Vars.has(ws, G.Rel(), Rel(two)), +lo: Sv.Low.room(v), +up: Sv.Up.room(Rel(two), v),
  h: Hp.Ex(Mm.Buffers, u => Gc.And({R.Run(B.Ends(Sv.Rest()), 0, 0, vs, v) == R.Run(Sv.Rest(), 0, 0, Le.Puts(F.Vars(), ws), u) : R.End()}, Fd.Failed(v, u, q, end, two, id, es, b, fc, ready)))) -> Ends(L.Save.code(), vs, v, Le.Puts(F.Vars(), ws), v, two, id, es, b):
  match h:
    case (+u, (+e, fd)):
      next(vs, ws, v, u, two, id, es, b, e, saves(ws, v, u, q, end, two, id, es, b, fc, ready, sm, ro, hr, lo, up, fd))

# STATEMENT, as Saves.law of ./lanes_saves.bend
def Saves.law() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+v: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+es: List<&2, S.Entry> -> @+k: Nat -> @+b: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 ->
    {U32.is_ne(F.Fails(B.Fail(B.Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(vs) -> F.Known(vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside) -> S.View.of(bs, l, two, v) -> S.Control.is(v, 0, end) ->
      S.Own.at(Some{S.Own{id, o, fs}}, v, two) -> S.Offers.at(es, v, two, Gr.U(66n)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n) -> Gc.Le(k, 1n+List.length(&2, S.Entry, es)) -> Fd.Records.in(es, b, v) -> {N.fits(Nu.n32(), Fd.End(id)) == True{} : Bool} -> W.In(v, 1, Sy.Note.at(id, b)) ->
        Sv.Low.room(v) -> Sv.Up.room(Fd.Rl(two), v) -> Ends(L.Save.code(), vs, v, Le.Puts(F.Vars(), B.Vars(B.Is.wrong(me, aside, end), vs)), v, two, id, es, b)

def saves.law() -> Saves.law():
  +vs => +bs => +v => +two => +l => +id => +o => +fs => +es => +k => +b => +ready => +fail => +me => +aside => +end => +f => +sm => +r => +kn => +vw => +hc => +ho => +hs => +n8 => +le => +rm => +hi => +wn => +lo => +up =>
    +q = B.Is.wrong(me, aside, end)
    joined(vs, B.Vars(q, vs), v, q, end, two, id, es, b, Gr.U(k), ready, sm, B.room(q, vs, r), Sv.rel(B.Vars(q, vs), Fd.Rl(two), b, Gr.U(k), ready, B.Fail(q, fail), me, aside, B.known(q, vs, Fd.Rl(two), b, Gr.U(k), ready, fail, me, aside, r, kn)), lo, up,
      Fd.failed.of(Sv.Rest())(vs)(bs)(v)(two)(l)(id)(o)(fs)(es)(k)(b)(ready)(fail)(me)(aside)(end)(f)(sm)(r)(kn)(vw)(hc)(ho)(hs)(n8)(le)(rm)(hi)(wn))

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/drops.bend as D
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_say.bend as Sy
import ./lanes_steps.bend as Ts
import ./lanes_fails.bend as F

# A lane that fails gives its work back, from the end of its turns on
# =====================================================================
#
# The start of Group.end of ../../Machine/group.bend, on the view v of the lane. A lane that does the work of an offer has failed when Fail is set, or when the first word of its control is 6: a jump had a wrong number
# of words. In both cases it drops its entries and says 3 of its own work (./lanes_fails.bend), and the host does not see the 6. Then comes Rest, which saves the lane.

def Rest() -> Sh.Code:
  F.Tail(F.Tail(G.Group.end()))

def end.is() -> {G.Group.end() == G.Seq(G.Wrong(), G.Seq(F.Part(), Rest())) : Sh.Code}:
  {==}

# end: the first word
def Is.wrong(+me: U32, +aside: U32, +end: U32) -> Bool:
  U32.is_ne(U32.or(me, aside), 0) && U32.is_eq(end, 6)

def Vars(q: Bool, +vs: List<&2, U32>) -> List<&2, U32>:
  match q:
    case True{}:
      Me.With(U32, vs, G.Fail(), 0, 1)
    case False{}:
      vs

def Mem(q: Bool, +v: Mm.Buffers) -> Mm.Buffers:
  match q:
    case True{}:
      St.After([St.Store{0, 0, 0}], v)
    case False{}:
      v

def Fail(q: Bool, +fail: U32) -> U32:
  match q:
    case True{}:
      1
    case False{}:
      fail

# d: what comes after both parts. It is Rest in Group.end, and the save alone in Save.code of ./lanes_lane.bend
def Ends(+d: Sh.Code) -> Sh.Code:
  G.Seq(G.Wrong(), G.Seq(F.Part(), d))

# STATEMENT. The lane has failed: it goes on with Rest, without entries, and its work is given back. What After says of the records is Dropped.law and Said.law of ./lanes_fails.bend
def Gives.back.of(+d: Sh.Code) -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+two: Nat -> @+id: Nat -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 -> @+es: D.Slots() ->
    {U32.is_ne(F.Fails(Fail(Is.wrong(me, aside, end), fail), me, aside), 0) == True{} : Bool} -> Sw.Small(two) -> Le.Room(vs) -> F.Known(vs, Gr.U(Sl.Slice.links(two)), b, fc, ready, fail, me, aside) -> S.Control.is(v, 0, end) -> {List.length(&2, D.Slot, es) == 8n : Nat} -> D.Slots.at(es, 0, v, Gr.U(Sl.Slice.links(two))) -> D.Rooms(es, 0, b, 0, fc, ready, v) ->
      S.Link.is(v, two, G.At.own(), S.Bytes(id)) -> {N.fits(Nu.n32(), Nat.mul(8n, id)) == True{} : Bool} -> F.Own.room(Gr.U(Sl.Slice.links(two)), id, b, v) ->
        {R.Run(Ends(d), 0, 0, vs, v) == R.Run(d, 0, 0, Le.Puts(F.Vars(), Vars(Is.wrong(me, aside, end), vs)), F.After(es, Gr.U(Sl.Slice.links(two)), id, b, fc, ready, Mem(Is.wrong(me, aside, end), v))) : R.End()}

def Gives.back.law() -> Type:
  Gives.back.of(Rest())

# STATEMENT. The lane has not failed: Rest comes at once, and nothing changed
def Goes.on.law() -> Type:
  @+vs: List<&2, U32> -> @+v: Mm.Buffers -> @+rl: U32 -> @+b: U32 -> @+fc: U32 -> @+ready: U32 -> @+fail: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 -> {Is.wrong(me, aside, end) == False{} : Bool} -> {U32.is_ne(F.Fails(fail, me, aside), 0) == False{} : Bool} -> F.Known(vs, rl, b, fc, ready, fail, me, aside) -> S.Control.is(v, 0, end) ->
    {R.Run(G.Group.end(), 0, 0, vs, v) == R.Run(Rest(), 0, 0, vs, v) : R.End()}

# Wrong
# -----

def Test() -> Sh.Exp:
  Ma.And(Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)))

def X(+me: U32, +aside: U32, +end: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(U32.or(me, aside), 0)), Me.Bit(U32.is_eq(end, 6)))

def test(+vs: List<&2, U32>, +v: Mm.Buffers, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +end: U32, k: F.Known(vs, rl, b, fc, ready, fail, me, aside), hc: S.Control.is(v, 0, end)) -> R.Is(Test(), vs, v, X(me, aside, end)):
  match k:
    case (_, (_, (_, (_, (_, (hm, ha)))))):
      R.bin(Sh.Bin.and{}, Ma.Ne(G.Lent(), G.K(0)), Ma.Eq(Sh.Exp.at{0, G.K(0)}, G.K(6)), vs, v, Me.Bit(U32.is_ne(U32.or(me, aside), 0)), Me.Bit(U32.is_eq(end, 6)), X(me, aside, end),
        R.bin(Sh.Bin.ne{}, G.Lent(), G.K(0), vs, v, U32.or(me, aside), 0, Me.Bit(U32.is_ne(U32.or(me, aside), 0)), R.bin(Sh.Bin.or{}, G.V(G.Me()), G.V(G.Aside()), vs, v, me, aside, U32.or(me, aside), hm, ha, {==}), {==}, {==}),
        R.bin(Sh.Bin.eq{}, Sh.Exp.at{0, G.K(0)}, G.K(6), vs, v, end, 6, Me.Bit(U32.is_eq(end, 6)), R.at(0, G.K(0), vs, v, 0, end, {==}, hc), {==}, {==}), {==})

def Away() -> Sh.Code:
  Ma.Put(0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()))

def wrong(q: Bool, +d: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +x: U32, +h: R.Is(Test(), vs, v, x), +e: {U32.is_ne(x, 0) == q : Bool}, +i: W.In(v, 0, 0)) -> {R.Run(G.Seq(G.Wrong(), d), 0, 0, vs, v) == R.Run(d, 0, 0, Vars(q, vs), Mem(q, v)) : R.End()}:
  match q:
    case True{}:
      +end = R.Run(d, 0, 0, Vars(True{}, vs), Mem(True{}, v))
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.Wrong(), Ma.End(), d, 0, 0, vs, v, 1, {==}, {==},
        R.if.yes(z => {R.Then(z, d, 0, 0) == end : R.End()}, Test(), Away(), Ma.End(), Ma.End(), 0, 0, vs, v, x, h, e,
          R.put(z => {R.Then(R.Then(z, Ma.End(), 0, 0), d, 0, 0) == end : R.End()}, 0, G.K(0), G.K(0), Ma.Let(G.Fail(), G.K(1), Ma.End()), 0, 0, vs, v, 0, 0, St.Do(v, 0, 0, 0), {==}, {==}, St.do.is(v, 0, 0, 0, i), {==})))
    case False{}:
      +end = R.Run(d, 0, 0, vs, v)
      R.if.yes(z => {z == end : R.End()}, G.K(1), G.Wrong(), Ma.End(), d, 0, 0, vs, v, 1, {==}, {==},
        R.if.no(z => {R.Then(z, d, 0, 0) == end : R.End()}, Test(), Away(), Ma.End(), Ma.End(), 0, 0, vs, v, x, h, e, {==}))

# The first word is no link
# -------------------------

def sum(+two: Nat, +j: U32) -> {U32.add(Gr.U(Sl.Slice.links(two)), j) == Gr.U(Nat.add(Sl.Slice.links(two), U32.to_nat(j))) : U32}:
  %Ln.halves(two) : {U32.add(Gr.U(_), j) == Gr.U(Nat.add(_, U32.to_nat(j))) : U32}
  Ar.word.nat(Ln.Halves(two), j)

def far(+two: Nat, +j: U32, +sm: Sw.Small(two), +h: {U32.is_lt(j, 128) == True{} : Bool}) -> {U32.is_eq(0, U32.add(Gr.U(Sl.Slice.links(two)), j)) == False{} : Bool}:
  +m = Nat.add(Sl.Slice.links(two), U32.to_nat(j))
  +le = {(%K.add.comm(Sl.Slice.links(two), 128n) : {Nat.is_le(m, _) == True{} : Bool}; K.le.mono(Sl.Slice.links(two), U32.to_nat(j), 128n, K.lt.weak(U32.to_nat(j), 128n, Q.lt.nat(j, 128, h)))) : {Nat.is_le(m, Sl.Slice.size(two)) == True{} : Bool}}
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), j), Gr.U(m), sum(two, j)) : {U32.is_eq(0, _) == False{} : Bool}
  %Equal.sym(Cmp, U32.cmp(Gr.U(0n), Gr.U(m)), Nat.cmp(0n, m), Q.cmp(Nu.n32(), 0n, m, {==}, N.fits.le(Nu.n32(), m, Sl.Slice.size(two), le, Ln.fits(two, sm)))) : {Cmp.is_eq(_) == False{} : Bool}
  {==}

def same(q: Bool, +v: Mm.Buffers, +j: U32, +i: W.In(v, 0, 0), +e: {U32.is_eq(0, j) == False{} : Bool}) -> {Me.Read(Mem(q, v), 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}:
  match q:
    case True{}:
      St.kept([St.Store{0, 0, 0}], v, 0, j, (i, Unit{}), (%Equal.sym(Bool, U32.is_eq(0, j), False{}, e) : {Bool.and(Bool.not(_), True{}) == True{} : Bool}; {==}))
    case False{}:
      {==}

def link(+q: Bool, +v: Mm.Buffers, +two: Nat, +j: U32, +x: U32, +sm: Sw.Small(two), +i: W.In(v, 0, 0), +l: {U32.is_lt(j, 128) == True{} : Bool}, h: {Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), j)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(Mem(q, v), 0, U32.add(Gr.U(Sl.Slice.links(two)), j)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Mem(q, v), 0, U32.add(Gr.U(Sl.Slice.links(two)), j)), Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), j)), Some{x}, same(q, v, U32.add(Gr.U(Sl.Slice.links(two)), j), i, far(two, j, sm, l)), h)

def Lows(n: Nat, +i: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      K.P2(K.P2({U32.is_lt(U32.add(64, U32.shln(i, 1n)), 128) == True{} : Bool}, {U32.is_lt(U32.add(65, U32.shln(i, 1n)), 128) == True{} : Bool}), Lows(p, U32.inc(i)))

def slots(es: D.Slots(), +i: U32, +q: Bool, +v: Mm.Buffers, +two: Nat, +sm: Sw.Small(two), +w: W.In(v, 0, 0), lo: Lows(List.length(&2, D.Slot, es), i), h: D.Slots.at(es, i, v, Gr.U(Sl.Slice.links(two)))) -> D.Slots.at(es, i, Mem(q, v), Gr.U(Sl.Slice.links(two))):
  match es lo h:
    case Nil{} _ _:
      Unit{}
    case Con{D.Slot{+r, +p}, +rest} Tuple{(+l1, +l2), lo} Tuple{(h1, h2), h}:
      ((link(q, v, two, U32.add(64, U32.shln(i, 1n)), r, sm, w, l1, h1), link(q, v, two, U32.add(65, U32.shln(i, 1n)), p, sm, w, l2, h2)), slots(rest, U32.inc(i), q, v, two, sm, w, lo, h))

def in(q: Bool, +v: Mm.Buffers, +b: U32, +j: U32, +i: W.In(v, 0, 0), h: W.In(v, b, j)) -> W.In(Mem(q, v), b, j):
  match q:
    case True{}:
      St.after.in([St.Store{0, 0, 0}], v, b, j, (i, Unit{}), h)
    case False{}:
      h

def when(p: Bool, +q: Bool, +v: Mm.Buffers, +a: U32, +i: W.In(v, 0, 0), h: D.When.in(p, v, a)) -> D.When.in(p, Mem(q, v), a):
  match p h:
    case True{} h:
      in(q, v, 1, a, i, h)
    case False{} _:
      Unit{}

def rooms(es: D.Slots(), +i: U32, +q: Bool, +v: Mm.Buffers, +b: U32, +fc: U32, +ready: U32, +w: W.In(v, 0, 0), h: D.Rooms(es, i, b, 0, fc, ready, v)) -> D.Rooms(es, i, b, 0, fc, ready, Mem(q, v)):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{D.Slot{+r, +p}, +rest} Tuple{h1, h}:
      (when(D.Is.dropped(D.Slot{r, p}, i, 0, fc, ready), q, v, D.Place(r, b), w, h1), rooms(rest, U32.inc(i), q, v, b, fc, ready, w, h))

def own(+q: Bool, +v: Mm.Buffers, +rl: U32, +id: Nat, +b: U32, +i: W.In(v, 0, 0), h: F.Own.room(rl, id, b, v)) -> F.Own.room(rl, id, b, Mem(q, v)):
  match h:
    case (i1, (i2, (i3, i4))):
      (in(q, v, 1, Sy.Note.at(id, b), i, i1), (in(q, v, 0, U32.add(rl, G.At.echo()), i, i2), (in(q, v, 0, U32.add(rl, U32.inc(G.At.echo())), i, i3), in(q, v, 0, U32.add(rl, 17), i, i4))))

def room(q: Bool, +vs: List<&2, U32>, +r: Le.Room(vs)) -> Le.Room(Vars(q, vs)):
  match q:
    case True{}:
      Le.room.puts([Le.Known{G.Fail(), 1}], vs, r)
    case False{}:
      r

def known(q: Bool, +vs: List<&2, U32>, +rl: U32, +b: U32, +fc: U32, +ready: U32, +fail: U32, +me: U32, +aside: U32, +r: Le.Room(vs), k: F.Known(vs, rl, b, fc, ready, fail, me, aside)) -> F.Known(Vars(q, vs), rl, b, fc, ready, Fail(q, fail), me, aside):
  match q k:
    case True{} Tuple{hr, (hb, (hf, (hy, (_, (hm, ha)))))}:
      +us = {[Le.Known{G.Fail(), 1}] : Le.Sets()}
      (Le.knows(us, vs, G.Rel(), rl, r, {==}, hr), (Le.knows(us, vs, G.Bank(), b, r, {==}, hb), (Le.knows(us, vs, G.Fc(), fc, r, {==}, hf), (Le.knows(us, vs, G.Ready(), ready, r, {==}, hy), (Le.knows(us, vs, G.Fail(), 1, r, {==}, {==}), (Le.knows(us, vs, G.Me(), me, r, {==}, hm), Le.knows(us, vs, G.Aside(), aside, r, {==}, ha)))))))
    case False{} k:
      k

def in.first(+v: Mm.Buffers, +end: U32, h: S.Control.is(v, 0, end)) -> W.In(v, 0, 0):
  Ts.in.read(v, 0, 0, end, h)

# Both parts
# ----------

def after.part(+d: Sh.Code, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, e: J.Runs(F.Part(), vs, v, ws, u)) -> {R.Run(G.Seq(F.Part(), d), 0, 0, vs, v) == R.Run(d, 0, 0, ws, u) : R.End()}:
  R.if.yes(z => {z == R.Run(d, 0, 0, ws, u) : R.End()}, G.K(1), F.Part(), Ma.End(), d, 0, 0, vs, v, 1, {==}, {==},
    (%Equal.sym(R.End(), R.Run(F.Part(), 0, 0, vs, v), Some{Me.St{ws, u}}, e) : {R.Then(_, d, 0, 0) == R.Run(d, 0, 0, ws, u) : R.End()}; {==}))

def lows() -> Lows(8n, 0):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))

def gives.back.of(+d: Sh.Code) -> Gives.back.of(d):
  +vs => +v => +two => +id => +b => +fc => +ready => +fail => +me => +aside => +end => +es => +f => +sm => +r => +k => +hc => +n => +sl => +ro => +ho => +fi => +w =>
    +rl = Gr.U(Sl.Slice.links(two))
    +q = Is.wrong(me, aside, end)
    +i = in.first(v, end, hc)
    +ws = Vars(q, vs)
    +m = Mem(q, v)
    Equal.trans(R.End(), R.Run(Ends(d), 0, 0, vs, v), R.Run(G.Seq(F.Part(), d), 0, 0, ws, m), R.Run(d, 0, 0, Le.Puts(F.Vars(), ws), F.After(es, rl, id, b, fc, ready, m)),
      wrong(q, G.Seq(F.Part(), d), vs, v, X(me, aside, end), test(vs, v, rl, b, fc, ready, fail, me, aside, end, k, hc), D.bits(U32.is_ne(U32.or(me, aside), 0), U32.is_eq(end, 6)), i),
      after.part(d, ws, m, Le.Puts(F.Vars(), ws), F.After(es, rl, id, b, fc, ready, m),
        F.fails()(ws)(m)(rl)(id)(b)(fc)(ready)(Fail(q, fail))(me)(aside)(es)(f)(room(q, vs, r))(known(q, vs, rl, b, fc, ready, fail, me, aside, r, k))(n)(slots(es, 0, q, v, two, sm, i, (%Equal.sym(Nat, List.length(&2, D.Slot, es), 8n, n) : Lows(_, 0); lows()), sl))(rooms(es, 0, q, v, b, fc, ready, i, ro))(link(q, v, two, G.At.own(), S.Bytes(id), sm, i, {==}, ho))(fi)(own(q, v, rl, id, b, i, w))))

def gives.back() -> Gives.back.law():
  gives.back.of(Rest())

def goes.on() -> Goes.on.law():
  +vs => +v => +rl => +b => +fc => +ready => +fail => +me => +aside => +end => +e => +f => +k => +hc =>
    Equal.trans(R.End(), R.Run(G.Group.end(), 0, 0, vs, v), R.Run(G.Seq(F.Part(), Rest()), 0, 0, vs, v), R.Run(Rest(), 0, 0, vs, v),
      wrong(False{}, G.Seq(F.Part(), Rest()), vs, v, X(me, aside, end), test(vs, v, rl, b, fc, ready, fail, me, aside, end, k, hc), Equal.trans(Bool, U32.is_ne(X(me, aside, end), 0), Is.wrong(me, aside, end), False{}, D.bits(U32.is_ne(U32.or(me, aside), 0), U32.is_eq(end, 6)), e), in.first(v, end, hc)),
      after.part(Rest(), vs, v, vs, v, F.keeps()(vs)(v)(rl)(b)(fc)(ready)(fail)(me)(aside)(f)(k)))

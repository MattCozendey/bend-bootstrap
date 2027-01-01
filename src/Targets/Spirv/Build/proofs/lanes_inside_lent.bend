# A lent first lane leaves the arrays
# ===================================
#
# The first lane is lent while the program is parked: its variable Aside is not 0. An operation that is for the arrays then does not go on in the lane (Flats of ./lanes_inside_turned.bend), so its turn does not change the buffer 2.

import Base
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_turned.bend as Td
import ./lanes_inside_ahead.bend as Ah
import ./lanes_lane.bend as L
import ../../Machine/proofs/slice.bend as Sc

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the variable Aside of the lane: where the program is parked. a: the value
def Away(+more: Vs(), +a: U32) -> Data:
  Gc.And(Gt.Own(more, G.Aside(), a), Yes(U32.is_ne(a, 0)))

def or.bit(x: Bool, y: Bool, h: {Bool.or(x, y) == False{} : Bool}) -> {y == False{} : Bool}:
  match x:
    case True{}:
      K.ft({y == False{} : Bool}, h)
    case False{}:
      h

def or.word(n: Nat, a: Word(n), b: Word(n), +h: {Word.or(n, a, b) == Word.zero(n) : Word(n)}) -> {b == Word.zero(n) : Word(n)}:
  match n a b:
    case 0n _ WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Wd.con2.eq(p, y, False{}, u, Word.zero(p), or.bit(x, y, Equal.cong(Word(1n+p), Bool, w => Td.head(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, h)),
        or.word(p, t, u, Equal.cong(Word(1n+p), Word(p), w => Td.rest(p, w), WCon{Bool.or(x, y), Word.or(p, t, u)}, WCon{False{}, Word.zero(p)}, h)))

def or.zero(a: U32, b: U32, h: {U32.or(a, b) == 0 : U32}) -> {b == 0 : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(Nms.n32()), U32, w => U32{w}, y, Word.zero(Nms.n32()), or.word(Nms.n32(), x, y, Equal.cong(U32, Word(Nms.n32()), z => Td.bits(z), U32{Word.or(Nms.n32(), x, y)}, 0, h)))

# such a lane is lent
def lent.no(+xs: Vs(), +more: Vs(), +y: Mm.Buffers, +me: U32, +a: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), +w: Away(more, a), z: Gt.Zero(G.Lent(), Gt.Lane.vars(xs, more), y)) -> Empty:
  (+oa, +na) = w
  +e0 = {(%Gt.own(xs, more, G.Me(), me, f, {==}, o) : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Me.At(U32, Gt.Lane.vars(xs, more), G.Aside(), 0), y => Some{U32.or(x, y)})) == Some{0} : Maybe<&2, U32>}; z) : {Maybe.bind(&2, U32, U32, Some{me}, x => Maybe.bind(&2, U32, U32, Me.At(U32, Gt.Lane.vars(xs, more), G.Aside(), 0), y => Some{U32.or(x, y)})) == Some{0} : Maybe<&2, U32>}}
  +e1 = {(%Gt.own(xs, more, G.Aside(), a, f, {==}, oa) : {Maybe.bind(&2, U32, U32, Some{me}, x => Maybe.bind(&2, U32, U32, _, y => Some{U32.or(x, y)})) == Some{0} : Maybe<&2, U32>}; e0) : {Some{U32.or(me, a)} == Some{0} : Maybe<&2, U32>}}
  K.ff(Empty, (%or.zero(me, a, K.some.inj(U32, U32.or(me, a), 0, e1)) : {U32.is_ne(_, 0) == True{} : Bool}; na))

def flats(+more: Vs(), +own2: Vs(), +xs: Vs(), +y: Mm.Buffers, +z: Mm.Buffers, +me: U32, +a: U32, +f: Gt.Full(xs), +o: Gt.Own(more, G.Me(), me), +w: Away(more, a), h: Td.Flats(more, own2, Gt.Lane.vars(xs, more), y, z)) -> Sc.Buffer.same(z, y, 2):
  match h:
    case Inl{Tuple{_, s}}:
      s
    case Inr{Tuple{_, g}}:
      Empty.absurd(Sc.Buffer.same(z, y, 2), lent.no(xs, more, y, me, a, f, o, w, g))

def chain(+v: Mm.Buffers, +y: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, a: Sc.Buffer.same(y, v, 2), b: Sc.Buffer.same(z, y, 2), c: Sc.Buffer.same(w, z, 2)) -> Sc.Buffer.same(w, v, 2):
  K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(z, 2), Mm.Buffers.at(y, 2), Mm.Buffers.at(v, 2), c, b, a)

# the turn of the machine
def whole(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +me: U32, +a: U32, m: Gt.Mid, +full: Gt.Full(vm), +hme: Gt.Own(more, G.Me(), me), +aw: Away(more, a), mid: Gt.Mid.is(vm, v, m), +q: Gt.Mid.quiet(m, more), +run: Gt.Runs(Ma.Turn(), 0, 0, vm, v, ws, w)) -> Sc.Buffer.same(w, v, 2):
  match m mid:
    case Gt.Mid{+k, +xs, +y, +ys, +z} Tuple{+h, Tuple{+b, +ca}}:
      +td = Ma.Tested(Ks.Turn.tail())
      +last = Equal.trans(R.End(), R.Run(td, 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vm, v), Some{Me.St{ws, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vm, v), R.Run(td, 0, 0, ys, z), Gt.turn.last(k, vm, v, xs, y, ys, z, h, b, ca)), run)
      chain(v, y, z, w, Td.still(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, h), flats(more, Gt.Ops.more(Ma.Ops.all(), k, 0, more), xs, y, z, me, a, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, y, {==}, full, h), hme, aw, Td.ops(Ma.Ops.all(), k, 0, more, xs, y, ys, z, q, ca)), Td.still(td, 0, 0, ys, z, ws, w, {==}, last))

def blank.of(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +us: Vs(), h: Hp.Ex(Mm.Buffers, y => Gc.And(Gc.And(Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, y), R.Is(Mu.Num(), us, y, Ma.Op.number(Ma.Op.flat_get{}))), Gc.And(Gc.And(Mu.Header(Gt.Lane.vars(us, more), y), Mu.Helper(Gt.Lane.vars(us, more), y)),
    Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, Gt.Heads.none(us), y, ws, w))))) -> Sc.Buffer.same(w, v, 2):
  (+y, ((+hd, _), (_, +last))) = h
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 2), Mm.Buffers.at(y, 2), Mm.Buffers.at(v, 2), Td.still(Ma.Tested(Ks.Turn.tail()), 0, 0, Gt.Heads.none(us), y, ws, w, {==}, last), Td.still(Ks.Turn.head(), 0, 0, vm, v, us, y, {==}, hd))

def blank(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, h: Ah.Blank(vm, more, v, ws, w)) -> Sc.Buffer.same(w, v, 2):
  (+us, h1) = h
  blank.of(vm, more, v, ws, w, us, h1)

# LEMMA. n: the number of the lane. A turn of a lent lane leaves the arrays
def arrays(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +a: U32, +ws: Vs(), +w: Mm.Buffers, la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +aw: Away(more, a), +mu: Mu.Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), t: Ah.Turned(vm, more, v, ws, w)) -> Sc.Buffer.same(w, v, 2):
  match la t:
    case Tuple{Tuple{+se, +l}, Tuple{+full, Tuple{+ow, +hme}}} Inl{Tuple{+run, Tuple{+m, Tuple{+mid, Tuple{+fr, +s}}}}}:
      whole(vm, more, v, ws, w, me, a, m, full, hme, aw, mid, Td.quiet(m, more, s, Mu.mute(n, vm, more, v, bs, start, size, wd, m, se, l, full, ow, mid, fr, mu)), run)
    case _ Inr{b}:
      blank(vm, more, v, ws, w, b)

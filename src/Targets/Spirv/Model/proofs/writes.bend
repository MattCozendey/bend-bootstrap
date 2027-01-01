# A step of a lane writes only what the guard lets pass
# =====================================================
#
# The guard Spirv.lane of the pair looks at three instructions: the store, the copy and the atomics. Here each instruction and each end of a block has its lemma, so no
# other one writes the memory, and these three write only the words that the guard asks for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/shared.bend as Sd
import ../../../Pair/Model/host.bend as H
import ../host.bend as Sh
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/tree.bend as Tr
import ../shared/memory.bend as Mm
import ../shared/lane.bend as Ln
import ../shared/value.bend as Vl
import ../shared/dispatch.bend as Ds
import ../shared/proofs/alone.bend as Al
import ./keep.bend as Kp

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# A read changes only marks
# -------------------------

def Read.buffer(r: Mm.Read) -> Mm.Buffer:
  match r:
    case Mm.Read{b, _}:
      b

def Reads(-b: Mm.Buffer, r: Mm.Read) -> Type:
  Kp.Quiet(b, Read.buffer(r))

def Loads(-b: Mm.Buffer, r: Ln.Loaded) -> Type:
  Kp.Quiet(b, Ln.Loaded.buffer(r))

def quiet.trans(+a: Mm.Buffer, +b: Mm.Buffer, +c: Mm.Buffer, f: Kp.Quiet(a, b), g: Kp.Quiet(b, c)) -> Kp.Quiet(a, c):
  Equal.trans(Mm.Buffer, Mm.Buffer.settle(c), Mm.Buffer.settle(b), Mm.Buffer.settle(a), g, f)

def load(+b: Mm.Buffer, +w: U32, +s: Mm.Self, +shared: Bool) -> Kp.Each(Mm.Read, Reads(b), Mm.Buffer.load(b, w, s, shared)):
  +r = Maybe.bind(&2, Mm.Cell, Mm.Read, Mm.Cell.read(Mm.Buffer.cell(b, w), s, shared), c => Some{Mm.Read{Mm.Buffer.with_cell(b, w, c), Mm.Buffer.word(b, w)}})
  Kp.each.pick(Mm.Read, Reads(b), U32.is_lt(w, Mm.Buffer.size(b)), r,
    _ => Kp.each.bind(Mm.Cell, Mm.Read, _ => Unit, Reads(b), Mm.Cell.read(Mm.Buffer.cell(b, w), s, shared), c => Some{Mm.Read{Mm.Buffer.with_cell(b, w, c), Mm.Buffer.word(b, w)}},
      Kp.each.any(Mm.Cell, Mm.Cell.read(Mm.Buffer.cell(b, w), s, shared)), +c => _ => Al.settle.cell(b, w, c)))

def loaded.w64(+b: Mm.Buffer, x: Word(32n), r: Mm.Read, h: Reads(b, r)) -> Loads(b, Ln.Loaded.w64(x, r)):
  match r:
    case Mm.Read{_, _}:
      h

def loaded.of(+b: Mm.Buffer, k: Ln.Bits, r: Mm.Read, +at: U32, +s: Mm.Self, +shared: Bool, h: Reads(b, r)) -> Kp.Each(Ln.Loaded, Loads(b), Ln.Loaded.of(k, r, at, s, shared)):
  match k r:
    case Ln.Bits.w32{} Mm.Read{_, _}:
      h
    case Ln.Bits.f32{} Mm.Read{_, _}:
      h
    case Ln.Bits.w64{} Mm.Read{+c, +x}:
      +g = {h : Kp.Quiet(b, c)}
      Kp.each.map(Mm.Read, Ln.Loaded, Reads(c), Loads(b), Mm.Buffer.load(c, U32.inc(Ln.U32.div4(at)), s, shared), z => Ln.Loaded.w64(x, z), load(c, U32.inc(Ln.U32.div4(at)), s, shared),
        +z => q => loaded.w64(b, x, z, quiet.trans(b, c, Read.buffer(z), g, q)))

def leaf(+b: Mm.Buffer, +k: Ln.Bits, +at: U32, +s: Mm.Self, +shared: Bool) -> Kp.Each(Ln.Loaded, Loads(b), Ln.Buffer.leaf(b, k, at, s, shared)):
  Kp.each.pick(Ln.Loaded, Loads(b), Ln.U32.fits(at, Ln.Bits.align(k)), Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(b, Ln.U32.div4(at), s, shared), r => Ln.Loaded.of(k, r, at, s, shared)),
    _ => Kp.each.bind(Mm.Read, Ln.Loaded, Reads(b), Loads(b), Mm.Buffer.load(b, Ln.U32.div4(at), s, shared), r => Ln.Loaded.of(k, r, at, s, shared), load(b, Ln.U32.div4(at), s, shared),
      +r => h => loaded.of(b, k, r, at, s, shared, h)))

def then(+b: Mm.Buffer, r: Ln.Loaded, q: Ln.Loaded, h: Loads(b, q)) -> Loads(b, Ln.Loaded.then(r, q)):
  match r q:
    case Ln.Loaded{_, _} Ln.Loaded{_, _}:
      h

def leaves(ls: List<&2, Ln.Leaf>, +b: Mm.Buffer, +at: U32, +s: Mm.Self, +shared: Bool) -> Kp.Each(Ln.Loaded, Loads(b), Ln.Buffer.leaves(ls, b, at, s, shared)):
  match ls:
    case Nil{}:
      {==}
    case Con{Ln.Leaf{+n, +k}, +rest}:
      +one = Maybe.bind(&2, Ln.Bits, Ln.Loaded, Ln.Shape.bits(k), j => Ln.Buffer.leaf(b, j, U32.add(at, n), s, shared))
      Kp.each.bind(Ln.Loaded, Ln.Loaded, Loads(b), Loads(b), one, r => Maybe.map(&2, Ln.Loaded, Ln.Loaded, q => Ln.Loaded.then(r, q), Ln.Buffer.leaves(rest, Ln.Loaded.buffer(r), at, s, shared)),
        Kp.each.bind(Ln.Bits, Ln.Loaded, _ => Unit, Loads(b), Ln.Shape.bits(k), j => Ln.Buffer.leaf(b, j, U32.add(at, n), s, shared), Kp.each.any(Ln.Bits, Ln.Shape.bits(k)), +j => _ => leaf(b, j, U32.add(at, n), s, shared)),
        +r => h => Kp.each.map(Ln.Loaded, Ln.Loaded, Loads(Ln.Loaded.buffer(r)), Loads(b), Ln.Buffer.leaves(rest, Ln.Loaded.buffer(r), at, s, shared), q => Ln.Loaded.then(r, q), leaves(rest, Ln.Loaded.buffer(r), at, s, shared),
          +q => g => then(b, r, q, quiet.trans(b, Ln.Loaded.buffer(r), Ln.Loaded.buffer(q), h, g))))

# A write of numbers
# ------------------

def Bits.words(k: Ln.Bits) -> Nat:
  match k:
    case Ln.Bits.w64{}:
      2n
    case _:
      1n

def Stores(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer, -w: U32, d: Mm.Buffer) -> Type:
  {U32.is_lt(w, Mm.Buffer.size(b)) == True{} : Bool} & Kp.Stay(live, lo, hi, b, d)

def stores.stay(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer, -w: U32, -d: Mm.Buffer, h: Stores(live, lo, hi, b, w, d)) -> Kp.Stay(live, lo, hi, b, d):
  (_, g) = h
  g

def stored(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +w: U32, +x: Word(32n), +c: Mm.Cell, +hs: Kp.Open(live, lo, hi, U32.to_nat(w), 1n)) -> Kp.Stay(live, lo, hi, b, Mm.Buffer.with_word(Mm.Buffer.with_cell(b, w, c), w, x)):
  Kp.stay.trans(live, lo, hi, b, Mm.Buffer.with_cell(b, w, c), Mm.Buffer.with_word(Mm.Buffer.with_cell(b, w, c), w, x),
    Kp.quiet.stay(live, lo, hi, b, Mm.Buffer.with_cell(b, w, c), Al.settle.cell(b, w, c)), Kp.put(live, lo, hi, Mm.Buffer.with_cell(b, w, c), w, x, hs))

def store(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +w: U32, +x: Word(32n), +s: Mm.Self, +shared: Bool, +hs: Kp.Open(live, lo, hi, U32.to_nat(w), 1n)) ->
  Kp.Each(Mm.Buffer, Stores(live, lo, hi, b, w), Mm.Buffer.store(b, w, x, s, shared)):
  Kp.each.pick(Mm.Buffer, Stores(live, lo, hi, b, w), U32.is_lt(w, Mm.Buffer.size(b)),
    Maybe.bind(&2, Mm.Cell, Mm.Buffer, Mm.Cell.write(Mm.Buffer.cell(b, w), s, shared), c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(b, w, c), w, x)}),
    +lt => Kp.each.bind(Mm.Cell, Mm.Buffer, _ => Unit, Stores(live, lo, hi, b, w), Mm.Cell.write(Mm.Buffer.cell(b, w), s, shared), c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(b, w, c), w, x)},
      Kp.each.any(Mm.Cell, Mm.Cell.write(Mm.Buffer.cell(b, w), s, shared)), +c => _ => (lt, stored(live, lo, hi, b, w, x, c, hs))))

def store.one(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +w: U32, +x: Word(32n), +s: Mm.Self, +shared: Bool, +hs: Kp.Open(live, lo, hi, U32.to_nat(w), 1n)) ->
  Kp.Each(Mm.Buffer, d => Kp.Stay(live, lo, hi, b, d), Mm.Buffer.store(b, w, x, s, shared)):
  Kp.each.imp(Mm.Buffer, Stores(live, lo, hi, b, w), d => Kp.Stay(live, lo, hi, b, d), Mm.Buffer.store(b, w, x, s, shared), store(live, lo, hi, b, w, x, s, shared, hs),
    +d => h => stores.stay(live, lo, hi, b, w, d, h))

def store.two(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +d: Mm.Buffer, +w: U32, +y: Word(32n), +s: Mm.Self, +shared: Bool, +hs: Kp.Open(live, lo, hi, U32.to_nat(w), 2n), h: Stores(live, lo, hi, b, w, d)) ->
  Kp.Each(Mm.Buffer, z => Kp.Stay(live, lo, hi, b, z), Mm.Buffer.store(d, U32.inc(w), y, s, shared)):
  (+lt, g) = h
  Kp.each.imp(Mm.Buffer, z => Kp.Stay(live, lo, hi, d, z), z => Kp.Stay(live, lo, hi, b, z), Mm.Buffer.store(d, U32.inc(w), y, s, shared),
    store.one(live, lo, hi, d, U32.inc(w), y, s, shared,
      (%Equal.sym(Nat, U32.to_nat(U32.inc(w)), 1n+U32.to_nat(w), Na.inc.to(w, Mm.Buffer.size(b), lt)) : Kp.Open(live, lo, hi, _, 1n); Kp.open.rest(live, lo, hi, U32.to_nat(w), 1n, hs))),
    +z => k => Kp.stay.trans(live, lo, hi, b, d, z, g, k))

def Put(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer, d: Mm.Buffer) -> Type:
  Kp.Stay(live, lo, hi, b, d)

def put_leaf(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, v: Sx.Val, k: Ln.Bits, +at: U32, +s: Mm.Self, +shared: Bool, +hs: Kp.Open(live, lo, hi, U32.to_nat(Ln.U32.div4(at)), Bits.words(k))) ->
  Kp.Each(Mm.Buffer, Put(live, lo, hi, b), Ln.Buffer.put_leaf(b, v, k, at, s, shared)):
  match v k:
    case Sx.Val.w32{+w} Ln.Bits.w32{}:
      Kp.each.pick(Mm.Buffer, Put(live, lo, hi, b), Ln.U32.fits(at, 3), Mm.Buffer.store(b, Ln.U32.div4(at), w, s, shared), _ => store.one(live, lo, hi, b, Ln.U32.div4(at), w, s, shared, hs))
    case Sx.Val.f32{+w} Ln.Bits.f32{}:
      Kp.each.pick(Mm.Buffer, Put(live, lo, hi, b), Ln.U32.fits(at, 3), Mm.Buffer.store(b, Ln.U32.div4(at), w, s, shared), _ => store.one(live, lo, hi, b, Ln.U32.div4(at), w, s, shared, hs))
    case Sx.Val.w64{+w} Ln.Bits.w64{}:
      Kp.each.pick(Mm.Buffer, Put(live, lo, hi, b), Ln.U32.fits(at, 7), Maybe.bind(&2, Mm.Buffer, Mm.Buffer, Mm.Buffer.store(b, Ln.U32.div4(at), Sd.Word.low(32n, 32n, w), s, shared),
          c => Mm.Buffer.store(c, U32.inc(Ln.U32.div4(at)), Sd.Word.high(32n, 32n, w), s, shared)),
        _ => Kp.each.bind(Mm.Buffer, Mm.Buffer, Stores(live, lo, hi, b, Ln.U32.div4(at)), Put(live, lo, hi, b), Mm.Buffer.store(b, Ln.U32.div4(at), Sd.Word.low(32n, 32n, w), s, shared),
          c => Mm.Buffer.store(c, U32.inc(Ln.U32.div4(at)), Sd.Word.high(32n, 32n, w), s, shared),
          store(live, lo, hi, b, Ln.U32.div4(at), Sd.Word.low(32n, 32n, w), s, shared, Kp.open.first(live, lo, hi, U32.to_nat(Ln.U32.div4(at)), 1n, hs)),
          +c => h => store.two(live, lo, hi, b, c, Ln.U32.div4(at), Sd.Word.high(32n, 32n, w), s, shared, hs, h)))
    case Sx.Val.undef{} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.undef{} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.undef{} Ln.Bits.f32{}:
      Unit{}
    case Sx.Val.bool{_} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.bool{_} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.bool{_} Ln.Bits.f32{}:
      Unit{}
    case Sx.Val.w32{_} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.w32{_} Ln.Bits.f32{}:
      Unit{}
    case Sx.Val.w64{_} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.w64{_} Ln.Bits.f32{}:
      Unit{}
    case Sx.Val.f32{_} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.f32{_} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.parts{_} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.parts{_} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.parts{_} Ln.Bits.f32{}:
      Unit{}
    case Sx.Val.pointer{_, _} Ln.Bits.w32{}:
      Unit{}
    case Sx.Val.pointer{_, _} Ln.Bits.w64{}:
      Unit{}
    case Sx.Val.pointer{_, _} Ln.Bits.f32{}:
      Unit{}

def shape.words(k: Sx.Shape, j: Ln.Bits, e: {Ln.Shape.bits(k) == Some{j} : Maybe<&2, Ln.Bits>}) -> {Sh.Spirv.words(k) == Bits.words(j) : Nat}:
  match k:
    case Sx.Shape.int{True{}, _}:
      Equal.cong(Ln.Bits, Nat, z => Bits.words(z), Ln.Bits.w64{}, j, K.some.inj(Ln.Bits, Ln.Bits.w64{}, j, e))
    case Sx.Shape.int{False{}, _}:
      Equal.cong(Ln.Bits, Nat, z => Bits.words(z), Ln.Bits.w32{}, j, K.some.inj(Ln.Bits, Ln.Bits.w32{}, j, e))
    case Sx.Shape.float{}:
      Equal.cong(Ln.Bits, Nat, z => Bits.words(z), Ln.Bits.f32{}, j, K.some.inj(Ln.Bits, Ln.Bits.f32{}, j, e))
    case Sx.Shape.void{}:
      K.none.some(Ln.Bits, {1n == Bits.words(j) : Nat}, j, e)
    case Sx.Shape.bool{}:
      K.none.some(Ln.Bits, {1n == Bits.words(j) : Nat}, j, e)
    case Sx.Shape.group{_, _}:
      K.none.some(Ln.Bits, {1n == Bits.words(j) : Nat}, j, e)
    case Sx.Shape.pointer{_, _}:
      K.none.some(Ln.Bits, {1n == Bits.words(j) : Nat}, j, e)
    case Sx.Shape.function{_, _}:
      K.none.some(Ln.Bits, {1n == Bits.words(j) : Nat}, j, e)

def put_leaves(ls: List<&2, Ln.Leaf>, vs: List<&2, Sx.Val>, +live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +at: U32, +s: Mm.Self, +shared: Bool, +hs: {Sh.Spirv.leaves(live, ls, at, lo, hi) == True{} : Bool}) ->
  Kp.Each(Mm.Buffer, Put(live, lo, hi, b), Ln.Buffer.put_leaves(ls, vs, b, at, s, shared)):
  match ls vs:
    case Nil{} Nil{}:
      Kp.stay.refl(live, lo, hi, b)
    case Nil{} Con{_, _}:
      Unit{}
    case Con{Ln.Leaf{_, _}, _} Nil{}:
      Unit{}
    case Con{Ln.Leaf{+n, +k}, +rest} Con{+v, +more}:
      +first = Sh.Spirv.outside(live, lo, hi, U32.to_nat(Ln.U32.div4(U32.add(at, n))), Sh.Spirv.words(k))
      +h1 = K.and.l(first, Sh.Spirv.leaves(live, rest, at, lo, hi), hs)
      +h2 = K.and.r(first, Sh.Spirv.leaves(live, rest, at, lo, hi), hs)
      Kp.each.bind(Mm.Buffer, Mm.Buffer, Put(live, lo, hi, b), Put(live, lo, hi, b),
        Maybe.bind(&2, Ln.Bits, Mm.Buffer, Ln.Shape.bits(k), j => Ln.Buffer.put_leaf(b, v, j, U32.add(at, n), s, shared)), c => Ln.Buffer.put_leaves(rest, more, c, at, s, shared),
        Kp.each.bind(Ln.Bits, Mm.Buffer, Kp.Is(Ln.Bits, Ln.Shape.bits(k)), Put(live, lo, hi, b), Ln.Shape.bits(k), j => Ln.Buffer.put_leaf(b, v, j, U32.add(at, n), s, shared), Kp.each.is(Ln.Bits, Ln.Shape.bits(k)),
          +j => e => put_leaf(live, lo, hi, b, v, j, U32.add(at, n), s, shared,
            (%shape.words(k, j, e) : Kp.Open(live, lo, hi, U32.to_nat(Ln.U32.div4(U32.add(at, n))), _); h1))),
        +c => g => Kp.each.imp(Mm.Buffer, Put(live, lo, hi, c), Put(live, lo, hi, b), Ln.Buffer.put_leaves(rest, more, c, at, s, shared), put_leaves(rest, more, live, lo, hi, c, at, s, shared, h2),
          +d => q => Kp.stay.trans(live, lo, hi, b, c, d, g, q)))

# Pointers
# --------

# the memory m after a step
def Kept(-live: H.Live, -lo: Nat, -hi: Nat, m: MB(), s: Ln.Stepped) -> Type:
  match s:
    case Ln.Stepped{_, bs}:
      Kp.Stays(live, lo, hi, m, Mm.Buffers.at(bs, 1))

def kept.trans(-live: H.Live, -lo: Nat, -hi: Nat, a: MB(), b: MB(), s: Ln.Stepped, f: Kp.Stays(live, lo, hi, a, b), g: Kept(live, lo, hi, b, s)) -> Kept(live, lo, hi, a, s):
  match s:
    case Ln.Stepped{_, +bs}:
      Kp.stays.trans(live, lo, hi, a, b, Mm.Buffers.at(bs, 1), f, g)

def Gets(-live: H.Live, -lo: Nat, -hi: Nat, m: MB(), g: Ln.Got) -> Type:
  match g:
    case Ln.Got{_, bs}:
      Kp.Stays(live, lo, hi, m, Mm.Buffers.at(bs, 1))

def got.of(+live: H.Live, +lo: Nat, +hi: Nat, +i: U32, +t: Sx.Ty, +bs: Mm.Buffers, +c: Mm.Buffer, r: Ln.Loaded, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()}, h: Loads(c, r)) ->
  Gets(live, lo, hi, Mm.Buffers.at(bs, 1), Ln.Got.of(i, t, bs, r)):
  match r:
    case Ln.Loaded{+d, _}:
      +q = {h : Kp.Quiet(c, d)}
      Kp.with(live, lo, hi, bs, i, c, d, e, _ => Kp.quiet.stay(live, lo, hi, c, d, q))

# a read through a pointer writes nothing
def pointer.load(+live: H.Live, +lo: Nat, +hi: Nat, p: Ln.Pointer, +l: Ln.Lane, +bs: Mm.Buffers, +shared: Bool) -> Kp.Each(Ln.Got, Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.load(p, l, bs, shared)):
  match p:
    case Ln.Pointer{Sx.Place.buffer{+i, +at}, +t}:
      +ls = Ln.Layout.of([Sx.Member{t, None{}}])
      Kp.each.bind(Mm.Buffer, Ln.Got, Kp.Is(Mm.Buffer, Mm.Buffers.at(bs, i)), Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Mm.Buffers.at(bs, i),
        c => Maybe.map(&2, Ln.Loaded, Ln.Got, r => Ln.Got.of(i, t, bs, r), Ln.Buffer.leaves(ls, c, at, Ln.Lane.me(l), shared)), Kp.each.is(Mm.Buffer, Mm.Buffers.at(bs, i)),
        +c => e0 => (+e = {e0 : {Mm.Buffers.at(bs, i) == Some{c} : MB()}}; Kp.each.map(Ln.Loaded, Ln.Got, Loads(c), Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Buffer.leaves(ls, c, at, Ln.Lane.me(l), shared), r => Ln.Got.of(i, t, bs, r),
          leaves(ls, c, at, Ln.Lane.me(l), shared), +r => h => got.of(live, lo, hi, i, t, bs, c, r, e, h))))
    case Ln.Pointer{Sx.Place.local{+v, +path}, _}:
      Kp.each.bind(Sx.Val, Ln.Got, _ => Unit, Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Vars.at(Ln.Lane.vars(l), v), x => Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, bs}, Vl.Val.at(path, x)),
        Kp.each.any(Sx.Val, Ln.Vars.at(Ln.Lane.vars(l), v)),
        +x => _ => Kp.each.map(Sx.Val, Ln.Got, _ => Unit, Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Vl.Val.at(path, x), y => Ln.Got{y, bs}, Kp.each.any(Sx.Val, Vl.Val.at(path, x)),
          +y => _ => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))))

# what the guard asks for a pointer to the buffer 1
def asked.leaves(+live: H.Live, +lo: Nat, +hi: Nat, +i: U32, +at: U32, +t: Sx.Ty, h: {Sh.Spirv.access(live, Some{Ln.Pointer{Sx.Place.buffer{i, at}, t}}, lo, hi, False{}) == True{} : Bool}, +e: {U32.is_eq(i, 1) == True{} : Bool}) ->
  {Sh.Spirv.leaves(live, Ln.Layout.of([Sx.Member{t, None{}}]), at, lo, hi) == True{} : Bool}:
  (%Q.eq.of(i, 1, e) : {Sh.Spirv.access(live, Some{Ln.Pointer{Sx.Place.buffer{_, at}, t}}, lo, hi, False{}) == True{} : Bool}; h)

def asked.atomic(+live: H.Live, +lo: Nat, +hi: Nat, +i: U32, +at: U32, +t: Sx.Ty, h: {Sh.Spirv.access(live, Some{Ln.Pointer{Sx.Place.buffer{i, at}, t}}, lo, hi, True{}) == True{} : Bool}, +e: {U32.is_eq(i, 1) == True{} : Bool}) ->
  Kp.Open(live, lo, hi, U32.to_nat(Ln.U32.div4(at)), 1n):
  (%Q.eq.of(i, 1, e) : {Sh.Spirv.access(live, Some{Ln.Pointer{Sx.Place.buffer{_, at}, t}}, lo, hi, True{}) == True{} : Bool}; h)

# a buffer that is not the memory may become any
def other(+live: H.Live, +lo: Nat, +hi: Nat, +bs: Mm.Buffers, +i: U32, +c: Mm.Buffer, +d: Mm.Buffer, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()}, +s: {U32.is_eq(i, 1) == False{} : Bool}) ->
  Kp.Stays(live, lo, hi, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1)):
  Kp.with(live, lo, hi, bs, i, c, d, e, y => K.ft(Kp.Stay(live, lo, hi, c, d), Equal.trans(Bool, True{}, U32.is_eq(i, 1), False{}, Equal.sym(Bool, U32.is_eq(i, 1), True{}, y), s)))

# the write to the buffer i: the guard asks only when it is the memory
def pointer.stored(s: Bool, +live: H.Live, +lo: Nat, +hi: Nat, +i: U32, +at: U32, +t: Sx.Ty, +vs: List<&2, Sx.Val>, +l: Ln.Lane, +bs: Mm.Buffers, +c: Mm.Buffer, +shared: Bool, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()},
  +h: {Sh.Spirv.access(live, Some{Ln.Pointer{Sx.Place.buffer{i, at}, t}}, lo, hi, False{}) == True{} : Bool}, +s1: {U32.is_eq(i, 1) == s : Bool}) ->
  Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Maybe.map(&2, Mm.Buffer, Ln.Stepped, d => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, i, d)}, Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{t, None{}}]), vs, c, at, Ln.Lane.me(l), shared))):
  match s:
    case True{}:
      Kp.each.map(Mm.Buffer, Ln.Stepped, Put(live, lo, hi, c), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{t, None{}}]), vs, c, at, Ln.Lane.me(l), shared), d => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, i, d)},
        put_leaves(Ln.Layout.of([Sx.Member{t, None{}}]), vs, live, lo, hi, c, at, Ln.Lane.me(l), shared, asked.leaves(live, lo, hi, i, at, t, h, s1)), +d => g => Kp.with(live, lo, hi, bs, i, c, d, e, _ => g))
    case False{}:
      Kp.each.map(Mm.Buffer, Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{t, None{}}]), vs, c, at, Ln.Lane.me(l), shared), d => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, i, d)},
        Kp.each.any(Mm.Buffer, Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{t, None{}}]), vs, c, at, Ln.Lane.me(l), shared)), +d => _ => other(live, lo, hi, bs, i, c, d, e, s1))

# LEMMA: a write through a pointer that the guard lets pass
def pointer.store(+live: H.Live, +lo: Nat, +hi: Nat, p: Ln.Pointer, +x: Sx.Val, +l: Ln.Lane, +bs: Mm.Buffers, +shared: Bool, +h: {Sh.Spirv.access(live, Some{p}, lo, hi, False{}) == True{} : Bool}) ->
  Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.store(p, x, l, bs, shared)):
  match p:
    case Ln.Pointer{Sx.Place.buffer{+i, +at}, +t}:
      +ls = Ln.Layout.of([Sx.Member{t, None{}}])
      +vs = Vl.Val.leaves([x], Nil{})
      Kp.each.bind(Mm.Buffer, Ln.Stepped, Kp.Is(Mm.Buffer, Mm.Buffers.at(bs, i)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Mm.Buffers.at(bs, i),
        c => Maybe.map(&2, Mm.Buffer, Ln.Stepped, d => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, i, d)}, Ln.Buffer.put_leaves(ls, vs, c, at, Ln.Lane.me(l), shared)), Kp.each.is(Mm.Buffer, Mm.Buffers.at(bs, i)),
        +c => e0 => (+e = {e0 : {Mm.Buffers.at(bs, i) == Some{c} : MB()}}; pointer.stored(U32.is_eq(i, 1), live, lo, hi, i, at, t, vs, l, bs, c, shared, e, h, {==})))
    case Ln.Pointer{Sx.Place.local{+v, +path}, _}:
      Kp.each.bind(Sx.Val, Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Vars.at(Ln.Lane.vars(l), v),
        y => Maybe.map(&2, Sx.Val, Ln.Stepped, z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), v, z))}, bs}, Vl.Val.put(path, x, y)), Kp.each.any(Sx.Val, Ln.Vars.at(Ln.Lane.vars(l), v)),
        +y => _ => Kp.each.map(Sx.Val, Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Vl.Val.put(path, x, y), z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), v, z))}, bs},
          Kp.each.any(Sx.Val, Vl.Val.put(path, x, y)), +z => _ => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))))

def got.store(+live: H.Live, +lo: Nat, +hi: Nat, +m: MB(), g: Ln.Got, +p: Ln.Pointer, +l: Ln.Lane, +shared: Bool, +h: {Sh.Spirv.access(live, Some{p}, lo, hi, False{}) == True{} : Bool}, k: Gets(live, lo, hi, m, g)) ->
  Kp.Each(Ln.Stepped, Kept(live, lo, hi, m), Ln.Got.store(g, p, l, shared)):
  match g:
    case Ln.Got{+v, +bs}:
      Kp.each.imp(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Kept(live, lo, hi, m), Ln.Pointer.store(p, v, l, bs, shared), pointer.store(live, lo, hi, p, v, l, bs, shared, h),
        +z => q => kept.trans(live, lo, hi, m, Mm.Buffers.at(bs, 1), z, k, q))

def got.load(+live: H.Live, +lo: Nat, +hi: Nat, +m: MB(), g: Ln.Got, +l: Ln.Lane, +r: U32, k: Gets(live, lo, hi, m, g)) -> Kept(live, lo, hi, m, Ln.Got.load(g, l, r)):
  match g:
    case Ln.Got{_, _}:
      k

# Atomics
# -------

def struck(+live: H.Live, +lo: Nat, +hi: Nat, s: Ln.Struck, +r: U32, +has: Bool, +old: Word(32n), +i: U32, +w: U32, +c: Mm.Buffer, +bs: Mm.Buffers, +new: Word(32n), +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()},
  hs: {U32.is_eq(i, 1) == True{} : Bool} -> Kp.Open(live, lo, hi, U32.to_nat(w), 1n)) -> Kept(live, lo, hi, Mm.Buffers.at(bs, 1), Ln.Struck.done(s, r, has, old, i, w, c, bs, new)):
  match s:
    case Ln.Struck{_, +d}:
      Kp.with(live, lo, hi, bs, i, c, Mm.Buffer.with_word(Mm.Buffer.with_cell(c, w, d), w, new), e, y => stored(live, lo, hi, c, w, new, d, hs(y)))

def atomic.at(+live: H.Live, +lo: Nat, +hi: Nat, +l: Ln.Lane, +bs: Mm.Buffers, +c: Mm.Buffer, +r: U32, +has: Bool, +o: Sx.Opc, +strict: Bool, +xs: List<&2, Sx.Val>, +i: U32, +w: U32, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()},
  hs: {U32.is_eq(i, 1) == True{} : Bool} -> Kp.Open(live, lo, hi, U32.to_nat(w), 1n)) -> Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.atomic.at(l, bs, c, r, has, o, strict, xs, i, w)):
  Kp.each.pick(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), U32.is_lt(w, Mm.Buffer.size(c)),
    Maybe.bind(&2, Ln.Struck, Ln.Stepped, Ln.Lane.strike(l, strict, Mm.Buffer.cell(c, w), i, w),
      s => Maybe.map(&2, Word(32n), Ln.Stepped, x => Ln.Struck.done(s, r, has, Mm.Buffer.word(c, w), i, w, c, bs, x), Ln.Atomic.next(o, xs, Mm.Buffer.word(c, w)))),
    _ => Kp.each.bind(Ln.Struck, Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.strike(l, strict, Mm.Buffer.cell(c, w), i, w),
      s => Maybe.map(&2, Word(32n), Ln.Stepped, x => Ln.Struck.done(s, r, has, Mm.Buffer.word(c, w), i, w, c, bs, x), Ln.Atomic.next(o, xs, Mm.Buffer.word(c, w))),
      Kp.each.any(Ln.Struck, Ln.Lane.strike(l, strict, Mm.Buffer.cell(c, w), i, w)),
      +s => _ => Kp.each.map(Word(32n), Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Atomic.next(o, xs, Mm.Buffer.word(c, w)), x => Ln.Struck.done(s, r, has, Mm.Buffer.word(c, w), i, w, c, bs, x),
        Kp.each.any(Word(32n), Ln.Atomic.next(o, xs, Mm.Buffer.word(c, w))), +x => _ => struck(live, lo, hi, s, r, has, Mm.Buffer.word(c, w), i, w, c, bs, x, e, hs))))

# LEMMA: an atomic that the guard lets pass
def atomic(+live: H.Live, +lo: Nat, +hi: Nat, p: Ln.Pointer, +l: Ln.Lane, +bs: Mm.Buffers, +r: U32, +has: Bool, +o: Sx.Opc, +strict: Bool, +xs: List<&2, Sx.Val>, +h: {Sh.Spirv.access(live, Some{p}, lo, hi, True{}) == True{} : Bool}) ->
  Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.atomic(p, l, bs, r, has, o, strict, xs)):
  match p:
    case Ln.Pointer{Sx.Place.local{_, _}, _}:
      Unit{}
    case Ln.Pointer{Sx.Place.buffer{+i, +at}, +t}:
      Kp.each.pick(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Bool.and(Ln.Ty.is_w32(t), Ln.U32.fits(at, 3)),
        Maybe.bind(&2, Mm.Buffer, Ln.Stepped, Mm.Buffers.at(bs, i), c => Ln.Lane.atomic.at(l, bs, c, r, has, o, strict, xs, i, Ln.U32.div4(at))),
        _ => Kp.each.bind(Mm.Buffer, Ln.Stepped, Kp.Is(Mm.Buffer, Mm.Buffers.at(bs, i)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Mm.Buffers.at(bs, i), c => Ln.Lane.atomic.at(l, bs, c, r, has, o, strict, xs, i, Ln.U32.div4(at)),
          Kp.each.is(Mm.Buffer, Mm.Buffers.at(bs, i)), +c => e => atomic.at(live, lo, hi, l, bs, c, r, has, o, strict, xs, i, Ln.U32.div4(at), e, y => asked.atomic(live, lo, hi, i, at, t, h, y))))

# A step
# ------

# a step that gives the buffers back as they are
def on(+live: H.Live, +lo: Nat, +hi: Nat, +m: Maybe<&2, Ln.Lane>, +bs: Mm.Buffers) -> Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Stepped.on(m, bs)):
  Kp.each.map(Ln.Lane, Ln.Stepped, _ => Unit, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), m, x => Ln.Stepped{Some{x}, bs}, Kp.each.any(Ln.Lane, m), +x => _ => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1)))

# what the guard asks of a pointer that is there
def asked.of(+live: H.Live, +lo: Nat, +hi: Nat, +b: Bool, +m: Maybe<&2, Ln.Pointer>, +q: Ln.Pointer, h: {Sh.Spirv.access(live, m, lo, hi, b) == True{} : Bool}, e: Kp.Is(Ln.Pointer, m, q)) -> {Sh.Spirv.access(live, Some{q}, lo, hi, b) == True{} : Bool}:
  %e : {Sh.Spirv.access(live, _, lo, hi, b) == True{} : Bool}
  h

def over(-A: Data, -Q: Ln.Stepped -> Type, +m: Maybe<&2, A>, -f: A -> Maybe<&2, Ln.Stepped>, g: @+x: A -> Kp.Each(Ln.Stepped, Q, f(x))) -> Kp.Each(Ln.Stepped, Q, Maybe.bind(&2, A, Ln.Stepped, m, f)):
  Kp.each.bind(A, Ln.Stepped, _ => Unit, Q, m, f, Kp.each.any(A, m), +x => _ => g(x))

def mapped(-A: Data, -Q: Ln.Stepped -> Type, +m: Maybe<&2, A>, -f: A -> Ln.Stepped, g: @+x: A -> Q(f(x))) -> Kp.Each(Ln.Stepped, Q, Maybe.map(&2, A, Ln.Stepped, f, m)):
  Kp.each.map(A, Ln.Stepped, _ => Unit, Q, m, f, Kp.each.any(A, m), +x => _ => g(x))

# what the guard asks before the instruction i
def Asked(-live: H.Live, -lo: Nat, -hi: Nat, i: Sx.Ins, -l: Ln.Lane, -c: Ln.Code) -> Data:
  match i:
    case Sx.Ins.store{p, _, _}:
      {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, False{}) == True{} : Bool}
    case Sx.Ins.copy{p, _, _}:
      {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, False{}) == True{} : Bool}
    case Sx.Ins.atomic{_, _, _, p, _, _}:
      {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, True{}) == True{} : Bool}
    case _:
      {True{} == True{} : Bool}

# LEMMA: each instruction
def run(+live: H.Live, +lo: Nat, +hi: Nat, i: Sx.Ins, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Asked(live, lo, hi, i, l, c)) -> Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.run(i, l, c, bs)):
  match i:
    case Sx.Ins.pure{+r, +t, +o, +xs, +ns}:
      over(List<&2, Sx.Val>, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.values(xs, l, c), vs => Maybe.map(&2, Sx.Val, Ln.Stepped, v => Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}, Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c))),
        +vs => mapped(Sx.Val, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c)), v => Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}, +v => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))))
    case Sx.Ins.load{+r, _, +p, +s}:
      over(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p), q => Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Ln.Pointer.load(q, l, bs, s)),
        +q => Kp.each.map(Ln.Got, Ln.Stepped, Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.load(q, l, bs, s), g => Ln.Got.load(g, l, r), pointer.load(live, lo, hi, q, l, bs, s),
          +g => k => got.load(live, lo, hi, Mm.Buffers.at(bs, 1), g, l, r, k)))
    case Sx.Ins.store{+p, +x, +s}:
      +h1 = {h : {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, False{}) == True{} : Bool}}
      Kp.each.bind(Ln.Pointer, Ln.Stepped, Kp.Is(Ln.Pointer, Ln.Lane.pointer(l, c, p)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p), q => Maybe.bind(&2, Sx.Val, Ln.Stepped, Ln.Lane.val(l, c, x), v => Ln.Pointer.store(q, v, l, bs, s)),
        Kp.each.is(Ln.Pointer, Ln.Lane.pointer(l, c, p)),
        +q => e0 => (+e = {e0 : {Ln.Lane.pointer(l, c, p) == Some{q} : Maybe<&2, Ln.Pointer>}}; over(Sx.Val, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.val(l, c, x), v => Ln.Pointer.store(q, v, l, bs, s),
          +v => pointer.store(live, lo, hi, q, v, l, bs, s, asked.of(live, lo, hi, False{}, Ln.Lane.pointer(l, c, p), q, h1, e)))))
    case Sx.Ins.copy{+p, +y, +s}:
      +h1 = {h : {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, False{}) == True{} : Bool}}
      Kp.each.bind(Ln.Pointer, Ln.Stepped, Kp.Is(Ln.Pointer, Ln.Lane.pointer(l, c, p)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p),
        to => Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Ln.Lane.pointer(l, c, y), from => Maybe.bind(&2, Ln.Got, Ln.Stepped, Ln.Pointer.load(from, l, bs, s), g => Ln.Got.store(g, to, l, s))),
        Kp.each.is(Ln.Pointer, Ln.Lane.pointer(l, c, p)),
        +q => e0 => (+e = {e0 : {Ln.Lane.pointer(l, c, p) == Some{q} : Maybe<&2, Ln.Pointer>}}; over(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, y), from => Maybe.bind(&2, Ln.Got, Ln.Stepped, Ln.Pointer.load(from, l, bs, s), g => Ln.Got.store(g, q, l, s)),
          +z => Kp.each.bind(Ln.Got, Ln.Stepped, Gets(live, lo, hi, Mm.Buffers.at(bs, 1)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.load(z, l, bs, s), g => Ln.Got.store(g, q, l, s), pointer.load(live, lo, hi, z, l, bs, s),
            +g => k => got.store(live, lo, hi, Mm.Buffers.at(bs, 1), g, q, l, s, asked.of(live, lo, hi, False{}, Ln.Lane.pointer(l, c, p), q, h1, e), k)))))
    case Sx.Ins.chain{+r, _, +p, +path}:
      over(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p), q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values(path, l, c), vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs}, Ln.Pointer.chain(vs, q))),
        +q => over(List<&2, Sx.Val>, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.values(path, l, c), vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs}, Ln.Pointer.chain(vs, q)),
          +vs => mapped(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.chain(vs, q), x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs}, +x => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1)))))
    case Sx.Ins.atomic{+r, +t, +o, +p, +s, +xs}:
      +h1 = {h : {Sh.Spirv.access(live, Ln.Lane.pointer(l, c, p), lo, hi, True{}) == True{} : Bool}}
      Kp.each.bind(Ln.Pointer, Ln.Stepped, Kp.Is(Ln.Pointer, Ln.Lane.pointer(l, c, p)), Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p),
        q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values(xs, l, c), vs => Ln.Lane.atomic(q, l, bs, r, Maybe.is_some(&2, Sx.Ty, t), o, s, vs)), Kp.each.is(Ln.Pointer, Ln.Lane.pointer(l, c, p)),
        +q => e0 => (+e = {e0 : {Ln.Lane.pointer(l, c, p) == Some{q} : Maybe<&2, Ln.Pointer>}}; over(List<&2, Sx.Val>, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.values(xs, l, c), vs => Ln.Lane.atomic(q, l, bs, r, Maybe.is_some(&2, Sx.Ty, t), o, s, vs),
          +vs => atomic(live, lo, hi, q, l, bs, r, Maybe.is_some(&2, Sx.Ty, t), o, s, vs, asked.of(live, lo, hi, True{}, Ln.Lane.pointer(l, c, p), q, h1, e)))))
    case Sx.Ins.length{+r, _, +p, +m}:
      over(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.pointer(l, c, p), q => Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Ln.Pointer.part(q, m), x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs))),
        +q => over(Ln.Pointer, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.part(q, m), x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs)),
          +x => mapped(U32, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Pointer.length(x, bs), n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, +n => Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1)))))
    case Sx.Ins.call{+r, _, +f, +xs}:
      over(Sx.Fun, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Code.fun(c, f), g => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values(xs, l, c), vs => Ln.Stepped.on(Ln.Lane.call(g, vs, l, r), bs)),
        +g => over(List<&2, Sx.Val>, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.values(xs, l, c), vs => Ln.Stepped.on(Ln.Lane.call(g, vs, l, r), bs), +vs => on(live, lo, hi, Ln.Lane.call(g, vs, l, r), bs)))
    case Sx.Ins.variable{+r, +t, None{}}:
      on(live, lo, hi, Ln.Lane.declare(l, r, t, Ln.Ty.blank(t)), bs)
    case Sx.Ins.variable{+r, +t, Some{+y}}:
      over(Sx.Val, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.val(l, c, y), v => Ln.Stepped.on(Ln.Lane.declare(l, r, t, v), bs), +v => on(live, lo, hi, Ln.Lane.declare(l, r, t, v), bs))

def leave(+live: H.Live, +lo: Nat, +hi: Nat, l: Ln.Lane, +v: Maybe<&2, Sx.Val>, +bs: Mm.Buffers) -> Kept(live, lo, hi, Mm.Buffers.at(bs, 1), Ln.Lane.leave(l, v, bs)):
  match l:
    case Ln.Lane{_, _, _, Nil{}, _, _, _, _, _}:
      Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))
    case Ln.Lane{_, _, _, Con{Ln.Frame{_, _, _, _, _}, _}, _, _, _, _, _}:
      Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))

# LEMMA: each end of a block
def finish(+live: H.Live, +lo: Nat, +hi: Nat, e: Sx.Term, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers) -> Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.finish(e, l, c, bs)):
  match e:
    case Sx.Term.branch{+b}:
      on(live, lo, hi, Ln.Lane.goto(l, c, b), bs)
    case Sx.Term.cond{+x, +a, +b}:
      over(Bool, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Maybe.bind(&2, Sx.Val, Bool, Ln.Lane.val(l, c, x), v => Ln.Val.bool(v)), y => Ln.Stepped.on(Ln.Lane.goto(l, c, Bool.pick(U32, y, a, b)), bs),
        +y => on(live, lo, hi, Ln.Lane.goto(l, c, Bool.pick(U32, y, a, b)), bs))
    case Sx.Term.switch{+x, +d, +cs}:
      over(U32, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Maybe.bind(&2, Sx.Val, U32, Ln.Lane.val(l, c, x), v => Ln.Val.choose(v, cs, d)), b => Ln.Stepped.on(Ln.Lane.goto(l, c, b), bs), +b => on(live, lo, hi, Ln.Lane.goto(l, c, b), bs))
    case Sx.Term.leave{}:
      leave(live, lo, hi, l, None{}, bs)
    case Sx.Term.return_value{+x}:
      mapped(Sx.Val, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.val(l, c, x), v => Ln.Lane.leave(l, Some{v}, bs), +v => leave(live, lo, hi, l, Some{v}, bs))
    case Sx.Term.unreachable{}:
      Unit{}

# LEMMA: a step of a lane that the guard lets pass keeps the protected words and the size of the memory
def asked.ins(+live: H.Live, +lo: Nat, +hi: Nat, i: Sx.Ins, +me: Mm.Self, +vs: Tr.Tree<Sx.Val>, +xs: Ln.Vars, +fs: List<&2, Ln.Frame>, +b: U32, +rest: List<&2, Sx.Ins>, +e: Sx.Term, +x: Maybe<&2, Ln.Word64>, +n: Nat, +c: Ln.Code,
  h: {Sh.Spirv.lane(live, Some{Ln.Lane{me, vs, xs, fs, b, Con{i, rest}, e, x, 1n+n}}, c, lo, hi) == True{} : Bool}) -> Asked(live, lo, hi, i, Ln.Lane{me, vs, xs, fs, b, rest, e, x, n}, c):
  match i:
    case Sx.Ins.store{_, _, _}:
      h
    case Sx.Ins.copy{_, _, _}:
      h
    case Sx.Ins.atomic{_, _, _, _, _, _}:
      h
    case Sx.Ins.pure{_, _, _, _, _}:
      {==}
    case Sx.Ins.load{_, _, _, _}:
      {==}
    case Sx.Ins.chain{_, _, _, _}:
      {==}
    case Sx.Ins.length{_, _, _, _}:
      {==}
    case Sx.Ins.call{_, _, _, _}:
      {==}
    case Sx.Ins.variable{_, _, _}:
      {==}

def step(+live: H.Live, +lo: Nat, +hi: Nat, l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: {Sh.Spirv.lane(live, Some{l}, c, lo, hi) == True{} : Bool}) -> Kp.Each(Ln.Stepped, Kept(live, lo, hi, Mm.Buffers.at(bs, 1)), Ln.Lane.step(l, c, bs)):
  match l:
    case Ln.Lane{_, _, _, _, _, Nil{}, _, _, 0n}:
      Unit{}
    case Ln.Lane{_, _, _, _, _, Con{_, _}, _, _, 0n}:
      Unit{}
    case Ln.Lane{+me, +vs, +xs, +fs, +b, Nil{}, +e, +x, 1n++n}:
      finish(live, lo, hi, e, Ln.Lane{me, vs, xs, fs, b, Nil{}, e, x, n}, c, bs)
    case Ln.Lane{+me, +vs, +xs, +fs, +b, Con{+i, +rest}, +e, +x, 1n++n}:
      run(live, lo, hi, i, Ln.Lane{me, vs, xs, fs, b, rest, e, x, n}, c, bs, asked.ins(live, lo, hi, i, me, vs, xs, fs, b, rest, e, x, n, c, h))

# The lane that the order chooses
# -------------------------------

def Lanes() -> Data:
  List<&2, Ln.Lane>

# the memory m after some steps of a dispatch
def On(-live: H.Live, -lo: Nat, -hi: Nat, m: MB(), r: Ds.Run) -> Type:
  match r:
    case Ds.Run.unsupported{}:
      Unit
    case Ds.Run.on{_, bs}:
      Kp.Stays(live, lo, hi, m, Mm.Buffers.at(bs, 1))

def after(+live: H.Live, +lo: Nat, +hi: Nat, +m: MB(), s: Maybe<&2, Ln.Stepped>, -before: Lanes(), -rest: Lanes(), h: Kp.Each(Ln.Stepped, Kept(live, lo, hi, m), s)) -> On(live, lo, hi, m, Ds.Run.after(s, before, rest)):
  match s:
    case None{}:
      Unit{}
    case Some{Ln.Stepped{None{}, _}}:
      h
    case Some{Ln.Stepped{Some{_}, _}}:
      h

def lane(+live: H.Live, +lo: Nat, +hi: Nat, ls: Lanes(), -before: Lanes(), +c: Ln.Code, +bs: Mm.Buffers, h: {Sh.Spirv.lane(live, List.head(&2, Ln.Lane, ls), c, lo, hi) == True{} : Bool}) ->
  On(live, lo, hi, Mm.Buffers.at(bs, 1), Ds.Run.lane(ls, before, c, bs)):
  match ls:
    case Nil{}:
      Kp.stays.refl(live, lo, hi, Mm.Buffers.at(bs, 1))
    case Con{+l, +rest}:
      after(live, lo, hi, Mm.Buffers.at(bs, 1), Ln.Lane.step(l, c, bs), before, rest, step(live, lo, hi, l, c, bs, h))

def get.head(xs: Lanes(), n: Nat) -> {List.get(&2, Ln.Lane, xs, n) == List.head(&2, Ln.Lane, List.drop(&2, Ln.Lane, xs, n)) : Maybe<&2, Ln.Lane>}:
  match xs n:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+p:
      get.head(rest, p)

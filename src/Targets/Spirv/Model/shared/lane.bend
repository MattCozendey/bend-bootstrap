import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ./shared/syntax.bend as Sx
import ./shared/tree.bend as Tr
import ./memory.bend as Mm
import ./value.bend as Vl

# Lanes
# =====
#
# One step of a lane: an instruction, or the end of a block with the phis of the next one. None: the specs leave undefined what
# it does, or the model does not cover it.

# a module as its lanes use it: the values of its constants and the pointers to its variables, its functions and its blocks by id
type Code is Data:
  Code{exact: Bool, base: Tr.Tree<Sx.Val>, funs: Tr.Tree<Sx.Fun>, blocks: Tr.Tree<Sx.Block>}

# a caller: its values, where it goes on, and the id of the result of the call
type Frame is Data:
  Frame{vals: Tr.Tree<Sx.Val>, label: U32, code: List<&2, Sx.Ins>, end: Sx.Term, r: U32}

# what a lane has in its own variables, and the number of the next one
type Vars is Data:
  Vars{t: Tr.Tree<Sx.Val>, next: U32}

# label: the block that it runs, code: what is left of it, before end. relaxed: the word that it uses with atomics that order
# nothing: with two such words, steps one at a time do not describe what the specs allow
type Lane is Data:
  Lane{me: Mm.Self, vals: Tr.Tree<Sx.Val>, vars: Vars, frames: List<&2, Frame>, label: U32, code: List<&2, Sx.Ins>, end: Sx.Term,
    relaxed: Maybe<&2, Word64>, left: Nat}

type Word64 is Data:
  Word64{binding: U32, at: U32}

# after a step: the lane, if it has not ended, and the buffers
type Stepped is Data:
  Stepped{l: Maybe<&2, Lane>, bs: Mm.Buffers}

# Layout
# ------

# a number with parts in memory: at which byte, and what
type Leaf is Data:
  Leaf{at: U32, k: Sx.Shape}

def U32.or0(o: Maybe<&2, U32>) -> U32:
  match o:
    case Some{x}: x
    case None{}: 0

def Leaves.at.go(ls: List<&2, Leaf>, +at: U32, acc: List<&2, Leaf>) -> List<&2, Leaf>:
  match ls:
    case Nil{}: acc
    case Con{Leaf{n, k}, rest}:
      Con{Leaf{U32.add(at, n), k}, Leaves.at.go(rest, at, acc)}

def Leaves.at(ls: List<&2, Leaf>, +at: U32) -> List<&2, Leaf>:
  Leaves.at.go(ls, at, Nil{})

# n copies, each stride bytes after the one before
def Leaves.times.go(n: Nat, +ls: List<&2, Leaf>, +at: U32, +stride: U32, acc: List<&2, Leaf>) -> List<&2, Leaf>:
  match n:
    case 0n: acc
    case 1n+p:
      Leaves.at.go(ls, at, Leaves.times.go(p, ls, U32.add(at, stride), stride, acc))

def Leaves.times(n: Nat, +ls: List<&2, Leaf>, +at: U32, +stride: U32) -> List<&2, Leaf>:
  Leaves.times.go(n, ls, at, stride, Nil{})

# the bytes of a part of a vector
def Shape.bytes(k: Sx.Shape) -> U32:
  match k:
    case Sx.Shape.int{True{}, _}:
      8
    case _:
      4

def Member.shape(ms: List<&2, Sx.Member>) -> Sx.Shape:
  match ms:
    case Con{Sx.Member{Sx.Ty{_, k}, _}, _}:
      k
    case Nil{}:
      Sx.Shape.void{}

# the numbers of the members, in order, from the byte 0 of what has them
def Layout.of.go(ms: List<&2, Sx.Member>, acc: List<&2, Leaf>) -> List<&2, Leaf>:
  match ms:
    case Nil{}:
      acc
    case Con{Sx.Member{Sx.Ty{_, k}, o}, rest}:
      match k:
        case Sx.Shape.group{g, +of}:
          match g:
            case Sx.Group.vector{n}:
              Leaves.times.go(U32.to_nat(n), Layout.of.go(of, Nil{}), U32.or0(o), Shape.bytes(Member.shape(of)), Layout.of.go(rest, acc))
            case Sx.Group.array{n, s}:
              Leaves.times.go(U32.to_nat(n), Layout.of.go(of, Nil{}), U32.or0(o), U32.or0(s), Layout.of.go(rest, acc))
            case Sx.Group.runtime{_}:
              Con{Leaf{0, Sx.Shape.void{}}, Layout.of.go(rest, acc)}
            case Sx.Group.struct{}:
              Leaves.at.go(Layout.of.go(of, Nil{}), U32.or0(o), Layout.of.go(rest, acc))
        case k:
          Con{Leaf{U32.or0(o), k}, Layout.of.go(rest, acc)}

def Layout.of(ms: List<&2, Sx.Member>) -> List<&2, Leaf>:
  Layout.of.go(ms, Nil{})

def U32.div4(n: U32) -> U32:
  match n:
    case U32{w}:
      U32{Sd.Word.shr_by(32n, 2n, w)}

def U32.fits(n: U32, m: U32) -> Bool:
  U32.is_eq(U32.and(n, m), 0)

# Buffers
# -------

type Loaded is Data:
  Loaded{b: Mm.Buffer, vs: List<&2, Sx.Val>}

def Loaded.con(v: Sx.Val, r: Loaded) -> Loaded:
  match r:
    case Loaded{b, vs}:
      Loaded{b, Con{v, vs}}

# the shape of the bits: whether they are 64, and whether they are a float; None: it has no bits that memory can hold
type Bits is Data:
  Bits.w32{}
  Bits.w64{}
  Bits.f32{}

def Shape.bits(k: Sx.Shape) -> Maybe<&2, Bits>:
  match k:
    case Sx.Shape.int{False{}, _}:
      Some{Bits.w32{}}
    case Sx.Shape.int{True{}, _}:
      Some{Bits.w64{}}
    case Sx.Shape.float{}:
      Some{Bits.f32{}}
    case _:
      None{}

def Loaded.w64(lo: Word(32n), r: Mm.Read) -> Loaded:
  match r:
    case Mm.Read{b, hi}:
      Loaded{b, [Sx.Val.w64{Sd.Word.cat(32n, 32n, lo, hi)}]}

def Loaded.of(k: Bits, r: Mm.Read, +at: U32, +s: Mm.Self, +shared: Bool) -> Maybe<&2, Loaded>:
  match k r:
    case Bits.w32{} Mm.Read{b, x}:
      Some{Loaded{b, [Sx.Val.w32{x}]}}
    case Bits.f32{} Mm.Read{b, x}:
      Some{Loaded{b, [Sx.Val.f32{x}]}}
    case Bits.w64{} Mm.Read{b, x}:
      Maybe.map(&2, Mm.Read, Loaded, h => Loaded.w64(x, h), Mm.Buffer.load(b, U32.inc(U32.div4(at)), s, shared))

def Bits.align(k: Bits) -> U32:
  match k:
    case Bits.w64{}:
      7
    case _:
      3

# the number at the byte at
def Buffer.leaf(b: Mm.Buffer, +k: Bits, +at: U32, +s: Mm.Self, +shared: Bool) -> Maybe<&2, Loaded>:
  Bool.pick(Maybe<&2, Loaded>, U32.fits(at, Bits.align(k)),
    Maybe.bind(&2, Mm.Read, Loaded, Mm.Buffer.load(b, U32.div4(at), s, shared), r => Loaded.of(k, r, at, s, shared)), None{})

def Loaded.then(a: Loaded, b: Loaded) -> Loaded:
  match a b:
    case Loaded{_, xs} Loaded{b, ys}:
      Loaded{b, List.append(&2, Sx.Val, xs, ys)}

def Loaded.buffer(a: Loaded) -> Mm.Buffer:
  match a:
    case Loaded{b, _}:
      b

# the numbers of the layout, from the byte at on
def Buffer.leaves(ls: List<&2, Leaf>, b: Mm.Buffer, +at: U32, +s: Mm.Self, +shared: Bool) -> Maybe<&2, Loaded>:
  match ls:
    case Nil{}:
      Some{Loaded{b, Nil{}}}
    case Con{Leaf{n, k}, rest}:
      Maybe.bind(&2, Loaded, Loaded, Maybe.bind(&2, Bits, Loaded, Shape.bits(k), j => Buffer.leaf(b, j, U32.add(at, n), s, shared)),
        +r => Maybe.map(&2, Loaded, Loaded, q => Loaded.then(r, q), Buffer.leaves(rest, Loaded.buffer(r), at, s, shared)))

# the buffer with a number at the byte at
def Buffer.put_leaf(b: Mm.Buffer, v: Sx.Val, k: Bits, +at: U32, +s: Mm.Self, +shared: Bool) -> Maybe<&2, Mm.Buffer>:
  match v k:
    case Sx.Val.w32{w} Bits.w32{}:
      Bool.pick(Maybe<&2, Mm.Buffer>, U32.fits(at, 3), Mm.Buffer.store(b, U32.div4(at), w, s, shared), None{})
    case Sx.Val.f32{w} Bits.f32{}:
      Bool.pick(Maybe<&2, Mm.Buffer>, U32.fits(at, 3), Mm.Buffer.store(b, U32.div4(at), w, s, shared), None{})
    case Sx.Val.w64{+w} Bits.w64{}:
      Bool.pick(Maybe<&2, Mm.Buffer>, U32.fits(at, 7), Maybe.bind(&2, Mm.Buffer, Mm.Buffer,
        Mm.Buffer.store(b, U32.div4(at), Sd.Word.low(32n, 32n, w), s, shared),
        c => Mm.Buffer.store(c, U32.inc(U32.div4(at)), Sd.Word.high(32n, 32n, w), s, shared)), None{})
    case _ _:
      None{}

def Buffer.put_leaves(ls: List<&2, Leaf>, vs: List<&2, Sx.Val>, b: Mm.Buffer, +at: U32, +s: Mm.Self, +shared: Bool) -> Maybe<&2, Mm.Buffer>:
  match ls vs:
    case Nil{} Nil{}:
      Some{b}
    case Con{Leaf{n, k}, rest} Con{v, more}:
      Maybe.bind(&2, Mm.Buffer, Mm.Buffer, Maybe.bind(&2, Bits, Mm.Buffer, Shape.bits(k), j => Buffer.put_leaf(b, v, j, U32.add(at, n), s, shared)),
        c => Buffer.put_leaves(rest, more, c, at, s, shared))
    case _ _:
      None{}

# Pointers
# --------

type Pointer is Data:
  Pointer{p: Sx.Place, of: Sx.Ty}

def Val.pointer(v: Sx.Val) -> Maybe<&2, Pointer>:
  match v:
    case Sx.Val.pointer{p, of}:
      Some{Pointer{p, of}}
    case _:
      None{}

def Pointer.val(p: Pointer) -> Sx.Val:
  match p:
    case Pointer{q, of}:
      Sx.Val.pointer{q, of}

# n * m + k, when it has 32 bits
def U32.spot(n: U32, m: U32, k: U32) -> Maybe<&2, U32>:
  match n m k:
    case U32{a} U32{b} U32{c}:
      +r = Word.add(64n, Word.mul(64n, Sd.Word.pad(32n, 32n, a), Sd.Word.pad(32n, 32n, b)), Sd.Word.pad(32n, 32n, c))
      Bool.pick(Maybe<&2, U32>, Sd.Word.is_zero(32n, Sd.Word.high(32n, 32n, r)), Some{U32{Sd.Word.low(32n, 32n, r)}}, None{})

# the place of the part n, which is stride bytes, times by, after it
def Place.part(p: Sx.Place, +n: U32, by: U32, stride: U32) -> Maybe<&2, Sx.Place>:
  match p:
    case Sx.Place.buffer{b, at}:
      Maybe.map(&2, U32, Sx.Place, x => Sx.Place.buffer{b, x}, U32.spot(by, stride, at))
    case Sx.Place.local{v, path}:
      Some{Sx.Place.local{v, List.append(&2, U32, path, [n])}}

def Pointer.to(p: Maybe<&2, Sx.Place>, of: Sx.Ty) -> Maybe<&2, Pointer>:
  Maybe.map(&2, Sx.Place, Pointer, q => Pointer{q, of}, p)

# the pointer to the part n of what p points at
def Pointer.part(p: Pointer, +n: U32) -> Maybe<&2, Pointer>:
  match p:
    case Pointer{q, Sx.Ty{_, k}}:
      match k:
        case Sx.Shape.group{g, ms}:
          match g ms:
            case Sx.Group.struct{} ms:
              Maybe.bind(&2, Sx.Member, Pointer, List.get(&2, Sx.Member, ms, U32.to_nat(n)), +m =>
                Pointer.to(Place.part(q, n, 1, Maybe.default(&2, U32, Sx.Member.offset(m), 0)), Sx.Member.type(m)))
            case Sx.Group.vector{c} Con{Sx.Member{+t, _}, _}:
              Bool.pick(Maybe<&2, Pointer>, U32.is_lt(n, c), Pointer.to(Place.part(q, n, n, Shape.bytes(Sx.Ty.shape(t))), t), None{})
            case Sx.Group.array{c, s} Con{Sx.Member{t, _}, _}:
              Bool.pick(Maybe<&2, Pointer>, U32.is_lt(n, c), Pointer.to(Place.part(q, n, n, Maybe.default(&2, U32, s, 0)), t), None{})
            case Sx.Group.runtime{s} Con{Sx.Member{t, _}, _}:
              Pointer.to(Place.part(q, n, n, Maybe.default(&2, U32, s, 0)), t)
            case _ _:
              None{}
        case _:
          None{}

def Pointer.chain(code: List<&2, Sx.Val>, p: Pointer) -> Maybe<&2, Pointer>:
  match code:
    case Nil{}:
      Some{p}
    case Con{Sx.Val.w32{n}, rest}:
      Maybe.bind(&2, Pointer, Pointer, Pointer.part(p, U32{n}), q => Pointer.chain(rest, q))
    case Con{Sx.Val.w64{+n}, rest}:
      Bool.pick(Maybe<&2, Pointer>, Sd.Word.is_zero(32n, Sd.Word.high(32n, 32n, n)),
        Maybe.bind(&2, Pointer, Pointer, Pointer.part(p, U32{Sd.Word.low(32n, 32n, n)}), q => Pointer.chain(rest, q)), None{})
    case _:
      None{}

# The state of a lane
# -------------------

def Lane.me(l: Lane) -> Mm.Self:
  match l:
    case Lane{me, _, _, _, _, _, _, _, _}:
      me

def Vars.at(vs: Vars, v: U32) -> Maybe<&2, Sx.Val>:
  match vs:
    case Vars{t, _}:
      Tr.Tree.get(Sx.Val, t, v)

def Vars.with(vs: Vars, v: U32, x: Sx.Val) -> Vars:
  match vs:
    case Vars{t, n}:
      Vars{Tr.Tree.set(Sx.Val, t, v, x), n}

def Code.base(c: Code) -> Tr.Tree<Sx.Val>:
  match c:
    case Code{_, b, _, _}:
      b

def Code.exact(c: Code) -> Bool:
  match c:
    case Code{x, _, _, _}:
      x

def Code.fun(c: Code, f: U32) -> Maybe<&2, Sx.Fun>:
  match c:
    case Code{_, _, fs, _}:
      Tr.Tree.get(Sx.Fun, fs, f)

def Code.block(c: Code, b: U32) -> Maybe<&2, Sx.Block>:
  match c:
    case Code{_, _, _, bs}:
      Tr.Tree.get(Sx.Block, bs, b)

def Lane.vals(l: Lane) -> Tr.Tree<Sx.Val>:
  match l:
    case Lane{_, vs, _, _, _, _, _, _, _}:
      vs

def Lane.vars(l: Lane) -> Vars:
  match l:
    case Lane{_, _, vs, _, _, _, _, _, _}:
      vs

def Lane.val(l: Lane, c: Code, +x: U32) -> Maybe<&2, Sx.Val>:
  Maybe.or(&2, Sx.Val, Tr.Tree.get(Sx.Val, Lane.vals(l), x), Tr.Tree.get(Sx.Val, Code.base(c), x))

def Lane.values(xs: List<&2, U32>, +l: Lane, +c: Code) -> Maybe<&2, List<&2, Sx.Val>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      Vl.Val.cons(Lane.val(l, c, x), Lane.values(rest, l, c))

def Lane.pointer(l: Lane, c: Code, p: U32) -> Maybe<&2, Pointer>:
  Maybe.bind(&2, Sx.Val, Pointer, Lane.val(l, c, p), v => Val.pointer(v))

def Lane.with(l: Lane, r: U32, v: Sx.Val) -> Lane:
  match l:
    case Lane{me, vs, xs, fs, b, code, e, x, n}:
      Lane{me, Tr.Tree.set(Sx.Val, vs, r, v), xs, fs, b, code, e, x, n}

def Lane.with_vars(l: Lane, xs: Vars) -> Lane:
  match l:
    case Lane{me, vs, _, fs, b, code, e, x, n}:
      Lane{me, vs, xs, fs, b, code, e, x, n}

def Lane.with_me(l: Lane, me: Mm.Self) -> Lane:
  match l:
    case Lane{_, vs, xs, fs, b, code, e, x, n}:
      Lane{me, vs, xs, fs, b, code, e, x, n}

def Stepped.on(l: Maybe<&2, Lane>, bs: Mm.Buffers) -> Maybe<&2, Stepped>:
  Maybe.map(&2, Lane, Stepped, x => Stepped{Some{x}, bs}, l)

# Reading and writing
# -------------------

# what a pointer points at, and the buffers after the read
type Got is Data:
  Got{v: Sx.Val, bs: Mm.Buffers}

def Got.of(b: U32, +t: Sx.Ty, bs: Mm.Buffers, r: Loaded) -> Got:
  match r:
    case Loaded{c, vs}:
      Got{Vl.Val.first(Vl.Filled.vals(Vl.Val.fill([Vl.Val.blank_of(t)], vs))), Mm.Buffers.with(bs, b, c)}

def Pointer.load(p: Pointer, l: Lane, +bs: Mm.Buffers, shared: Bool) -> Maybe<&2, Got>:
  match p:
    case Pointer{Sx.Place.buffer{+b, at}, +t}:
      Maybe.bind(&2, Mm.Buffer, Got, Mm.Buffers.at(bs, b), c => Maybe.map(&2, Loaded, Got, r => Got.of(b, t, bs, r),
        Buffer.leaves(Layout.of([Sx.Member{t, None{}}]), c, at, Lane.me(l), shared)))
    case Pointer{Sx.Place.local{v, path}, _}:
      Maybe.bind(&2, Sx.Val, Got, Vars.at(Lane.vars(l), v), x => Maybe.map(&2, Sx.Val, Got, y => Got{y, bs}, Vl.Val.at(path, x)))

def Pointer.store(p: Pointer, x: Sx.Val, +l: Lane, +bs: Mm.Buffers, shared: Bool) -> Maybe<&2, Stepped>:
  match p:
    case Pointer{Sx.Place.buffer{+b, at}, t}:
      Maybe.bind(&2, Mm.Buffer, Stepped, Mm.Buffers.at(bs, b), c => Maybe.map(&2, Mm.Buffer, Stepped,
        d => Stepped{Some{l}, Mm.Buffers.with(bs, b, d)},
        Buffer.put_leaves(Layout.of([Sx.Member{t, None{}}]), Vl.Val.leaves([x], Nil{}), c, at, Lane.me(l), shared)))
    case Pointer{Sx.Place.local{+v, path}, _}:
      Maybe.bind(&2, Sx.Val, Stepped, Vars.at(Lane.vars(l), v), y => Maybe.map(&2, Sx.Val, Stepped,
        z => Stepped{Some{Lane.with_vars(l, Vars.with(Lane.vars(l), v, z))}, bs}, Vl.Val.put(path, x, y)))

def Got.load(g: Got, l: Lane, r: U32) -> Stepped:
  match g:
    case Got{v, bs}:
      Stepped{Some{Lane.with(l, r, v)}, bs}

def Got.store(g: Got, p: Pointer, l: Lane, shared: Bool) -> Maybe<&2, Stepped>:
  match g:
    case Got{v, bs}:
      Pointer.store(p, v, l, bs, shared)

# Atomics
# -------

# what an atomic writes: old: what was there, xs: its operands
def Atomic.next(o: Sx.Opc, xs: List<&2, Sx.Val>, +old: Word(32n)) -> Maybe<&2, Word(32n)>:
  match o xs:
    case Sx.Opc.AtomicLoad{} Nil{}:
      Some{old}
    case Sx.Opc.AtomicIIncrement{} Nil{}:
      Some{Word.inc(32n, old)}
    case Sx.Opc.AtomicIDecrement{} Nil{}:
      Some{Word.sub(32n, old, Sd.Word.from_nat(32n, 1n))}
    case Sx.Opc.AtomicCompareExchange{} Con{Sx.Val.w32{x}, Con{Sx.Val.w32{y}, Nil{}}}:
      Some{Bool.pick(Word(32n), I.Int.is_eq(32n, old, y), x, old)}
    case Sx.Opc.AtomicStore{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{x}
    case Sx.Opc.AtomicExchange{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{x}
    case Sx.Opc.AtomicIAdd{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{Word.add(32n, old, x)}
    case Sx.Opc.AtomicISub{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{Word.sub(32n, old, x)}
    case Sx.Opc.AtomicUMin{} Con{Sx.Val.w32{+x}, Nil{}}:
      Some{Bool.pick(Word(32n), I.Int.is_lt_u(32n, x, old), x, old)}
    case Sx.Opc.AtomicUMax{} Con{Sx.Val.w32{+x}, Nil{}}:
      Some{Bool.pick(Word(32n), I.Int.is_lt_u(32n, old, x), x, old)}
    case Sx.Opc.AtomicSMin{} Con{Sx.Val.w32{+x}, Nil{}}:
      Some{Bool.pick(Word(32n), I.Int.is_lt_s(32n, x, old), x, old)}
    case Sx.Opc.AtomicSMax{} Con{Sx.Val.w32{+x}, Nil{}}:
      Some{Bool.pick(Word(32n), I.Int.is_lt_s(32n, old, x), x, old)}
    case Sx.Opc.AtomicAnd{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{Word.and(32n, old, x)}
    case Sx.Opc.AtomicOr{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{Word.or(32n, old, x)}
    case Sx.Opc.AtomicXor{} Con{Sx.Val.w32{x}, Nil{}}:
      Some{Word.xor(32n, old, x)}
    case _ _:
      None{}

# the lane, which now uses the word with atomics that order nothing
def Lane.relax(l: Lane, +b: U32, +w: U32) -> Maybe<&2, Lane>:
  match l:
    case Lane{me, vs, xs, fs, k, code, e, x, n}:
      match x:
        case None{}:
          Some{Lane{me, vs, xs, fs, k, code, e, Some{Word64{b, w}}, n}}
        case Some{Word64{c, y}}:
          Bool.pick(Maybe<&2, Lane>, U32.is_eq(b, c) && U32.is_eq(w, y), Some{Lane{me, vs, xs, fs, k, code, e, Some{Word64{b, w}}, n}}, None{})

# a lane and a cell after an atomic of the lane
type Struck is Data:
  Struck{l: Lane, c: Mm.Cell}

def Struck.strict(l: Lane, a: Mm.Atomic) -> Struck:
  match a:
    case Mm.Atomic{c, me}:
      Struck{Lane.with_me(l, me), c}

def Lane.strike(+l: Lane, strict: Bool, c: Mm.Cell, b: U32, w: U32) -> Maybe<&2, Struck>:
  match strict:
    case True{}:
      Maybe.map(&2, Mm.Atomic, Struck, a => Struck.strict(l, a), Mm.Cell.strict(c, Lane.me(l)))
    case False{}:
      Maybe.bind(&2, Mm.Cell, Struck, Mm.Cell.relaxed(c, Lane.me(l)), d => Maybe.map(&2, Lane, Struck, m => Struck{m, d}, Lane.relax(l, b, w)))

def Struck.done(s: Struck, r: U32, has: Bool, old: Word(32n), b: U32, +w: U32, c: Mm.Buffer, bs: Mm.Buffers, new: Word(32n)) -> Stepped:
  match s:
    case Struck{+l, d}:
      Stepped{Some{Bool.pick(Lane, has, Lane.with(l, r, Sx.Val.w32{old}), l)},
        Mm.Buffers.with(bs, b, Mm.Buffer.with_word(Mm.Buffer.with_cell(c, w, d), w, new))}

def Lane.atomic.at(+l: Lane, +bs: Mm.Buffers, +c: Mm.Buffer, r: U32, has: Bool, o: Sx.Opc, strict: Bool, xs: List<&2, Sx.Val>, +b: U32, +w: U32)
  -> Maybe<&2, Stepped>:
  Bool.pick(Maybe<&2, Stepped>, U32.is_lt(w, Mm.Buffer.size(c)),
    Maybe.bind(&2, Struck, Stepped, Lane.strike(l, strict, Mm.Buffer.cell(c, w), b, w),
      s => Maybe.map(&2, Word(32n), Stepped, x => Struck.done(s, r, has, Mm.Buffer.word(c, w), b, w, c, bs, x),
        Atomic.next(o, xs, Mm.Buffer.word(c, w)))), None{})

def Ty.is_w32(t: Sx.Ty) -> Bool:
  match t:
    case Sx.Ty{_, Sx.Shape.int{False{}, _}}:
      True{}
    case _:
      False{}

def Lane.atomic(p: Pointer, +l: Lane, +bs: Mm.Buffers, r: U32, has: Bool, o: Sx.Opc, strict: Bool, xs: List<&2, Sx.Val>) -> Maybe<&2, Stepped>:
  match p:
    case Pointer{Sx.Place.buffer{+b, +at}, t}:
      Bool.pick(Maybe<&2, Stepped>, Ty.is_w32(t) && U32.fits(at, 3), Maybe.bind(&2, Mm.Buffer, Stepped, Mm.Buffers.at(bs, b),
        c => Lane.atomic.at(l, bs, c, r, has, o, strict, xs, b, U32.div4(at))), None{})
    case _:
      None{}

# Blocks
# ------

def Phi.from.go(xs: List<&2, Sx.From>, eq: Bool, x: U32, +b: U32) -> Maybe<&2, U32>:
  match xs eq:
    case _ True{}: Some{x}
    case Nil{} False{}: None{}
    case Con{Sx.From{x2, c}, rest} False{}: Phi.from.go(rest, U32.is_eq(b, c), x2, b)

def Phi.from(xs: List<&2, Sx.From>, +b: U32) -> Maybe<&2, U32>:
  Phi.from.go(xs, False{}, 0, b)

# the values with those of the phis, each by what was there when control left the block b; old: the lane then
def Phis.go(ps: List<&2, Sx.Phi>, vs: Tr.Tree<Sx.Val>, +old: Lane, +c: Code, +b: U32) -> Maybe<&2, Tr.Tree<Sx.Val>>:
  match ps:
    case Nil{}:
      Some{vs}
    case Con{Sx.Phi{r, _, xs}, rest}:
      Maybe.bind(&2, Sx.Val, Tr.Tree<Sx.Val>, Maybe.bind(&2, U32, Sx.Val, Phi.from(xs, b), x => Lane.val(old, c, x)),
        v => Phis.go(rest, Tr.Tree.set(Sx.Val, vs, r, v), old, c, b))

def Lane.enter(l: Lane, vs: Tr.Tree<Sx.Val>, b: Sx.Block) -> Lane:
  match l b:
    case Lane{me, _, xs, fs, _, _, _, x, n} Sx.Block{k, _, code, _, e}:
      Lane{me, vs, xs, fs, k, code, e, x, n}

def Lane.label(l: Lane) -> U32:
  match l:
    case Lane{_, _, _, _, b, _, _, _, _}:
      b

def Block.phis(b: Sx.Block) -> List<&2, Sx.Phi>:
  match b:
    case Sx.Block{_, ps, _, _, _}:
      ps

def Lane.goto(+l: Lane, +c: Code, b: U32) -> Maybe<&2, Lane>:
  Maybe.bind(&2, Sx.Block, Lane, Code.block(c, b), +k => Maybe.map(&2, Tr.Tree<Sx.Val>, Lane, vs => Lane.enter(l, vs, k),
    Phis.go(Block.phis(k), Lane.vals(l), l, c, Lane.label(l))))

# Calls
# -----

def Params.bind(ps: List<&2, Sx.Param>, xs: List<&2, Sx.Val>, vs: Tr.Tree<Sx.Val>) -> Maybe<&2, Tr.Tree<Sx.Val>>:
  match ps xs:
    case Nil{} Nil{}:
      Some{vs}
    case Con{Sx.Param{p, _}, pr} Con{x, xr}:
      Params.bind(pr, xr, Tr.Tree.set(Sx.Val, vs, p, x))
    case _ _:
      None{}

def Lane.push(l: Lane, r: U32) -> Lane:
  match l:
    case Lane{me, vs, xs, fs, +b, code, +e, x, n}:
      Lane{me, Tr.Tree.none{}, xs, Con{Frame{vs, b, code, e, r}, fs}, b, Nil{}, e, x, n}

def Lane.call(f: Sx.Fun, xs: List<&2, Sx.Val>, l: Lane, r: U32) -> Maybe<&2, Lane>:
  match f:
    case Sx.Fun{_, _, ps, bs}:
      match bs:
        case Con{b, _}:
          Maybe.map(&2, Tr.Tree<Sx.Val>, Lane, vs => Lane.enter(Lane.push(l, r), vs, b), Params.bind(ps, xs, Tr.Tree.none{}))
        case Nil{}:
          None{}

def Lane.with_result(l: Lane, r: U32, v: Maybe<&2, Sx.Val>) -> Lane:
  match v:
    case Some{x}:
      Lane.with(l, r, x)
    case None{}:
      l

# back in the caller; the lane ends when there is none
def Lane.leave(l: Lane, v: Maybe<&2, Sx.Val>, bs: Mm.Buffers) -> Stepped:
  match l:
    case Lane{me, _, xs, fs, _, _, _, x, n}:
      match fs:
        case Nil{}:
          Stepped{None{}, bs}
        case Con{Frame{vs, b, code, e, r}, rest}:
          Stepped{Some{Lane.with_result(Lane{me, vs, xs, rest, b, code, e, x, n}, r, v)}, bs}

# Steps
# -----

def Lane.declare(l: Lane, r: U32, t: Sx.Ty, v: Sx.Val) -> Maybe<&2, Lane>:
  match l t:
    case Lane{me, vs, Vars{xs, +n}, fs, b, code, e, x, k} Sx.Ty{_, Sx.Shape.pointer{_, of}}:
      Some{Lane{me, Tr.Tree.set(Sx.Val, vs, r, Sx.Val.pointer{Sx.Place.local{n, Nil{}}, of}), Vars{Tr.Tree.set(Sx.Val, xs, n, v), U32.inc(n)},
        fs, b, code, e, x, k}}
    case _ _:
      None{}

def Ty.blank(t: Sx.Ty) -> Sx.Val:
  match t:
    case Sx.Ty{_, Sx.Shape.pointer{_, of}}:
      Vl.Val.blank_of(of)
    case _:
      Sx.Val.undef{}

def U32.over(a: U32, b: U32) -> Maybe<&2, U32>:
  match a b:
    case U32{x} U32{y}:
      Maybe.map(&2, Word(32n), U32, w => U32{w}, I.Int.div_u(32n, x, y))

def U32.times4(n: U32) -> U32:
  match n:
    case U32{w}:
      U32{Sd.Word.shl_by(32n, 2n, w)}

# how many whole elements the array has that q points at, up to the end of its buffer
def Pointer.length(q: Pointer, bs: Mm.Buffers) -> Maybe<&2, U32>:
  match q:
    case Pointer{Sx.Place.buffer{b, at}, Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{Some{s}}, _}}}:
      Maybe.bind(&2, Mm.Buffer, U32, Mm.Buffers.at(bs, b), c => U32.over(U32.sub(U32.times4(Mm.Buffer.size(c)), at), s))
    case _:
      None{}

def Lane.run(i: Sx.Ins, +l: Lane, +c: Code, +bs: Mm.Buffers) -> Maybe<&2, Stepped>:
  match i:
    case Sx.Ins.pure{r, t, o, xs, ns}:
      Maybe.bind(&2, List<&2, Sx.Val>, Stepped, Lane.values(xs, l, c), vs => Maybe.map(&2, Sx.Val, Stepped,
        v => Stepped{Some{Lane.with(l, r, v)}, bs}, Vl.Val.apply(o, vs, ns, t, Code.exact(c))))
    case Sx.Ins.load{r, _, p, s}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), q => Maybe.map(&2, Got, Stepped, g => Got.load(g, l, r), Pointer.load(q, l, bs, s)))
    case Sx.Ins.store{p, x, s}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), q => Maybe.bind(&2, Sx.Val, Stepped, Lane.val(l, c, x), v => Pointer.store(q, v, l, bs, s)))
    case Sx.Ins.copy{p, q, +s}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), to => Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, q),
        from => Maybe.bind(&2, Got, Stepped, Pointer.load(from, l, bs, s), g => Got.store(g, to, l, s))))
    case Sx.Ins.chain{r, _, p, path}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), q => Maybe.bind(&2, List<&2, Sx.Val>, Stepped, Lane.values(path, l, c),
        vs => Maybe.map(&2, Pointer, Stepped, x => Stepped{Some{Lane.with(l, r, Pointer.val(x))}, bs}, Pointer.chain(vs, q))))
    case Sx.Ins.atomic{r, t, o, p, s, xs}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), q => Maybe.bind(&2, List<&2, Sx.Val>, Stepped, Lane.values(xs, l, c),
        vs => Lane.atomic(q, l, bs, r, Maybe.is_some(&2, Sx.Ty, t), o, s, vs)))
    case Sx.Ins.length{r, _, p, m}:
      Maybe.bind(&2, Pointer, Stepped, Lane.pointer(l, c, p), q => Maybe.bind(&2, Pointer, Stepped, Pointer.part(q, m),
        x => Maybe.map(&2, U32, Stepped, n => Stepped{Some{Lane.with(l, r, Vl.U32.val(n))}, bs}, Pointer.length(x, bs))))
    case Sx.Ins.call{r, _, f, xs}:
      Maybe.bind(&2, Sx.Fun, Stepped, Code.fun(c, f), g => Maybe.bind(&2, List<&2, Sx.Val>, Stepped, Lane.values(xs, l, c),
        vs => Stepped.on(Lane.call(g, vs, l, r), bs)))
    case Sx.Ins.variable{r, +t, x}:
      match x:
        case None{}:
          Stepped.on(Lane.declare(l, r, t, Ty.blank(t)), bs)
        case Some{y}:
          Maybe.bind(&2, Sx.Val, Stepped, Lane.val(l, c, y), v => Stepped.on(Lane.declare(l, r, t, v), bs))

def Val.bool(v: Sx.Val) -> Maybe<&2, Bool>:
  match v:
    case Sx.Val.bool{b}:
      Some{b}
    case _:
      None{}

def Case.find.go(cs: List<&2, Sx.Case>, eq: Bool, to: U32, +w: Word(64n), d: U32) -> U32:
  match cs eq:
    case _ True{}: to
    case Nil{} False{}: d
    case Con{Sx.Case{n, to2}, rest} False{}: Case.find.go(rest, I.Int.is_eq(64n, n, w), to2, w, d)

def Case.find(cs: List<&2, Sx.Case>, +w: Word(64n), d: U32) -> U32:
  Case.find.go(cs, False{}, 0, w, d)

def Val.choose(v: Sx.Val, cs: List<&2, Sx.Case>, d: U32) -> Maybe<&2, U32>:
  match v:
    case Sx.Val.w32{w}:
      Some{Case.find(cs, Sd.Word.pad(32n, 32n, w), d)}
    case _:
      None{}

def Lane.finish(e: Sx.Term, +l: Lane, +c: Code, +bs: Mm.Buffers) -> Maybe<&2, Stepped>:
  match e:
    case Sx.Term.branch{b}:
      Stepped.on(Lane.goto(l, c, b), bs)
    case Sx.Term.cond{x, a, b}:
      Maybe.bind(&2, Bool, Stepped, Maybe.bind(&2, Sx.Val, Bool, Lane.val(l, c, x), v => Val.bool(v)),
        y => Stepped.on(Lane.goto(l, c, Bool.pick(U32, y, a, b)), bs))
    case Sx.Term.switch{x, d, cs}:
      Maybe.bind(&2, U32, Stepped, Maybe.bind(&2, Sx.Val, U32, Lane.val(l, c, x), v => Val.choose(v, cs, d)), b => Stepped.on(Lane.goto(l, c, b), bs))
    case Sx.Term.leave{}:
      Some{Lane.leave(l, None{}, bs)}
    case Sx.Term.return_value{x}:
      Maybe.map(&2, Sx.Val, Stepped, v => Lane.leave(l, Some{v}, bs), Lane.val(l, c, x))
    case Sx.Term.unreachable{}:
      None{}

# one step; none is left when the lane used up its turns
def Lane.step(l: Lane, c: Code, bs: Mm.Buffers) -> Maybe<&2, Stepped>:
  match l:
    case Lane{me, vs, xs, fs, b, code, +e, x, n}:
      match code n:
        case _ 0n:
          None{}
        case Nil{} 1n+p:
          Lane.finish(e, Lane{me, vs, xs, fs, b, Nil{}, e, x, p}, c, bs)
        case Con{i, rest} 1n+p:
          Lane.run(i, Lane{me, vs, xs, fs, b, rest, e, x, p}, c, bs)

# the lane with no caller to go back to: its function is the entry point
def Lane.root(l: Lane) -> Lane:
  match l:
    case Lane{me, vs, xs, _, b, code, e, x, n}:
      Lane{me, vs, xs, Nil{}, b, code, e, x, n}

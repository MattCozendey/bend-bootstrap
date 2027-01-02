import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ./tree.bend as Tt
import ./spot.bend as Sp
import ../../../../Shared/f32.bend as Zf32
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wor
import ../../../../Shared/proofs/num.bend as Num
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/bools.bend as Boo
import ../../../../Shared/proofs/numop.bend as Num2
import ../../../../Shared/shared.bend as Sha
import ../../../../Shared/proofs/lin.bend as Lin
import ../../../../Shared/proofs/sums.bend as Sum
import ../../../../Spirv/shared/shared/tree.bend as Tr

# What each instruction does
# ==========================
#
# For the instructions that a shader uses, when the lane has the values that they take.


def Does(i: Sx.Ins, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, m: Ln.Lane, ds: Mm.Buffers) -> Data:
  {Ln.Lane.run(i, l, c, bs) == Some{Ln.Stepped{Some{m}, ds}} : Maybe<&2, Ln.Stepped>}

# the lane has the value v with the id x
def Holds(l: Ln.Lane, c: Ln.Code, x: U32, v: Sx.Val) -> Data:
  {Ln.Lane.val(l, c, x) == Some{v} : Maybe<&2, Sx.Val>}

# a pointer to the variable s, and to the word at the byte 4 * i of the buffer b
def Var(s: U32, t: Sx.Ty) -> Sx.Val:
  Sx.Val.pointer{Sx.Place.local{s, Nil{}}, t}

def Spot(b: U32, i: U32) -> Sx.Val:
  Sx.Val.pointer{Sx.Place.buffer{b, Sp.Four(i)}, Tt.Ty.word()}

def set.Spot(vals3: Tr.Tree<(Sx.Val)>, p0: U32, b: U32, v: U32) -> Tr.Tree<(Sx.Val)>:
  Tr.Tree.set(Sx.Val, vals3, p0, Spot(b, v))


def Buf(b: U32) -> Sx.Val:
  Sx.Val.pointer{Sx.Place.buffer{b, 0}, Tt.Ty.buffer()}

def Lit(x: U32) -> Sx.Val:
  Sx.Val.w32{Zf32.Float32.bits(x)}

# Values
# ------

def values.one(+l: Ln.Lane, +c: Ln.Code, +x: U32, +a: Sx.Val, h: Holds(l, c, x, a)) -> {Ln.Lane.values([x], l, c) == Some{[a]} : Maybe<&2, List<&2, Sx.Val>>}:
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{a}, h) : {Vl.Val.cons(_, Some{Nil{}}) == Some{[a]} : Maybe<&2, List<&2, Sx.Val>>}
  {==}

def values.con(+l: Ln.Lane, +c: Ln.Code, +x: U32, +a: Sx.Val, +xs: List<&2, U32>, +vs: List<&2, Sx.Val>, h: Holds(l, c, x, a),
  g: {Ln.Lane.values(xs, l, c) == Some{vs} : Maybe<&2, List<&2, Sx.Val>>}) -> {Ln.Lane.values(Con{x, xs}, l, c) == Some{Con{a, vs}} : Maybe<&2, List<&2, Sx.Val>>}:
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{a}, h) : {Vl.Val.cons(_, Ln.Lane.values(xs, l, c)) == Some{Con{a, vs}} : Maybe<&2, List<&2, Sx.Val>>}
  %Equal.sym(Maybe<&2, List<&2, Sx.Val>>, Ln.Lane.values(xs, l, c), Some{vs}, g) : {Vl.Val.cons(Some{a}, _) == Some{Con{a, vs}} : Maybe<&2, List<&2, Sx.Val>>}
  {==}

def values.two(+l: Ln.Lane, +c: Ln.Code, +x: U32, +y: U32, +a: Sx.Val, +b: Sx.Val, h: Holds(l, c, x, a), g: Holds(l, c, y, b)) ->
  {Ln.Lane.values([x, y], l, c) == Some{[a, b]} : Maybe<&2, List<&2, Sx.Val>>}:
  values.con(l, c, x, a, [y], [b], h, values.one(l, c, y, b, g))

def pure(+r: U32, +t: Sx.Ty, +o: Sx.Opc, +xs: List<&2, U32>, +ns: List<&2, U32>, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +vs: List<&2, Sx.Val>, +v: Sx.Val,
  h: {Ln.Lane.values(xs, l, c) == Some{vs} : Maybe<&2, List<&2, Sx.Val>>}, g: {Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c)) == Some{v} : Maybe<&2, Sx.Val>}) ->
  Does(Sx.Ins.pure{r, t, o, xs, ns}, l, c, bs, Ln.Lane.with(l, r, v), bs):
  %Equal.sym(Maybe<&2, List<&2, Sx.Val>>, Ln.Lane.values(xs, l, c), Some{vs}, h) :
    {Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, _, ws => Maybe.map(&2, Sx.Val, Ln.Stepped, w => Ln.Stepped{Some{Ln.Lane.with(l, r, w)}, bs}, Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(c))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c)), Some{v}, g) :
    {Maybe.map(&2, Sx.Val, Ln.Stepped, w => Ln.Stepped{Some{Ln.Lane.with(l, r, w)}, bs}, _) == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}} : Maybe<&2, Ln.Stepped>}
  {==}

# Variables
# ---------

def load.var(+r: U32, +t: Sx.Ty, +p: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Holds(l, c, p, Var(s, u)),
  g: {Ln.Vars.at(Ln.Lane.vars(l), s) == Some{v} : Maybe<&2, Sx.Val>}) -> Does(Sx.Ins.load{r, t, p, False{}}, l, c, bs, Ln.Lane.with(l, r, v), bs):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Var(s, u)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, w => Ln.Val.pointer(w)),
      q => Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Ln.Pointer.load(q, l, bs, False{}))) == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Vars.at(Ln.Lane.vars(l), s), Some{v}, g) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.bind(&2, Sx.Val, Ln.Got, _, x => Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, bs}, Vl.Val.at(Nil{}, x))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}} : Maybe<&2, Ln.Stepped>}
  {==}

def store.var(+p: U32, +x: U32, +s: U32, +u: Sx.Ty, +old: Sx.Val, +v: Sx.Val, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Holds(l, c, p, Var(s, u)), k: Holds(l, c, x, v),
  g: {Ln.Vars.at(Ln.Lane.vars(l), s) == Some{old} : Maybe<&2, Sx.Val>}) ->
  Does(Sx.Ins.store{p, x, False{}}, l, c, bs, Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, v)), bs):
  -t1: Ln.Stepped = Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, v))}, bs}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Var(s, u)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, w => Ln.Val.pointer(w)),
      q => Maybe.bind(&2, Sx.Val, Ln.Stepped, Ln.Lane.val(l, c, x), w => Ln.Pointer.store(q, w, l, bs, False{})))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{v}, k) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, w => Ln.Pointer.store(Ln.Pointer{Sx.Place.local{s, Nil{}}, u}, w, l, bs, False{}))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Vars.at(Ln.Lane.vars(l), s), Some{old}, g) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, y => Maybe.map(&2, Sx.Val, Ln.Stepped,
        z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, z))}, bs}, Vl.Val.put(Nil{}, v, y)))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  {==}

# Buffers
# -------

# the pointer to the word i
def place(+r: U32, +t: Sx.Ty, +p: U32, +z: U32, +x: U32, +b: U32, +i: U32, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Holds(l, c, p, Buf(b)), g: Holds(l, c, z, Lit(0)),
  k: Holds(l, c, x, Lit(i)), f: K.Yes(U32.is_lt(i, 1073741824))) -> Does(Sx.Ins.chain{r, t, p, [z, x]}, l, c, bs, Ln.Lane.with(l, r, Spot(b, i)), bs):
  match i:
    case U32{+w}:
      -t1: Ln.Stepped = Ln.Stepped{Some{Ln.Lane.with(l, r, Spot(b, i))}, bs}
      %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Buf(b)}, h) :
        {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, v => Ln.Val.pointer(v)), q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values([z, x], l, c),
          vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs}, Ln.Pointer.chain(vs, q))))
          == Some{t1} : Maybe<&2, Ln.Stepped>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Val>>, Ln.Lane.values([z, x], l, c), Some{[Lit(0), Lit(i)]}, values.two(l, c, z, x, Lit(0), Lit(i), g, k)) :
        {Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, _, vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs},
          Ln.Pointer.chain(vs, Ln.Pointer{Sx.Place.buffer{b, 0}, Tt.Ty.buffer()}))) == Some{t1} : Maybe<&2, Ln.Stepped>}
      %Equal.sym(Maybe<&2, U32>, Ln.U32.spot(i, 4, 0), Some{Sp.Four(i)}, {\{Tuple: +v => e => (%Equal.sym(U32, i, Sp.Low(v), e) : {Ln.U32.spot(_, 4, 0) == Some{Sp.Four(_)} : Maybe<&2, U32>}; %Equal.sym(Word(32n), Wor.cat(30n, 2n, v, Word.zero(2n)), Num.from(32n, Num.to(30n, v)), Sp.low.nat(v)) : {Ln.U32.spot(U32{_}, 4, 0) == Some{Sp.Four(U32{_})} : Maybe<&2, U32>}; Sp.spot.nat(Num.to(30n, v), Dou.fits.to(30n, v))); \{}} : @w2: Sp.Is.low(i) -> {Ln.U32.spot(i, 4, 0) == Some{Sp.Four(i)} : Maybe<&2, U32>}}(Sp.low(i, f))) :
        {Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs}, Maybe.bind(&2, Ln.Pointer, Ln.Pointer,
          Ln.Pointer.to(Maybe.map(&2, U32, Sx.Place, y => Sx.Place.buffer{b, y}, _), Tt.Ty.word()), q => Ln.Pointer.chain(Nil{}, q)))
          == Some{t1} : Maybe<&2, Ln.Stepped>}
      {==}

def Self.of(l: Ln.Lane, a: U32, n: Nat, k: Mm.Clock) -> Data:
  {Ln.Lane.me(l) == Mm.Self{a, n, k} : Mm.Self}

def load.word(+r: U32, +t: Sx.Ty, +p: U32, +b: U32, +i: U32, +d: Mm.Buffer, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +a: U32, +n: Nat, +k: Mm.Clock, m: Self.of(l, a, n, k),
  h: Holds(l, c, p, Spot(b, i)), e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, o: K.Yes(Al.Buffer.own(a, d)), g: K.Yes(U32.is_lt(i, Mm.Buffer.size(d))), f: K.Yes(U32.is_lt(i, 1073741824))) ->
  Does(Sx.Ins.load{r, t, p, True{}}, l, c, bs, Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)}), Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))):
  +t5 = Mm.Buffer.cell(d, i)
  -t4 = Mm.Buffer.word(d, i)
  -t3: Mm.Self = Mm.Self{a, n, k}
  -t6 = Al.Buffer.read_by(d, i, t3)
  -t2: Ln.Loaded = Ln.Loaded{t6, [Sx.Val.w32{t4}]}
  -t1: Ln.Stepped = Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{t4})}, Mm.Buffers.with(bs, b, t6)}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Spot(b, i)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, w => Ln.Val.pointer(w)),
      q => Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Ln.Pointer.load(q, l, bs, True{})))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.bind(&2, Mm.Buffer, Ln.Got, _, y => Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), y, Sp.Four(i), Ln.Lane.me(l), True{}))))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), t3, m) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], d, Sp.Four(i), _, True{})))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Ln.Loaded>, Ln.Buffer.leaf(d, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), t3, True{}),
    Some{t2}, (%Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) : {Ln.Buffer.leaf(d, Ln.Bits.w32{}, _, t3, True{}) == Some{t2} : Maybe<&2, Ln.Loaded>}; %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) : {Bool.pick(Maybe<&2, Ln.Loaded>, _, Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, Ln.U32.div4(Sp.Four(i)), t3, True{}), r2 => Ln.Loaded.of(Ln.Bits.w32{}, r2, Sp.Four(i), t3, True{})), None{}) == Some{t2} : Maybe<&2, Ln.Loaded>}; %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) : {Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, _, t3, True{}), r2 => Ln.Loaded.of(Ln.Bits.w32{}, r2, Sp.Four(i), t3, True{})) == Some{t2} : Maybe<&2, Ln.Loaded>}; %Equal.sym(Maybe<&2, Mm.Read>, Mm.Buffer.load(d, i, t3, True{}), Some{Mm.Read{t6, t4}}, (%Al.bind.some(Mm.Cell, Mm.Read, Mm.Cell.read(t5, t3, True{}), Al.Cell.read_by(t5, t3), c => Some{Mm.Read{Mm.Buffer.with_cell(d, i, c), t4}}, Al.cell.read(t5, a, n, k, Al.buffer.cell(d, i, a, o))) : {Mm.Buffer.load(d, i, t3, True{}) == _ : Maybe<&2, Mm.Read>}; Boo.pick.t(Maybe<&2, Mm.Read>, U32.is_lt(i, Mm.Buffer.size(d)), Maybe.bind(&2, Mm.Cell, Mm.Read, Mm.Cell.read(t5, t3, True{}), c => Some{Mm.Read{Mm.Buffer.with_cell(d, i, c), t4}}), None{}, g))) : {Maybe.bind(&2, Mm.Read, Ln.Loaded, _, r2 => Ln.Loaded.of(Ln.Bits.w32{}, r2, Sp.Four(i), t3, True{})) == Some{t2} : Maybe<&2, Ln.Loaded>}; {==})) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Maybe.bind(&2, Ln.Loaded, Ln.Loaded, _, +z => Maybe.map(&2, Ln.Loaded, Ln.Loaded, q => Ln.Loaded.then(z, q), Ln.Buffer.leaves(Nil{}, Ln.Loaded.buffer(z), Sp.Four(i), t3, True{})))))
      == Some{t1} : Maybe<&2, Ln.Stepped>}
  {==}

def store.word(+p: U32, +x: U32, +b: U32, +i: U32, +w: Word(32n), +d: Mm.Buffer, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +a: U32, +n: Nat, +k: Mm.Clock, m: Self.of(l, a, n, k),
  h: Holds(l, c, p, Spot(b, i)), v: Holds(l, c, x, Sx.Val.w32{w}), e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, o: K.Yes(Al.Buffer.own(a, d)), g: K.Yes(U32.is_lt(i, Mm.Buffer.size(d))),
  f: K.Yes(U32.is_lt(i, 1073741824))) -> Does(Sx.Ins.store{p, x, True{}}, l, c, bs, l, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))):
  +t4 = Mm.Buffer.cell(d, i)
  -t3: Mm.Self = Mm.Self{a, n, k}
  -t1 = Al.Buffer.written_by(d, i, w, t3)
  -t2: Ln.Stepped = Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, t1)}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Spot(b, i)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, y => Ln.Val.pointer(y)),
      q => Maybe.bind(&2, Sx.Val, Ln.Stepped, Ln.Lane.val(l, c, x), y => Ln.Pointer.store(q, y, l, bs, True{})))
      == Some{t2} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{Sx.Val.w32{w}}, v) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, y => Ln.Pointer.store(Ln.Pointer{Sx.Place.buffer{b, Sp.Four(i)}, Tt.Ty.word()}, y, l, bs, True{}))
      == Some{t2} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.bind(&2, Mm.Buffer, Ln.Stepped, _, y => Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), Vl.Val.leaves([Sx.Val.w32{w}], Nil{}), y, Sp.Four(i), Ln.Lane.me(l), True{})))
      == Some{t2} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), t3, m) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Ln.Buffer.put_leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], [Sx.Val.w32{w}], d, Sp.Four(i), _, True{}))
      == Some{t2} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), t3, True{}),
    Some{t1}, (%Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) : {Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, _, t3, True{}) == Some{t1} : Maybe<&2, Mm.Buffer>}; %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) : {Bool.pick(Maybe<&2, Mm.Buffer>, _, Mm.Buffer.store(d, Ln.U32.div4(Sp.Four(i)), w, t3, True{}), None{}) == Some{t1} : Maybe<&2, Mm.Buffer>}; %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) : {Mm.Buffer.store(d, _, w, t3, True{}) == Some{t1} : Maybe<&2, Mm.Buffer>}; (%Al.bind.some(Mm.Cell, Mm.Buffer, Mm.Cell.write(t4, t3, True{}), Al.Cell.written_by(t4, t3), c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(d, i, c), i, w)}, Al.cell.write(t4, a, n, k, Al.buffer.cell(d, i, a, o))) : {Mm.Buffer.store(d, i, w, t3, True{}) == _ : Maybe<&2, Mm.Buffer>}; Boo.pick.t(Maybe<&2, Mm.Buffer>, U32.is_lt(i, Mm.Buffer.size(d)), Maybe.bind(&2, Mm.Cell, Mm.Buffer, Mm.Cell.write(t4, t3, True{}), c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(d, i, c), i, w)}), None{}, g)))) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Maybe.bind(&2, Mm.Buffer, Mm.Buffer, _, z => Ln.Buffer.put_leaves(Nil{}, Nil{}, z, Sp.Four(i), t3, True{})))
      == Some{t2} : Maybe<&2, Ln.Stepped>}
  {==}

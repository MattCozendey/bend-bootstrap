import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/half.bend as H
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./spot.bend as Sp

# What each instruction does
# ==========================
#
# For the instructions that a shader uses, when the lane has the values that they take.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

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

def Buf(b: U32) -> Sx.Val:
  Sx.Val.pointer{Sx.Place.buffer{b, 0}, Tt.Ty.buffer()}

def Lit(x: U32) -> Sx.Val:
  Sx.Val.w32{Me.Word.of(x)}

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

def values.three(+l: Ln.Lane, +c: Ln.Code, +x: U32, +y: U32, +z: U32, +a: Sx.Val, +b: Sx.Val, +d: Sx.Val, h: Holds(l, c, x, a), g: Holds(l, c, y, b), k: Holds(l, c, z, d)) ->
  {Ln.Lane.values([x, y, z], l, c) == Some{[a, b, d]} : Maybe<&2, List<&2, Sx.Val>>}:
  values.con(l, c, x, a, [y, z], [b, d], h, values.two(l, c, y, z, b, d, g, k))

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
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Var(s, u)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, w => Ln.Val.pointer(w)),
      q => Maybe.bind(&2, Sx.Val, Ln.Stepped, Ln.Lane.val(l, c, x), w => Ln.Pointer.store(q, w, l, bs, False{})))
      == Some{Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, v))}, bs}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{v}, k) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, w => Ln.Pointer.store(Ln.Pointer{Sx.Place.local{s, Nil{}}, u}, w, l, bs, False{}))
      == Some{Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, v))}, bs}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Vars.at(Ln.Lane.vars(l), s), Some{old}, g) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, y => Maybe.map(&2, Sx.Val, Ln.Stepped,
        z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, z))}, bs}, Vl.Val.put(Nil{}, v, y)))
      == Some{Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), s, v))}, bs}} : Maybe<&2, Ln.Stepped>}
  {==}

# Buffers
# -------

# the pointer to the word i
def place(+r: U32, +t: Sx.Ty, +p: U32, +z: U32, +x: U32, +b: U32, +i: U32, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, h: Holds(l, c, p, Buf(b)), g: Holds(l, c, z, Lit(0)),
  k: Holds(l, c, x, Lit(i)), f: Yes(U32.is_lt(i, 1073741824))) -> Does(Sx.Ins.chain{r, t, p, [z, x]}, l, c, bs, Ln.Lane.with(l, r, Spot(b, i)), bs):
  match i:
    case U32{+w}:
      %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Buf(b)}, h) :
        {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, v => Ln.Val.pointer(v)), q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values([z, x], l, c),
          vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs}, Ln.Pointer.chain(vs, q))))
          == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Spot(b, U32{w}))}, bs}} : Maybe<&2, Ln.Stepped>}
      %Equal.sym(Maybe<&2, List<&2, Sx.Val>>, Ln.Lane.values([z, x], l, c), Some{[Lit(0), Lit(U32{w})]}, values.two(l, c, z, x, Lit(0), Lit(U32{w}), g, k)) :
        {Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, _, vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs},
          Ln.Pointer.chain(vs, Ln.Pointer{Sx.Place.buffer{b, 0}, Tt.Ty.buffer()}))) == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Spot(b, U32{w}))}, bs}} : Maybe<&2, Ln.Stepped>}
      %Equal.sym(Maybe<&2, U32>, Ln.U32.spot(U32{w}, 4, 0), Some{Sp.Four(U32{w})}, Sp.spot(U32{w}, f)) :
        {Maybe.map(&2, Ln.Pointer, Ln.Stepped, y => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(y))}, bs}, Maybe.bind(&2, Ln.Pointer, Ln.Pointer,
          Ln.Pointer.to(Maybe.map(&2, U32, Sx.Place, y => Sx.Place.buffer{b, y}, _), Tt.Ty.word()), q => Ln.Pointer.chain(Nil{}, q)))
          == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Spot(b, U32{w}))}, bs}} : Maybe<&2, Ln.Stepped>}
      {==}

# the number at the byte of the word i
def leaf(+d: Mm.Buffer, +i: U32, +a: U32, +n: Nat, +k: Mm.Clock, h: Yes(Al.Buffer.own(a, d)), g: Yes(U32.is_lt(i, Mm.Buffer.size(d))), +f: Yes(U32.is_lt(i, 1073741824))) ->
  {Ln.Buffer.leaf(d, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), Mm.Self{a, n, k}, True{})
    == Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}:
  %Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) :
    {Ln.Buffer.leaf(d, Ln.Bits.w32{}, _, Mm.Self{a, n, k}, True{}) == Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) :
    {Bool.pick(Maybe<&2, Ln.Loaded>, _, Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, Ln.U32.div4(Sp.Four(i)), Mm.Self{a, n, k}, True{}),
      r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), Mm.Self{a, n, k}, True{})), None{})
      == Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) :
    {Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, _, Mm.Self{a, n, k}, True{}), r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), Mm.Self{a, n, k}, True{}))
      == Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  %Equal.sym(Maybe<&2, Mm.Read>, Mm.Buffer.load(d, i, Mm.Self{a, n, k}, True{}), Some{Mm.Read{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), Mm.Buffer.word(d, i)}}, Al.load(d, i, a, n, k, h, g)) :
    {Maybe.bind(&2, Mm.Read, Ln.Loaded, _, r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), Mm.Self{a, n, k}, True{}))
      == Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  {==}

def put_leaf(+d: Mm.Buffer, +i: U32, +w: Word(32n), +a: U32, +n: Nat, +k: Mm.Clock, h: Yes(Al.Buffer.own(a, d)), g: Yes(U32.is_lt(i, Mm.Buffer.size(d))), +f: Yes(U32.is_lt(i, 1073741824))) ->
  {Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), Mm.Self{a, n, k}, True{}) == Some{Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k})} : Maybe<&2, Mm.Buffer>}:
  %Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) :
    {Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, _, Mm.Self{a, n, k}, True{}) == Some{Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k})} : Maybe<&2, Mm.Buffer>}
  %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) :
    {Bool.pick(Maybe<&2, Mm.Buffer>, _, Mm.Buffer.store(d, Ln.U32.div4(Sp.Four(i)), w, Mm.Self{a, n, k}, True{}), None{}) == Some{Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k})} : Maybe<&2, Mm.Buffer>}
  %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) :
    {Mm.Buffer.store(d, _, w, Mm.Self{a, n, k}, True{}) == Some{Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k})} : Maybe<&2, Mm.Buffer>}
  Al.store(d, i, w, a, n, k, h, g)

def Self.of(l: Ln.Lane, a: U32, n: Nat, k: Mm.Clock) -> Data:
  {Ln.Lane.me(l) == Mm.Self{a, n, k} : Mm.Self}

def load.word(+r: U32, +t: Sx.Ty, +p: U32, +b: U32, +i: U32, +d: Mm.Buffer, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +a: U32, +n: Nat, +k: Mm.Clock, m: Self.of(l, a, n, k),
  h: Holds(l, c, p, Spot(b, i)), e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, o: Yes(Al.Buffer.own(a, d)), g: Yes(U32.is_lt(i, Mm.Buffer.size(d))), f: Yes(U32.is_lt(i, 1073741824))) ->
  Does(Sx.Ins.load{r, t, p, True{}}, l, c, bs, Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)}), Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Spot(b, i)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, w => Ln.Val.pointer(w)),
      q => Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Ln.Pointer.load(q, l, bs, True{})))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.bind(&2, Mm.Buffer, Ln.Got, _, y => Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), y, Sp.Four(i), Ln.Lane.me(l), True{}))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), Mm.Self{a, n, k}, m) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], d, Sp.Four(i), _, True{})))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Ln.Loaded>, Ln.Buffer.leaf(d, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), Mm.Self{a, n, k}, True{}),
    Some{Ln.Loaded{Al.Buffer.read_by(d, i, Mm.Self{a, n, k}), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}}, leaf(d, i, a, n, k, o, g, f)) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Maybe.bind(&2, Ln.Loaded, Ln.Loaded, _, +z => Maybe.map(&2, Ln.Loaded, Ln.Loaded, q => Ln.Loaded.then(z, q), Ln.Buffer.leaves(Nil{}, Ln.Loaded.buffer(z), Sp.Four(i), Mm.Self{a, n, k}, True{})))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  {==}

def store.word(+p: U32, +x: U32, +b: U32, +i: U32, +w: Word(32n), +d: Mm.Buffer, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +a: U32, +n: Nat, +k: Mm.Clock, m: Self.of(l, a, n, k),
  h: Holds(l, c, p, Spot(b, i)), v: Holds(l, c, x, Sx.Val.w32{w}), e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>}, o: Yes(Al.Buffer.own(a, d)), g: Yes(U32.is_lt(i, Mm.Buffer.size(d))),
  f: Yes(U32.is_lt(i, 1073741824))) -> Does(Sx.Ins.store{p, x, True{}}, l, c, bs, l, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Spot(b, i)}, h) :
    {Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Maybe.bind(&2, Sx.Val, Ln.Pointer, _, y => Ln.Val.pointer(y)),
      q => Maybe.bind(&2, Sx.Val, Ln.Stepped, Ln.Lane.val(l, c, x), y => Ln.Pointer.store(q, y, l, bs, True{})))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{Sx.Val.w32{w}}, v) :
    {Maybe.bind(&2, Sx.Val, Ln.Stepped, _, y => Ln.Pointer.store(Ln.Pointer{Sx.Place.buffer{b, Sp.Four(i)}, Tt.Ty.word()}, y, l, bs, True{}))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.bind(&2, Mm.Buffer, Ln.Stepped, _, y => Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), Vl.Val.leaves([Sx.Val.w32{w}], Nil{}), y, Sp.Four(i), Ln.Lane.me(l), True{})))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), Mm.Self{a, n, k}, m) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Ln.Buffer.put_leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], [Sx.Val.w32{w}], d, Sp.Four(i), _, True{}))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), Mm.Self{a, n, k}, True{}),
    Some{Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k})}, put_leaf(d, i, w, a, n, k, o, g, f)) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Maybe.bind(&2, Mm.Buffer, Mm.Buffer, _, z => Ln.Buffer.put_leaves(Nil{}, Nil{}, z, Sp.Four(i), Mm.Self{a, n, k}, True{})))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, Mm.Self{a, n, k}))}} : Maybe<&2, Ln.Stepped>}
  {==}

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/bools.bend as Bo
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/value.bend as Vl
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/spot.bend as Sp
import ./together.bend as T
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma

# A step of a lane among others
# =============================
#
# A lane that touches only the words ts does the same step in the buffers of the dispatch that it does alone.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What a step touches
# -------------------

def In(x: T.Touch, ts: T.Touches()) -> Data:
  match ts:
    case Nil{}:
      Empty
    case Con{y, rest}:
      Either<&2, &2, {x == y : T.Touch}, In(x, rest)>

def At(at: U32) -> U32:
  Ln.U32.div4(at)

# the pointer p, to a word of a buffer that is there and in ts, or to a variable. w: whether the step writes, s: whether it is no private access
def Near(p: Maybe<&2, Ln.Pointer>, w: Bool, s: Bool, ts: T.Touches(), bs: Mm.Buffers) -> Data:
  match p:
    case None{}:
      Empty
    case Some{Ln.Pointer{Sx.Place.local{_, _}, _}}:
      Unit
    case Some{Ln.Pointer{Sx.Place.buffer{+b, +at}, of}}:
      K.P2(K.P2(K.P2({Sp.Four(At(at)) == at : U32}, {of == Tt.Ty.word() : Sx.Ty}), K.P2(Yes(s), Yes(U32.is_lt(At(at), 1073741824)))),
        K.P2(In(T.Touch{w, b, At(at)}, ts), Yes(Maybe.is_some(&2, U32, Me.Read(bs, b, At(at))))))

# a word of a buffer gets a number of 32 bits
def Whole(p: Maybe<&2, Ln.Pointer>, v: Maybe<&2, Sx.Val>) -> Data:
  match p v:
    case Some{Ln.Pointer{Sx.Place.buffer{_, _}, _}} Some{Sx.Val.w32{_}}:
      Unit
    case Some{Ln.Pointer{Sx.Place.local{_, _}, _}} _:
      Unit
    case _ _:
      Empty

def Ins.fair(i: Sx.Ins, +l: Ln.Lane, +c: Ln.Code, ts: T.Touches(), bs: Mm.Buffers) -> Data:
  match i:
    case Sx.Ins.pure{_, _, _, _, _}:
      Unit
    case Sx.Ins.chain{_, _, _, _}:
      Unit
    case Sx.Ins.variable{_, _, _}:
      Unit
    case Sx.Ins.length{_, _, _, _}:
      Unit
    case Sx.Ins.load{_, _, p, s}:
      Near(Ln.Lane.pointer(l, c, p), False{}, s, ts, bs)
    case Sx.Ins.store{+p, x, s}:
      K.P2(Near(Ln.Lane.pointer(l, c, p), True{}, s, ts, bs), Whole(Ln.Lane.pointer(l, c, p), Ln.Lane.val(l, c, x)))
    case _:
      Empty

# the next step of l is one of the lane me, and touches only ts
def Fair(+l: Ln.Lane, +c: Ln.Code, me: Mm.Self, ts: T.Touches(), bs: Mm.Buffers) -> Data:
  match l:
    case Ln.Lane{+a, +vs, +xs, +fs, +b, code, +e, +x, +n}:
      match code:
        case Nil{}:
          {a == me : Mm.Self}
        case Con{i, +rest}:
          K.P2({a == me : Mm.Self}, Ins.fair(i, Ln.Lane{a, vs, xs, fs, b, rest, e, x, n}, c, ts, bs))

def Ev.load(p: Maybe<&2, Ln.Pointer>) -> Wr.Ev:
  match p:
    case Some{Ln.Pointer{Sx.Place.buffer{b, at}, _}}:
      Wr.Ev.read{b, At(at)}
    case _:
      Wr.Ev.none{}

def Ev.store(p: Maybe<&2, Ln.Pointer>, v: Maybe<&2, Sx.Val>) -> Wr.Ev:
  match p v:
    case Some{Ln.Pointer{Sx.Place.buffer{b, at}, _}} Some{Sx.Val.w32{w}}:
      Wr.Ev.write{b, At(at), w}
    case _ _:
      Wr.Ev.none{}

def Ins.ev(i: Sx.Ins, +l: Ln.Lane, +c: Ln.Code) -> Wr.Ev:
  match i:
    case Sx.Ins.load{_, _, p, _}:
      Ev.load(Ln.Lane.pointer(l, c, p))
    case Sx.Ins.store{p, x, _}:
      Ev.store(Ln.Lane.pointer(l, c, p), Ln.Lane.val(l, c, x))
    case _:
      Wr.Ev.none{}

# what the next step of l does
def Ev(l: Ln.Lane, +c: Ln.Code) -> Wr.Ev:
  match l:
    case Ln.Lane{a, vs, xs, fs, b, code, e, x, n}:
      match code:
        case Nil{}:
          Wr.Ev.none{}
        case Con{i, rest}:
          Ins.ev(i, Ln.Lane{a, vs, xs, fs, b, rest, e, x, n}, c)

# A step with other buffers
# -------------------------

def Out.lane(s: Ln.Stepped) -> Maybe<&2, Ln.Lane>:
  match s:
    case Ln.Stepped{l, _}:
      l

# the step s, with the buffers rs in place of its own
def Turn(s: Maybe<&2, Ln.Stepped>, rs: Mm.Buffers) -> Maybe<&2, Ln.Stepped>:
  match s:
    case None{}:
      None{}
    case Some{Ln.Stepped{l, _}}:
      Some{Ln.Stepped{l, rs}}

# a step that does nothing to the buffers
def Same(-a: Maybe<&2, Ln.Stepped>, -b: Maybe<&2, Ln.Stepped>, -rs: Mm.Buffers) -> Data:
  {b == Turn(a, rs) : Maybe<&2, Ln.Stepped>}

def same.map(-A: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, Ln.Lane>, -bs: Mm.Buffers, -rs: Mm.Buffers) ->
  Same(Maybe.map(&2, A, Ln.Stepped, x => Ln.Stepped{f(x), bs}, m), Maybe.map(&2, A, Ln.Stepped, x => Ln.Stepped{f(x), rs}, m), rs):
  match m:
    case None{}:
      {==}
    case Some{x}:
      {==}

def same.on(m: Maybe<&2, Ln.Lane>, -bs: Mm.Buffers, -rs: Mm.Buffers) -> Same(Ln.Stepped.on(m, bs), Ln.Stepped.on(m, rs), rs):
  match m:
    case None{}:
      {==}
    case Some{x}:
      {==}

def same.bind(-A: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, Ln.Stepped>, -g: A -> Maybe<&2, Ln.Stepped>, -rs: Mm.Buffers, h: @+x: A -> Same(f(x), g(x), rs)) ->
  Same(Maybe.bind(&2, A, Ln.Stepped, m, f), Maybe.bind(&2, A, Ln.Stepped, m, g), rs):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def leave(l: Ln.Lane, +v: Maybe<&2, Sx.Val>, -bs: Mm.Buffers, -rs: Mm.Buffers) -> Same(Some{Ln.Lane.leave(l, v, bs)}, Some{Ln.Lane.leave(l, v, rs)}, rs):
  match l:
    case Ln.Lane{_, _, _, Nil{}, _, _, _, _, _}:
      {==}
    case Ln.Lane{_, _, _, Con{Ln.Frame{_, _, _, _, _}, _}, _, _, _, _, _}:
      {==}

def return.value(m: Maybe<&2, Sx.Val>, +l: Ln.Lane, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Maybe.map(&2, Sx.Val, Ln.Stepped, v => Ln.Lane.leave(l, Some{v}, bs), m), Maybe.map(&2, Sx.Val, Ln.Stepped, v => Ln.Lane.leave(l, Some{v}, rs), m), rs):
  match m:
    case None{}:
      {==}
    case Some{+v}:
      leave(l, Some{v}, bs, rs)

# the end of a block
def finish(e: Sx.Term, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +rs: Mm.Buffers) -> Same(Ln.Lane.finish(e, l, c, bs), Ln.Lane.finish(e, l, c, rs), rs):
  match e:
    case Sx.Term.branch{+b}:
      same.on(Ln.Lane.goto(l, c, b), bs, rs)
    case Sx.Term.cond{+x, +a, +b}:
      same.bind(Bool, Maybe.bind(&2, Sx.Val, Bool, Ln.Lane.val(l, c, x), v => Ln.Val.bool(v)), y => Ln.Stepped.on(Ln.Lane.goto(l, c, Bool.pick(U32, y, a, b)), bs),
        y => Ln.Stepped.on(Ln.Lane.goto(l, c, Bool.pick(U32, y, a, b)), rs), rs, y => same.on(Ln.Lane.goto(l, c, Bool.pick(U32, y, a, b)), bs, rs))
    case Sx.Term.switch{+x, +d, +cs}:
      same.bind(U32, Maybe.bind(&2, Sx.Val, U32, Ln.Lane.val(l, c, x), v => Ln.Val.choose(v, cs, d)), b => Ln.Stepped.on(Ln.Lane.goto(l, c, b), bs),
        b => Ln.Stepped.on(Ln.Lane.goto(l, c, b), rs), rs, b => same.on(Ln.Lane.goto(l, c, b), bs, rs))
    case Sx.Term.leave{}:
      leave(l, None{}, bs, rs)
    case Sx.Term.return_value{+x}:
      return.value(Ln.Lane.val(l, c, x), l, bs, rs)
    case Sx.Term.unreachable{}:
      {==}

# Instructions that touch no word
# -------------------------------

def pure(+r: U32, +t: Sx.Ty, +o: Sx.Opc, +xs: List<&2, U32>, +ns: List<&2, U32>, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Ln.Lane.run(Sx.Ins.pure{r, t, o, xs, ns}, l, c, bs), Ln.Lane.run(Sx.Ins.pure{r, t, o, xs, ns}, l, c, rs), rs):
  same.bind(List<&2, Sx.Val>, Ln.Lane.values(xs, l, c), vs => Maybe.map(&2, Sx.Val, Ln.Stepped, v => Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, bs}, Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c))),
    vs => Maybe.map(&2, Sx.Val, Ln.Stepped, v => Ln.Stepped{Some{Ln.Lane.with(l, r, v)}, rs}, Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c))), rs,
    vs => same.map(Sx.Val, Vl.Val.apply(o, vs, ns, t, Ln.Code.exact(c)), v => Some{Ln.Lane.with(l, r, v)}, bs, rs))

def chain(+r: U32, +t: Sx.Ty, +p: U32, +path: List<&2, U32>, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Ln.Lane.run(Sx.Ins.chain{r, t, p, path}, l, c, bs), Ln.Lane.run(Sx.Ins.chain{r, t, p, path}, l, c, rs), rs):
  same.bind(Ln.Pointer, Ln.Lane.pointer(l, c, p),
    q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values(path, l, c), vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs}, Ln.Pointer.chain(vs, q))),
    q => Maybe.bind(&2, List<&2, Sx.Val>, Ln.Stepped, Ln.Lane.values(path, l, c), vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, rs}, Ln.Pointer.chain(vs, q))), rs,
    q => same.bind(List<&2, Sx.Val>, Ln.Lane.values(path, l, c), vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs}, Ln.Pointer.chain(vs, q)),
      vs => Maybe.map(&2, Ln.Pointer, Ln.Stepped, x => Ln.Stepped{Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, rs}, Ln.Pointer.chain(vs, q)), rs,
      vs => same.map(Ln.Pointer, Ln.Pointer.chain(vs, q), x => Some{Ln.Lane.with(l, r, Ln.Pointer.val(x))}, bs, rs)))

def variable(+r: U32, +t: Sx.Ty, x: Maybe<&2, U32>, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Ln.Lane.run(Sx.Ins.variable{r, t, x}, l, c, bs), Ln.Lane.run(Sx.Ins.variable{r, t, x}, l, c, rs), rs):
  match x:
    case None{}:
      same.on(Ln.Lane.declare(l, r, t, Ln.Ty.blank(t)), bs, rs)
    case Some{+y}:
      same.bind(Sx.Val, Ln.Lane.val(l, c, y), v => Ln.Stepped.on(Ln.Lane.declare(l, r, t, v), bs), v => Ln.Stepped.on(Ln.Lane.declare(l, r, t, v), rs), rs,
        v => same.on(Ln.Lane.declare(l, r, t, v), bs, rs))

# how long the array is, by the sizes of the buffers
def Long(q: Ln.Pointer, z: Tr.Tree<U32>) -> Maybe<&2, U32>:
  match q:
    case Ln.Pointer{Sx.Place.buffer{b, at}, Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{Some{s}}, _}}}:
      Maybe.bind(&2, U32, U32, Tr.Tree.get(U32, z, b), n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s))
    case _:
      None{}

def long.size(q: Maybe<&2, Mm.Buffer>, +at: U32, +s: U32) ->
  {Maybe.bind(&2, Mm.Buffer, U32, q, c => Ln.U32.over(U32.sub(Ln.U32.times4(Mm.Buffer.size(c)), at), s)) == Maybe.bind(&2, U32, U32, Ma.Size(q), n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s)) : Maybe<&2, U32>}:
  match q:
    case None{}:
      {==}
    case Some{_}:
      {==}

def long.at(+b: U32, +at: U32, +s: U32, +bs: Mm.Buffers) ->
  {Maybe.bind(&2, Mm.Buffer, U32, Mm.Buffers.at(bs, b), c => Ln.U32.over(U32.sub(Ln.U32.times4(Mm.Buffer.size(c)), at), s))
    == Maybe.bind(&2, U32, U32, Tr.Tree.get(U32, Ma.Sizes(bs), b), n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s)) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Maybe.bind(&2, Mm.Buffer, U32, Mm.Buffers.at(bs, b), c => Ln.U32.over(U32.sub(Ln.U32.times4(Mm.Buffer.size(c)), at), s)),
    Maybe.bind(&2, U32, U32, Ma.Size(Mm.Buffers.at(bs, b)), n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s)),
    Maybe.bind(&2, U32, U32, Tr.Tree.get(U32, Ma.Sizes(bs), b), n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s)), long.size(Mm.Buffers.at(bs, b), at, s),
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, n => Ln.U32.over(U32.sub(Ln.U32.times4(n), at), s)), Ma.Size(Mm.Buffers.at(bs, b)), Tr.Tree.get(U32, Ma.Sizes(bs), b),
      Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Ma.Sizes(bs), b), Ma.Size(Mm.Buffers.at(bs, b)), Ma.size.at(bs, b))))

def long(q: Ln.Pointer, +bs: Mm.Buffers) -> {Ln.Pointer.length(q, bs) == Long(q, Ma.Sizes(bs)) : Maybe<&2, U32>}:
  match q:
    case Ln.Pointer{Sx.Place.buffer{+b, +at}, Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{Some{+s}}, _}}}:
      long.at(b, at, s, bs)
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.group{Sx.Group.runtime{None{}}, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.group{Sx.Group.vector{_}, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.group{Sx.Group.array{_, _}, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.group{Sx.Group.struct{}, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.void{}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.bool{}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.int{_, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.float{}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.pointer{_, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.buffer{_, _}, Sx.Ty{_, Sx.Shape.function{_, _}}}:
      {==}
    case Ln.Pointer{Sx.Place.local{_, _}, _}:
      {==}

def long.same(+q: Ln.Pointer, +bs: Mm.Buffers, +rs: Mm.Buffers, +z: {Ma.Sizes(bs) == Ma.Sizes(rs) : Tr.Tree<U32>}) -> {Ln.Pointer.length(q, rs) == Ln.Pointer.length(q, bs) : Maybe<&2, U32>}:
  K.trans3(Maybe<&2, U32>, Ln.Pointer.length(q, rs), Long(q, Ma.Sizes(rs)), Long(q, Ma.Sizes(bs)), Ln.Pointer.length(q, bs), long(q, rs),
    Equal.cong(Tr.Tree<U32>, Maybe<&2, U32>, y => Long(q, y), Ma.Sizes(rs), Ma.Sizes(bs), Equal.sym(Tr.Tree<U32>, Ma.Sizes(bs), Ma.Sizes(rs), z)),
    Equal.sym(Maybe<&2, U32>, Ln.Pointer.length(q, bs), Long(q, Ma.Sizes(bs)), long(q, bs)))

def length(+r: U32, +t: Sx.Ty, +p: U32, +m: U32, +l: Ln.Lane, +c: Ln.Code, +bs: Mm.Buffers, +rs: Mm.Buffers, +z: {Ma.Sizes(bs) == Ma.Sizes(rs) : Tr.Tree<U32>}) ->
  Same(Ln.Lane.run(Sx.Ins.length{r, t, p, m}, l, c, bs), Ln.Lane.run(Sx.Ins.length{r, t, p, m}, l, c, rs), rs):
  same.bind(Ln.Pointer, Ln.Lane.pointer(l, c, p),
    q => Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Ln.Pointer.part(q, m), x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs))),
    q => Maybe.bind(&2, Ln.Pointer, Ln.Stepped, Ln.Pointer.part(q, m), x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, rs}, Ln.Pointer.length(x, rs))), rs,
    q => same.bind(Ln.Pointer, Ln.Pointer.part(q, m), x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs)),
      x => Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, rs}, Ln.Pointer.length(x, rs)), rs,
      x => (%Equal.sym(Maybe<&2, U32>, Ln.Pointer.length(x, rs), Ln.Pointer.length(x, bs), long.same(x, bs, rs, z)) :
        Same(Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs}, Ln.Pointer.length(x, bs)), Maybe.map(&2, U32, Ln.Stepped, n => Ln.Stepped{Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, rs}, _), rs);
        same.map(U32, Ln.Pointer.length(x, bs), n => Some{Ln.Lane.with(l, r, Vl.U32.val(n))}, bs, rs))))

# Variables
# ---------

def local.got(m: Maybe<&2, Sx.Val>, +l: Ln.Lane, +r: U32, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, bs}, m)),
    Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, rs}, m)), rs):
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def local.load(m: Maybe<&2, Sx.Val>, +path: List<&2, U32>, +l: Ln.Lane, +r: U32, +bs: Mm.Buffers, +rs: Mm.Buffers) ->
  Same(Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Maybe.bind(&2, Sx.Val, Ln.Got, m, x => Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, bs}, Vl.Val.at(path, x)))),
    Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Maybe.bind(&2, Sx.Val, Ln.Got, m, x => Maybe.map(&2, Sx.Val, Ln.Got, y => Ln.Got{y, rs}, Vl.Val.at(path, x)))), rs):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      local.got(Vl.Val.at(path, x), l, r, bs, rs)

def local.store(+v: U32, +path: List<&2, U32>, +x: Sx.Val, +l: Ln.Lane, +bs: Mm.Buffers, +rs: Mm.Buffers, +of: Sx.Ty, +s: Bool) ->
  Same(Ln.Pointer.store(Ln.Pointer{Sx.Place.local{v, path}, of}, x, l, bs, s), Ln.Pointer.store(Ln.Pointer{Sx.Place.local{v, path}, of}, x, l, rs, s), rs):
  same.bind(Sx.Val, Ln.Vars.at(Ln.Lane.vars(l), v), y => Maybe.map(&2, Sx.Val, Ln.Stepped, z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), v, z))}, bs}, Vl.Val.put(path, x, y)),
    y => Maybe.map(&2, Sx.Val, Ln.Stepped, z => Ln.Stepped{Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), v, z))}, rs}, Vl.Val.put(path, x, y)), rs,
    y => same.map(Sx.Val, Vl.Val.put(path, x, y), z => Some{Ln.Lane.with_vars(l, Ln.Vars.with(Ln.Lane.vars(l), v, z))}, bs, rs))

# Words
# -----

def fine.read(c: Mm.Cell, +a: U32, me: Mm.Self, +o: {Mm.Self.lane(me) == a : U32}, +h: Yes(Ma.Cell.fine(a, False{}, c))) -> {Mm.Cell.read(c, me, True{}) == Some{Al.Cell.read_by(c, me)} : Maybe<&2, Mm.Cell>}:
  match c me:
    case Mm.Cell{+ws, +rs, +y, Mm.Use.none{}, +l1, +l2} Mm.Self{+l, +n, +k}:
      Bo.pick.t(Maybe<&2, Mm.Cell>, Mm.Self.sees(Mm.Self{l, n, k}, True{}, ws) && (True{} || Mm.Lanes.only(l1, Mm.Self{l, n, k})),
        Some{Al.Cell.read_by(Mm.Cell{ws, rs, y, Mm.Use.none{}, l1, l2}, Mm.Self{l, n, k})}, None{},
        K.and.i(Mm.Self.sees(Mm.Self{l, n, k}, True{}, ws), True{}, Al.sees(l, n, k, ws, (%Equal.sym(U32, l, a, o) : Yes(Al.Stamps.own(_, ws)); K.and.l(Al.Stamps.own(a, ws), True{}, h))), {==}))
    case Mm.Cell{+ws, +rs, +y, Mm.Use.strict{}, +l1, +l2} Mm.Self{+l, +n, +k}:
      Bo.pick.t(Maybe<&2, Mm.Cell>, Mm.Self.sees(Mm.Self{l, n, k}, True{}, ws) && (True{} || Mm.Lanes.only(l1, Mm.Self{l, n, k})),
        Some{Al.Cell.read_by(Mm.Cell{ws, rs, y, Mm.Use.strict{}, l1, l2}, Mm.Self{l, n, k})}, None{},
        K.and.i(Mm.Self.sees(Mm.Self{l, n, k}, True{}, ws), True{}, Al.sees(l, n, k, ws, (%Equal.sym(U32, l, a, o) : Yes(Al.Stamps.own(_, ws)); K.and.l(Al.Stamps.own(a, ws), True{}, h))), {==}))
    case Mm.Cell{+ws, +rs, +y, Mm.Use.relaxed{}, +l1, +l2} Mm.Self{+l, +n, +k}:
      K.ff({None{} == Some{Al.Cell.read_by(Mm.Cell{ws, rs, y, Mm.Use.relaxed{}, l1, l2}, Mm.Self{l, n, k})} : Maybe<&2, Mm.Cell>}, K.and.r(Al.Stamps.own(a, ws), False{}, h))

def fine.own(c: Mm.Cell, +a: U32, +h: Yes(Ma.Cell.fine(a, True{}, c))) -> Yes(Al.Cell.own(a, c)):
  match c:
    case Mm.Cell{+ws, +rs, _, +u, _, _}:
      +q = K.and.r(Al.Stamps.own(a, ws), Al.Stamps.own(a, rs) && Al.Use.strict(u), h)
      K.and.i(Al.Stamps.own(a, ws) && Al.Stamps.own(a, rs), Al.Use.strict(u),
        K.and.i(Al.Stamps.own(a, ws), Al.Stamps.own(a, rs), K.and.l(Al.Stamps.own(a, ws), Al.Stamps.own(a, rs) && Al.Use.strict(u), h), K.and.l(Al.Stamps.own(a, rs), Al.Use.strict(u), q)),
        K.and.r(Al.Stamps.own(a, rs), Al.Use.strict(u), q))

def fine.write(+c: Mm.Cell, +a: U32, me: Mm.Self, +o: {Mm.Self.lane(me) == a : U32}, +h: Yes(Ma.Cell.fine(a, True{}, c))) -> {Mm.Cell.write(c, me, True{}) == Some{Al.Cell.written_by(c, me)} : Maybe<&2, Mm.Cell>}:
  match me:
    case Mm.Self{+l, +n, +k}:
      Al.cell.write(c, l, n, k, (%Equal.sym(U32, l, a, o) : Yes(Al.Cell.own(_, c)); fine.own(c, a, h)))

# the word i of the buffer d can be read, or written, by the lane me
def Loads(d: Mm.Buffer, i: U32, me: Mm.Self) -> Data:
  {Mm.Buffer.load(d, i, me, True{}) == Some{Mm.Read{Al.Buffer.read_by(d, i, me), Mm.Buffer.word(d, i)}} : Maybe<&2, Mm.Read>}

def Stores(d: Mm.Buffer, i: U32, w: Word(32n), me: Mm.Self) -> Data:
  {Mm.Buffer.store(d, i, w, me, True{}) == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}

def loads(+d: Mm.Buffer, +i: U32, +a: U32, +me: Mm.Self, +o: {Mm.Self.lane(me) == a : U32}, g: Yes(U32.is_lt(i, Mm.Buffer.size(d))), +h: Yes(Ma.Cell.fine(a, False{}, Mm.Buffer.cell(d, i)))) -> Loads(d, i, me):
  %Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(d)), True{}, g) :
    {Bool.pick(Maybe<&2, Mm.Read>, _, Maybe.bind(&2, Mm.Cell, Mm.Read, Mm.Cell.read(Mm.Buffer.cell(d, i), me, True{}), c => Some{Mm.Read{Mm.Buffer.with_cell(d, i, c), Mm.Buffer.word(d, i)}}), None{})
      == Some{Mm.Read{Al.Buffer.read_by(d, i, me), Mm.Buffer.word(d, i)}} : Maybe<&2, Mm.Read>}
  Equal.cong(Maybe<&2, Mm.Cell>, Maybe<&2, Mm.Read>, z => Maybe.bind(&2, Mm.Cell, Mm.Read, z, c => Some{Mm.Read{Mm.Buffer.with_cell(d, i, c), Mm.Buffer.word(d, i)}}),
    Mm.Cell.read(Mm.Buffer.cell(d, i), me, True{}), Some{Al.Cell.read_by(Mm.Buffer.cell(d, i), me)}, fine.read(Mm.Buffer.cell(d, i), a, me, o, h))

def stores(+d: Mm.Buffer, +i: U32, +w: Word(32n), +a: U32, +me: Mm.Self, +o: {Mm.Self.lane(me) == a : U32}, g: Yes(U32.is_lt(i, Mm.Buffer.size(d))), +h: Yes(Ma.Cell.fine(a, True{}, Mm.Buffer.cell(d, i)))) -> Stores(d, i, w, me):
  %Equal.sym(Bool, U32.is_lt(i, Mm.Buffer.size(d)), True{}, g) :
    {Bool.pick(Maybe<&2, Mm.Buffer>, _, Maybe.bind(&2, Mm.Cell, Mm.Buffer, Mm.Cell.write(Mm.Buffer.cell(d, i), me, True{}), c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(d, i, c), i, w)}), None{})
      == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}
  Equal.cong(Maybe<&2, Mm.Cell>, Maybe<&2, Mm.Buffer>, z => Maybe.bind(&2, Mm.Cell, Mm.Buffer, z, c => Some{Mm.Buffer.with_word(Mm.Buffer.with_cell(d, i, c), i, w)}),
    Mm.Cell.write(Mm.Buffer.cell(d, i), me, True{}), Some{Al.Cell.written_by(Mm.Buffer.cell(d, i), me)}, fine.write(Mm.Buffer.cell(d, i), a, me, o, h))

# as leaf, put_leaf, load.word and store.word of ../../Shader/proofs/steps.bend, where the lane is alone
def leaf(+d: Mm.Buffer, +i: U32, +me: Mm.Self, h: Loads(d, i, me), +f: Yes(U32.is_lt(i, 1073741824))) ->
  {Ln.Buffer.leaf(d, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), me, True{}) == Some{Ln.Loaded{Al.Buffer.read_by(d, i, me), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}:
  %Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) :
    {Ln.Buffer.leaf(d, Ln.Bits.w32{}, _, me, True{}) == Some{Ln.Loaded{Al.Buffer.read_by(d, i, me), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) :
    {Bool.pick(Maybe<&2, Ln.Loaded>, _, Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, Ln.U32.div4(Sp.Four(i)), me, True{}), r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), me, True{})), None{})
      == Some{Ln.Loaded{Al.Buffer.read_by(d, i, me), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) :
    {Maybe.bind(&2, Mm.Read, Ln.Loaded, Mm.Buffer.load(d, _, me, True{}), r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), me, True{})) == Some{Ln.Loaded{Al.Buffer.read_by(d, i, me), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}} : Maybe<&2, Ln.Loaded>}
  Equal.cong(Maybe<&2, Mm.Read>, Maybe<&2, Ln.Loaded>, z => Maybe.bind(&2, Mm.Read, Ln.Loaded, z, r => Ln.Loaded.of(Ln.Bits.w32{}, r, Sp.Four(i), me, True{})), Mm.Buffer.load(d, i, me, True{}),
    Some{Mm.Read{Al.Buffer.read_by(d, i, me), Mm.Buffer.word(d, i)}}, h)

def put_leaf(+d: Mm.Buffer, +i: U32, +w: Word(32n), +me: Mm.Self, h: Stores(d, i, w, me), +f: Yes(U32.is_lt(i, 1073741824))) ->
  {Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), me, True{}) == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}:
  %Equal.sym(U32, U32.add(Sp.Four(i), 0), Sp.Four(i), H.u32.add.zero(Sp.Four(i))) :
    {Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, _, me, True{}) == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}
  %Equal.sym(Bool, Ln.U32.fits(Sp.Four(i), 3), True{}, Sp.fits(i)) :
    {Bool.pick(Maybe<&2, Mm.Buffer>, _, Mm.Buffer.store(d, Ln.U32.div4(Sp.Four(i)), w, me, True{}), None{}) == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}
  %Equal.sym(U32, Ln.U32.div4(Sp.Four(i)), i, Sp.back(i, f)) : {Mm.Buffer.store(d, _, w, me, True{}) == Some{Al.Buffer.written_by(d, i, w, me)} : Maybe<&2, Mm.Buffer>}
  h

def load.word(+r: U32, +b: U32, +i: U32, +d: Mm.Buffer, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, m: {Ln.Lane.me(l) == me : Mm.Self}, e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>},
  h: Loads(d, i, me), f: Yes(U32.is_lt(i, 1073741824))) ->
  {Maybe.map(&2, Ln.Got, Ln.Stepped, g => Ln.Got.load(g, l, r), Ln.Pointer.load(Ln.Pointer{Sx.Place.buffer{b, Sp.Four(i)}, Tt.Ty.word()}, l, bs, True{}))
    == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))}} : Maybe<&2, Ln.Stepped>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.bind(&2, Mm.Buffer, Ln.Got, _, y => Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), y, Sp.Four(i), Ln.Lane.me(l), True{}))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), me, m) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Ln.Buffer.leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], d, Sp.Four(i), _, True{})))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Ln.Loaded>, Ln.Buffer.leaf(d, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), me, True{}),
    Some{Ln.Loaded{Al.Buffer.read_by(d, i, me), [Sx.Val.w32{Mm.Buffer.word(d, i)}]}}, leaf(d, i, me, h, f)) :
    {Maybe.map(&2, Ln.Got, Ln.Stepped, x => Ln.Got.load(x, l, r), Maybe.map(&2, Ln.Loaded, Ln.Got, z => Ln.Got.of(b, Tt.Ty.word(), bs, z),
      Maybe.bind(&2, Ln.Loaded, Ln.Loaded, _, +z => Maybe.map(&2, Ln.Loaded, Ln.Loaded, q => Ln.Loaded.then(z, q), Ln.Buffer.leaves(Nil{}, Ln.Loaded.buffer(z), Sp.Four(i), me, True{})))))
      == Some{Ln.Stepped{Some{Ln.Lane.with(l, r, Sx.Val.w32{Mm.Buffer.word(d, i)})}, Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, i, me))}} : Maybe<&2, Ln.Stepped>}
  {==}

def store.word(+b: U32, +i: U32, +w: Word(32n), +d: Mm.Buffer, +l: Ln.Lane, +bs: Mm.Buffers, +me: Mm.Self, m: {Ln.Lane.me(l) == me : Mm.Self}, e: {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>},
  h: Stores(d, i, w, me), f: Yes(U32.is_lt(i, 1073741824))) ->
  {Ln.Pointer.store(Ln.Pointer{Sx.Place.buffer{b, Sp.Four(i)}, Tt.Ty.word()}, Sx.Val.w32{w}, l, bs, True{}) == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, me))}} : Maybe<&2, Ln.Stepped>}:
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, e) :
    {Maybe.bind(&2, Mm.Buffer, Ln.Stepped, _, y => Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)},
      Ln.Buffer.put_leaves(Ln.Layout.of([Sx.Member{Tt.Ty.word(), None{}}]), Vl.Val.leaves([Sx.Val.w32{w}], Nil{}), y, Sp.Four(i), Ln.Lane.me(l), True{})))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, me))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Mm.Self, Ln.Lane.me(l), me, m) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)}, Ln.Buffer.put_leaves([Ln.Leaf{0, Sx.Shape.int{False{}, False{}}}], [Sx.Val.w32{w}], d, Sp.Four(i), _, True{}))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, me))}} : Maybe<&2, Ln.Stepped>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Ln.Buffer.put_leaf(d, Sx.Val.w32{w}, Ln.Bits.w32{}, U32.add(Sp.Four(i), 0), me, True{}), Some{Al.Buffer.written_by(d, i, w, me)}, put_leaf(d, i, w, me, h, f)) :
    {Maybe.map(&2, Mm.Buffer, Ln.Stepped, z => Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, z)}, Maybe.bind(&2, Mm.Buffer, Mm.Buffer, _, z => Ln.Buffer.put_leaves(Nil{}, Nil{}, z, Sp.Four(i), me, True{})))
      == Some{Ln.Stepped{Some{l}, Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, i, w, me))}} : Maybe<&2, Ln.Stepped>}
  {==}

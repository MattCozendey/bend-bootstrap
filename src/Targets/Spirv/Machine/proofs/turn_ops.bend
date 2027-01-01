# The operations of a turn that are as in ../impl.bend
# ===================================================
#
# A turn of ../group.bend is a head, a switch and a tail (./ks.bend, ./group_turn.bend). When its operation is none of Special, it touches what the turn of the machine touches.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ../impl.bend as Ma
import ./group_turn.bend as Gt
import ./ks.bend as Ks
import ./together.bend as T
import ./touches_seq.bend as Sq
import ./turn_same.bend as Ts

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mo() -> Data:
  Maybe<&2, Ma.Op>

# Which operation it is
# ---------------------

def Special(o: Ma.Op) -> Bool:
  match o:
    case Ma.Op.flo{_}:
      False{}
    case Ma.Op.eq{}:
      False{}
    case Ma.Op.lt{}:
      False{}
    case Ma.Op.kind{}:
      False{}
    case Ma.Op.high{}:
      False{}
    case Ma.Op.low{}:
      False{}
    case Ma.Op.near{}:
      False{}
    case Ma.Op.no{_}:
      False{}
    case Ma.Op.move{}:
      False{}
    case Ma.Op.add{}:
      False{}
    case Ma.Op.sub{}:
      False{}
    case Ma.Op.mul{}:
      False{}
    case Ma.Op.div{}:
      False{}
    case Ma.Op.mod{}:
      False{}
    case Ma.Op.and{}:
      False{}
    case Ma.Op.or{}:
      False{}
    case Ma.Op.xor{}:
      False{}
    case Ma.Op.shl{}:
      False{}
    case Ma.Op.shr{}:
      False{}
    case Ma.Op.ones{}:
      False{}
    case Ma.Op.zeros{}:
      False{}
    case Ma.Op.log{}:
      False{}
    case Ma.Op.nat_add{}:
      False{}
    case Ma.Op.nat_mul{}:
      False{}
    case Ma.Op.nat_sub{}:
      False{}
    case Ma.Op.tag{}:
      False{}
    case Ma.Op.half{}:
      False{}
    case Ma.Op.with_low{}:
      False{}
    case Ma.Op.slot{}:
      False{}
    case Ma.Op.plus{}:
      False{}
    case Ma.Op.minus{}:
      False{}
    case Ma.Op.span{}:
      False{}
    case Ma.Op.at{}:
      False{}
    case Ma.Op.words{}:
      False{}
    case Ma.Op.keep{}:
      False{}
    case Ma.Op.own{}:
      False{}
    case Ma.Op.cons{}:
      False{}
    case Ma.Op.snoc{}:
      False{}
    case Ma.Op.bool{}:
      False{}
    case Ma.Op.label{}:
      False{}
    case Ma.Op.build{}:
      False{}
    case Ma.Op.odd{}:
      False{}
    case Ma.Op.size{}:
      False{}
    case Ma.Op.load{}:
      False{}
    case Ma.Op.byte{}:
      False{}
    case Ma.Op.flat_get{}:
      True{}
    case Ma.Op.left{}:
      False{}
    case Ma.Op.right{}:
      False{}
    case Ma.Op.from{}:
      False{}
    case Ma.Op.count{}:
      False{}
    case Ma.Op.arr{}:
      False{}
    case Ma.Op.new{}:
      True{}
    case Ma.Op.move_two{}:
      False{}
    case Ma.Op.arg{}:
      False{}
    case Ma.Op.arg_two{}:
      False{}
    case Ma.Op.call_arg{}:
      False{}
    case Ma.Op.call_arg_two{}:
      False{}
    case Ma.Op.store{}:
      True{}
    case Ma.Op.put{}:
      True{}
    case Ma.Op.flat_set{}:
      True{}
    case Ma.Op.set{}:
      False{}
    case Ma.Op.cell{}:
      False{}
    case Ma.Op.cell_two{}:
      False{}
    case Ma.Op.go{}:
      True{}
    case Ma.Op.jump{}:
      False{}
    case Ma.Op.jump_one{}:
      True{}
    case Ma.Op.jump_two{}:
      True{}
    case Ma.Op.goto{}:
      False{}
    case Ma.Op.goto_one{}:
      True{}
    case Ma.Op.call{}:
      False{}
    case Ma.Op.call_one{}:
      False{}
    case Ma.Op.return{}:
      True{}
    case Ma.Op.host{}:
      True{}

# of the operations os, the first one with the number i, the one with the number k
def Found(os: List<&2, Ma.Op>, +i: U32, +k: U32) -> Mo():
  match os:
    case Nil{}:
      None{}
    case Con{o, rest}:
      Bool.pick(Mo(), U32.is_eq(i, k), Some{o}, Found(rest, U32.inc(i), k))

def Is.plain(m: Mo()) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{o}:
      Bool.not(Special(o))

def Numbered(os: List<&2, Ma.Op>, +i: U32) -> Bool:
  match os:
    case Nil{}:
      True{}
    case Con{o, rest}:
      U32.is_eq(Ma.Op.number(o), i) && Numbered(rest, U32.inc(i))

def number.if(b: Bool, +x: Ma.Op, +rest: List<&2, Ma.Op>, +i: U32, +k: U32, +o: Ma.Op, +e: {U32.is_eq(i, k) == b : Bool}, +q: Yes(U32.is_eq(Ma.Op.number(x), i) && Numbered(rest, U32.inc(i))), h: {Bool.pick(Mo(), b, Some{x}, Found(rest, U32.inc(i), k)) == Some{o} : Mo()}, f: {Found(rest, U32.inc(i), k) == Some{o} : Mo()} -> {Ma.Op.number(o) == k : U32}) -> {Ma.Op.number(o) == k : U32}:
  match b:
    case True{}:
      %K.some.inj(Ma.Op, x, o, h) : {Ma.Op.number(_) == k : U32}
      Equal.trans(U32, Ma.Op.number(x), i, k, Q.eq.of(Ma.Op.number(x), i, K.and.l(U32.is_eq(Ma.Op.number(x), i), Numbered(rest, U32.inc(i)), q)), Q.eq.of(i, k, e))
    case False{}:
      f(h)

def number.of(os: List<&2, Ma.Op>, +i: U32, +k: U32, +o: Ma.Op, +q: Yes(Numbered(os, i)), h: {Found(os, i, k) == Some{o} : Mo()}) -> {Ma.Op.number(o) == k : U32}:
  match os:
    case Nil{}:
      K.none.some(Ma.Op, {Ma.Op.number(o) == k : U32}, o, h)
    case Con{+x, +rest}:
      number.if(U32.is_eq(i, k), x, rest, i, k, o, {==}, q, h, g => number.of(rest, U32.inc(i), k, o, K.and.r(U32.is_eq(Ma.Op.number(x), i), Numbered(rest, U32.inc(i)), q), g))

# LEMMA
def number(+k: U32, +o: Ma.Op, +h: {Found(Ma.Ops.all(), 0, k) == Some{o} : Mo()}) -> {Ma.Op.number(o) == k : U32}:
  number.of(Ma.Ops.all(), 0, k, o, {==}, h)

# The same code
# -------------

def op.same(o: Ma.Op, h: Yes(Bool.not(Special(o)))) -> {G.Group.op(o) == Ma.Op.code(o) : Sh.Code}:
  match o:
    case Ma.Op.flo{+p}:
      {==}
    case Ma.Op.eq{}:
      {==}
    case Ma.Op.lt{}:
      {==}
    case Ma.Op.kind{}:
      {==}
    case Ma.Op.high{}:
      {==}
    case Ma.Op.low{}:
      {==}
    case Ma.Op.near{}:
      {==}
    case Ma.Op.no{+p}:
      {==}
    case Ma.Op.move{}:
      {==}
    case Ma.Op.add{}:
      {==}
    case Ma.Op.sub{}:
      {==}
    case Ma.Op.mul{}:
      {==}
    case Ma.Op.div{}:
      {==}
    case Ma.Op.mod{}:
      {==}
    case Ma.Op.and{}:
      {==}
    case Ma.Op.or{}:
      {==}
    case Ma.Op.xor{}:
      {==}
    case Ma.Op.shl{}:
      {==}
    case Ma.Op.shr{}:
      {==}
    case Ma.Op.ones{}:
      {==}
    case Ma.Op.zeros{}:
      {==}
    case Ma.Op.log{}:
      {==}
    case Ma.Op.nat_add{}:
      {==}
    case Ma.Op.nat_mul{}:
      {==}
    case Ma.Op.nat_sub{}:
      {==}
    case Ma.Op.tag{}:
      {==}
    case Ma.Op.half{}:
      {==}
    case Ma.Op.with_low{}:
      {==}
    case Ma.Op.slot{}:
      {==}
    case Ma.Op.plus{}:
      {==}
    case Ma.Op.minus{}:
      {==}
    case Ma.Op.span{}:
      {==}
    case Ma.Op.at{}:
      {==}
    case Ma.Op.words{}:
      {==}
    case Ma.Op.keep{}:
      {==}
    case Ma.Op.own{}:
      {==}
    case Ma.Op.cons{}:
      {==}
    case Ma.Op.snoc{}:
      {==}
    case Ma.Op.bool{}:
      {==}
    case Ma.Op.label{}:
      {==}
    case Ma.Op.build{}:
      {==}
    case Ma.Op.odd{}:
      {==}
    case Ma.Op.size{}:
      {==}
    case Ma.Op.load{}:
      {==}
    case Ma.Op.byte{}:
      {==}
    case Ma.Op.flat_get{}:
      K.ff({G.Group.op(Ma.Op.flat_get{}) == Ma.Op.code(Ma.Op.flat_get{}) : Sh.Code}, h)
    case Ma.Op.left{}:
      {==}
    case Ma.Op.right{}:
      {==}
    case Ma.Op.from{}:
      {==}
    case Ma.Op.count{}:
      {==}
    case Ma.Op.arr{}:
      {==}
    case Ma.Op.new{}:
      K.ff({G.Group.op(Ma.Op.new{}) == Ma.Op.code(Ma.Op.new{}) : Sh.Code}, h)
    case Ma.Op.move_two{}:
      {==}
    case Ma.Op.arg{}:
      {==}
    case Ma.Op.arg_two{}:
      {==}
    case Ma.Op.call_arg{}:
      {==}
    case Ma.Op.call_arg_two{}:
      {==}
    case Ma.Op.store{}:
      K.ff({G.Group.op(Ma.Op.store{}) == Ma.Op.code(Ma.Op.store{}) : Sh.Code}, h)
    case Ma.Op.put{}:
      K.ff({G.Group.op(Ma.Op.put{}) == Ma.Op.code(Ma.Op.put{}) : Sh.Code}, h)
    case Ma.Op.flat_set{}:
      K.ff({G.Group.op(Ma.Op.flat_set{}) == Ma.Op.code(Ma.Op.flat_set{}) : Sh.Code}, h)
    case Ma.Op.set{}:
      {==}
    case Ma.Op.cell{}:
      {==}
    case Ma.Op.cell_two{}:
      {==}
    case Ma.Op.go{}:
      K.ff({G.Group.op(Ma.Op.go{}) == Ma.Op.code(Ma.Op.go{}) : Sh.Code}, h)
    case Ma.Op.jump{}:
      {==}
    case Ma.Op.jump_one{}:
      K.ff({G.Group.op(Ma.Op.jump_one{}) == Ma.Op.code(Ma.Op.jump_one{}) : Sh.Code}, h)
    case Ma.Op.jump_two{}:
      K.ff({G.Group.op(Ma.Op.jump_two{}) == Ma.Op.code(Ma.Op.jump_two{}) : Sh.Code}, h)
    case Ma.Op.goto{}:
      {==}
    case Ma.Op.goto_one{}:
      K.ff({G.Group.op(Ma.Op.goto_one{}) == Ma.Op.code(Ma.Op.goto_one{}) : Sh.Code}, h)
    case Ma.Op.call{}:
      {==}
    case Ma.Op.call_one{}:
      {==}
    case Ma.Op.return{}:
      K.ff({G.Group.op(Ma.Op.return{}) == Ma.Op.code(Ma.Op.return{}) : Sh.Code}, h)
    case Ma.Op.host{}:
      K.ff({G.Group.op(Ma.Op.host{}) == Ma.Op.code(Ma.Op.host{}) : Sh.Code}, h)

def Same(+os: List<&2, Ma.Op>, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> Data:
  K.P2({Sq.Of(G.Group.cases(os), k, i, vs, v) == Sq.Of(Ma.Ops.cases(os), k, i, vs, v) : T.Touches()}, {Me.Code.run(G.Group.cases(os), 0, k, i, vs, v) == Me.Code.run(Ma.Ops.cases(os), 0, k, i, vs, v) : End()})

def same.if(b: Bool, +o: Ma.Op, +rest: List<&2, Ma.Op>, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +h: Yes(Is.plain(Bool.pick(Mo(), b, Some{o}, Found(rest, U32.inc(i), k)))), f: Yes(Is.plain(Found(rest, U32.inc(i), k))) -> Same(rest, k, U32.inc(i), vs, v)) ->
  K.P2({Bool.pick(T.Touches(), b, Sq.Of(G.Group.op(o), k, i, vs, v), Sq.Of(G.Group.cases(rest), k, U32.inc(i), vs, v)) == Bool.pick(T.Touches(), b, Sq.Of(Ma.Op.code(o), k, i, vs, v), Sq.Of(Ma.Ops.cases(rest), k, U32.inc(i), vs, v)) : T.Touches()},
    {Bool.pick(End(), b, Me.Code.run(G.Group.op(o), 0, k, i, vs, v), Me.Code.run(G.Group.cases(rest), 0, k, U32.inc(i), vs, v)) == Bool.pick(End(), b, Me.Code.run(Ma.Op.code(o), 0, k, i, vs, v), Me.Code.run(Ma.Ops.cases(rest), 0, k, U32.inc(i), vs, v)) : End()}):
  match b:
    case True{}:
      (Equal.cong(Sh.Code, T.Touches(), c => Sq.Of(c, k, i, vs, v), G.Group.op(o), Ma.Op.code(o), op.same(o, h)), Equal.cong(Sh.Code, End(), c => Me.Code.run(c, 0, k, i, vs, v), G.Group.op(o), Ma.Op.code(o), op.same(o, h)))
    case False{}:
      f(h)

def same(os: List<&2, Ma.Op>, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, h: Yes(Is.plain(Found(os, i, k)))) -> Same(os, k, i, vs, v):
  match os:
    case Nil{}:
      ({==}, {==})
    case Con{+o, +rest}:
      same.if(U32.is_eq(i, k), o, rest, k, i, vs, v, h, g => same(rest, k, U32.inc(i), vs, v, g))

# The tail
# --------

def fork.no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +x: U32, +e: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == False{} : Bool}) ->
  {Sq.Of(Sh.Code.if{t, a, b, d}, 0, 0, vs, v) == T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(b, 0, 0, vs, v), T.After(Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Sq.Of(d, 0, 0, ws, cs)))) : T.Touches()}:
  +R = T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(b, 0, 0, vs, v), T.After(Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Sq.Of(d, 0, 0, ws, cs))))
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, v), Some{x}, e) : {T.Both(T.Exp.touches(t, 0, vs, v), T.Next(_, +y => T.Both(Bool.pick(T.Touches(), U32.is_ne(y, 0), Sq.Of(a, 0, 0, vs, v), Sq.Of(b, 0, 0, vs, v)), T.After(Bool.pick(End(), U32.is_ne(y, 0), Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Sq.Of(d, 0, 0, ws, cs))))) == R : T.Touches()}
  %Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Bool.pick(T.Touches(), _, Sq.Of(a, 0, 0, vs, v), Sq.Of(b, 0, 0, vs, v)), T.After(Bool.pick(End(), _, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Sq.Of(d, 0, 0, ws, cs)))) == R : T.Touches()}
  {==}

def fork.yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +x: U32, +e: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == True{} : Bool}) ->
  {Sq.Of(Sh.Code.if{t, a, b, d}, 0, 0, vs, v) == T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(a, 0, 0, vs, v), T.After(Me.Code.run(a, 0, 0, 0, vs, v), ws => cs => Sq.Of(d, 0, 0, ws, cs)))) : T.Touches()}:
  +R = T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(a, 0, 0, vs, v), T.After(Me.Code.run(a, 0, 0, 0, vs, v), ws => cs => Sq.Of(d, 0, 0, ws, cs))))
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, v), Some{x}, e) : {T.Both(T.Exp.touches(t, 0, vs, v), T.Next(_, +y => T.Both(Bool.pick(T.Touches(), U32.is_ne(y, 0), Sq.Of(a, 0, 0, vs, v), Sq.Of(b, 0, 0, vs, v)), T.After(Bool.pick(End(), U32.is_ne(y, 0), Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Sq.Of(d, 0, 0, ws, cs))))) == R : T.Touches()}
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, q) : {T.Both(T.Exp.touches(t, 0, vs, v), T.Both(Bool.pick(T.Touches(), _, Sq.Of(a, 0, 0, vs, v), Sq.Of(b, 0, 0, vs, v)), T.After(Bool.pick(End(), _, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Sq.Of(d, 0, 0, ws, cs)))) == R : T.Touches()}
  {==}

def run.no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +x: U32, +e: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Maybe<&2, U32>}, +q: {U32.is_ne(x, 0) == False{} : Bool}) ->
  {Me.Code.run(Sh.Code.if{t, a, b, d}, 0, 0, 0, vs, v) == Me.St.then(Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs)) : End()}:
  +R = Me.St.then(Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs))
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, v), Some{x}, e) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs))) == R : End()}
  %Equal.sym(Bool, U32.is_ne(x, 0), False{}, q) : {Me.St.then(Bool.pick(End(), _, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs)) == R : End()}
  {==}

def Var(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Tested() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Calls() -> Sh.Code:
  G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())

def Call.test() -> Sh.Exp:
  Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again()))

def call.no(+ws: Vs(), +w: Mm.Buffers, +g: Var(ws, G.Goes(), 0), +a: Var(ws, G.Again(), 0)) -> {Me.Exp.eval(Call.test(), 0, ws, w) == Some{0} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Goes(), 0), Some{0}, g) : {Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Me.At(U32, ws, G.Again(), 0), y => Me.Bin.eval(Sh.Bin.or{}, x, y))) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Again(), 0), Some{0}, a) : {Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.or{}, 0, y)) == Some{0} : Maybe<&2, U32>}
  {==}

# LEMMA: nothing of the forks is to do
def tail(+ws: Vs(), +w: Mm.Buffers, +g: Var(ws, G.Goes(), 0), +a: Var(ws, G.Again(), 0)) -> {Sq.Of(Gt.Group.tail(), 0, 0, ws, w) == Sq.Of(Tested(), 0, 0, ws, w) : T.Touches()}:
  +W = G.When(Call.test(), Calls())
  +e = call.no(ws, w, g, a)
  %Equal.sym(T.Touches(), Sq.Of(W, 0, 0, ws, w), Nil{}, fork.no(Call.test(), Calls(), Ma.End(), Ma.End(), ws, w, 0, e, {==})) : {T.Both(_, T.After(Me.Code.run(W, 0, 0, 0, ws, w), us => u => Sq.Of(Tested(), 0, 0, us, u))) == Sq.Of(Tested(), 0, 0, ws, w) : T.Touches()}
  %Equal.sym(End(), Me.Code.run(W, 0, 0, 0, ws, w), Some{Me.St{ws, w}}, run.no(Call.test(), Calls(), Ma.End(), Ma.End(), ws, w, 0, e, {==})) : {T.Both(Nil{}, T.After(_, us => u => Sq.Of(Tested(), 0, 0, us, u))) == Sq.Of(Tested(), 0, 0, ws, w) : T.Touches()}
  {==}

# The switch
# ----------

def Which() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def choice(+cs: Sh.Code, +d: Sh.Code, +xs: Vs(), +u: Mm.Buffers, +n: U32, +e: {Me.Exp.eval(Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}) ->
  {Sq.Of(Sh.Code.switch{Which(), cs, d}, 0, 0, xs, u) == T.Both(Sq.Of(cs, n, 0, xs, u), T.After(Me.Code.run(cs, 0, n, 0, xs, u), ws => w => Sq.Of(d, 0, 0, ws, w))) : T.Touches()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Which(), 0, xs, u), Some{n}, e) : {T.Both(T.Exp.touches(Which(), 0, xs, u), T.Next(_, +x => T.Both(Sq.Of(cs, x, 0, xs, u), T.After(Me.Code.run(cs, 0, x, 0, xs, u), ws => w => Sq.Of(d, 0, 0, ws, w))))) == T.Both(Sq.Of(cs, n, 0, xs, u), T.After(Me.Code.run(cs, 0, n, 0, xs, u), ws => w => Sq.Of(d, 0, 0, ws, w))) : T.Touches()}
  {==}

def kept(+j: U32, +xs: Vs(), +u: Mm.Buffers, +n: U32, +ws: Vs(), +w: Mm.Buffers, +x: U32, +k: Yes(Ts.Code.keeps(Ma.Ops.cases(Ma.Ops.all()), j)), +r: {Me.Code.run(Ma.Ops.cases(Ma.Ops.all()), 0, n, 0, xs, u) == Some{Me.St{ws, w}} : End()}, +h: Var(xs, j, x)) -> Var(ws, j, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, j, 0), Me.At(U32, xs, j, 0), Some{x}, Ts.stays(Ma.Ops.cases(Ma.Ops.all()), n, 0, j, xs, u, Me.St{ws, w}, k, r), h)

def behind(m: End(), +xs: Vs(), +u: Mm.Buffers, +n: U32, +e: {Me.Code.run(Ma.Ops.cases(Ma.Ops.all()), 0, n, 0, xs, u) == m : End()}, +g: Var(xs, G.Goes(), 0), +a: Var(xs, G.Again(), 0)) -> {T.After(m, ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w)) == T.After(m, ws => w => Sq.Of(Tested(), 0, 0, ws, w)) : T.Touches()}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+ws, +w}}:
      tail(ws, w, kept(G.Goes(), xs, u, n, ws, w, 0, {==}, e, g), kept(G.Again(), xs, u, n, ws, w, 0, {==}, e, a))

# LEMMA. The turn behind its head, when its operation is not Special
def plain(+xs: Vs(), +u: Mm.Buffers, +n: U32, +e: {Me.Exp.eval(Which(), 0, xs, u) == Some{n} : Maybe<&2, U32>}, +h: Yes(Is.plain(Found(Ma.Ops.all(), 0, n))), +g: Var(xs, G.Goes(), 0), +a: Var(xs, G.Again(), 0)) -> {Sq.Of(Gt.Group.sw(), 0, 0, xs, u) == Sq.Of(Ks.Turn.sw(), 0, 0, xs, u) : T.Touches()}:
  +A = G.Group.cases(Ma.Ops.all())
  +B = Ma.Ops.cases(Ma.Ops.all())
  +s = same(Ma.Ops.all(), n, 0, xs, u, h)
  +e1 = {K.p2.fst({Sq.Of(A, n, 0, xs, u) == Sq.Of(B, n, 0, xs, u) : T.Touches()}, {Me.Code.run(A, 0, n, 0, xs, u) == Me.Code.run(B, 0, n, 0, xs, u) : End()}, s) : {Sq.Of(A, n, 0, xs, u) == Sq.Of(B, n, 0, xs, u) : T.Touches()}}
  +e2 = {K.p2.snd({Sq.Of(A, n, 0, xs, u) == Sq.Of(B, n, 0, xs, u) : T.Touches()}, {Me.Code.run(A, 0, n, 0, xs, u) == Me.Code.run(B, 0, n, 0, xs, u) : End()}, s) : {Me.Code.run(A, 0, n, 0, xs, u) == Me.Code.run(B, 0, n, 0, xs, u) : End()}}
  Equal.trans(T.Touches(), Sq.Of(Gt.Group.sw(), 0, 0, xs, u), T.Both(Sq.Of(A, n, 0, xs, u), T.After(Me.Code.run(A, 0, n, 0, xs, u), ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w))), Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), choice(A, Gt.Group.tail(), xs, u, n, e),
    Equal.sym(T.Touches(), Sq.Of(Ks.Turn.sw(), 0, 0, xs, u), T.Both(Sq.Of(A, n, 0, xs, u), T.After(Me.Code.run(A, 0, n, 0, xs, u), ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w))),
      (%Equal.sym(T.Touches(), Sq.Of(A, n, 0, xs, u), Sq.Of(B, n, 0, xs, u), e1) : {Sq.Of(Ks.Turn.sw(), 0, 0, xs, u) == T.Both(_, T.After(Me.Code.run(A, 0, n, 0, xs, u), ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w))) : T.Touches()};
       %Equal.sym(End(), Me.Code.run(A, 0, n, 0, xs, u), Me.Code.run(B, 0, n, 0, xs, u), e2) : {Sq.Of(Ks.Turn.sw(), 0, 0, xs, u) == T.Both(Sq.Of(B, n, 0, xs, u), T.After(_, ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w))) : T.Touches()};
       %Equal.sym(T.Touches(), T.After(Me.Code.run(B, 0, n, 0, xs, u), ws => w => Sq.Of(Gt.Group.tail(), 0, 0, ws, w)), T.After(Me.Code.run(B, 0, n, 0, xs, u), ws => w => Sq.Of(Tested(), 0, 0, ws, w)), behind(Me.Code.run(B, 0, n, 0, xs, u), xs, u, n, {==}, g, a)) :
         {Sq.Of(Ks.Turn.sw(), 0, 0, xs, u) == T.Both(Sq.Of(B, n, 0, xs, u), _) : T.Touches()};
       choice(B, Tested(), xs, u, n, e))))

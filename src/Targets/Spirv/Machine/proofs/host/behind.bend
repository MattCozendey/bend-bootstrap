import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Shared/proofs/u32.bend as U
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/lane.bend as Ln
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/shared/tree.bend as Tr
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/exp.bend as X
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as Ss
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../together.bend as T
import ../touched.bend as To
import ../writes.bend as W
import ../may_loose.bend as My
import ../may_wide.bend as Wd
import ../left.bend as Lf
import ./model.bend as M
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./sure.bend as Su
import ./may.bend as Hm
import ./loads.bend as Ld

# The words of control after the frames
# =====================================
#
# LEMMA steps: when each turn of a run touches only the words of control that it may (./may.bend), a word after the frames stays as the host gave it first. The host writes the words 0, 2
# and 4 of control, and gives it more pages; a word that comes with them has been there before its buffer grew (Lf.Raw).
#
# two: the word 4 of the code, the size of the frames. j: the word after them. r: what it was

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Stay(m: Mm.Buffers, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd()) -> Data:
  K.P2({Lf.Raw(m, 0, j) == r : Lf.Wd()}, {Lf.Raw(m, 3, 4) == Some{two} : Lf.Wd()})

def Size(vs: List<&2, U32>, +two: Word(Nu.n32())) -> Data:
  {Me.At(U32, vs, Ma.Two(), 0) == Some{U32{two}} : Maybe<&2, U32>}

def Keep(c: M.Cfg, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd()) -> Data:
  match c:
    case M.Cfg.on{vs, m, _, _}:
      K.P2(Stay(m, two, j, r), Size(vs, two))
    case _:
      Unit

def Past(+two: Word(Nu.n32()), +j: U32) -> Data:
  Lf.Past(U32{two}, j)

# Code
# ----

def Ends(y: Maybe<&2, Me.St>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd()) -> Data:
  match y:
    case None{}:
      Unit
    case Some{Me.St{_, d}}:
      Stay(d, two, j, r)

def ends.of(y: Maybe<&2, Me.St>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), h: Lf.Left(y, 0, j, r), g: Lf.Left(y, 3, 4, Some{two})) -> Ends(y, two, j, r):
  match y h g:
    case None{} _ _:
      Unit{}
    case Some{Me.St{_, _}} h0 g0:
      (h0, g0)

def code(+c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r), +f: Yes(Lf.All.spare(T.Code.touches(c, 0, 0, 0, vs, m), 0, j)), +l: Yes(To.Code.leaves(c, Nil{})), +q: Yes(Lf.Sites.spare(To.Code.sites(c, Nil{}), 3))) ->
  Ends(Me.Code.run(c, 0, 0, 0, vs, m), two, j, r):
  +ts = T.Code.touches(c, 0, 0, 0, vs, m)
  ends.of(Me.Code.run(c, 0, 0, 0, vs, m), two, j, r,
    Lf.code(c, 0, 0, 0, vs, m, 0, j, r, f, K.p2.fst({Lf.Raw(m, 0, j) == r : Lf.Wd()}, {Lf.Raw(m, 3, 4) == Some{two} : Lf.Wd()}, s)),
    Lf.code(c, 0, 0, 0, vs, m, 3, 4, Some{two}, Lf.sites(ts, To.Code.sites(c, Nil{}), Nil{}, 0, vs, 3, 4, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, m, l, Unit{}), q), K.p2.snd({Lf.Raw(m, 0, j) == r : Lf.Wd()}, {Lf.Raw(m, 3, 4) == Some{two} : Lf.Wd()}, s)))

# a turn leaves the size of the frames
def turn.size(+vs: List<&2, U32>, +m: Mm.Buffers, +ws: List<&2, U32>, +d: Mm.Buffers, +two: Word(Nu.n32()), e: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>}, h: Size(vs, two)) -> Size(ws, two):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, Ma.Two(), 0), Me.At(U32, vs, Ma.Two(), 0), Some{U32{two}},
    Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Me.At(U32, ws, Ma.Two(), 0),
      K.p2.fst({Me.At(U32, vs, Ma.Two(), 0) == Me.At(U32, ws, Ma.Two(), 0) : Maybe<&2, U32>}, Unit, To.kept(Ma.Turn(), 0, 0, 0, [Ma.Two()], vs, vs, m, Me.St{ws, d}, e, {==}, To.kept.all([Ma.Two()], vs)))), h)

def turn.on(y: Maybe<&2, Me.St>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +e: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == y : Maybe<&2, Me.St>}, h: Ends(y, two, j, r), z: Size(vs, two)) -> Keep(M.On(y, b, q), two, j, r):
  match y e h:
    case None{} _ _:
      Unit{}
    case Some{Me.St{+ws, +d}} e0 h0:
      (h0, turn.size(vs, m, ws, d, two, e0, z))

def turn(b: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r), +z: Size(vs, two), +f: Yes(Su.Turn.may(vs, m, q))) -> Keep(M.Turn(b, vs, m, q), two, j, r):
  match b:
    case 0n:
      Unit{}
    case 1n++n:
      turn.on(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m), vs, m, n, q, two, j, r, {==},
        code(Ma.Turn(), vs, m, two, j, r, p, s, Lf.past(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), U32{two}, j, p, (%z : Yes(Wd.Touches.may(Maybe.default(&2, U32, _, 0), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m))); Su.touches(vs, m, q, f))), {==}, {==}), z)

# The host writes control
# -----------------------

def spirv.word(x: U32, +d: Mm.Buffer, +n: U32) -> {Sv.Spirv.with_word(d, n, x) == Mm.Buffer.with_word(d, n, Me.Word.of(x)) : Mm.Buffer}:
  match x:
    case U32{_}:
      {==}

def control.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +n: U32, +x: U32, +b: U32, +j: U32, +e: {Mm.Buffers.at(m, 0) == a : Maybe<&2, Mm.Buffer>}, +h: Yes(Bool.not(U32.is_eq(b, 0) && U32.is_eq(j, n)))) ->
  {Lf.Raw(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, d => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(d, n, x)), a), m), b, j) == Lf.Raw(m, b, j) : Lf.Wd()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Mm.Buffer, Sv.Spirv.with_word(d, n, x), Mm.Buffer.with_word(d, n, Me.Word.of(x)), spirv.word(x, d, n)) : {Lf.Raw(Mm.Buffers.with(m, 0, _), b, j) == Lf.Raw(m, b, j) : Lf.Wd()}
      Lf.put.raw(U32.is_eq(b, 0), m, 0, n, Me.Word.of(x), d, b, j, e, {==}, h)

def low.if(q: Bool, +two: Word(Nu.n32()), +j: U32, +n: U32, +e: {U32.is_eq(j, n) == q : Bool}, +p: Past(two, j), +l: Yes(U32.is_lt(n, 128))) -> Yes(Bool.not(q)):
  match q:
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, U32.is_lt(j, 128) || U32.is_lt(j, My.End(U32{two})), False{}, Equal.sym(Bool, U32.is_lt(j, 128) || U32.is_lt(j, My.End(U32{two})), True{},
        My.or.l(U32.is_lt(j, 128), U32.is_lt(j, My.End(U32{two})), (%Equal.sym(U32, j, n, U.u32.eq(j, n, e)) : Yes(U32.is_lt(_, 128)); l))), p))
    case False{}:
      {==}

def control(+m: Mm.Buffers, +n: U32, +x: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +l: Yes(U32.is_lt(n, 128)), s: Stay(m, two, j, r)) -> Stay(Sv.Spirv.with_control(m, n, x), two, j, r):
  (h, g) = s
  (Equal.trans(Lf.Wd(), Lf.Raw(Sv.Spirv.with_control(m, n, x), 0, j), Lf.Raw(m, 0, j), r, control.of(Mm.Buffers.at(m, 0), m, n, x, 0, j, {==}, low.if(U32.is_eq(j, n), two, j, n, {==}, p, l)), h),
   Equal.trans(Lf.Wd(), Lf.Raw(Sv.Spirv.with_control(m, n, x), 3, 4), Lf.Raw(m, 3, 4), Some{two}, control.of(Mm.Buffers.at(m, 0), m, n, x, 3, 4, {==}, {==}), g))

# The start of a dispatch
# -----------------------

def raw.if(b: Bool, +w: Word(Nu.n32()), +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{U32{w}}, None{}) == Some{x} : Maybe<&2, U32>}) -> {U32{w} == x : U32}:
  match b h:
    case True{} h0:
      K.some.inj(U32, U32{w}, x, h0)
    case False{} h0:
      K.none.some(U32, {U32{w} == x : U32}, x, h0)

# what is read is what is there
def raw.read(a: Maybe<&2, Mm.Buffer>, +i: U32, +x: U32, +two: Word(Nu.n32()), h: {Maybe.bind(&2, Mm.Buffer, U32, a, d => Me.Read.of(d, i)) == Some{x} : Maybe<&2, U32>}, g: {Lf.Raw.of(a, i) == Some{two} : Lf.Wd()}) -> {x == U32{two} : U32}:
  match a h g:
    case None{} h0 _:
      K.none.some(U32, {x == U32{two} : U32}, x, h0)
    case Some{+d} h0 +g0:
      %K.some.inj(Word(Nu.n32()), Mm.Buffer.word(d, i), two, g0) : {x == U32{_} : U32}
      Equal.sym(U32, U32{Mm.Buffer.word(d, i)}, x, raw.if(Me.Has(d, i), Mm.Buffer.word(d, i), x, h0))

def Rest2() -> Sh.Code:
  Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)),
    Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))))))

def Rest1() -> Sh.Code:
  Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Rest2())

def Vs0() -> List<&2, U32>:
  Me.With(U32, Ss.Zeros(28n), Ma.Run(), 0, 1)

# the machine reads the size of the frames from the code
def load.size(+m: Mm.Buffers, +ws: List<&2, U32>, +d: Mm.Buffers, +two: Word(Nu.n32()), +g: {Lf.Raw(m, 3, 4) == Some{two} : Lf.Wd()}, e: {M.Load(m) == Some{Me.St{ws, d}} : Maybe<&2, Me.St>}) -> Size(ws, two):
  C.ran(Size(ws, two), Me.Code.run(Ma.Machine.resume(Sh.Exp.at{0, Ma.K(2)}), 0, 0, 0, Ss.Zeros(28n), m), us => cs => Me.Code.run(Ma.End(), 0, 0, 0, us, cs), Me.St{ws, d}, e, +us => +cs => h => q =>
    X.given(U32, Me.St, Size(ws, two), Me.Exp.eval(Sh.Exp.at{0, Ma.K(2)}, 0, Vs0(), m), x => Me.Code.run(Rest1(), 0, 0, 0, Me.With(U32, Vs0(), Ma.Left(), 0, x), m), Me.St{us, cs}, h, +left => _ => h1 =>
      X.given(U32, Me.St, Size(ws, two), Me.Exp.eval(Sh.Exp.at{3, Ma.K(4)}, 0, Me.With(U32, Vs0(), Ma.Left(), 0, left), m), x => Me.Code.run(Rest2(), 0, 0, 0, Me.With(U32, Me.With(U32, Vs0(), Ma.Left(), 0, left), Ma.Two(), 0, x), m), Me.St{us, cs}, h1, +x => +r3 => h2 =>
        +vs = Me.With(U32, Me.With(U32, Vs0(), Ma.Left(), 0, left), Ma.Two(), 0, x)
        %Equal.cong(Me.St, List<&2, U32>, s => C.St.vs(s), Me.St{us, cs}, Me.St{ws, d}, K.some.inj(Me.St, Me.St{us, cs}, Me.St{ws, d}, q)) : Size(_, two)
        Equal.trans(Maybe<&2, U32>, Me.At(U32, us, Ma.Two(), 0), Me.At(U32, vs, Ma.Two(), 0), Some{U32{two}},
          Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Two(), 0), Me.At(U32, us, Ma.Two(), 0),
            K.p2.fst({Me.At(U32, vs, Ma.Two(), 0) == Me.At(U32, us, Ma.Two(), 0) : Maybe<&2, U32>}, Unit, To.kept(Rest2(), 0, 0, 0, [Ma.Two()], vs, vs, m, Me.St{us, cs}, h2, {==}, To.kept.all([Ma.Two()], vs)))),
          Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, x, U32{two}, raw.read(Mm.Buffers.at(m, 3), 4, x, two, r3, g))))))

def load.on(y: Maybe<&2, Me.St>, +m: Mm.Buffers, +b: Nat, +q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +e: {M.Load(m) == y : Maybe<&2, Me.St>}, k: Ld.Keeps(y, m), +s: Stay(m, two, j, r)) -> Keep(M.On(y, b, q), two, j, r):
  match y e k:
    case None{} _ _:
      Unit{}
    case Some{Me.St{+ws, +d}} e0 k0:
      ((%Equal.sym(Mm.Buffers, d, m, k0) : Stay(_, two, j, r); s), load.size(m, ws, d, two, K.p2.snd({Lf.Raw(m, 0, j) == r : Lf.Wd()}, {Lf.Raw(m, 3, 4) == Some{two} : Lf.Wd()}, s), e0))

def next.pick(z: Bool, +m: Mm.Buffers, +b: Nat, +q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +s: Stay(m, two, j, r)) -> Keep(Bool.pick(M.Cfg, z, M.On(M.Load(m), b, q), M.Cfg.bad{}), two, j, r):
  match z:
    case True{}:
      load.on(M.Load(m), m, b, q, two, j, r, {==}, Ld.loads(m), s)
    case False{}:
      Unit{}

# LEMMA: the start of a dispatch
def next(+m: Mm.Buffers, q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Keep(M.Next(m, q), two, j, r):
  match q:
    case M.Rest{+ts, +gs, +xs, +qs}:
      +t = Sv.Spirv.turn(ts)
      next.pick(U32.is_eq(Sv.Spirv.control(m, 1), 0), M.Ready(m, t), 1n+t, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, two, j, r,
        control(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), two, j, r, p, {==}, control(m, 0, 0, two, j, r, p, {==}, s)))

# What the host does
# ------------------

def Stays(y: Maybe<&2, Mm.Buffers>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd()) -> Data:
  match y:
    case None{}:
      Unit
    case Some{d}:
      Stay(d, two, j, r)

def next.if(y: Maybe<&2, Mm.Buffers>, +q: M.Rest, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), h: Stays(y, two, j, r)) -> Keep(M.Next.if(y, q), two, j, r):
  match y h:
    case None{} _:
      Unit{}
    case Some{+d} +h0:
      next(d, q, two, j, r, p, h0)

# the buffer 1 gets the input
def cells(+m: Mm.Buffers, +d: Mm.Buffer, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), s: Stay(m, two, j, r)) -> Stay(Mm.Buffers.with(m, 1, d), two, j, r):
  (h, g) = s
  (Equal.trans(Lf.Wd(), Lf.Raw(Mm.Buffers.with(m, 1, d), 0, j), Lf.Raw(m, 0, j), r, Equal.cong(Maybe<&2, Mm.Buffer>, Lf.Wd(), a => Lf.Raw.of(a, j), Mm.Buffers.at(Mm.Buffers.with(m, 1, d), 0), Mm.Buffers.at(m, 0), W.with.other(m, 1, d, 0, {==})), h),
   Equal.trans(Lf.Wd(), Lf.Raw(Mm.Buffers.with(m, 1, d), 3, 4), Lf.Raw(m, 3, 4), Some{two}, Equal.cong(Maybe<&2, Mm.Buffer>, Lf.Wd(), a => Lf.Raw.of(a, 4), Mm.Buffers.at(Mm.Buffers.with(m, 1, d), 3), Mm.Buffers.at(m, 3), W.with.other(m, 1, d, 3, {==})), g))

def put.if(b: Bool, +m: Mm.Buffers, +d: Mm.Buffer, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +s: Stay(m, two, j, r)) -> Stays(Bool.pick(Maybe<&2, Mm.Buffers>, b, Some{Mm.Buffers.with(m, 1, d)}, None{}), two, j, r):
  match b:
    case True{}:
      cells(m, d, two, j, r, s)
    case False{}:
      Unit{}

def put.at(y: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +s: Stay(m, two, j, r)) ->
  Stays(Maybe.bind(&2, Mm.Buffer, Mm.Buffers, y, +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, k), Some{Mm.Buffers.with(m, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{})), two, j, r):
  match y:
    case None{}:
      Unit{}
    case Some{+b}:
      put.if(Sv.Spirv.has(b, a, k), m, Sv.Spirv.write(xs, Ln.U32.div4(a), b), two, j, r, s)

def put.pick(b: Bool, +m: Mm.Buffers, +y: Maybe<&2, Mm.Buffers>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), s: Stay(m, two, j, r), h: Stays(y, two, j, r)) -> Stays(Bool.pick(Maybe<&2, Mm.Buffers>, b, Some{m}, y), two, j, r):
  match b:
    case True{}:
      s
    case False{}:
      h

def put(+m: Mm.Buffers, +a: U32, +n: U32, +xs: List<&2, Word(8n)>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Stays(Sv.Spirv.put(m, a, n, xs), two, j, r):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  +cs = Sv.Spirv.with_control(m, 4, k)
  +s2 = control(m, 4, k, two, j, r, p, {==}, s)
  put.pick(U32.is_lt(n, k), cs, Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(cs, 1), +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, k), Some{Mm.Buffers.with(cs, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{})), two, j, r, s2,
    put.at(Mm.Buffers.at(cs, 1), cs, a, k, xs, two, j, r, s2))

# a buffer that grows keeps its words
def grown.raw(q: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +z: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>, +b: U32, +j: U32, +e: {Mm.Buffers.at(m, a) == Some{Mm.Buffer{n, ws, cs}} : Maybe<&2, Mm.Buffer>}, +eq: {U32.is_eq(b, a) == q : Bool}) ->
  {Lf.Raw(Mm.Buffers.with(m, a, Mm.Buffer{z, ws, cs}), b, j) == Lf.Raw(m, b, j) : Lf.Wd()}:
  match q:
    case True{}:
      %Equal.sym(U32, b, a, U.u32.eq(b, a, eq)) : {Lf.Raw(Mm.Buffers.with(m, a, Mm.Buffer{z, ws, cs}), _, j) == Lf.Raw(m, _, j) : Lf.Wd()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(m, a, Mm.Buffer{z, ws, cs}), a), Some{Mm.Buffer{z, ws, cs}}, W.with.same(m, a, Mm.Buffer{z, ws, cs})) : {Lf.Raw.of(_, j) == Lf.Raw(m, a, j) : Lf.Wd()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, a), Some{Mm.Buffer{n, ws, cs}}, e) : {Lf.Raw.of(Some{Mm.Buffer{z, ws, cs}}, j) == Lf.Raw.of(_, j) : Lf.Wd()}
      {==}
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Lf.Wd(), y => Lf.Raw.of(y, j), Mm.Buffers.at(Mm.Buffers.with(m, a, Mm.Buffer{z, ws, cs}), b), Mm.Buffers.at(m, b), W.with.other(m, a, Mm.Buffer{z, ws, cs}, b, eq))

def pages(d: Mm.Buffer, +m: Mm.Buffers, +a: U32, +n: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +e: {Mm.Buffers.at(m, a) == Some{d} : Maybe<&2, Mm.Buffer>}, s: Stay(m, two, j, r)) -> Stay(Sv.Spirv.with_pages(m, a, d, n), two, j, r):
  match d e:
    case Mm.Buffer{+o, +ws, +cs} +e0:
      (h, g) = s
      control(Mm.Buffers.with(m, a, Mm.Buffer{U32.mul(n, 16384), ws, cs}), 4, n, two, j, r, p, {==},
        (Equal.trans(Lf.Wd(), Lf.Raw(Mm.Buffers.with(m, a, Mm.Buffer{U32.mul(n, 16384), ws, cs}), 0, j), Lf.Raw(m, 0, j), r, grown.raw(U32.is_eq(0, a), m, a, o, U32.mul(n, 16384), ws, cs, 0, j, e0, {==}), h),
         Equal.trans(Lf.Wd(), Lf.Raw(Mm.Buffers.with(m, a, Mm.Buffer{U32.mul(n, 16384), ws, cs}), 3, 4), Lf.Raw(m, 3, 4), Some{two}, grown.raw(U32.is_eq(3, a), m, a, o, U32.mul(n, 16384), ws, cs, 3, 4, e0, {==}), g)))

def grow.at(y: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +e: {Mm.Buffers.at(m, a) == y : Maybe<&2, Mm.Buffer>}, s: Stay(m, two, j, r)) ->
  Stays(Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(m, a, b, Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)), y), two, j, r):
  match y:
    case None{}:
      Unit{}
    case Some{+d}:
      pages(d, m, a, Sv.Spirv.grown(x, Sv.Spirv.pages(d), n, most), two, j, r, p, e, s)

def grow.if(b: Bool, +y: Maybe<&2, Mm.Buffers>, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), h: Stays(y, two, j, r)) -> Stays(Bool.pick(Maybe<&2, Mm.Buffers>, b, y, None{}), two, j, r):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def grow(+m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), s: Stay(m, two, j, r)) -> Stays(Sv.Spirv.grow(m, a, n, x, most), two, j, r):
  grow.if(U32.is_lt(a, 3), Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(m, a, b, Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)), Mm.Buffers.at(m, a)), two, j, r, grow.at(Mm.Buffers.at(m, a), m, a, n, x, most, two, j, r, p, {==}, s))

def granted(b: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), s: Stay(m, two, j, r)) -> Stays(M.Granted.if(b, m, a, n, x, most), two, j, r):
  match b:
    case True{}:
      grow(m, a, n, x, most, two, j, r, p, s)
    case False{}:
      control(m, 4, 0, two, j, r, p, {==}, s)

def input.if(ok: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +xs: M.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Keep(M.Input.if(ok, m, a, n, x, xs, ts, gs, qs), two, j, r):
  match ok:
    case True{}:
      next.if(Sv.Spirv.put(m, a, n, x), M.Rest{ts, gs, Bool.pick(M.Bytes(), Sv.Spirv.is_short(x, n), Con{x, xs}, xs), qs}, two, j, r, p, put(m, a, n, x, two, j, r, p, s))
    case False{}:
      Unit{}

def input(+m: Mm.Buffers, +a: U32, +n: U32, xs: M.Bytes(), +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +qs: M.Bytes(), +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Keep(M.Input(m, a, n, M.Rest{ts, gs, xs, qs}), two, j, r):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m, a, n, x, rest, ts, gs, qs, two, j, r, p, s)

def halt(out: Maybe<&2, List<&2, Word(8n)>>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd()) -> Keep(M.Halt(out, M.Rest{ts, gs, xs, qs}), two, j, r):
  match out:
    case Some{_}:
      Unit{}
    case None{}:
      Unit{}

def ask(q: Maybe<&2, List<&2, Word(8n)>>, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Keep(M.Ask(q, m, M.Rest{ts, gs, xs, qs}), two, j, r):
  match q:
    case Some{+x}:
      next(m, M.Rest{ts, gs, xs, Con{x, qs}}, two, j, r, p, s)
    case None{}:
      Unit{}

def serve.low(b0: Bool, b1: Bool, b2: Bool, +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) ->
  Keep(M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, Word.zero(Nu.n29())}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most), two, j, r):
  match b0 b1 b2:
    case False{} False{} False{}:
      next(m, M.Rest{ts, gs, xs, qs}, two, j, r, p, s)
    case True{} False{} False{}:
      input(m, a, n, xs, ts, gs, qs, two, j, r, p, s)
    case False{} True{} False{}:
      halt(Sv.Spirv.said(m, a, n), ts, gs, xs, qs, two, j, r)
    case True{} True{} False{}:
      ask(Sv.Spirv.said(m, a, n), m, ts, gs, xs, qs, two, j, r, p, s)
    case False{} False{} True{}:
      next.if(M.Granted(m, a, n, Sv.Spirv.answer(gs), most), M.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}, two, j, r, p, granted(M.Has.host(most), m, a, n, Sv.Spirv.answer(gs), M.Cap(most), two, j, r, p, s))
    case True{} False{} True{}:
      Unit{}
    case False{} True{} True{}:
      Unit{}
    case True{} True{} True{}:
      Unit{}

def serve.by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +w: Word(Nu.n29()), +m: Mm.Buffers, +a: U32, +n: U32, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r), +e: {Sr.Zero(Nu.n29(), w) == z : Bool}) ->
  Keep(M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most), two, j, r):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n29()), w, Word.zero(Nu.n29()), Sr.zero.is(Nu.n29(), w, e)) : Keep(M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, _}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most), two, j, r)
      serve.low(b0, b1, b2, m, a, n, ts, gs, xs, qs, most, two, j, r, p, s)
    case False{}:
      %Equal.sym(M.Cfg, M.Serve(U32{WCon{b0, WCon{b1, WCon{b2, w}}}}, m, a, n, M.Rest{ts, gs, xs, qs}, most), M.Cfg.bad{}, Sr.high(b0, b1, b2, w, m, a, n, M.Rest{ts, gs, xs, qs}, most, e)) : Keep(_, two, j, r)
      Unit{}

def serve(c: U32, +m: Mm.Buffers, +a: U32, +n: U32, q: M.Rest, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r)) -> Keep(M.Serve(c, m, a, n, q, most), two, j, r):
  match c q:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, +w}}}} M.Rest{+ts, +gs, +xs, +qs}:
      serve.by(Sr.Zero(Nu.n29(), w), b0, b1, b2, w, m, a, n, ts, gs, xs, qs, most, two, j, r, p, s, {==})

def over(y: Maybe<&2, Me.St>, +q: M.Rest, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), h: Ends(y, two, j, r)) -> Keep(M.Over(y, q, most), two, j, r):
  match y h:
    case None{} _:
      Unit{}
    case Some{Me.St{_, +m}} +h0:
      serve(Sv.Spirv.control(m, 0), m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), q, most, two, j, r, p, h0)

# The end of a dispatch
# ---------------------

# a site that writes control does it at a place before the word 128 that is fixed in the text
def Site.low(w: Bool, c: U32, e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{n}:
      Bool.not(w && U32.is_eq(0, c)) || U32.is_lt(n, 128)
    case _:
      Bool.not(w && U32.is_eq(0, c)) || False{}

def Sites.low(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, c, e}, rest}:
      Site.low(w, c, e) && Sites.low(rest)

def not.last(a: Bool, s: Bool, q: Bool, h: Yes(Bool.not(q))) -> Yes(Bool.not(a && (s && q))):
  match a s:
    case True{} True{}:
      h
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def no.site(a: Bool, +s: Bool, +q: Bool, h: Yes(Bool.not(a && s) || False{})) -> Yes(Bool.not(a && (s && q))):
  match a s h:
    case True{} True{} h0:
      K.ff(Yes(Bool.not(q)), h0)
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

def low.pick(z: Bool, +a: Bool, +s: Bool, +q: Bool, +l: Bool, +e: {Bool.not(a && s) == z : Bool}, h: Yes(z || l), f: Yes(l) -> Yes(Bool.not(q))) -> Yes(Bool.not(a && (s && q))):
  match z:
    case True{}:
      Lf.not.more(a, s, q, e)
    case False{}:
      not.last(a, s, q, f(h))

def low.site(e: Sh.Exp, +w: Bool, +b: U32, +i: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, +n: U32, +two: Word(Nu.n32()), +j: U32, +p: Past(two, j), x: {Me.Exp.eval(e, n, ws, ds) == Some{i} : Maybe<&2, U32>}, h: Yes(Site.low(w, b, e))) -> Yes(Lf.Touch.spares(T.Touch{w, b, i}, 0, j)):
  match e:
    case Sh.Exp.k{+c}:
      %K.some.inj(U32, c, i, x) : Yes(Lf.Touch.spares(T.Touch{w, b, _}, 0, j))
      low.pick(Bool.not(w && U32.is_eq(0, b)), w, U32.is_eq(0, b), U32.is_eq(j, c), U32.is_lt(c, 128), {==}, h, l => low.if(U32.is_eq(j, c), two, j, c, {==}, p, l))
    case Sh.Exp.var{_}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)
    case Sh.Exp.at{_, _}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)
    case Sh.Exp.op{_, _, _}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)
    case Sh.Exp.ones{_}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)
    case Sh.Exp.pick{_, _, _}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)
    case Sh.Exp.lane{}:
      no.site(w, U32.is_eq(0, b), U32.is_eq(j, i), h)

def low.one(ss: To.Sites(), t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, +n: U32, +two: Word(Nu.n32()), +j: U32, +p: Past(two, j), h: To.One.of(ss, t, n, ws, ds), q: Yes(Sites.low(ss))) -> Yes(Lf.Touch.spares(t, 0, j)):
  match ss t h:
    case Nil{} +t0 h0:
      Empty.absurd(Yes(Lf.Touch.spares(t0, 0, j)), h0)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+w, +b, +i} Inl{((ev, eb), ei)}:
      low.site(e, w, b, i, ws, ds, n, two, j, p, ei, (%Equal.sym(U32, b, c, eb) : Yes(Site.low(w, _, e)); %Equal.sym(Bool, w, v, ev) : Yes(Site.low(_, c, e)); K.and.l(Site.low(v, c, e), Sites.low(rest), q)))
    case Con{To.Site{+v, +c, +e}, +rest} +t0 Inr{h0}:
      low.one(rest, t0, ws, ds, n, two, j, p, h0, K.and.r(Site.low(v, c, e), Sites.low(rest), q))

def low(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, +two: Word(Nu.n32()), +j: U32, +p: Past(two, j), h: To.All.reached(ts, ss, fs, n, vs), +q: Yes(Sites.low(ss))) -> Yes(Lf.All.spare(ts, 0, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      K.and.i(Lf.Touch.spares(t, 0, j), Lf.All.spare(rest, 0, j), low.one(ss, t, ws, ds, n, two, j, p, h0, q), low(rest, ss, fs, n, vs, two, j, p, more, q))

# Steps
# -----

def step.word(z: Bool, +w: Word(Nu.n32()), +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +q: M.Rest, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r), +y: Size(vs, two), +e: {Sr.Zero(Nu.n32(), w) == z : Bool}, +f: Yes(Hm.Run.may(Some{U32{w}}, vs, m, q))) ->
  Keep(M.Step.on(Some{U32{w}}, vs, m, b, q, most), two, j, r):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n32()), w, Word.zero(Nu.n32()), Sr.zero.is(Nu.n32(), w, e)) : Keep(M.Step.on(Some{U32{_}}, vs, m, b, q, most), two, j, r)
      +c = Ck.Z(Ma.Machine.shader())
      over(Me.Code.run(c, 0, 0, 0, vs, m), q, most, two, j, r, p, code(c, vs, m, two, j, r, p, s, low(T.Code.touches(c, 0, 0, 0, vs, m), To.Code.sites(c, Nil{}), Nil{}, 0, vs, two, j, p, To.code(c, Nil{}, 0, 0, 0, Nil{}, vs, vs, m, {==}, Unit{}), {==}), {==}, {==}))
    case False{}:
      %Equal.sym(M.Cfg, M.Step.on(Some{U32{w}}, vs, m, b, q, most), M.Turn(b, vs, m, q), Tu.another(w, vs, m, b, q, most, e)) : Keep(_, two, j, r)
      turn(b, vs, m, q, two, j, r, p, s, y,
        (%Hm.run.word(w, vs, m, q, e) : Yes(_); f))

def step.on(x: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers, +b: Nat, +q: M.Rest, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), +s: Stay(m, two, j, r), +y: Size(vs, two), +f: Yes(Hm.Run.may(x, vs, m, q))) -> Keep(M.Step.on(x, vs, m, b, q, most), two, j, r):
  match x f:
    case None{} _:
      Unit{}
    case Some{U32{+w}} +f0:
      step.word(Sr.Zero(Nu.n32(), w), w, vs, m, b, q, most, two, j, r, p, s, y, {==}, f0)

def step(c: M.Cfg, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), f: Yes(Hm.Cfg.may(c)), h: Keep(c, two, j, r)) -> Keep(M.Step(c, most), two, j, r):
  match c f h:
    case M.Cfg.on{+vs, +m, +b, +q} f0 Tuple{+s, +y}:
      step.on(Me.At(U32, vs, 0, 0), vs, m, b, q, most, two, j, r, p, s, y, f0)
    case M.Cfg.end{_} _ _:
      Unit{}
    case M.Cfg.bad{} _ _:
      Unit{}

# LEMMA
def steps(k: Nat, +c: M.Cfg, +most: U32, +two: Word(Nu.n32()), +j: U32, +r: Lf.Wd(), +p: Past(two, j), f: Yes(Hm.Steps.may(k, c, most)), h: Keep(c, two, j, r)) -> Keep(M.Steps(k, c, most), two, j, r):
  match k f:
    case 0n _:
      h
    case 1n++n +f0:
      steps(n, M.Step(c, most), most, two, j, r, p, K.and.r(Hm.Cfg.may(c), Hm.Steps.may(n, M.Step(c, most), most), f0), step(c, most, two, j, r, p, K.and.l(Hm.Cfg.may(c), Hm.Steps.may(n, M.Step(c, most), most), f0), h))


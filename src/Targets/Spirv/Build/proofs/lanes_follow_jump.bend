# The turn at the front of a block
# ================================
#
# For Front.law of ./lanes_follow_way.bend. There the instruction has a mark with the number 3. LEMMA lane: the turn of the lane writes nothing, and it changes only the place of the code. LEMMA plain: the turn of the machine without lanes
# does the same, and goes on where the instruction says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/puts.bend as Pu
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lane_mark_same.bend as Lm
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/group_quits.bend as Gq

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# Code that writes nothing
# ------------------------

def Mute(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Mute(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, x, y, d}:
      Mute(x) && (Mute(y) && Mute(d))
    case Sh.Code.switch{_, x, d}:
      Mute(x) && Mute(d)
    case Sh.Code.case{x, d}:
      Mute(x) && Mute(d)

def Bu(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {v == u : Mm.Buffers}

def quiet(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: {Mute(c) == True{} : Bool}, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Bu(v, u):
  match c:
    case Sh.Code.end{}:
      Pu.bufs(vs, v, ws, u, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run))
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, Bu(v, u), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r => quiet(d, k, i, Me.With(U32, vs, w, 0, x), v, ws, u, ok, r))
    case Sh.Code.put{_, _, _, _}:
      K.ff(Bu(v, u), ok)
    case Sh.Code.if{+t, +x, +y, +d}:
      +o1 = Mute(x)
      +o2 = Mute(y)
      +o3 = Mute(d)
      +o4 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, Bu(v, u), Me.Exp.eval(t, 0, vs, v), a => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Bu(v, u), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          Equal.trans(Mm.Buffers, v, z, u, Pu.pick(U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v), Me.St{us, z}, Bu(v, z), p2, g => quiet(x, k, i, vs, v, us, z, K.and.l(o1, o2 && o3, ok), g), g => quiet(y, k, i, vs, v, us, z, K.and.l(o2, o3, o4), g)),
            quiet(d, k, i, us, z, ws, u, K.and.r(o2, o3, o4), r2))))
    case Sh.Code.switch{+e, +x, +d}:
      +o1 = Mute(x)
      +o2 = Mute(d)
      X.given(U32, Me.St, Bu(v, u), Me.Exp.eval(e, 0, vs, v), a => Me.St.then(Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Bu(v, u), Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          Equal.trans(Mm.Buffers, v, z, u, quiet(x, a, 0, vs, v, us, z, K.and.l(o1, o2, ok), p2), quiet(d, k, i, us, z, ws, u, K.and.r(o1, o2, ok), r2))))
    case Sh.Code.case{+x, +d}:
      +o1 = Mute(x)
      +o2 = Mute(d)
      Pu.pick(U32.is_eq(i, k), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, Bu(v, u), run, g => quiet(x, k, i, vs, v, ws, u, K.and.l(o1, o2, ok), g), g => quiet(d, k, U32.inc(i), vs, v, ws, u, K.and.r(o1, o2, ok), g))

# The registers but the place
# ---------------------------

type Four is Data:
  Four{fp: U32, alt: U32, sp: U32, acc: U32}

def Has(+vs: Vs(), r: Four) -> Data:
  match r:
    case Four{fp, alt, sp, acc}:
      K.P2(La.V(vs, Ma.Fp(), fp), K.P2(La.V(vs, Ma.Alt(), alt), K.P2(La.V(vs, Ma.Sp(), sp), La.V(vs, Ma.Acc(), acc))))

def Keep(+c: Sh.Code) -> Data:
  K.P2({Ts.Code.keeps(c, Ma.Fp()) == True{} : Bool}, K.P2({Ts.Code.keeps(c, Ma.Alt()) == True{} : Bool}, K.P2({Ts.Code.keeps(c, Ma.Sp()) == True{} : Bool}, {Ts.Code.keeps(c, Ma.Acc()) == True{} : Bool})))

def four(r: Four, +c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, o: Keep(c), +run: Gt.Runs(c, k, i, vs, v, ws, u), h: Has(vs, r)) -> Has(ws, r):
  match r o h:
    case Four{+fp, +alt, +sp, +acc} Tuple{+o1, Tuple{+o2, Tuple{+o3, +o4}}} Tuple{+a, Tuple{+b, Tuple{+e, +f}}}:
      (La.stays(c, k, i, Ma.Fp(), fp, vs, v, ws, u, o1, run, a), (La.stays(c, k, i, Ma.Alt(), alt, vs, v, ws, u, o2, run, b), (La.stays(c, k, i, Ma.Sp(), sp, vs, v, ws, u, o3, run, e), La.stays(c, k, i, Ma.Acc(), acc, vs, v, ws, u, o4, run, f))))

# The turn of the lane
# --------------------

def Early() -> Sh.Code:
  Lm.Go(G.Go.early())

def pick.early(+vs: Vs(), +v: Mm.Buffers, +h: La.V(vs, Ma.PA(), 3)) -> {R.Run(G.Bulk(), 61, 61, vs, v) == R.Run(G.Go.early(), 61, 61, vs, v) : R.End()}:
  +g = R.Run(G.Go.early(), 61, 61, vs, v)
  +t = {Sh.Code.if{Lm.Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End()} : Sh.Code}
  R.if.no(q => {q == g : R.End()}, Lm.Pa(1), G.Slide.bulk(), t, Ma.End(), 61, 61, vs, v, 0, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(1), vs, v, 3, 1, 0, h, {==}, {==}), {==},
    Equal.trans(R.End(), R.Then(R.Run(t, 61, 61, vs, v), Ma.End(), 61, 61), R.Run(t, 61, 61, vs, v), g, Lm.end.same(R.Run(t, 61, 61, vs, v), 61, 61),
      R.if.no(q => {q == g : R.End()}, Lm.Pa(2), G.Scan.bulk(), G.Go.early(), Ma.End(), 61, 61, vs, v, 0, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PA()), Ma.K(2), vs, v, 3, 2, 0, h, {==}, {==}), {==}, Lm.end.same(g, 61, 61))))

def go.of(r: R.End(), +vs: Vs(), +v: Mm.Buffers, +h: La.V(vs, Ma.PA(), 3), +e: {R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, vs, v) == r : R.End()}) -> {R.Then(r, G.When(Lm.Flag(), G.Bulk()), 61, 61) == R.Then(r, G.When(Lm.Flag(), G.Go.early()), 61, 61) : R.End()}:
  match r:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      Lm.when.same(Lm.Flag(), G.Bulk(), G.Go.early(), 61, 61, ws, u, pick.early(ws, u, La.stays(Ma.Op.code(Ma.Op.go{}), 61, 61, Ma.PA(), 3, vs, v, ws, u, {==}, e, h)))

def go.is(+vs: Vs(), +v: Mm.Buffers, +h: La.V(vs, Ma.PA(), 3)) -> {R.Run(La.Go(), 61, 61, vs, v) == R.Run(Early(), 61, 61, vs, v) : R.End()}:
  +a = R.Run(Ma.Op.code(Ma.Op.go{}), 61, 61, vs, v)
  Equal.trans(R.End(), R.Run(La.Go(), 61, 61, vs, v), R.Then(a, G.When(Lm.Flag(), G.Bulk()), 61, 61), R.Run(Early(), 61, 61, vs, v),
    (%Equal.sym(Sh.Code, La.Go(), Lm.Go(G.Bulk()), Lm.go.split()) : {R.Run(_, 61, 61, vs, v) == R.Then(a, G.When(Lm.Flag(), G.Bulk()), 61, 61) : R.End()}; Lm.seq(Ma.Op.code(Ma.Op.go{}), G.When(Lm.Flag(), G.Bulk()), vs, v)),
    Equal.trans(R.End(), R.Then(a, G.When(Lm.Flag(), G.Bulk()), 61, 61), R.Then(a, G.When(Lm.Flag(), G.Go.early()), 61, 61), R.Run(Early(), 61, 61, vs, v), go.of(a, vs, v, h, {==}),
      Equal.sym(R.End(), R.Run(Early(), 61, 61, vs, v), R.Then(a, G.When(Lm.Flag(), G.Go.early()), 61, 61), Lm.seq(Ma.Op.code(Ma.Op.go{}), G.When(Lm.Flag(), G.Go.early()), vs, v))))

def sw.is(+vs: Vs(), +v: Mm.Buffers, +pv: La.V(vs, Ma.PA(), 3), +c: La.V(vs, Ma.Code(), 189)) -> {R.Run(Gt.Group.sw(), 0, 0, vs, v) == R.Then(R.Run(Early(), 61, 61, vs, v), Gt.Group.tail(), 0, 0) : R.End()}:
  Equal.trans(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(La.Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Then(R.Run(Early(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), La.sw.is(vs, v, c),
    Equal.cong(R.End(), R.End(), o => R.Then(o, Gt.Group.tail(), 0, 0), R.Run(La.Go(), 61, 61, vs, v), R.Run(Early(), 61, 61, vs, v), go.is(vs, v, pv)))

def Out(+v: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +r: Four) -> Data:
  K.P2(Bu(v, u), Has(ws, r))

# the head puts zero in the number of words that go out
def Head.before() -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.End())))))))

def Head.after() -> Sh.Code:
  Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
    Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), La.Head.end()))))

def Head.many() -> Sh.Code:
  Ma.Let(Ma.Many.var(), Ma.K(0), Head.after())

def many.split() -> {Ks.Turn.head() == Ks.Seq(Head.before(), Head.many()) : Sh.Code}:
  {==}

def many.of(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, p: Sigma<&2, &2, U32, x => La.V(vs, Ma.Many.var(), x)>, +run: {R.Run(Ks.Turn.head(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Many.var(), 0):
  match p:
    case Tuple{+m, +h}:
      +e = {(%many.split() : {R.Run(_, 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}; run) : {R.Run(Ks.Seq(Head.before(), Head.many()), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}}
      C.ran(La.V(ws, Ma.Many.var(), 0), R.Run(Head.before(), 0, 0, vs, v), xs => ds => R.Run(Head.many(), 0, 0, xs, ds), Me.St{ws, u},
        Equal.trans(R.End(), R.Then(R.Run(Head.before(), 0, 0, vs, v), Head.many(), 0, 0), R.Run(Ks.Seq(Head.before(), Head.many()), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ks.Seq(Head.before(), Head.many()), 0, 0, vs, v), R.Then(R.Run(Head.before(), 0, 0, vs, v), Head.many(), 0, 0), Gt.seq(Head.before(), Head.many(), 0, 0, vs, v, {==})), e),
        +xs => +y => +p => +q => La.stays(Head.after(), 0, 0, Ma.Many.var(), 0, Me.With(U32, xs, Ma.Many.var(), 0, 0), y, ws, u, {==}, q,
          Le.with.same(xs, Ma.Many.var(), 0, 0, La.some.of(xs, Ma.Many.var(), (m, La.stays(Head.before(), 0, 0, Ma.Many.var(), m, vs, v, xs, y, {==}, p, h))))))

def many(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: La.Fits(vs), +run: {R.Run(Ks.Turn.head(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Many.var(), 0):
  many.of(vs, v, ws, u, Ts.some(vs, Ma.Many.var(), 0, La.fits.has(vs, Ma.Many.var(), f, {==})), run)

def no.is(+vs: Vs(), +v: Mm.Buffers, +m0: La.V(vs, Ma.Many.var(), 0), +c: La.V(vs, Ma.Code(), 189)) -> {R.Run(Ts.No(), 0, 0, vs, v) == R.Run(Ks.Turn.tail(), 0, 0, vs, v) : R.End()}:
  +n = {Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)) : Sh.Exp}
  +t = {Sh.Code.if{n, Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  +g = R.Run(Ks.Turn.tail(), 0, 0, vs, v)
  R.if.no(q => {q == g : R.End()}, Ma.K(0), Ma.End(), t, Ks.Turn.tail(), 0, 0, vs, v, 0, {==}, {==},
    R.then(q => {q == g : R.End()}, R.Run(t, 0, 0, vs, v), Ks.Turn.tail(), 0, 0, vs, v,
      R.if.yes(q => {q == Some{Me.St{vs, v}} : R.End()}, n, Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, vs, v, 1, R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), vs, v, 61, 71, 1, La.number(vs, v, c), {==}, {==}), {==}, Gq.given.none(vs, v, m0)), {==}))

def last(+r: Four, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +m0: La.V(vs, Ma.Many.var(), 0), +c: La.V(vs, Ma.Code(), 189), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0), run: {R.Run(Gt.Group.tail(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, h: Has(vs, r)) -> Out(v, u, ws, r):
  +q = {Equal.trans(R.End(), R.Run(Ks.Turn.tail(), 0, 0, vs, v), R.Run(Gt.Group.tail(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(Ks.Turn.tail(), 0, 0, vs, v), Equal.trans(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v), R.Run(Ks.Turn.tail(), 0, 0, vs, v), La.tail.is(vs, v, c, g, a), no.is(vs, v, m0, c))), run) : {R.Run(Ks.Turn.tail(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}}
  (quiet(Ks.Turn.tail(), 0, 0, vs, v, ws, u, {==}, q), four(r, Ks.Turn.tail(), 0, 0, vs, v, ws, u, ({==}, ({==}, ({==}, {==}))), q, h))

def more(+v: Mm.Buffers, +y: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +r: Four, e: Bu(v, y), o: Out(y, u, ws, r)) -> Out(v, u, ws, r):
  (f, h) = o
  (Equal.trans(Mm.Buffers, v, y, u, e, f), h)

def op(+r: Four, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +m0: La.V(vs, Ma.Many.var(), 0), +c: La.V(vs, Ma.Code(), 189), +p: La.V(vs, Ma.PA(), 3), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0), run: {R.Run(Gt.Group.sw(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +h: Has(vs, r)) -> Out(v, u, ws, r):
  C.ran(Out(v, u, ws, r), R.Run(Early(), 61, 61, vs, v), xs => ds => R.Run(Gt.Group.tail(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Early(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Run(Gt.Group.sw(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(Early(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), sw.is(vs, v, p, c)), run),
    +xs => +y => +e => +q => more(v, y, u, ws, r, quiet(Early(), 61, 61, vs, v, xs, y, {==}, e),
      last(r, xs, y, ws, u, La.stays(Early(), 61, 61, Ma.Many.var(), 0, vs, v, xs, y, {==}, e, m0), La.stays(Early(), 61, 61, Ma.Code(), 189, vs, v, xs, y, {==}, e, c), La.stays(Early(), 61, 61, G.Goes(), 0, vs, v, xs, y, {==}, e, g), La.stays(Early(), 61, 61, G.Again(), 0, vs, v, xs, y, {==}, e, a), q, four(r, Early(), 61, 61, vs, v, xs, y, ({==}, ({==}, ({==}, {==}))), e, h))))

# LEMMA
def lane(+r: Four, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pc: U32, +f: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +c0: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +c1: {Me.Read(v, 3, U32.add(pc, 1)) == Some{3} : Mu()}, +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0), run: {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +h: Has(vs, r)) -> Out(v, u, ws, r):
  C.ran(Out(v, u, ws, r), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Gt.Group.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), La.turn.is(vs, v)), run),
    +xs => +y => +e => +q => more(v, y, u, ws, r, quiet(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, e),
      op(r, xs, y, ws, u, many(vs, v, xs, y, f, e), La.head.code(vs, v, pc, xs, y, f, hp, c0, e), Lm.head.arg(vs, v, pc, 189, 3, xs, y, f, hp, c0, c1, e), La.stays(Ks.Turn.head(), 0, 0, G.Goes(), 0, vs, v, xs, y, {==}, e, g), La.stays(Ks.Turn.head(), 0, 0, G.Again(), 0, vs, v, xs, y, {==}, e, a), q, four(r, Ks.Turn.head(), 0, 0, vs, v, xs, y, ({==}, ({==}, ({==}, {==}))), e, h))))

# The turn without lanes
# ----------------------

# the words behind the third one
def Third() -> Sh.Code:
  Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
    Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
      Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), La.Head.end()))))))))

def With(+vs: Vs(), +i: U32, +x: U32) -> Vs():
  Me.With(U32, vs, i, 0, x)

def some(+vs: Vs(), +i: U32, +f: Gt.Full(vs), +h: Ts.Yes(Gt.Has(Gt.First(), i, 0))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0))):
  La.some.of(vs, i, Ts.some(vs, i, 0, (%Equal.sym(Vs(), Gt.Shape(vs), Gt.First(), f) : Ts.Yes(Gt.Has(_, i, 0)); h)))

def other(+vs: Vs(), +i: U32, +k: U32, +x: U32, +y: U32, +n: {U32.is_eq(i, k) == False{} : Bool}, h: La.V(vs, k, y)) -> La.V(With(vs, i, x), k, y):
  Equal.trans(Mu(), Me.At(U32, With(vs, i, x), k, 0), Me.At(U32, vs, k, 0), Some{y}, Le.with.other(vs, i, k, 0, x, n), h)

def word.is(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +i: U32, +w: U32, +x: U32, +hp: La.V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, U32.add(pc, i)) == Some{w} : Mu()}, h: {Me.Exp.eval(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(i))}, 0, vs, v) == Some{x} : Mu()}) -> {w == x : U32}:
  K.some.inj(U32, w, x, Equal.trans(Mu(), Some{w}, Me.Exp.eval(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(i))}, 0, vs, v), Some{x}, Equal.sym(Mu(), Me.Exp.eval(Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(i))}, 0, vs, v), Some{w}, R.at(3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(i)), vs, v, U32.add(pc, i), w, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(i), vs, v, pc, i, U32.add(pc, i), hp, {==}, {==}), c)), h))

def code.is(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +x: U32, +hp: La.V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Mu()}, h: {Me.Exp.eval(Sh.Exp.at{3, Ma.V(Ma.Pc())}, 0, vs, v) == Some{x} : Mu()}) -> {189 == x : U32}:
  K.some.inj(U32, 189, x, Equal.trans(Mu(), Some{189}, Me.Exp.eval(Sh.Exp.at{3, Ma.V(Ma.Pc())}, 0, vs, v), Some{x}, Equal.sym(Mu(), Me.Exp.eval(Sh.Exp.at{3, Ma.V(Ma.Pc())}, 0, vs, v), Some{189}, R.at(3, Ma.V(Ma.Pc()), vs, v, pc, 189, hp, c)), h))

def Want(+ws: Vs(), +w: U32) -> Data:
  K.P2(La.V(ws, Ma.Code(), 189), La.V(ws, Ma.PD(), w))

def Mids() -> Sh.Code:
  Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
    Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
      Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.End()))))))))

def third.split() -> {Third() == Ks.Seq(Mids(), La.Head.end()) : Sh.Code}:
  {==}

def third(+w: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: La.V(vs, Ma.Code(), 189), +d: La.V(vs, Ma.PD(), w), +run: {R.Run(Third(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Want(ws, w):
  +e = {(%third.split() : {R.Run(_, 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}; run) : {R.Run(Ks.Seq(Mids(), La.Head.end()), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}}
  (C.ran(La.V(ws, Ma.Code(), 189), R.Run(Mids(), 0, 0, vs, v), xs => ds => R.Run(La.Head.end(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Mids(), 0, 0, vs, v), La.Head.end(), 0, 0), R.Run(Ks.Seq(Mids(), La.Head.end()), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ks.Seq(Mids(), La.Head.end()), 0, 0, vs, v), R.Then(R.Run(Mids(), 0, 0, vs, v), La.Head.end(), 0, 0), Gt.seq(Mids(), La.Head.end(), 0, 0, vs, v, {==})), e),
    +xs => +y => +p => +q => La.end.code(xs, y, ws, u, La.stays(Mids(), 0, 0, Ma.Code(), 189, vs, v, xs, y, {==}, p, c), q)),
    La.stays(Third(), 0, 0, Ma.PD(), w, vs, v, ws, u, {==}, run, d))

def E1() -> Sh.Exp:
  Sh.Exp.at{3, Ma.V(Ma.Pc())}

def At(+i: U32) -> Sh.Exp:
  Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(i))}

def C3() -> Sh.Code:
  Ma.Let(Ma.PD(), At(3), Third())

def C2() -> Sh.Code:
  Ma.Let(Ma.PB(), At(2), C3())

def C1() -> Sh.Code:
  Ma.Let(Ma.PA(), At(1), C2())

def head.split() -> {Ks.Turn.head() == Ma.Let(Ma.Code(), E1(), C1()) : Sh.Code}:
  {==}

def head(+w: U32, +vs: Vs(), +v: Mm.Buffers, +pc: U32, +ws: Vs(), +u: Mm.Buffers, +f: Gt.Full(vs), +hp: La.V(vs, Ma.Pc(), pc), +c0: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +c3: {Me.Read(v, 3, U32.add(pc, 3)) == Some{w} : Mu()}, run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> Want(ws, w):
  X.given(U32, Me.St, Want(ws, w), Me.Exp.eval(E1(), 0, vs, v), x => R.Run(C1(), 0, 0, With(vs, Ma.Code(), x), v), Me.St{ws, u}, (%head.split() : {R.Run(_, 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}; run), +a => +p => r =>
    X.given(U32, Me.St, Want(ws, w), Me.Exp.eval(At(1), 0, With(vs, Ma.Code(), a), v), x => R.Run(C2(), 0, 0, With(With(vs, Ma.Code(), a), Ma.PA(), x), v), Me.St{ws, u}, r, +b => _ => r2 =>
      X.given(U32, Me.St, Want(ws, w), Me.Exp.eval(At(2), 0, With(With(vs, Ma.Code(), a), Ma.PA(), b), v), x => R.Run(C3(), 0, 0, With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), x), v), Me.St{ws, u}, r2, +e => _ => r3 =>
        X.given(U32, Me.St, Want(ws, w), Me.Exp.eval(At(3), 0, With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), v), x => R.Run(Third(), 0, 0, With(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), x), v), Me.St{ws, u}, r3, +g => +p4 => +r4 =>
          third(w, With(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), g), v, ws, u,
            other(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), Ma.Code(), g, 189, {==}, other(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), Ma.Code(), e, 189, {==}, other(With(vs, Ma.Code(), a), Ma.PA(), Ma.Code(), b, 189, {==},
              (%code.is(vs, v, pc, a, hp, c0, p) : La.V(With(vs, Ma.Code(), _), Ma.Code(), 189); Le.with.same(vs, Ma.Code(), 0, 189, some(vs, Ma.Code(), f, {==})))))),
            (%word.is(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), v, pc, 3, w, g, other(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), Ma.Pc(), e, pc, {==}, other(With(vs, Ma.Code(), a), Ma.PA(), Ma.Pc(), b, pc, {==}, other(vs, Ma.Code(), Ma.Pc(), a, pc, {==}, hp))), c3, p4) :
              La.V(With(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), _), Ma.PD(), w); Le.with.same(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), 0, w, some(With(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e), Ma.PD(), Ts.full.with(With(With(vs, Ma.Code(), a), Ma.PA(), b), Ma.PB(), e, Ts.full.with(With(vs, Ma.Code(), a), Ma.PA(), b, Ts.full.with(vs, Ma.Code(), a, f))), {==}))),
            r4)))))

# the end of the turn goes to the place in Next
def Tails() -> Sh.Code:
  Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}

def tail.pc(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +n: U32, +hn: La.V(vs, Ma.Next(), n), +sp: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.Pc(), 0))), +run: {R.Run(Ks.Turn.tail(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Pc(), n):
  La.stays(Tails(), 0, 0, Ma.Pc(), n, With(vs, Ma.Pc(), n), v, ws, u, {==},
    Equal.trans(R.End(), R.Run(Tails(), 0, 0, With(vs, Ma.Pc(), n), v), R.Run(Ks.Turn.tail(), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Turn.tail(), 0, 0, vs, v), R.Run(Tails(), 0, 0, With(vs, Ma.Pc(), n), v), R.set(o => {o == R.Run(Tails(), 0, 0, With(vs, Ma.Pc(), n), v) : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Tails(), 0, 0, vs, v, n, hn, {==})), run),
    Le.with.same(vs, Ma.Pc(), 0, n, sp))

def Plain(+v: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +n: U32, +r: Four) -> Data:
  K.P2(Out(v, u, ws, r), La.V(ws, Ma.Pc(), n))

def td.is(+vs: Vs(), +v: Mm.Buffers, +m0: La.V(vs, Ma.Many.var(), 0), +c: La.V(vs, Ma.Code(), 189)) -> {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, vs, v) == R.Run(Ks.Turn.tail(), 0, 0, vs, v) : R.End()}:
  Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v), R.Run(Ks.Turn.tail(), 0, 0, vs, v), Ts.tested.no(vs, v, 61, La.number(vs, v, c), {==}), no.is(vs, v, m0, c))

# the operation: Next is the place and the third word
def go.run(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +w: U32, +hp: La.V(vs, Ma.Pc(), pc), +hd: La.V(vs, Ma.PD(), w)) -> {R.Run(Ma.Ops.cases(Ma.Ops.all()), 61, 0, vs, v) == Some{Me.St{With(vs, Ma.Next(), U32.add(pc, w)), v}} : R.End()}:
  R.set(o => {o == Some{Me.St{With(vs, Ma.Next(), U32.add(pc, w)), v}} : R.End()}, Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End(), 61, 61, vs, v, U32.add(pc, w), R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.V(Ma.PD()), vs, v, pc, w, U32.add(pc, w), hp, hd, {==}), {==})

def next.four(r: Four, +vs: Vs(), +n: U32, h: Has(vs, r)) -> Has(With(vs, Ma.Next(), n), r):
  match r h:
    case Four{+fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, f}}}:
      (other(vs, Ma.Next(), Ma.Fp(), n, fp, {==}, a), (other(vs, Ma.Next(), Ma.Alt(), n, alt, {==}, b), (other(vs, Ma.Next(), Ma.Sp(), n, sp, {==}, e), other(vs, Ma.Next(), Ma.Acc(), n, acc, {==}, f))))

def head.full(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: Gt.Full(vs), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> Gt.Full(ws):
  Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, ws, u, {==}, f, run)

def plain.sw(+r: Four, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +m0: La.V(vs, Ma.Many.var(), 0), +pc: U32, +w: U32, +f: Gt.Full(vs), +hp: La.V(vs, Ma.Pc(), pc), want: Want(vs, w), +run: {R.Run(Ks.Turn.sw(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +h: Has(vs, r)) -> Plain(v, u, ws, U32.add(pc, w), r):
  (+c, +hd) = want
  +n = U32.add(pc, w)
  +v2 = {With(vs, Ma.Next(), n) : Vs()}
  +e1 = {go.run(vs, v, pc, w, hp, hd) : {R.Run(Ma.Ops.cases(Ma.Ops.all()), 61, 0, vs, v) == Some{Me.St{v2, v}} : R.End()}}
  +c2 = {other(vs, Ma.Next(), Ma.Code(), n, 189, {==}, c) : La.V(v2, Ma.Code(), 189)}
  +e2 = {Equal.trans(R.End(), R.Run(Ks.Turn.tail(), 0, 0, v2, v), R.Run(Ks.Turn.sw(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ks.Turn.sw(), 0, 0, vs, v), R.Run(Ks.Turn.tail(), 0, 0, v2, v),
    Equal.trans(R.End(), R.Run(Ks.Turn.sw(), 0, 0, vs, v), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, v2, v), R.Run(Ks.Turn.tail(), 0, 0, v2, v), Gt.chosen(Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 61, vs, v, v2, v, La.number(vs, v, c), e1), td.is(v2, v, other(vs, Ma.Next(), Ma.Many.var(), n, 0, {==}, m0), c2))), run) : {R.Run(Ks.Turn.tail(), 0, 0, v2, v) == Some{Me.St{ws, u}} : R.End()}}
  ((quiet(Ks.Turn.tail(), 0, 0, v2, v, ws, u, {==}, e2), four(r, Ks.Turn.tail(), 0, 0, v2, v, ws, u, ({==}, ({==}, ({==}, {==}))), e2, next.four(r, vs, n, h))),
    tail.pc(v2, v, ws, u, n, Le.with.same(vs, Ma.Next(), 0, n, some(vs, Ma.Next(), f, {==})), some(v2, Ma.Pc(), Ts.full.with(vs, Ma.Next(), n, f), {==}), e2))

def plain.more(+v: Mm.Buffers, +y: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +n: U32, +r: Four, e: Bu(v, y), p: Plain(y, u, ws, n, r)) -> Plain(v, u, ws, n, r):
  (o, q) = p
  (more(v, y, u, ws, r, e, o), q)

# LEMMA
def plain(+r: Four, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pc: U32, +w: U32, +f: Gt.Full(vs), +hp: La.V(vs, Ma.Pc(), pc), +c0: {Me.Read(v, 3, pc) == Some{189} : Mu()}, +c3: {Me.Read(v, 3, U32.add(pc, 3)) == Some{w} : Mu()}, run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +h: Has(vs, r)) -> Plain(v, u, ws, U32.add(pc, w), r):
  C.ran(Plain(v, u, ws, U32.add(pc, w), r), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +e => +q => plain.more(v, y, u, ws, U32.add(pc, w), r, quiet(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, e),
      plain.sw(r, xs, y, ws, u, many(vs, v, xs, y, (Nil{}, f), e), pc, w, head.full(vs, v, xs, y, f, e), La.stays(Ks.Turn.head(), 0, 0, Ma.Pc(), pc, vs, v, xs, y, {==}, e, hp), head(w, vs, v, pc, xs, y, f, hp, c0, c3, e), q, four(r, Ks.Turn.head(), 0, 0, vs, v, xs, y, ({==}, ({==}, ({==}, {==}))), e, h))))

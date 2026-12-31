import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lets.bend as L

# No code loses a variable
# ========================

def Vs() -> Data:
  List<&2, U32>

def Ran(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers) -> Data:
  {Me.Code.run(c, n, k, i, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}

def St.vars(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def bind.split(-A: Data, -B: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, +y: B, h: {Maybe.bind(&2, A, B, m, f) == Some{y} : Maybe<&2, B>}) -> Sigma<A, x => {m == Some{x} : Maybe<&2, A>} & {f(x) == Some{y} : Maybe<&2, B>}>:
  match m:
    case None{}:
      K.none.some(B, (Sigma<A, x => {None{} == Some{x} : Maybe<&2, A>} & {f(x) == Some{y} : Maybe<&2, B>}>), y, h)
    case Some{+x}:
      (x, ({==}, h))

def then.split(m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> Maybe<&2, Me.St>, +y: Me.St, h: {Me.St.then(m, f) == Some{y} : Maybe<&2, Me.St>}) -> Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {f(us)(ds) == Some{y} : Maybe<&2, Me.St>}>>:
  match m:
    case None{}:
      K.none.some(Me.St, (Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {None{} == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {f(us)(ds) == Some{y} : Maybe<&2, Me.St>}>>), y, h)
    case Some{Me.St{+us, +ds}}:
      (us, (ds, ({==}, h)))

def after.set(+d: Sh.Code, +v: U32, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>, +r: L.Room(vs),
    s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    next: @+us: Vs() -> L.Room(us) -> Ran(d, n, k, i, us, bs, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+x, (_, h)):
      next(Me.With(U32, vs, v, 0, x))(L.room.puts([L.Known{v, x}], vs, r))(h)

def after.write(+d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, Mm.Buffers>, s: Sigma<Mm.Buffers, ds => {m == Some{ds} : Maybe<&2, Mm.Buffers>} & {Me.Code.run(d, n, k, i, vs, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    next: @+ds: Mm.Buffers -> Ran(d, n, k, i, vs, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+ds, (_, h)):
      next(ds)(h)

def after.value(+d: Sh.Code, +b: U32, +n: U32, +k: U32, +i: U32, +j: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>,
    s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    next: @+ds: Mm.Buffers -> Ran(d, n, k, i, vs, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+x, (_, h)):
      after.write(d, n, k, i, vs, ws, cs, Me.Write(bs, b, j, x), bind.split(Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds), Me.St{ws, cs}, h), next)

def after.place(+d: Sh.Code, +b: U32, +e: Sh.Exp, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>,
    s: Sigma<U32, j => {m == Some{j} : Maybe<&2, U32>} & {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    next: @+ds: Mm.Buffers -> Ran(d, n, k, i, vs, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+j, (_, h)):
      after.value(d, b, n, k, i, j, vs, bs, ws, cs, Me.Exp.eval(e, n, vs, bs), bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds)), Me.St{ws, cs}, h), next)

def after.part(+d: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, Me.St>, s: Sigma<Vs(), us => Sigma<Mm.Buffers, ds => {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} & {Me.Code.run(d, n, k, i, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>>,
    one: @+us: Vs() -> @+ds: Mm.Buffers -> {m == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} -> L.Room(us), next: @+us: Vs() -> @+ds: Mm.Buffers -> L.Room(us) -> Ran(d, n, k, i, us, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+us, (+ds, (a, b))):
      next(us)(ds)(one(us)(ds)(a))(b)

def pick.room(q: Bool, +a: Maybe<&2, Me.St>, +b: Maybe<&2, Me.St>, +us: Vs(), +ds: Mm.Buffers, h: {Bool.pick(Maybe<&2, Me.St>, q, a, b) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}, x: {a == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} -> L.Room(us), y: {b == Some{Me.St{us, ds}} : Maybe<&2, Me.St>} -> L.Room(us)) -> L.Room(us):
  match q:
    case True{}:
      x(h)
    case False{}:
      y(h)

def after.test(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>,
    s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>,
    x: @+us: Vs() -> @+ds: Mm.Buffers -> Ran(a, n, k, i, vs, bs, us, ds) -> L.Room(us), y: @+us: Vs() -> @+ds: Mm.Buffers -> Ran(b, n, k, i, vs, bs, us, ds) -> L.Room(us),
    next: @+us: Vs() -> @+ds: Mm.Buffers -> L.Room(us) -> Ran(d, n, k, i, us, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+v, (_, h)):
      +pa = Me.Code.run(a, n, k, i, vs, bs)
      +pb = Me.Code.run(b, n, k, i, vs, bs)
      +q = U32.is_ne(v, 0)
      after.part(d, n, k, i, ws, cs, Bool.pick(Maybe<&2, Me.St>, q, pa, pb), then.split(Bool.pick(Maybe<&2, Me.St>, q, pa, pb), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h), +us => +ds => g => pick.room(q, pa, pb, us, ds, g, x(us)(ds), y(us)(ds)), next)

def after.switch(+c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +m: Maybe<&2, U32>,
    s: Sigma<U32, x => {m == Some{x} : Maybe<&2, U32>} & {Me.St.then(Me.Code.run(c, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}>, x: @+j: U32 -> @+us: Vs() -> @+ds: Mm.Buffers -> Ran(c, n, j, 0, vs, bs, us, ds) -> L.Room(us),
    next: @+us: Vs() -> @+ds: Mm.Buffers -> L.Room(us) -> Ran(d, n, k, i, us, ds, ws, cs) -> L.Room(ws)) -> L.Room(ws):
  match s:
    case (+j, (_, h)):
      after.part(d, n, k, i, ws, cs, Me.Code.run(c, n, j, 0, vs, bs), then.split(Me.Code.run(c, n, j, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds), Me.St{ws, cs}, h), x(j), next)

def room(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +r: L.Room(vs), h: Ran(c, n, k, i, vs, bs, ws, cs)) -> L.Room(ws):
  match c:
    case Sh.Code.end{}:
      %Equal.cong(Me.St, Vs(), s => St.vars(s), Me.St{vs, bs}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{vs, bs}, Me.St{ws, cs}, h)) : L.Room(_)
      r
    case Sh.Code.set{+v, +e, +d}:
      after.set(d, v, n, k, i, vs, bs, ws, cs, Me.Exp.eval(e, n, vs, bs), r, bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs), Me.St{ws, cs}, h), +us => +q => g => room(d, n, k, i, us, bs, ws, cs, q, g))
    case Sh.Code.put{+b, +a, +e, +d}:
      after.place(d, b, e, n, k, i, vs, bs, ws, cs, Me.Exp.eval(a, n, vs, bs), bind.split(U32, Me.St, Me.Exp.eval(a, n, vs, bs), j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), ds => Me.Code.run(d, n, k, i, vs, ds))), Me.St{ws, cs}, h),
        +ds => g => room(d, n, k, i, vs, ds, ws, cs, r, g))
    case Sh.Code.if{+t, +a, +b, +d}:
      after.test(a, b, d, n, k, i, vs, bs, ws, cs, Me.Exp.eval(t, n, vs, bs), bind.split(U32, Me.St, Me.Exp.eval(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h),
        +us => +ds => g => room(a, n, k, i, vs, bs, us, ds, r, g), +us => +ds => g => room(b, n, k, i, vs, bs, us, ds, r, g), +us => +ds => +q => g => room(d, n, k, i, us, ds, ws, cs, q, g))
    case Sh.Code.switch{+e, +cc, +d}:
      after.switch(cc, d, n, k, i, vs, bs, ws, cs, Me.Exp.eval(e, n, vs, bs), bind.split(U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(cc, n, x, 0, vs, bs), us => ds => Me.Code.run(d, n, k, i, us, ds)), Me.St{ws, cs}, h),
        +j => +us => +ds => g => room(cc, n, j, 0, vs, bs, us, ds, r, g), +us => +ds => +q => g => room(d, n, k, i, us, ds, ws, cs, q, g))
    case Sh.Code.case{+a, +d}:
      pick.room(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(d, n, k, U32.inc(i), vs, bs), ws, cs, h, g => room(a, n, k, i, vs, bs, ws, cs, r, g), g => room(d, n, k, U32.inc(i), vs, bs, ws, cs, r, g))

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./board_text.bend as Bt
import ./lets.bend as L
import ./writes.bend as Wr
import ./cells.bend as C
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/kit.bend as K

# Up to a piece of code
# =====================
#
# A run that ./areas_run.bend computes is a whole one. Some code goes on with a piece that has a proof of its own. So here is a code with another one behind it.

def Xs() -> Data:
  List<&2, U32>

def Then(c: Sh.Code, +d: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.end{}:
      d
    case Sh.Code.set{i, e, r}:
      Sh.Code.set{i, e, Then(r, d)}
    case Sh.Code.put{b, i, e, r}:
      Sh.Code.put{b, i, e, Then(r, d)}
    case Sh.Code.if{t, a, b, r}:
      Sh.Code.if{t, a, b, Then(r, d)}
    case Sh.Code.switch{e, cs, r}:
      Sh.Code.switch{e, cs, Then(r, d)}
    case Sh.Code.case{a, cs}:
      Sh.Code.case{a, cs}

# no part of a switch
def Is.whole(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, r}:
      Is.whole(r)
    case Sh.Code.put{_, _, _, r}:
      Is.whole(r)
    case Sh.Code.if{_, _, _, r}:
      Is.whole(r)
    case Sh.Code.switch{_, _, r}:
      Is.whole(r)
    case Sh.Code.case{_, _}:
      False{}

def Code(+c: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  Me.Code.run(G.Group.slice(c), n, 0, 0, vs, bs)

# d after the run m
def Goes(m: Maybe<&2, Me.St>, +d: Sh.Code, +n: U32) -> Maybe<&2, Me.St>:
  Me.St.then(m, ws => cs => Code(d, n, ws, cs))

def bind.goes(-X: Data, m: Maybe<&2, X>, f: X -> Maybe<&2, Me.St>, g: X -> Maybe<&2, Me.St>, +d: Sh.Code, +n: U32, h: @+x: X -> {f(x) == Goes(g(x), d, n) : Maybe<&2, Me.St>}) -> {Maybe.bind(&2, X, Me.St, m, f) == Goes(Maybe.bind(&2, X, Me.St, m, g), d, n) : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def then.goes(m: Maybe<&2, Me.St>, +r: Sh.Code, +d: Sh.Code, +n: U32, h: @+ws: Xs() -> @+cs: Mm.Buffers -> {Code(Then(r, d), n, ws, cs) == Goes(Code(r, n, ws, cs), d, n) : Maybe<&2, Me.St>}) -> {Goes(m, Then(r, d), n) == Goes(Goes(m, r, n), d, n) : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{+ws, +cs}}:
      h(ws)(cs)

def then(c: Sh.Code, +d: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +w: {Is.whole(c) == True{} : Bool}) -> {Code(Then(c, d), n, vs, bs) == Goes(Code(c, n, vs, bs), d, n) : Maybe<&2, Me.St>}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+i, +e, +r}:
      bind.goes(U32, V.Num(e, n, vs, bs), x => Code(Then(r, d), n, Me.With(U32, vs, i, 0, x), bs), x => Code(r, n, Me.With(U32, vs, i, 0, x), bs), d, n, +x => then(r, d, n, Me.With(U32, vs, i, 0, x), bs, w))
    case Sh.Code.put{+b, +a, +e, +r}:
      bind.goes(U32, V.At(b, a, n, vs, bs), +i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => Code(Then(r, d), n, vs, ds))),
        +i => Maybe.bind(&2, U32, Me.St, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => Code(r, n, vs, ds))), d, n,
        +i => bind.goes(U32, V.Num(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => Code(Then(r, d), n, vs, ds)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, i, x), ds => Code(r, n, vs, ds)), d, n,
          +x => bind.goes(Mm.Buffers, Me.Write(bs, b, i, x), ds => Code(Then(r, d), n, vs, ds), ds => Code(r, n, vs, ds), d, n, +ds => then(r, d, n, vs, ds, w))))
    case Sh.Code.if{+t, +a, +b, +r}:
      bind.goes(U32, V.Num(t, n, vs, bs), +x => Goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Code(a, n, vs, bs), Code(b, n, vs, bs)), Then(r, d), n), +x => Goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Code(a, n, vs, bs), Code(b, n, vs, bs)), r, n), d, n,
        +x => then.goes(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Code(a, n, vs, bs), Code(b, n, vs, bs)), r, d, n, +ws => +cs => then(r, d, n, ws, cs, w)))
    case Sh.Code.switch{+e, +cs, +r}:
      bind.goes(U32, V.Num(e, n, vs, bs), +x => Goes(Me.Code.run(G.Group.slice(cs), n, x, 0, vs, bs), Then(r, d), n), +x => Goes(Me.Code.run(G.Group.slice(cs), n, x, 0, vs, bs), r, n), d, n,
        +x => then.goes(Me.Code.run(G.Group.slice(cs), n, x, 0, vs, bs), r, d, n, +ws => +ds => then(r, d, n, ws, ds, w)))
    case Sh.Code.case{+a, +cs}:
      K.ff(({Code(Sh.Code.case{a, cs}, n, vs, bs) == Goes(Code(Sh.Code.case{a, cs}, n, vs, bs), d, n) : Maybe<&2, Me.St>}), w)

# the run m goes on as d from the state z
def Until(+m: Maybe<&2, Me.St>, +d: Sh.Code, z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32) -> Data:
  match z:
    case R.State{+us, +ps}:
      Sigma<&2, &2, Mm.Buffers, cs => K.P2({m == Code(d, n, L.Puts(V.Un(us, rs), vs), cs) : Maybe<&2, Me.St>}, K.P2(R.Sure(us, vs, fs, ps, cs, rs, s), K.P2(R.Miss(ps, rs, s, b, j), C.Kept(bs, cs, b, j))))>

def until(+c: Sh.Code, +d: Sh.Code, z: R.State, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +w: {Is.whole(c) == True{} : Bool}, x: R.Ends(R.Run(c, n, us, vs, bs, rs), z, vs, fs, bs, rs, s, b, j)) ->
    Until(R.Run(Then(c, d), n, us, vs, bs, rs), d, z, n, vs, fs, bs, rs, s, b, j):
  match z x:
    case R.State{+u1, +ps} Tuple{+cs, (+run, more)}:
      +ws = L.Puts(V.Un(us, rs), vs)
      (cs, (Equal.trans(Maybe<&2, Me.St>, Code(Then(c, d), n, ws, bs), Goes(Code(c, n, ws, bs), d, n), Code(d, n, L.Puts(V.Un(u1, rs), vs), cs), then(c, d, n, ws, bs, w),
        (%Equal.sym(Maybe<&2, Me.St>, Code(c, n, ws, bs), Some{Me.St{L.Puts(V.Un(u1, rs), vs), cs}}, run) : {Goes(_, d, n) == Code(d, n, L.Puts(V.Un(u1, rs), vs), cs) : Maybe<&2, Me.St>}; {==})), more))

# the same run, said of another code
def until.from(+m: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, +d: Sh.Code, z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == q : Maybe<&2, Me.St>}, kp: C.Kept(bs, ds, b, j), x: Until(q, d, z, n, vs, fs, ds, rs, s, b, j)) -> Until(m, d, z, n, vs, fs, bs, rs, s, b, j):
  match z kp x:
    case R.State{+us, +ps} Tuple{a1, a2} Tuple{+cs, (run, (su, (mi, (b1, b2))))}:
      (cs, (Equal.trans(Maybe<&2, Me.St>, m, q, Code(d, n, L.Puts(V.Un(us, rs), vs), cs), e, run), (su, (mi, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(ds, b, j), Me.Read(bs, b, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(ds, b), Wr.Size(bs, b), b2, a2))))))

# a question at the end of a code
def whole(m: Maybe<&2, Me.St>) -> {Me.St.then(m, ws => cs => Some{Me.St{ws, cs}}) == m : Maybe<&2, Me.St>}:
  match m:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def either(q: Bool, +a: Sh.Code, +b: Sh.Code, +n: U32, +vs: Xs(), +bs: Mm.Buffers) -> {Bool.pick(Maybe<&2, Me.St>, q, Code(a, n, vs, bs), Code(b, n, vs, bs)) == Code(Bool.pick(Sh.Code, q, a, b), n, vs, bs) : Maybe<&2, Me.St>}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def ask(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +su: R.Sure(us, vs, fs, ps, bs, rs, s), +h: {V.Sx(t, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}) ->
    {R.Run(Sh.Code.if{t, a, b, Sh.Code.end{}}, n, us, vs, bs, rs) == R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, b), n, us, vs, bs, rs) : Maybe<&2, Me.St>}:
  +ws = L.Puts(V.Un(us, rs), vs)
  +q = U32.is_ne(A.Real(v, rs), 0)
  %Equal.sym(Maybe<&2, U32>, V.Num(t, n, ws, bs), Some{A.Real(v, rs)}, R.value(t, n, us, vs, fs, ps, bs, rs, s, v, r, fi, su, h)) :
    {Maybe.bind(&2, U32, Me.St, _, +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Code(a, n, ws, bs), Code(b, n, ws, bs)), us => ds => Some{Me.St{us, ds}})) == Code(Bool.pick(Sh.Code, q, a, b), n, ws, bs) : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, Me.St.then(Bool.pick(Maybe<&2, Me.St>, q, Code(a, n, ws, bs), Code(b, n, ws, bs)), us => ds => Some{Me.St{us, ds}}), Bool.pick(Maybe<&2, Me.St>, q, Code(a, n, ws, bs), Code(b, n, ws, bs)), Code(Bool.pick(Sh.Code, q, a, b), n, ws, bs),
    whole(Bool.pick(Maybe<&2, Me.St>, q, Code(a, n, ws, bs), Code(b, n, ws, bs))), either(q, a, b, n, ws, bs))

def after.of(+u1: V.Facts(), +ps: V.Cells(), +c1: Sh.Code, +t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +h: {V.Sx(t, u1, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>},
    x: Until(R.Run(Then(c1, Sh.Code.if{t, a, e, Sh.Code.end{}}), n, us, vs, bs, rs), Sh.Code.if{t, a, e, Sh.Code.end{}}, R.State{u1, ps}, n, vs, fs, bs, rs, s, b, j)) -> Until(R.Run(Then(c1, Sh.Code.if{t, a, e, Sh.Code.end{}}), n, us, vs, bs, rs), Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), R.State{u1, ps}, n, vs, fs, bs, rs, s, b, j):
  match x:
    case (+cs, (+run, (+su, more))):
      (cs, (Equal.trans(Maybe<&2, Me.St>, R.Run(Then(c1, Sh.Code.if{t, a, e, Sh.Code.end{}}), n, us, vs, bs, rs), R.Run(Sh.Code.if{t, a, e, Sh.Code.end{}}, n, u1, vs, cs, rs), R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), n, u1, vs, cs, rs), run, ask(t, a, e, n, u1, vs, fs, ps, cs, rs, s, v, r, fi, su, h)), (su, more)))

# after such a question, from the state z1 on
def after(z1: R.State, +c1: Sh.Code, +t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +us: V.Facts(), +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +w: {Is.whole(c1) == True{} : Bool}, +h: {V.Sx(t, R.State.us(z1), fs, R.State.ps(z1), rs) == Some{v} : Maybe<&2, A.Val>},
    x: R.Ends(R.Run(c1, n, us, vs, bs, rs), z1, vs, fs, bs, rs, s, b, j)) -> Until(R.Run(Then(c1, Sh.Code.if{t, a, e, Sh.Code.end{}}), n, us, vs, bs, rs), Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), z1, n, vs, fs, bs, rs, s, b, j):
  match z1 x:
    case R.State{+u1, +ps} x:
      after.of(u1, ps, c1, t, a, e, n, us, vs, fs, bs, rs, s, b, j, v, r, fi, h, until(c1, Sh.Code.if{t, a, e, Sh.Code.end{}}, R.State{u1, ps}, n, us, vs, fs, bs, rs, s, b, j, w, x))

# the next piece is one that a computation runs
def on.of(+m: Maybe<&2, Me.St>, +c: Sh.Code, +d: Sh.Code, +u1: V.Facts(), +p1: V.Cells(), +z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +w: {Is.whole(c) == True{} : Bool}, +h: {R.Go(c, u1, fs, p1, rs) == Some{z} : Maybe<&2, R.State>},
    x: Until(m, Then(c, d), R.State{u1, p1}, n, vs, fs, bs, rs, s, b, j)) -> Until(m, d, z, n, vs, fs, bs, rs, s, b, j):
  match x:
    case (+cs, (+run, (+su, (+mi, +kp)))):
      until.from(m, R.Run(Then(c, d), n, u1, vs, cs, rs), d, z, n, vs, fs, bs, cs, rs, s, b, j, run, kp, until(c, d, z, n, u1, vs, fs, cs, rs, s, b, j, w, R.go(c, n, u1, vs, fs, p1, cs, z, rs, s, b, j, r, fi, su, mi, h)))

def on(+m: Maybe<&2, Me.St>, +c: Sh.Code, +d: Sh.Code, z1: R.State, +z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +w: {Is.whole(c) == True{} : Bool}, h: {R.Go(c, R.State.us(z1), fs, R.State.ps(z1), rs) == Some{z} : Maybe<&2, R.State>},
    x: Until(m, Then(c, d), z1, n, vs, fs, bs, rs, s, b, j)) -> Until(m, d, z, n, vs, fs, bs, rs, s, b, j):
  match z1:
    case R.State{+u1, +p1}:
      on.of(m, c, d, u1, p1, z, n, vs, fs, bs, rs, s, b, j, r, fi, w, h, x)

# or a question at the end of the code
def on.ask.of(+m: Maybe<&2, Me.St>, +t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +u1: V.Facts(), +p1: V.Cells(), +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), +h: {V.Sx(t, u1, fs, p1, rs) == Some{v} : Maybe<&2, A.Val>},
    x: Until(m, Sh.Code.if{t, a, e, Sh.Code.end{}}, R.State{u1, p1}, n, vs, fs, bs, rs, s, b, j)) -> Until(m, Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), R.State{u1, p1}, n, vs, fs, bs, rs, s, b, j):
  match x:
    case (+cs, (+run, (+su, more))):
      (cs, (Equal.trans(Maybe<&2, Me.St>, m, R.Run(Sh.Code.if{t, a, e, Sh.Code.end{}}, n, u1, vs, cs, rs), R.Run(Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), n, u1, vs, cs, rs), run, ask(t, a, e, n, u1, vs, fs, p1, cs, rs, s, v, r, fi, su, h)), (su, more)))

def on.ask(+m: Maybe<&2, Me.St>, +t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, z1: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +v: A.Val, +r: L.Room(vs), +fi: A.Areas.fine(rs), h: {V.Sx(t, R.State.us(z1), fs, R.State.ps(z1), rs) == Some{v} : Maybe<&2, A.Val>},
    x: Until(m, Sh.Code.if{t, a, e, Sh.Code.end{}}, z1, n, vs, fs, bs, rs, s, b, j)) -> Until(m, Bool.pick(Sh.Code, U32.is_ne(A.Real(v, rs), 0), a, e), z1, n, vs, fs, bs, rs, s, b, j):
  match z1:
    case R.State{+u1, +p1}:
      on.ask.of(m, t, a, e, u1, p1, n, vs, fs, bs, rs, s, b, j, v, r, fi, h, x)

# a question whose answer q is not a number that is written down
def go.either(q: Bool, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +z: R.State, +w: R.State, hz: {R.Go(Bool.pick(Sh.Code, q, a, b), us, fs, ps, rs) == Some{z} : Maybe<&2, R.State>}, +hw: {R.Go(d, R.State.us(z), fs, R.State.ps(z), rs) == Some{w} : Maybe<&2, R.State>}) ->
    {Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, q, R.Go(a, us, fs, ps, rs), R.Go(b, us, fs, ps, rs)), +z => R.Go(d, R.State.us(z), fs, R.State.ps(z), rs)) == Some{w} : Maybe<&2, R.State>}:
  match q:
    case True{}:
      %Equal.sym(Maybe<&2, R.State>, R.Go(a, us, fs, ps, rs), Some{z}, hz) : {Maybe.bind(&2, R.State, R.State, _, +z => R.Go(d, R.State.us(z), fs, R.State.ps(z), rs)) == Some{w} : Maybe<&2, R.State>}
      hw
    case False{}:
      %Equal.sym(Maybe<&2, R.State>, R.Go(b, us, fs, ps, rs), Some{z}, hz) : {Maybe.bind(&2, R.State, R.State, _, +z => R.Go(d, R.State.us(z), fs, R.State.ps(z), rs)) == Some{w} : Maybe<&2, R.State>}
      hw

def go.if(+q: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +us: V.Facts(), +fs: V.Facts(), +ps: V.Cells(), +rs: A.Areas(), +v: A.Val, +z: R.State, +w: R.State, +ht: {V.Sx(t, us, fs, ps, rs) == Some{v} : Maybe<&2, A.Val>}, +hq: {U32.is_ne(A.Real(v, rs), 0) == q : Bool},
    hz: {R.Go(Bool.pick(Sh.Code, q, a, b), us, fs, ps, rs) == Some{z} : Maybe<&2, R.State>}, +hw: {R.Go(d, R.State.us(z), fs, R.State.ps(z), rs) == Some{w} : Maybe<&2, R.State>}) -> {R.Go(Sh.Code.if{t, a, b, d}, us, fs, ps, rs) == Some{w} : Maybe<&2, R.State>}:
  %Equal.sym(Maybe<&2, A.Val>, V.Sx(t, us, fs, ps, rs), Some{v}, ht) : {Maybe.bind(&2, A.Val, R.State, _, +v => Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, U32.is_ne(A.Real(v, rs), 0), R.Go(a, us, fs, ps, rs), R.Go(b, us, fs, ps, rs)), +z => R.Go(d, R.State.us(z), fs, R.State.ps(z), rs))) == Some{w} : Maybe<&2, R.State>}
  %Equal.sym(Bool, U32.is_ne(A.Real(v, rs), 0), q, hq) : {Maybe.bind(&2, R.State, R.State, Bool.pick(Maybe<&2, R.State>, _, R.Go(a, us, fs, ps, rs), R.Go(b, us, fs, ps, rs)), +z => R.Go(d, R.State.us(z), fs, R.State.ps(z), rs)) == Some{w} : Maybe<&2, R.State>}
  go.either(q, a, b, d, us, fs, ps, rs, z, w, hz, hw)

# the answer of a comparison
def bit(q: Bool) -> {U32.is_ne(Me.Bit(q), 0) == q : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      {==}

def look.on(q: Bool, +vs: Xs(), +x: U32, +s: U32, h: {Bool.not(q) == True{} : Bool}, hs: Bt.Vars.has(vs, G.Base(), s)) -> {Bool.pick(Maybe<&2, U32>, q, Some{x}, Me.At(U32, vs, G.Base(), 0)) == Some{s} : Maybe<&2, U32>}:
  match q:
    case True{}:
      K.ff(({Some{x} == Some{s} : Maybe<&2, U32>}), h)
    case False{}:
      hs

# a variable gets a value that is known from somewhere else, for instance from the words of another lane
def reads(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: Xs(), +fs: V.Facts(), +ps: V.Cells(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +x: U32, he: {V.Num(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, +hm: {R.May(i) == True{} : Bool},
    +ha: L.Has.all(V.Un(fs, rs), vs), +hs: Bt.Vars.has(vs, G.Base(), s), +al: V.All(ps, rs, s, bs), +mi: R.Miss(ps, rs, s, b, j)) -> Until(Code(Sh.Code.set{i, e, d}, n, vs, bs), d, R.State{[V.Fact{i, A.Num{x}}], ps}, n, vs, fs, bs, rs, s, b, j):
  +ho = {K.and.l(L.Ok(i), Bool.not(U32.is_eq(i, G.Base())), hm) : {L.Ok(i) == True{} : Bool}}
  +hn = {K.and.r(L.Ok(i), Bool.not(U32.is_eq(i, G.Base())), hm) : {Bool.not(U32.is_eq(i, G.Base())) == True{} : Bool}}
  (bs, ((%Equal.sym(Maybe<&2, U32>, V.Num(e, n, vs, bs), Some{x}, he) : {Maybe.bind(&2, U32, Me.St, _, x => Code(d, n, Me.With(U32, vs, i, 0, x), bs)) == Code(d, n, Me.With(U32, vs, i, 0, x), bs) : Maybe<&2, Me.St>}; {==}),
    ((ha, ((%Equal.sym(Bool, L.Ok(i), True{}, ho) : {_ && True{} == True{} : Bool}; {==}), (look.on(U32.is_eq(i, G.Base()), vs, x, s, hn, hs), al))), (mi, ({==}, {==})))))

# the last piece is one that a computation runs
def ends.from(+m: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, z: R.State, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +ds: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +e: {m == q : Maybe<&2, Me.St>}, kp: C.Kept(bs, ds, b, j), x: R.Ends(q, z, vs, fs, ds, rs, s, b, j)) -> R.Ends(m, z, vs, fs, bs, rs, s, b, j):
  match z kp x:
    case R.State{+us, +ps} Tuple{a1, a2} Tuple{+cs, (run, (su, (mi, (b1, b2))))}:
      (cs, (Equal.trans(Maybe<&2, Me.St>, m, q, Some{Me.St{L.Puts(V.Un(us, rs), vs), cs}}, e, run), (su, (mi, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, b, j), Me.Read(ds, b, j), Me.Read(bs, b, j), b1, a1), Equal.trans(Maybe<&2, U32>, Wr.Size(cs, b), Wr.Size(ds, b), Wr.Size(bs, b), b2, a2))))))

def on.end.of(+m: Maybe<&2, Me.St>, +c: Sh.Code, +u1: V.Facts(), +p1: V.Cells(), +z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), +h: {R.Go(c, u1, fs, p1, rs) == Some{z} : Maybe<&2, R.State>},
    x: Until(m, c, R.State{u1, p1}, n, vs, fs, bs, rs, s, b, j)) -> R.Ends(m, z, vs, fs, bs, rs, s, b, j):
  match x:
    case (+cs, (+run, (+su, (+mi, +kp)))):
      ends.from(m, R.Run(c, n, u1, vs, cs, rs), z, vs, fs, bs, cs, rs, s, b, j, run, kp, R.go(c, n, u1, vs, fs, p1, cs, z, rs, s, b, j, r, fi, su, mi, h))

def on.end(+m: Maybe<&2, Me.St>, +c: Sh.Code, z1: R.State, +z: R.State, +n: U32, +vs: Xs(), +fs: V.Facts(), +bs: Mm.Buffers, +rs: A.Areas(), +s: U32, +b: U32, +j: U32, +r: L.Room(vs), +fi: A.Areas.fine(rs), h: {R.Go(c, R.State.us(z1), fs, R.State.ps(z1), rs) == Some{z} : Maybe<&2, R.State>},
    x: Until(m, c, z1, n, vs, fs, bs, rs, s, b, j)) -> R.Ends(m, z, vs, fs, bs, rs, s, b, j):
  match z1:
    case R.State{+u1, +p1}:
      on.end.of(m, c, u1, p1, z, n, vs, fs, bs, rs, s, b, j, r, fi, h, x)

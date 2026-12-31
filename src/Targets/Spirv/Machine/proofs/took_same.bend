import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_shader.bend as Ss
import ./together_same.bend as Sa
import ./took.bend as Tk

# A run takes as many steps
# =========================
#
# ./together_same.bend: a code gives the same on the buffers u as on m, when both have the same word at each place that it touches on m. Here: then it also takes as many steps.

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def word.same(-f: U32 -> Nat, -g: U32 -> Nat, +p: Mu(), +q: Mu(), +x: U32, ep: {p == Some{x} : Mu()}, eq: {q == Some{x} : Mu()}, h: {f(x) == g(x) : Nat}) -> {Tk.On.word(p, f) == Tk.On.word(q, g) : Nat}:
  %Equal.sym(Mu(), p, Some{x}, ep) : {Tk.On.word(_, f) == Tk.On.word(q, g) : Nat}
  %Equal.sym(Mu(), q, Some{x}, eq) : {f(x) == Tk.On.word(_, g) : Nat}
  h

def mem.same(-f: Mm.Buffers -> Nat, -g: Mm.Buffers -> Nat, +p: Maybe<&2, Mm.Buffers>, +q: Maybe<&2, Mm.Buffers>, +x: Mm.Buffers, +y: Mm.Buffers, ep: {p == Some{x} : Maybe<&2, Mm.Buffers>}, eq: {q == Some{y} : Maybe<&2, Mm.Buffers>}, h: {f(x) == g(y) : Nat}) -> {Tk.On.mem(p, f) == Tk.On.mem(q, g) : Nat}:
  %Equal.sym(Maybe<&2, Mm.Buffers>, p, Some{x}, ep) : {Tk.On.mem(_, f) == Tk.On.mem(q, g) : Nat}
  %Equal.sym(Maybe<&2, Mm.Buffers>, q, Some{y}, eq) : {f(x) == Tk.On.mem(_, g) : Nat}
  h

# what comes after a run that ends the same on both
def state.same(-f: Vs() -> Mm.Buffers -> Nat, -g: Vs() -> Mm.Buffers -> Nat, +w: Mst(), +r: Mst(), +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), er: {r == Some{Me.St{ws, cs}} : Mst()}, h: Sa.Res(ts, w, Me.St{ws, cs}), next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, cs, u2) -> {f(ws)(u2) == g(ws)(cs) : Nat}) ->
  {Tk.On.state(w, f) == Tk.On.state(r, g) : Nat}:
  match h:
    case (+u2, (e, +a)):
      %Equal.sym(Mst(), w, Some{Me.St{ws, u2}}, e) : {Tk.On.state(_, f) == Tk.On.state(r, g) : Nat}
      %Equal.sym(Mst(), r, Some{Me.St{ws, cs}}, er) : {f(ws)(u2) == Tk.On.state(_, g) : Nat}
      next(u2)(a)

# The parts of the count
# ----------------------

def Of.set(+v: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +r: Nat, x: U32) -> Nat:
  X.Exp.cost(e, 1n+Tk.Code.took(d, n, k, i, Me.With(U32, vs, v, 0, x), m, r))

def Of.put(+y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +r: Nat, z: Mm.Buffers) -> Nat:
  X.Exp.cost(y, X.Exp.cost(e, 2n+Tk.Code.took(d, n, k, i, vs, z, r)))

def Of.puts(+b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +r: Nat, +v: U32, x: U32) -> Nat:
  Tk.On.mem(Me.Write(m, b, v, x), z => Of.put(y, e, d, n, k, i, vs, r, z))

def Two(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> Mst():
  Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))

def Two.touches(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m))

def Rest(+d: Sh.Code, +n: U32, +k: U32, +i: U32, +r: Nat, w: Mst()) -> Nat:
  Tk.On.state(w, ws => cs => Tk.Code.took(d, n, k, i, ws, cs, r))

def Of.if(+e: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +r: Nat, +x: U32) -> Nat:
  X.Exp.cost(e, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a, n, k, i, vs, m, 1n+Rest(d, n, k, i, r, Two(a, b, n, k, i, vs, m, x))), Tk.Code.took(b, n, k, i, vs, m, 1n+Rest(d, n, k, i, r, Two(a, b, n, k, i, vs, m, x)))))

def Of.switch(+e: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +r: Nat, +x: U32) -> Nat:
  X.Exp.cost(e, 1n+Tk.Code.took(c, n, x, 0, vs, m, Rest(d, n, k, i, r, Me.Code.run(c, n, x, 0, vs, m))))

# what the parts touch
def Wrote(+b: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +j: U32, x: U32) -> T.Touches():
  T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))

def Puts(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +j: U32) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), y => Wrote(b, d, n, k, i, vs, m, j, y))}

def Ifs(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(Two.touches(a, b, n, k, i, vs, m, x), T.After(Two(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

def Switch(+c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(T.Code.touches(c, n, x, 0, vs, m), T.After(Me.Code.run(c, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

# the same write on both
def Goes(+ts: T.Touches(), +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>}, Sa.Agree(ts, z, u2))>

def Mark(m: Mm.Buffers) -> Mst():
  Some{Me.St{Nil{}, m}}

def mark.of(q: Maybe<&2, Mm.Buffers>, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ts: T.Touches(), +z: Mm.Buffers, +e: {Me.Write(u, b, j, x) == q : Maybe<&2, Mm.Buffers>}, h: Sa.Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, q, cs => Mark(cs)), Me.St{Nil{}, z})) -> Goes(ts, u, b, j, x, z):
  match q e h:
    case None{} _ Tuple{+u2, Tuple{no, _}}:
      Tp.none.some(Goes(ts, u, b, j, x, z), Me.St, Me.St{Nil{}, u2}, no)
    case Some{+w} +e1 Tuple{+u2, Tuple{y, +ag}}:
      (w, (e1, (%Equal.sym(Mm.Buffers, w, u2, Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{Nil{}, w}, Me.St{Nil{}, u2}, K.some.inj(Me.St, Me.St{Nil{}, w}, Me.St{Nil{}, u2}, y))) : Sa.Agree(ts, z, _); ag)))

def write(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, +p: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +a: Sa.Agree(ts, m, u), +g: St.In(T.Touch{True{}, b, j}, ts)) -> Goes(ts, u, b, j, x, z):
  mark.of(Me.Write(u, b, j, x), u, b, j, x, ts, z, {==}, Sa.put(ts, m, u, b, j, x, z, cs => Mark(cs), Me.St{Nil{}, z}, p, a, g, +u2 => +a2 => (u2, ({==}, a2))))

def two.res(+a1: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +s: Me.St, +ts: T.Touches(), +a: Sa.Agree(ts, m, u), h: {Two(a1, b, n, k, i, vs, m, x) == Some{s} : Mst()}, g: Xt.Subs(Two.touches(a1, b, n, k, i, vs, m, x), ts)) -> Sa.Res(ts, Two(a1, b, n, k, i, vs, u, x), s):
  Sa.branch(U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), s, h, g,
    p3 => tg => Sa.code(a1, n, k, i, vs, ts, m, u, s, p3, tg, a), p3 => tg => Sa.code(b, n, k, i, vs, ts, m, u, s, p3, tg, a))

def branch(q: Bool, +s: Me.St, -A: Mst(), -B: Mst(), +ts: T.Touches(), -ta: T.Touches(), -tb: T.Touches(), -ma: Nat, -mb: Nat, -ua: Nat, -ub: Nat, h: {Bool.pick(Mst(), q, A, B) == Some{s} : Mst()}, g: Xt.Subs(Bool.pick(T.Touches(), q, ta, tb), ts),
  x: {A == Some{s} : Mst()} -> Xt.Subs(ta, ts) -> {ua == ma : Nat}, y: {B == Some{s} : Mst()} -> Xt.Subs(tb, ts) -> {ub == mb : Nat}) -> {Bool.pick(Nat, q, ua, ub) == Bool.pick(Nat, q, ma, mb) : Nat}:
  match q:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def put.on(+b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +ts: T.Touches(), +x0: Nat, +y0: Nat, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  g: Goes(ts, u, b, j, x, z), next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, z, u2) -> {Tk.Code.took(d, n, k, i, vs, u2, x0) == Tk.Code.took(d, n, k, i, vs, z, y0) : Nat}) -> {Of.puts(b, y, e, d, n, k, i, vs, u, x0, j, x) == Of.puts(b, y, e, d, n, k, i, vs, m, y0, j, x) : Nat}:
  match g:
    case (+u2, (+pu, +a2)):
      mem.same(w => Of.put(y, e, d, n, k, i, vs, x0, w), w => Of.put(y, e, d, n, k, i, vs, y0, w), Me.Write(u, b, j, x), Me.Write(m, b, j, x), u2, z, pu, pm,
        Equal.cong(Nat, Nat, w => X.Exp.cost(y, X.Exp.cost(e, 2n+w)), Tk.Code.took(d, n, k, i, vs, u2, x0), Tk.Code.took(d, n, k, i, vs, z, y0), next(u2)(a2)))

def put.goes(+b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +ts: T.Touches(), +x0: Nat, +y0: Nat, +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +a: Sa.Agree(ts, m, u),
  tp: Xt.Subs(Puts(b, e, d, n, k, i, vs, m, j), ts), next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, z, u2) -> @+g: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts) -> {Tk.Code.took(d, n, k, i, vs, u2, x0) == Tk.Code.took(d, n, k, i, vs, z, y0) : Nat}) -> {Of.puts(b, y, e, d, n, k, i, vs, u, x0, j, x) == Of.puts(b, y, e, d, n, k, i, vs, m, y0, j, x) : Nat}:
  (+t, tr) = tp
  +g = {Ct.subs.write(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y1 => Wrote(b, d, n, k, i, vs, m, j, y1), x, ts, tr, em), pm) : Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts)}
  put.on(b, y, e, d, n, k, i, vs, m, u, j, x, z, ts, x0, y0, pm, write(ts, m, u, b, j, x, z, pm, a, t), +u2 => +a2 => next(u2)(a2)(g))

# LAW: a code takes as many steps on u
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +x0: Nat, +y0: Nat, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Sa.Agree(ts, m, u), +e0: {x0 == y0 : Nat}) ->
  {Tk.Code.took(c, n, k, i, vs, u, x0) == Tk.Code.took(c, n, k, i, vs, m, y0) : Nat}:
  match c:
    case Sh.Code.end{}:
      e0
    case Sh.Code.set{+v, +e, +d}:
      +te = T.Exp.touches(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), m)) : T.Touches()}
      X.given(U32, Me.St, {Tk.Code.took(Sh.Code.set{v, e, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.set{v, e, d}, n, k, i, vs, m, y0) : Nat}, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        +x => +p => +q => word.same(y => Of.set(v, e, d, n, k, i, vs, u, x0, y), y => Of.set(v, e, d, n, k, i, vs, m, y0, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(te, tn, ts, tc), a), p,
          Equal.cong(Nat, Nat, z => X.Exp.cost(e, 1n+z), Tk.Code.took(d, n, k, i, Me.With(U32, vs, v, 0, x), u, x0), Tk.Code.took(d, n, k, i, Me.With(U32, vs, v, 0, x), m, y0),
            code(d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, x0, y0, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, y), m), x, ts, Xt.subs.r(te, tn, ts, tc), p), a, e0))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +ty = T.Exp.touches(y, n, vs, m)
      +te = T.Exp.touches(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(y, n, vs, m), +j => Puts(b, e, d, n, k, i, vs, m, j)) : T.Touches()}
      +t1 = {Xt.subs.l(ty, T.Both(te, tn), ts, tc) : Xt.Subs(ty, ts)}
      +t0 = {Xt.subs.r(ty, T.Both(te, tn), ts, tc) : Xt.Subs(T.Both(te, tn), ts)}
      +t2 = {Xt.subs.l(te, tn, ts, t0) : Xt.Subs(te, ts)}
      +t3 = {Xt.subs.r(te, tn, ts, t0) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, m, y0) : Nat}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        +v => +p => q => X.given(U32, Me.St, {Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, m, y0) : Nat}, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          +x => +p2 => q2 => X.given(Mm.Buffers, Me.St, {Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.put{b, y, e, d}, n, k, i, vs, m, y0) : Nat}, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            +z => +p3 => +q3 => word.same(+w => Tk.On.word(Me.Exp.eval(e, n, vs, u), o => Of.puts(b, y, e, d, n, k, i, vs, u, x0, w, o)), +w => Tk.On.word(Me.Exp.eval(e, n, vs, m), o => Of.puts(b, y, e, d, n, k, i, vs, m, y0, w, o)), Me.Exp.eval(y, n, vs, u), Me.Exp.eval(y, n, vs, m), v, Sa.exp(y, n, vs, ts, m, u, v, p, t1, a), p,
              word.same(o => Of.puts(b, y, e, d, n, k, i, vs, u, x0, v, o), o => Of.puts(b, y, e, d, n, k, i, vs, m, y0, v, o), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p2, t2, a), p2,
                put.goes(b, y, e, d, n, k, i, vs, m, u, v, x, z, ts, x0, y0, p2, p3, a, Xt.subs.next(Me.Exp.eval(y, n, vs, m), +j => Puts(b, e, d, n, k, i, vs, m, j), v, ts, t3, p), +u2 => +a2 => +g => code(d, n, k, i, vs, ts, z, u2, s, x0, y0, q3, g, a2, e0)))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      +te = T.Exp.touches(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Ifs(a1, b, d, n, k, i, vs, m, x)) : T.Touches()}
      X.given(U32, Me.St, {Tk.Code.took(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m, y0) : Nat}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Tk.Code.took(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m, y0) : Nat}, Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            +tg = {Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Ifs(a1, b, d, n, k, i, vs, m, y), x, ts, Xt.subs.r(te, tn, ts, tc), p) : Xt.Subs(Ifs(a1, b, d, n, k, i, vs, m, x), ts)}
            +tw = Two.touches(a1, b, n, k, i, vs, m, x)
            +ta = {T.After(Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
            +g1 = {Xt.subs.l(tw, ta, ts, tg) : Xt.Subs(tw, ts)}
            +g2 = {Ct.subs.after(Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, tg), p2) : Xt.Subs(T.Code.touches(d, n, k, i, ws, cs), ts)}
            +ru = Rest(d, n, k, i, x0, Two(a1, b, n, k, i, vs, u, x))
            +rm = Rest(d, n, k, i, y0, Two(a1, b, n, k, i, vs, m, x))
            +er = {state.same(us => bs => Tk.Code.took(d, n, k, i, us, bs, x0), us => bs => Tk.Code.took(d, n, k, i, us, bs, y0), Two(a1, b, n, k, i, vs, u, x), Two(a1, b, n, k, i, vs, m, x), ws, cs, ts, p2, two.res(a1, b, n, k, i, vs, m, u, x, Me.St{ws, cs}, ts, a, p2, g1),
              +u2 => +a2 => code(d, n, k, i, ws, ts, cs, u2, s, x0, y0, q2, g2, a2, e0)) : {Rest(d, n, k, i, x0, Two(a1, b, n, k, i, vs, u, x)) == Rest(d, n, k, i, y0, Two(a1, b, n, k, i, vs, m, x)) : Nat}}
            +e1 = {Equal.cong(Nat, Nat, z => 1n+z, ru, rm, er) : {1n+ru == 1n+rm : Nat}}
            word.same(+y => Of.if(e, a1, b, d, n, k, i, vs, u, x0, y), +y => Of.if(e, a1, b, d, n, k, i, vs, m, y0, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(te, tn, ts, tc), a), p,
              Equal.cong(Nat, Nat, z => X.Exp.cost(e, 2n+z), Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a1, n, k, i, vs, u, 1n+ru), Tk.Code.took(b, n, k, i, vs, u, 1n+ru)), Bool.pick(Nat, U32.is_ne(x, 0), Tk.Code.took(a1, n, k, i, vs, m, 1n+rm), Tk.Code.took(b, n, k, i, vs, m, 1n+rm)),
                branch(U32.is_ne(x, 0), Me.St{ws, cs}, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), ts, T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), Tk.Code.took(a1, n, k, i, vs, m, 1n+rm), Tk.Code.took(b, n, k, i, vs, m, 1n+rm), Tk.Code.took(a1, n, k, i, vs, u, 1n+ru), Tk.Code.took(b, n, k, i, vs, u, 1n+ru), p2, g1,
                  p3 => tj => code(a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, 1n+ru, 1n+rm, p3, tj, a, e1), p3 => tj => code(b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, 1n+ru, 1n+rm, p3, tj, a, e1))))))
    case Sh.Code.switch{+e, +c1, +d}:
      +te = T.Exp.touches(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Switch(c1, d, n, k, i, vs, m, x)) : T.Touches()}
      X.given(U32, Me.St, {Tk.Code.took(Sh.Code.switch{e, c1, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.switch{e, c1, d}, n, k, i, vs, m, y0) : Nat}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Tk.Code.took(Sh.Code.switch{e, c1, d}, n, k, i, vs, u, x0) == Tk.Code.took(Sh.Code.switch{e, c1, d}, n, k, i, vs, m, y0) : Nat}, Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            +tg = {Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Switch(c1, d, n, k, i, vs, m, y), x, ts, Xt.subs.r(te, tn, ts, tc), p) : Xt.Subs(Switch(c1, d, n, k, i, vs, m, x), ts)}
            +tw = T.Code.touches(c1, n, x, 0, vs, m)
            +ta = {T.After(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
            +g1 = {Xt.subs.l(tw, ta, ts, tg) : Xt.Subs(tw, ts)}
            +g2 = {Ct.subs.after(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, tg), p2) : Xt.Subs(T.Code.touches(d, n, k, i, ws, cs), ts)}
            +ru = Rest(d, n, k, i, x0, Me.Code.run(c1, n, x, 0, vs, u))
            +rm = Rest(d, n, k, i, y0, Me.Code.run(c1, n, x, 0, vs, m))
            +er = {state.same(us => bs => Tk.Code.took(d, n, k, i, us, bs, x0), us => bs => Tk.Code.took(d, n, k, i, us, bs, y0), Me.Code.run(c1, n, x, 0, vs, u), Me.Code.run(c1, n, x, 0, vs, m), ws, cs, ts, p2, Sa.code(c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, p2, g1, a),
              +u2 => +a2 => code(d, n, k, i, ws, ts, cs, u2, s, x0, y0, q2, g2, a2, e0)) : {Rest(d, n, k, i, x0, Me.Code.run(c1, n, x, 0, vs, u)) == Rest(d, n, k, i, y0, Me.Code.run(c1, n, x, 0, vs, m)) : Nat}}
            word.same(+y => Of.switch(e, c1, d, n, k, i, vs, u, x0, y), +y => Of.switch(e, c1, d, n, k, i, vs, m, y0, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(te, tn, ts, tc), a), p,
              Equal.cong(Nat, Nat, z => X.Exp.cost(e, 1n+z), Tk.Code.took(c1, n, x, 0, vs, u, ru), Tk.Code.took(c1, n, x, 0, vs, m, rm), code(c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, ru, rm, p2, g1, a, er)))))
    case Sh.Code.case{+a1, +c1}:
      branch(U32.is_eq(i, k), s, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(c1, n, k, U32.inc(i), vs, m), ts, T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(c1, n, k, U32.inc(i), vs, m), Tk.Code.took(a1, n, k, i, vs, m, 1n+y0), Tk.Code.took(c1, n, k, U32.inc(i), vs, m, y0), Tk.Code.took(a1, n, k, i, vs, u, 1n+x0), Tk.Code.took(c1, n, k, U32.inc(i), vs, u, x0), h, tc,
        p => tg => code(a1, n, k, i, vs, ts, m, u, s, 1n+x0, 1n+y0, p, tg, a, Equal.cong(Nat, Nat, z => 1n+z, x0, y0, e0)), p => tg => code(c1, n, k, U32.inc(i), vs, ts, m, u, s, x0, y0, p, tg, a, e0))

# The loop, and the whole shader
# ------------------------------

def Turn(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +r: Nat) -> Nat:
  Tk.Code.took(b, n, 0, 0, vs, m, 2n+Tk.On.state(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Tk.Loop.took(p, t, b, n, ws, ds, r)))

def Turn.touches(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)))

def turn(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +x0: Nat, +y0: Nat, +a: Sa.Agree(ts, m, u), +tg: Xt.Subs(Turn.touches(p, t, b, n, vs, m), ts), e: {Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)) == Some{s} : Mst()},
  next: @+ws: Vs() -> @+ds: Mm.Buffers -> @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, ds, u2) -> {Lo.Loop.run(p, t, b, n, ws, ds) == Some{s} : Mst()} -> Xt.Subs(T.Loop.touches(p, t, b, n, ws, ds), ts) -> {Tk.Loop.took(p, t, b, n, ws, u2, x0) == Tk.Loop.took(p, t, b, n, ws, ds, y0) : Nat}) ->
    {Turn(p, t, b, n, vs, u, x0) == Turn(p, t, b, n, vs, m, y0) : Nat}:
  +tb = T.Code.touches(b, n, 0, 0, vs, m)
  +tl = {T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)) : T.Touches()}
  +g1 = {Xt.subs.l(tb, tl, ts, tg) : Xt.Subs(tb, ts)}
  +g2 = {Xt.subs.r(tb, tl, ts, tg) : Xt.Subs(tl, ts)}
  C.ran({Turn(p, t, b, n, vs, u, x0) == Turn(p, t, b, n, vs, m, y0) : Nat}, Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, e,
    +ws => +ds => +e2 => e3 =>
      +ru = Tk.On.state(Me.Code.run(b, n, 0, 0, vs, u), ws1 => ds1 => Tk.Loop.took(p, t, b, n, ws1, ds1, x0))
      +rm = Tk.On.state(Me.Code.run(b, n, 0, 0, vs, m), ws1 => ds1 => Tk.Loop.took(p, t, b, n, ws1, ds1, y0))
      code(b, n, 0, 0, vs, ts, m, u, Me.St{ws, ds}, 2n+ru, 2n+rm, e2, g1, a, Equal.cong(Nat, Nat, z => 2n+z, ru, rm,
        state.same(ws1 => ds1 => Tk.Loop.took(p, t, b, n, ws1, ds1, x0), ws1 => ds1 => Tk.Loop.took(p, t, b, n, ws1, ds1, y0), Me.Code.run(b, n, 0, 0, vs, u), Me.Code.run(b, n, 0, 0, vs, m), ws, ds, ts, e2, Sa.code(b, n, 0, 0, vs, ts, m, u, Me.St{ws, ds}, e2, g1, a),
          +u2 => +a2 => next(ws)(ds)(u2)(a2)(e3)(Ct.subs.after(Me.Code.run(b, n, 0, 0, vs, m), ws1 => ds1 => T.Loop.touches(p, t, b, n, ws1, ds1), ws, ds, ts, g2, e2))))))

def Turns(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, x: U32) -> T.Touches():
  Bool.pick(T.Touches(), U32.is_ne(x, 0), Turn.touches(p, t, b, n, vs, m), Nil{})

def last(+t: Sh.Exp, +b: Bool, +x0: Nat, +y0: Nat, e: {x0 == y0 : Nat}) -> {X.Exp.cost(t, 2n+Bool.pick(Nat, b, 0n, x0)) == X.Exp.cost(t, 2n+Bool.pick(Nat, b, 0n, y0)) : Nat}:
  Equal.cong(Nat, Nat, z => X.Exp.cost(t, 2n+Bool.pick(Nat, b, 0n, z)), x0, y0, e)

def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +x0: Nat, +y0: Nat, +h: {Lo.Loop.run(k, t, b, n, vs, m) == Some{s} : Mst()}, +tc: Xt.Subs(T.Loop.touches(k, t, b, n, vs, m), ts), +a: Sa.Agree(ts, m, u), +e0: {x0 == y0 : Nat}) ->
  {Tk.Loop.took(k, t, b, n, vs, u, x0) == Tk.Loop.took(k, t, b, n, vs, m, y0) : Nat}:
  match k:
    case 0n:
      X.given(U32, Me.St, {Tk.Loop.took(0n, t, b, n, vs, u, x0) == Tk.Loop.took(0n, t, b, n, vs, m, y0) : Nat}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h,
        +x => +p => _ => word.same(x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, x0)), x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, y0)), Me.Exp.eval(t, n, vs, u), Me.Exp.eval(t, n, vs, m), x, Sa.exp(t, n, vs, ts, m, u, x, p, tc, a), p, last(t, U32.is_ne(x, 0), x0, y0, e0)))
    case 1n++p:
      +te = T.Exp.touches(t, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(t, n, vs, m), x => Turns(p, t, b, n, vs, m, x)) : T.Touches()}
      X.given(U32, Me.St, {Tk.Loop.took(1n+p, t, b, n, vs, u, x0) == Tk.Loop.took(1n+p, t, b, n, vs, m, y0) : Nat}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h,
        +x => +q0 => q => word.same(x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Turn(p, t, b, n, vs, u, x0), x0)), x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), Turn(p, t, b, n, vs, m, y0), y0)), Me.Exp.eval(t, n, vs, u), Me.Exp.eval(t, n, vs, m), x, Sa.exp(t, n, vs, ts, m, u, x, q0, Xt.subs.l(te, tn, ts, tc), a), q0,
          Equal.cong(Nat, Nat, z => X.Exp.cost(t, 2n+z), Bool.pick(Nat, U32.is_ne(x, 0), Turn(p, t, b, n, vs, u, x0), x0), Bool.pick(Nat, U32.is_ne(x, 0), Turn(p, t, b, n, vs, m, y0), y0),
            branch(U32.is_ne(x, 0), s, Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}, ts, Turn.touches(p, t, b, n, vs, m), Nil{}, Turn(p, t, b, n, vs, m, y0), y0, Turn(p, t, b, n, vs, u, x0), x0, q, Xt.subs.next(Me.Exp.eval(t, n, vs, m), y => Turns(p, t, b, n, vs, m, y), x, ts, Xt.subs.r(te, tn, ts, tc), q0),
              e => tg => turn(p, t, b, n, vs, ts, m, u, s, x0, y0, a, tg, e, +ws => +ds => +u2 => +a2 => e3 => g => loop(p, t, b, n, ws, ts, ds, u2, s, x0, y0, e3, g, a2, e0)), _ => _ => e0))))

def Went(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> Mst():
  Me.St.then(Me.Code.run(a1, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs))

# what comes after the first code, and after the loop
def Loops(+t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +us: Vs(), +cs: Mm.Buffers) -> Nat:
  Tk.Loop.took(k, t, b, n, us, cs, Tk.On.state(Lo.Loop.run(k, t, b, n, us, cs), ws => ds => Tk.Code.took(c, n, 0, 0, ws, ds, 1n)))

# LAW: a shader takes as many steps on u
def shader(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.St.then(Went(a1, t, b, k, n, vs, m), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{s} : Mst()},
  +tc: Xt.Subs(Ss.Touched(a1, t, b, c, k, n, vs, m), ts), +g: Sa.Agree(ts, m, u)) -> {Tk.Shader.took(a1, t, b, c, k, n, vs, u) == Tk.Shader.took(a1, t, b, c, k, n, vs, m) : Nat}:
  +ta = T.Code.touches(a1, n, 0, 0, vs, m)
  +tl = {T.After(Me.Code.run(a1, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)) : T.Touches()}
  +te = {T.After(Went(a1, t, b, k, n, vs, m), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)) : T.Touches()}
  +g0 = {Xt.subs.r(ta, T.Both(tl, te), ts, tc) : Xt.Subs(T.Both(tl, te), ts)}
  +g1 = {Xt.subs.l(ta, T.Both(tl, te), ts, tc) : Xt.Subs(ta, ts)}
  C.ran({Tk.Shader.took(a1, t, b, c, k, n, vs, u) == Tk.Shader.took(a1, t, b, c, k, n, vs, m) : Nat}, Went(a1, t, b, k, n, vs, m), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs), s, h,
    +ws => +ds => +p => +q => C.ran({Tk.Shader.took(a1, t, b, c, k, n, vs, u) == Tk.Shader.took(a1, t, b, c, k, n, vs, m) : Nat}, Me.Code.run(a1, n, 0, 0, vs, m), ws1 => bs => Lo.Loop.run(k, t, b, n, ws1, bs), Me.St{ws, ds}, p,
      +us => +cs => +p2 => +q2 =>
        +gl = {Ct.subs.after(Me.Code.run(a1, n, 0, 0, vs, m), vs1 => bs => T.Loop.touches(k, t, b, n, vs1, bs), us, cs, ts, Xt.subs.l(tl, te, ts, g0), p2) : Xt.Subs(T.Loop.touches(k, t, b, n, us, cs), ts)}
        +ge = {Ct.subs.after(Went(a1, t, b, k, n, vs, m), vs1 => bs => T.Code.touches(c, n, 0, 0, vs1, bs), ws, ds, ts, Xt.subs.r(tl, te, ts, g0), p) : Xt.Subs(T.Code.touches(c, n, 0, 0, ws, ds), ts)}
        +ru = Tk.On.state(Me.Code.run(a1, n, 0, 0, vs, u), us1 => cs1 => Loops(t, b, c, k, n, us1, cs1))
        +rm = Tk.On.state(Me.Code.run(a1, n, 0, 0, vs, m), us1 => cs1 => Loops(t, b, c, k, n, us1, cs1))
        code(a1, n, 0, 0, vs, ts, m, u, Me.St{us, cs}, 1n+ru, 1n+rm, p2, g1, g, Equal.cong(Nat, Nat, z => 1n+z, ru, rm,
          state.same(us1 => cs1 => Loops(t, b, c, k, n, us1, cs1), us1 => cs1 => Loops(t, b, c, k, n, us1, cs1), Me.Code.run(a1, n, 0, 0, vs, u), Me.Code.run(a1, n, 0, 0, vs, m), us, cs, ts, p2, Sa.code(a1, n, 0, 0, vs, ts, m, u, Me.St{us, cs}, p2, g1, g),
            +u2 => +a2 => loop(k, t, b, n, us, ts, cs, u2, Me.St{ws, ds}, Tk.On.state(Lo.Loop.run(k, t, b, n, us, u2), ws1 => ds1 => Tk.Code.took(c, n, 0, 0, ws1, ds1, 1n)), Tk.On.state(Lo.Loop.run(k, t, b, n, us, cs), ws1 => ds1 => Tk.Code.took(c, n, 0, 0, ws1, ds1, 1n)), q2, gl, a2,
              state.same(ws1 => ds1 => Tk.Code.took(c, n, 0, 0, ws1, ds1, 1n), ws1 => ds1 => Tk.Code.took(c, n, 0, 0, ws1, ds1, 1n), Lo.Loop.run(k, t, b, n, us, u2), Lo.Loop.run(k, t, b, n, us, cs), ws, ds, ts, q2, Sa.loop(k, t, b, n, us, ts, cs, u2, Me.St{ws, ds}, q2, gl, a2),
                +u3 => +a3 => code(c, n, 0, 0, ws, ts, ds, u3, s, 1n, 1n, q, ge, a3, {==}))))))))

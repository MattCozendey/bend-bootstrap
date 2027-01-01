import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_follow_blind.bend as Fb

# The variables that a turn does not read
# =======================================
#
# LEMMA turn: two turns with the same registers and the same buffers touch the same words. ../../Machine/proofs/turn_same.bend says that they end the same way

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def To() -> Data:
  T.Touches()

# Code without a buffer
# ---------------------
def Dry.exp(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{_, _}:
      False{}
    case Sh.Exp.op{_, x, y}:
      Dry.exp(x) && Dry.exp(y)
    case Sh.Exp.ones{x}:
      Dry.exp(x)
    case Sh.Exp.pick{c, x, y}:
      Dry.exp(c) && (Dry.exp(x) && Dry.exp(y))
    case _:
      True{}

def Dry(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Dry.exp(e) && Dry(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{t, a, b, d}:
      Dry.exp(t) && (Dry(a) && (Dry(b) && Dry(d)))
    case Sh.Code.switch{e, cs, d}:
      Dry.exp(e) && (Dry(cs) && Dry(d))
    case Sh.Code.case{a, rest}:
      Dry(a) && Dry(rest)

def both.nil(+a: To(), +b: To(), p: {a == Nil{} : To()}, q: {b == Nil{} : To()}) -> {T.Both(a, b) == Nil{} : To()}:
  %Equal.sym(To(), a, Nil{}, p) : {T.Both(_, b) == Nil{} : To()}
  q

def dry.exp(e: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +h: Yes(Dry.exp(e))) -> {T.Exp.touches(e, 0, vs, v) == Nil{} : To()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      K.ff({T.Exp.touches(Sh.Exp.at{b, i}, 0, vs, v) == Nil{} : To()}, h)
    case Sh.Exp.op{+o, +x, +y}:
      both.nil(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), dry.exp(x, vs, v, K.and.l(Dry.exp(x), Dry.exp(y), h)), dry.exp(y, vs, v, K.and.r(Dry.exp(x), Dry.exp(y), h)))
    case Sh.Exp.ones{+x}:
      dry.exp(x, vs, v, h)
    case Sh.Exp.pick{+c, +x, +y}:
      both.nil(T.Exp.touches(c, 0, vs, v), T.Both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v)), dry.exp(c, vs, v, K.and.l(Dry.exp(c), Dry.exp(x) && Dry.exp(y), h)),
        both.nil(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), dry.exp(x, vs, v, K.and.l(Dry.exp(x), Dry.exp(y), K.and.r(Dry.exp(c), Dry.exp(x) && Dry.exp(y), h))), dry.exp(y, vs, v, K.and.r(Dry.exp(x), Dry.exp(y), K.and.r(Dry.exp(c), Dry.exp(x) && Dry.exp(y), h)))))
    case Sh.Exp.lane{}:
      {==}

def eq.nil(+a: To(), +b: To(), p: {a == Nil{} : To()}, q: {b == Nil{} : To()}) -> {a == b : To()}:
  Equal.trans(To(), a, Nil{}, b, p, Equal.sym(To(), b, Nil{}, q))

def next.nil(a: Mu(), -f: U32 -> To(), h: @+x: U32 -> {f(x) == Nil{} : To()}) -> {T.Next(a, f) == Nil{} : To()}:
  match a:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def after.nil(s: R.End(), -f: Gt.Vars() -> Mm.Buffers -> To(), h: @+ws: Gt.Vars() -> @+u: Mm.Buffers -> {f(ws)(u) == Nil{} : To()}) -> {T.After(s, f) == Nil{} : To()}:
  match s:
    case None{}:
      {==}
    case Some{Me.St{+ws, +u}}:
      h(ws)(u)

def pick.nil(b: Bool, +x: To(), +y: To(), p: {x == Nil{} : To()}, q: {y == Nil{} : To()}) -> {Bool.pick(To(), b, x, y) == Nil{} : To()}:
  match b:
    case True{}:
      p
    case False{}:
      q

def dry(c: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +h: Yes(Dry(c))) -> {T.Code.touches(c, 0, k, i, vs, v) == Nil{} : To()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      both.nil(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v)), dry.exp(e, vs, v, K.and.l(Dry.exp(e), Dry(d), h)),
        next.nil(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), x => dry(d, k, i, Me.With(U32, vs, w, 0, x), v, K.and.r(Dry.exp(e), Dry(d), h))))
    case Sh.Code.put{+b, +a, +e, +d}:
      K.ff({T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v) == Nil{} : To()}, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = K.and.r(Dry.exp(t), Dry(a) && (Dry(b) && Dry(d)), h)
      +h2 = K.and.r(Dry(a), Dry(b) && Dry(d), h1)
      both.nil(T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), +x => T.Both(Bool.pick(To(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))),
        dry.exp(t, vs, v, K.and.l(Dry.exp(t), Dry(a) && (Dry(b) && Dry(d)), h)),
        next.nil(Me.Exp.eval(t, 0, vs, v), +x => T.Both(Bool.pick(To(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), +x =>
          both.nil(Bool.pick(To(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)),
            pick.nil(U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v), dry(a, k, i, vs, v, K.and.l(Dry(a), Dry(b) && Dry(d), h1)), dry(b, k, i, vs, v, K.and.l(Dry(b), Dry(d), h2))),
            after.nil(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), +ws => +cs => dry(d, k, i, ws, cs, K.and.r(Dry(b), Dry(d), h2))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +h1 = K.and.r(Dry.exp(e), Dry(cs) && Dry(d), h)
      both.nil(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), dry.exp(e, vs, v, K.and.l(Dry.exp(e), Dry(cs) && Dry(d), h)),
        next.nil(Me.Exp.eval(e, 0, vs, v), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), +x =>
          both.nil(T.Code.touches(cs, 0, x, 0, vs, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), dry(cs, x, 0, vs, v, K.and.l(Dry(cs), Dry(d), h1)),
            after.nil(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), +ws => +ds => dry(d, k, i, ws, ds, K.and.r(Dry(cs), Dry(d), h1))))))
    case Sh.Code.case{+a, +rest}:
      pick.nil(U32.is_eq(i, k), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(rest, 0, k, U32.inc(i), vs, v), dry(a, k, i, vs, v, K.and.l(Dry(a), Dry(rest), h)), dry(rest, k, U32.inc(i), vs, v, K.and.r(Dry(a), Dry(rest), h)))

# The flow of the variables
# -------------------------
# m: the variables that are the same in both, as Code.flow of turn_same.bend. Some: c touches the same words
def Flow(c: Sh.Code, +m: Ts.Mask()) -> Ts.Masks():
  match c:
    case Sh.Code.end{}:
      Some{m}
    case Sh.Code.set{+w, +e, +d}:
      Ts.When(Ts.Exp.reads(e, m), Flow(d, Ts.Mask.with(m, w, 0, True{})))
    case Sh.Code.put{_, +a, +e, +d}:
      Ts.When(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Flow(d, m))
    case Sh.Code.if{+t, +a, +b, +d}:
      Ts.When(Ts.Exp.reads(t, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(a, m), _ => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(b, m), _ =>
        Bool.pick(Ts.Masks(), Dry(d), Some{m}, Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Flow(d, Ts.Mask.meet(x, y))))))))
    case Sh.Code.switch{+e, +cs, +d}:
      Ts.When(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(cs, m), _ => Ts.When(Dry(d), Some{m})))
    case Sh.Code.case{+a, +rest}:
      Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(a, m), _ => Flow(rest, m))

def Good(m: Ts.Masks()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def flow.ops() -> Yes(Good(Flow(Ma.Ops.cases(Ma.Ops.all()), Ts.Seen()))):
  {==}

def flow.no() -> Yes(Good(Flow(Ts.No(), Ts.Seen()))):
  {==}

def flow.test() -> Yes(Good(Flow(Ma.Tested(Ks.Turn.tail()), Ts.Seen.test()))):
  {==}

# The same words
# --------------
def both.eq(-a: To(), -b: To(), -c: To(), -d: To(), p: {a == b : To()}, q: {c == d : To()}) -> {T.Both(a, c) == T.Both(b, d) : To()}:
  %p : {T.Both(a, c) == T.Both(_, d) : To()}
  %q : {T.Both(a, c) == T.Both(a, _) : To()}
  {==}

def next.eq(+a: Mu(), +b: Mu(), +x: U32, -f: U32 -> To(), -g: U32 -> To(), p: {a == Some{x} : Mu()}, q: {b == Some{x} : Mu()}, h: {f(x) == g(x) : To()}) -> {T.Next(a, f) == T.Next(b, g) : To()}:
  %Equal.sym(Mu(), a, Some{x}, p) : {T.Next(_, f) == T.Next(b, g) : To()}
  %Equal.sym(Mu(), b, Some{x}, q) : {T.Next(Some{x}, f) == T.Next(_, g) : To()}
  h

def after.eq(+a: R.End(), +b: R.End(), +ws: Gt.Vars(), +xs: Gt.Vars(), +u: Mm.Buffers, -f: Gt.Vars() -> Mm.Buffers -> To(), -g: Gt.Vars() -> Mm.Buffers -> To(), p: {a == Some{Me.St{ws, u}} : R.End()}, q: {b == Some{Me.St{xs, u}} : R.End()}, h: {f(ws)(u) == g(xs)(u) : To()}) -> {T.After(a, f) == T.After(b, g) : To()}:
  %Equal.sym(R.End(), a, Some{Me.St{ws, u}}, p) : {T.After(_, f) == T.After(b, g) : To()}
  %Equal.sym(R.End(), b, Some{Me.St{xs, u}}, q) : {T.After(Some{Me.St{ws, u}}, f) == T.After(_, g) : To()}
  h

def exp(e: Sh.Exp, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.reads(e, m)), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}) -> {T.Exp.touches(e, 0, vs, v) == T.Exp.touches(e, 0, us, v) : To()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      both.eq(T.Exp.touches(i, 0, vs, v), T.Exp.touches(i, 0, us, v), T.Next(Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}]), T.Next(Me.Exp.eval(i, 0, us, v), j => [T.Touch{False{}, b, j}]), exp(i, m, vs, us, v, ok, q),
        Equal.cong(Mu(), To(), a => T.Next(a, j => [T.Touch{False{}, b, j}]), Me.Exp.eval(i, 0, vs, v), Me.Exp.eval(i, 0, us, v), Ts.exp(i, m, vs, us, v, ok, q)))
    case Sh.Exp.op{_, +x, +y}:
      both.eq(T.Exp.touches(x, 0, vs, v), T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, vs, v), T.Exp.touches(y, 0, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q))
    case Sh.Exp.ones{+x}:
      exp(x, m, vs, us, v, ok, q)
    case Sh.Exp.pick{+c, +x, +y}:
      +o2 = K.and.r(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok)
      both.eq(T.Exp.touches(c, 0, vs, v), T.Exp.touches(c, 0, us, v), T.Both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v)), T.Both(T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, us, v)), exp(c, m, vs, us, v, K.and.l(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok), q),
        both.eq(T.Exp.touches(x, 0, vs, v), T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, vs, v), T.Exp.touches(y, 0, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), o2), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), o2), q)))
    case Sh.Exp.lane{}:
      {==}

# a set variable
def with.same(+m: Ts.Mask(), +w: U32, +x: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}) -> {Ts.Only(Me.With(U32, vs, w, 0, x), Ts.Mask.with(m, w, 0, True{})) == Ts.Only(Me.With(U32, us, w, 0, x), Ts.Mask.with(m, w, 0, True{})) : Gt.Vars()}:
  +m1 = Ts.Mask.with(m, w, 0, True{})
  K.trans3(Gt.Vars(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
    Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Gt.Vars(), Gt.Vars(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q), Equal.sym(Gt.Vars(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x)))

def good.when(b: Bool, +m: Ts.Masks(), h: Yes(Good(Ts.When(b, m)))) -> K.P2(Yes(b), Yes(Good(m))):
  match b h:
    case True{} h0:
      ({==}, h0)
    case False{} h0:
      K.ff(K.P2(Yes(False{}), Yes(Good(m))), h0)

def when.l(+b: Bool, +m: Ts.Masks(), h: Yes(Good(Ts.When(b, m)))) -> Yes(b):
  K.p2.fst(Yes(b), Yes(Good(m)), good.when(b, m, h))

def when.r(+b: Bool, +m: Ts.Masks(), h: Yes(Good(Ts.When(b, m)))) -> Yes(Good(m)):
  K.p2.snd(Yes(b), Yes(Good(m)), good.when(b, m, h))

# a flow that goes on after another one
def good.bind(-G: Data, a: Ts.Masks(), -f: Ts.Mask() -> Ts.Masks(), h: Yes(Good(Maybe.bind(&2, Ts.Mask(), Ts.Mask(), a, f))), k: @+x: Ts.Mask() -> @+p: {a == Some{x} : Ts.Masks()} -> @+r: Yes(Good(f(x))) -> G) -> G:
  match a:
    case None{}:
      K.ff(G, h)
    case Some{+x}:
      k(x)({==})(h)

def good.of(+m: Ts.Masks(), +x: Ts.Mask(), p: {m == Some{x} : Ts.Masks()}) -> Yes(Good(m)):
  %Equal.sym(Ts.Masks(), m, Some{x}, p) : Yes(Good(_))
  {==}

def pick.eq(b: Bool, +A: To(), +B: To(), +C: To(), +D: To(), +E: R.End(), +F: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, E, F) == Some{s} : R.End()}, f: {E == Some{s} : R.End()} -> {A == C : To()}, g: {F == Some{s} : R.End()} -> {B == D : To()}) -> {Bool.pick(To(), b, A, B) == Bool.pick(To(), b, C, D) : To()}:
  match b:
    case True{}:
      f(run)
    case False{}:
      g(run)

# A test
# ------
def Runs.if(+z: U32, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers) -> R.End():
  Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v))

def Test.touches(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, f: Gt.Vars() -> Mm.Buffers -> To()) -> To():
  T.Both(T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Runs.if(z, a, b, k, i, vs, v), f))))

def test.eq(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, -f: Gt.Vars() -> Mm.Buffers -> To(), -g: Gt.Vars() -> Mm.Buffers -> To(), -r: Gt.Vars() -> Mm.Buffers -> R.End(), +ok: Yes(Ts.Exp.reads(t, m)), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()},
  run: {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, 0, vs, v), +z => Me.St.then(Runs.if(z, a, b, k, i, vs, v), r)) == Some{s} : R.End()},
  ta: @+y: Me.St -> {R.Run(a, k, i, vs, v) == Some{y} : R.End()} -> {T.Code.touches(a, 0, k, i, vs, v) == T.Code.touches(a, 0, k, i, us, v) : To()}, tb: @+y: Me.St -> {R.Run(b, k, i, vs, v) == Some{y} : R.End()} -> {T.Code.touches(b, 0, k, i, vs, v) == T.Code.touches(b, 0, k, i, us, v) : To()},
  h: @+z: U32 -> @+ws: Gt.Vars() -> @+u: Mm.Buffers -> @+p: {Runs.if(z, a, b, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()} -> {r(ws)(u) == Some{s} : R.End()} -> {T.After(Runs.if(z, a, b, k, i, vs, v), f) == T.After(Runs.if(z, a, b, k, i, us, v), g) : To()}) ->
  {Test.touches(t, a, b, k, i, vs, v, f) == Test.touches(t, a, b, k, i, us, v, g) : To()}:
  X.given(U32, Me.St, {Test.touches(t, a, b, k, i, vs, v, f) == Test.touches(t, a, b, k, i, us, v, g) : To()}, Me.Exp.eval(t, 0, vs, v), +z => Me.St.then(Runs.if(z, a, b, k, i, vs, v), r), s, run, +z => +p => r1 =>
    C.ran({Test.touches(t, a, b, k, i, vs, v, f) == Test.touches(t, a, b, k, i, us, v, g) : To()}, Runs.if(z, a, b, k, i, vs, v), r, s, r1, +ws => +u => +e => r2 =>
      both.eq(T.Exp.touches(t, 0, vs, v), T.Exp.touches(t, 0, us, v), T.Next(Me.Exp.eval(t, 0, vs, v), +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Runs.if(z, a, b, k, i, vs, v), f))),
        T.Next(Me.Exp.eval(t, 0, us, v), +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Runs.if(z, a, b, k, i, us, v), g))), exp(t, m, vs, us, v, ok, q),
        next.eq(Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, us, v), z, +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Runs.if(z, a, b, k, i, vs, v), f)), +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Runs.if(z, a, b, k, i, us, v), g)), p,
          Ts.value(t, m, vs, us, v, z, ok, q, p),
          both.eq(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Runs.if(z, a, b, k, i, vs, v), f), T.After(Runs.if(z, a, b, k, i, us, v), g),
            pick.eq(U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, e, ta(Me.St{ws, u}), tb(Me.St{ws, u})),
            h(z)(ws)(u)(e)(r2))))))

# after the test
def then.of(+x: Ts.Mask(), +y: Ts.Mask(), +A: R.End(), +B: R.End(), +ws: Gt.Vars(), +u: Mm.Buffers, -f: Gt.Vars() -> Mm.Buffers -> To(), p: {A == Some{Me.St{ws, u}} : R.End()}, r: Ts.Same(Ts.Mask.meet(x, y), B, Me.St{ws, u}),
  h: @+xs: Gt.Vars() -> @+q2: {Ts.Only(ws, Ts.Mask.meet(x, y)) == Ts.Only(xs, Ts.Mask.meet(x, y)) : Gt.Vars()} -> @+fw: Gt.Full(ws) -> @+fx: Gt.Full(xs) -> {f(ws)(u) == f(xs)(u) : To()}) -> {T.After(A, f) == T.After(B, f) : To()}:
  match r:
    case Tuple{+xs, Tuple{+e, Tuple{+q2, Tuple{+fw, +fx}}}}:
      after.eq(A, B, ws, xs, u, f, f, p, e, h(xs)(q2)(fw)(fx))

def then.eq(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +y: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +z: U32, +ws: Gt.Vars(), +u: Mm.Buffers, -f: Gt.Vars() -> Mm.Buffers -> To(), +fa: {Ts.Code.flow(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.flow(b, m) == Some{y} : Ts.Masks()}, +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us),
  +p: {Runs.if(z, a, b, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}, h: @+xs: Gt.Vars() -> @+q2: {Ts.Only(ws, Ts.Mask.meet(x, y)) == Ts.Only(xs, Ts.Mask.meet(x, y)) : Gt.Vars()} -> @+fw: Gt.Full(ws) -> @+fx: Gt.Full(xs) -> {f(ws)(u) == f(xs)(u) : To()}) -> {T.After(Runs.if(z, a, b, k, i, vs, v), f) == T.After(Runs.if(z, a, b, k, i, us, v), f) : To()}:
  then.of(x, y, Runs.if(z, a, b, k, i, vs, v), Runs.if(z, a, b, k, i, us, v), ws, u, f, p, Ts.fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, p,
    ha => Ts.same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa, q, fv, fu, ha), hb => Ts.same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)), h)

def reads.l(+a: Sh.Exp, +e: Sh.Exp, +m: Ts.Mask(), h: Yes(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m))) -> Yes(Ts.Exp.reads(a, m)):
  K.and.l(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), h)

def reads.r(+a: Sh.Exp, +e: Sh.Exp, +m: Ts.Mask(), h: Yes(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m))) -> Yes(Ts.Exp.reads(e, m)):
  K.and.r(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), h)

def Put.rest(+b: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers) -> To():
  T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))

def Put.touches(+b: U32, +j: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers) -> To():
  Con{T.Touch{True{}, b, j}, Put.rest(b, j, e, d, k, i, vs, v)}

def put.eq(+b: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +ok: Yes(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m)), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}, run: {R.Run(Sh.Code.put{b, a, e, d}, k, i, vs, v) == Some{s} : R.End()},
  h: @+cs: Mm.Buffers -> @+r: {R.Run(d, k, i, vs, cs) == Some{s} : R.End()} -> {T.Code.touches(d, 0, k, i, vs, cs) == T.Code.touches(d, 0, k, i, us, cs) : To()}) -> {T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v) : To()}:
  X.given(U32, Me.St, {T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v) : To()}, Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, +j => +p => r =>
    X.given(U32, Me.St, {T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v) : To()}, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, +x => +p2 => r2 =>
      X.given(Mm.Buffers, Me.St, {T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v) : To()}, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, +cs => +w => +r3 =>
        both.eq(T.Exp.touches(a, 0, vs, v), T.Exp.touches(a, 0, us, v), T.Both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), +j => Put.touches(b, j, e, d, k, i, vs, v))), T.Both(T.Exp.touches(e, 0, us, v), T.Next(Me.Exp.eval(a, 0, us, v), +j => Put.touches(b, j, e, d, k, i, us, v))), exp(a, m, vs, us, v, reads.l(a, e, m, ok), q),
          both.eq(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), T.Next(Me.Exp.eval(a, 0, vs, v), +j => Put.touches(b, j, e, d, k, i, vs, v)), T.Next(Me.Exp.eval(a, 0, us, v), +j => Put.touches(b, j, e, d, k, i, us, v)), exp(e, m, vs, us, v, reads.r(a, e, m, ok), q),
            next.eq(Me.Exp.eval(a, 0, vs, v), Me.Exp.eval(a, 0, us, v), j, +j => Put.touches(b, j, e, d, k, i, vs, v), +j => Put.touches(b, j, e, d, k, i, us, v), p, Ts.value(a, m, vs, us, v, j, reads.l(a, e, m, ok), q, p),
              Equal.cong(To(), To(), l => Con{T.Touch{True{}, b, j}, l}, Put.rest(b, j, e, d, k, i, vs, v), Put.rest(b, j, e, d, k, i, us, v),
                next.eq(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), p2, Ts.value(e, m, vs, us, v, x, reads.r(a, e, m, ok), q, p2),
                  after.eq(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), vs, us, cs, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => T.Code.touches(d, 0, k, i, ws, cs),
                    Equal.cong(Maybe<&2, Mm.Buffers>, R.End(), o => Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, o), Me.Write(v, b, j, x), Some{cs}, w), Equal.cong(Maybe<&2, Mm.Buffers>, R.End(), o => Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, o), Me.Write(v, b, j, x), Some{cs}, w), h(cs)(r3))))))))))

def switch.eq(+e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +ok: Yes(Ts.Exp.reads(e, m)), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}, +dr: Yes(Dry(d)), run: {R.Run(Sh.Code.switch{e, cs, d}, k, i, vs, v) == Some{s} : R.End()},
  h: @+x: U32 -> @+y: Me.St -> {R.Run(cs, x, 0, vs, v) == Some{y} : R.End()} -> {T.Code.touches(cs, 0, x, 0, vs, v) == T.Code.touches(cs, 0, x, 0, us, v) : To()}) -> {T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v) : To()}:
  X.given(U32, Me.St, {T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v) : To()}, Me.Exp.eval(e, 0, vs, v), x => Me.St.then(R.Run(cs, x, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds)), s, run, +x => +p => r1 =>
    C.ran({T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v) : To()}, R.Run(cs, x, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r1, +ws => +u => +y => r2 =>
      both.eq(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), T.Next(Me.Exp.eval(e, 0, vs, v), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), T.Next(Me.Exp.eval(e, 0, us, v), +x => T.Both(T.Code.touches(cs, 0, x, 0, us, v), T.After(R.Run(cs, x, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), exp(e, m, vs, us, v, ok, q),
        next.eq(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x, +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), +x => T.Both(T.Code.touches(cs, 0, x, 0, us, v), T.After(R.Run(cs, x, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), p, Ts.value(e, m, vs, us, v, x, ok, q, p),
          both.eq(T.Code.touches(cs, 0, x, 0, vs, v), T.Code.touches(cs, 0, x, 0, us, v), T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), T.After(R.Run(cs, x, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), h(x)(Me.St{ws, u})(y),
            eq.nil(T.After(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), T.After(R.Run(cs, x, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), after.nil(R.Run(cs, x, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), +ws => +ds => dry(d, k, i, ws, ds, dr)),
              after.nil(R.Run(cs, x, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), +ws => +ds => dry(d, k, i, ws, ds, dr))))))))

# the text behind a test, in the flow
def Rest(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +m: Ts.Mask()) -> Ts.Masks():
  Bool.pick(Ts.Masks(), Dry(d), Some{m}, Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Flow(d, Ts.Mask.meet(x, y)))))

def rest.way(b: Bool, -G: Data, +A: Ts.Masks(), +B: Ts.Masks(), h: Yes(Good(Bool.pick(Ts.Masks(), b, A, B))), f: Yes(b) -> G, g: Yes(Good(B)) -> G) -> G:
  match b:
    case True{}:
      f({==})
    case False{}:
      g(h)

# LEMMA: two runs that begin with the same values in the variables of m, and the same buffers, touch the same words
def code(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +f: Yes(Good(Flow(c, m))), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> {T.Code.touches(c, 0, k, i, vs, v) == T.Code.touches(c, 0, k, i, us, v) : To()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, True{})
      +ok = when.l(Ts.Exp.reads(e, m), Flow(d, m1), f)
      X.given(U32, Me.St, {T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, us, v) : To()}, Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, +x => +p => +r =>
        both.eq(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v)), T.Next(Me.Exp.eval(e, 0, us, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, us, w, 0, x), v)), exp(e, m, vs, us, v, ok, q),
          next.eq(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x, x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), x => T.Code.touches(d, 0, k, i, Me.With(U32, us, w, 0, x), v), p, Ts.value(e, m, vs, us, v, x, ok, q, p),
            code(d, k, i, m1, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, when.r(Ts.Exp.reads(e, m), Flow(d, m1), f), with.same(m, w, x, vs, us, q), Ts.full.with(vs, w, x, fv), Ts.full.with(us, w, x, fu), r))))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ok = when.l(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Flow(d, m), f)
      put.eq(b, a, e, d, k, i, m, vs, us, v, s, ok, q, run, +cs => +r => code(d, k, i, m, vs, us, cs, s, when.r(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Flow(d, m), f), q, fv, fu, r))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ok = when.l(Ts.Exp.reads(t, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(a, m), _ => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(b, m), _ => Rest(a, b, d, m))), f)
      +g = when.r(Ts.Exp.reads(t, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(a, m), _ => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(b, m), _ => Rest(a, b, d, m))), f)
      good.bind({T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v) : To()}, Flow(a, m), _ => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(b, m), _ => Rest(a, b, d, m)), g, +x0 => +ga => g1 =>
        good.bind({T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v) : To()}, Flow(b, m), _ => Rest(a, b, d, m), g1, +y0 => +gb => +g2 =>
          test.eq(t, a, b, k, i, m, vs, us, v, s, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => R.Run(d, k, i, ws, cs), ok, q, run,
            +y => ra => code(a, k, i, m, vs, us, v, y, good.of(Flow(a, m), x0, ga), q, fv, fu, ra), +y => rb => code(b, k, i, m, vs, us, v, y, good.of(Flow(b, m), y0, gb), q, fv, fu, rb), +z => +ws => +u => +e => +r =>
              rest.way(Dry(d), {T.After(Runs.if(z, a, b, k, i, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) == T.After(Runs.if(z, a, b, k, i, us, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) : To()}, Some{m}, Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Flow(d, Ts.Mask.meet(x, y)))), g2,
                +h => eq.nil(T.After(Runs.if(z, a, b, k, i, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), T.After(Runs.if(z, a, b, k, i, us, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)),
                  after.nil(Runs.if(z, a, b, k, i, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), +ws => +cs => dry(d, k, i, ws, cs, h)), after.nil(Runs.if(z, a, b, k, i, us, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), +ws => +cs => dry(d, k, i, ws, cs, h))),
                g3 => good.bind({T.After(Runs.if(z, a, b, k, i, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) == T.After(Runs.if(z, a, b, k, i, us, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) : To()}, Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Flow(d, Ts.Mask.meet(x, y))), g3, +x => +fa => g4 =>
                  good.bind({T.After(Runs.if(z, a, b, k, i, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) == T.After(Runs.if(z, a, b, k, i, us, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) : To()}, Ts.Code.flow(b, m), y => Flow(d, Ts.Mask.meet(x, y)), g4, +y => +fb => +g5 =>
                    then.eq(t, a, b, k, i, m, x, y, vs, us, v, z, ws, u, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), fa, fb, q, fv, fu, e, +xs => +q2 => +fw => +fx => code(d, k, i, Ts.Mask.meet(x, y), ws, xs, u, s, g5, q2, fw, fx, r))))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ok = when.l(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(cs, m), _ => Ts.When(Dry(d), Some{m})), f)
      +g = when.r(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Flow(cs, m), _ => Ts.When(Dry(d), Some{m})), f)
      good.bind({T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v) : To()}, Flow(cs, m), _ => Ts.When(Dry(d), Some{m}), g, +x0 => +gc => +g1 =>
        switch.eq(e, cs, d, k, i, m, vs, us, v, s, ok, q, when.l(Dry(d), Some{m}, g1), run, +x => +y => rc => code(cs, x, 0, m, vs, us, v, y, good.of(Flow(cs, m), x0, gc), q, fv, fu, rc)))
    case Sh.Code.case{+a, +rest}:
      good.bind({T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, us, v) : To()}, Flow(a, m), _ => Flow(rest, m), f, +x0 => +ga => +g1 =>
        pick.eq(U32.is_eq(i, k), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(rest, 0, k, U32.inc(i), vs, v), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(rest, 0, k, U32.inc(i), us, v), R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), s, run,
          ra => code(a, k, i, m, vs, us, v, s, good.of(Flow(a, m), x0, ga), q, fv, fu, ra), rb => code(rest, k, U32.inc(i), m, vs, us, v, s, g1, q, fv, fu, rb)))


# A turn
# ------
def glue(+e: To(), +x: To(), +y: To(), +z: To(), h: {x == T.Both(y, z) : To()}) -> {T.Both(e, x) == T.Both(T.Both(e, y), z) : To()}:
  %Equal.sym(To(), x, T.Both(y, z), h) : {T.Both(e, _) == T.Both(T.Both(e, y), z) : To()}
  Equal.sym(To(), T.Both(T.Both(e, y), z), T.Both(e, T.Both(y, z)), K.app.assoc(T.Touch, e, y, z))

def Line(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Line(d)
    case Sh.Code.if{_, _, _, d}:
      Line(d)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def At(+d: Sh.Code, s: R.End()) -> To():
  T.After(s, ws => cs => T.Code.touches(d, 0, 0, 0, ws, cs))

def Split(+c: Sh.Code, +d: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  {T.Code.touches(Ks.Seq(c, d), 0, 0, 0, vs, v) == T.Both(T.Code.touches(c, 0, 0, 0, vs, v), At(d, R.Run(c, 0, 0, vs, v))) : To()}

def split.set(a: Mu(), +e: To(), +w: U32, +c: Sh.Code, +d: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers, h: @+x: U32 -> Split(c, d, Me.With(U32, vs, w, 0, x), v)) ->
  {T.Both(e, T.Next(a, x => T.Code.touches(Ks.Seq(c, d), 0, 0, 0, Me.With(U32, vs, w, 0, x), v))) == T.Both(T.Both(e, T.Next(a, x => T.Code.touches(c, 0, 0, 0, Me.With(U32, vs, w, 0, x), v))), At(d, Maybe.bind(&2, U32, Me.St, a, x => R.Run(c, 0, 0, Me.With(U32, vs, w, 0, x), v)))) : To()}:
  match a:
    case None{}:
      glue(e, Nil{}, Nil{}, Nil{}, {==})
    case Some{+x}:
      glue(e, T.Code.touches(Ks.Seq(c, d), 0, 0, 0, Me.With(U32, vs, w, 0, x), v), T.Code.touches(c, 0, 0, 0, Me.With(U32, vs, w, 0, x), v), At(d, R.Run(c, 0, 0, Me.With(U32, vs, w, 0, x), v)), h(x))

def split.then(s: R.End(), +c: Sh.Code, +d: Sh.Code, h: @+vs: Gt.Vars() -> @+v: Mm.Buffers -> Split(c, d, vs, v)) -> {At(Ks.Seq(c, d), s) == T.Both(At(c, s), At(d, R.Then(s, c, 0, 0))) : To()}:
  match s:
    case None{}:
      {==}
    case Some{Me.St{+vs, +v}}:
      h(vs)(v)

def split.if(t: Mu(), +e: To(), +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +d: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers, h: @+us: Gt.Vars() -> @+u: Mm.Buffers -> Split(c, d, us, u)) ->
  {T.Both(e, T.Next(t, +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, 0, 0, vs, v), T.Code.touches(b, 0, 0, 0, vs, v)), At(Ks.Seq(c, d), Runs.if(z, a, b, 0, 0, vs, v))))) ==
    T.Both(T.Both(e, T.Next(t, +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, 0, 0, vs, v), T.Code.touches(b, 0, 0, 0, vs, v)), At(c, Runs.if(z, a, b, 0, 0, vs, v))))), At(d, Maybe.bind(&2, U32, Me.St, t, +z => R.Then(Runs.if(z, a, b, 0, 0, vs, v), c, 0, 0)))) : To()}:
  match t:
    case None{}:
      glue(e, Nil{}, Nil{}, Nil{}, {==})
    case Some{+z}:
      +A = Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(a, 0, 0, 0, vs, v), T.Code.touches(b, 0, 0, 0, vs, v))
      +s = Runs.if(z, a, b, 0, 0, vs, v)
      glue(e, T.Both(A, At(Ks.Seq(c, d), s)), T.Both(A, At(c, s)), At(d, R.Then(s, c, 0, 0)), glue(A, At(Ks.Seq(c, d), s), At(c, s), At(d, R.Then(s, c, 0, 0)), split.then(s, c, d, h)))

def split(c: Sh.Code, +d: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Line(c))) -> Split(c, d, vs, v):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +c2}:
      split.set(Me.Exp.eval(e, 0, vs, v), T.Exp.touches(e, 0, vs, v), w, c2, d, vs, v, +x => split(c2, d, Me.With(U32, vs, w, 0, x), v, ok))
    case Sh.Code.if{+t, +a, +b, +c2}:
      split.if(Me.Exp.eval(t, 0, vs, v), T.Exp.touches(t, 0, vs, v), a, b, c2, d, vs, v, +us => +u => split(c2, d, us, u, ok))
    case Sh.Code.put{+a, +b, +e, +c2}:
      K.ff(Split(Sh.Code.put{a, b, e, c2}, d, vs, v), ok)
    case Sh.Code.switch{+e, +a, +c2}:
      K.ff(Split(Sh.Code.switch{e, a, c2}, d, vs, v), ok)
    case Sh.Code.case{+a, +c2}:
      K.ff(Split(Sh.Code.case{a, c2}, d, vs, v), ok)

def Ops() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def Last() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Num() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# what comes after the operations that are no test
def Puts() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Num(), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

def Small() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def last.is() -> {Last() == Sh.Code.if{Ma.Lt(Num(), Ma.K(6)), Small(), Puts(), Ks.Turn.tail()} : Sh.Code}:
  {==}

def flow.puts() -> Yes(Good(Flow(Puts(), Ts.Seen()))):
  {==}

def flow.head() -> Yes(Good(Flow(Ks.Turn.head(), Ts.Kept()))):
  {==}

def not.small(+k: U32, +xs: Gt.Vars(), +v: Mm.Buffers, +l: {U32.is_lt(k, 6) == False{} : Bool}, +a: R.Is(Num(), xs, v, k)) -> R.Is(Ma.Lt(Num(), Ma.K(6)), xs, v, 0):
  R.bin(Sh.Bin.lt{}, Num(), Ma.K(6), xs, v, k, 6, 0, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 6), False{}, l) : {Some{Me.Bit(_)} == Some{0} : Mu()}; {==}))

def num.stays(+k: U32, +xs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +a: R.Is(Num(), xs, v, k), +run: Gt.Runs(Ops(), k, 0, xs, v, ws, u)) -> R.Is(Num(), ws, u, k):
  Equal.trans(Mu(), Me.Exp.eval(Num(), 0, ws, u), Me.Exp.eval(Num(), 0, xs, v), Some{k},
    Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ops(), k, 0, Ma.Code(), xs, v, Me.St{ws, u}, {==}, run)), a)

# the run of Puts is there when the run of Last is
def puts.run(+ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +z: R.Is(Ma.Lt(Num(), Ma.K(6)), ws, u, 0), +last: {R.Run(Last(), 0, 0, ws, u) == Some{s} : R.End()}) -> {R.Then(R.Run(Puts(), 0, 0, ws, u), Ks.Turn.tail(), 0, 0) == Some{s} : R.End()}:
  Equal.trans(R.End(), R.Then(R.Run(Puts(), 0, 0, ws, u), Ks.Turn.tail(), 0, 0), R.Run(Last(), 0, 0, ws, u), Some{s},
    Equal.sym(R.End(), R.Run(Last(), 0, 0, ws, u), R.Then(R.Run(Puts(), 0, 0, ws, u), Ks.Turn.tail(), 0, 0),
      R.if.no(o => {o == R.Then(R.Run(Puts(), 0, 0, ws, u), Ks.Turn.tail(), 0, 0) : R.End()}, Ma.Lt(Num(), Ma.K(6)), Small(), Puts(), Ks.Turn.tail(), 0, 0, ws, u, 0, z, {==}, {==})), last)

# at the end of a turn whose operation is no test
def last.no(+ws: Gt.Vars(), +zs: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +z: R.Is(Ma.Lt(Num(), Ma.K(6)), ws, u, 0), +q: {Ts.Only(ws, Ts.Seen()) == Ts.Only(zs, Ts.Seen()) : Gt.Vars()}, +fw: Gt.Full(ws), +fz: Gt.Full(zs), +last: {R.Run(Last(), 0, 0, ws, u) == Some{s} : R.End()}) -> {T.Code.touches(Last(), 0, 0, 0, ws, u) == T.Code.touches(Last(), 0, 0, 0, zs, u) : To()}:
  C.ran({T.Code.touches(Last(), 0, 0, 0, ws, u) == T.Code.touches(Last(), 0, 0, 0, zs, u) : To()}, R.Run(Puts(), 0, 0, ws, u), ws => ds => R.Run(Ks.Turn.tail(), 0, 0, ws, ds), s, puts.run(ws, u, s, z, last), +ys => +d => +p => _ =>
    next.eq(Me.Exp.eval(Ma.Lt(Num(), Ma.K(6)), 0, ws, u), Me.Exp.eval(Ma.Lt(Num(), Ma.K(6)), 0, zs, u), 0,
      +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(Small(), 0, 0, 0, ws, u), T.Code.touches(Puts(), 0, 0, 0, ws, u)), At(Ks.Turn.tail(), Runs.if(z, Small(), Puts(), 0, 0, ws, u))),
      +z => T.Both(Bool.pick(To(), U32.is_ne(z, 0), T.Code.touches(Small(), 0, 0, 0, zs, u), T.Code.touches(Puts(), 0, 0, 0, zs, u)), At(Ks.Turn.tail(), Runs.if(z, Small(), Puts(), 0, 0, zs, u))), z, Ts.value(Ma.Lt(Num(), Ma.K(6)), Ts.Seen(), ws, zs, u, 0, {==}, q, z),
      both.eq(T.Code.touches(Puts(), 0, 0, 0, ws, u), T.Code.touches(Puts(), 0, 0, 0, zs, u), At(Ks.Turn.tail(), R.Run(Puts(), 0, 0, ws, u)), At(Ks.Turn.tail(), R.Run(Puts(), 0, 0, zs, u)), code(Puts(), 0, 0, Ts.Seen(), ws, zs, u, Me.St{ys, d}, flow.puts(), q, fw, fz, p),
        eq.nil(At(Ks.Turn.tail(), R.Run(Puts(), 0, 0, ws, u)), At(Ks.Turn.tail(), R.Run(Puts(), 0, 0, zs, u)), after.nil(R.Run(Puts(), 0, 0, ws, u), ws => cs => T.Code.touches(Ks.Turn.tail(), 0, 0, 0, ws, cs), +xs => +e => dry(Ks.Turn.tail(), 0, 0, xs, e, {==})),
          after.nil(R.Run(Puts(), 0, 0, zs, u), ws => cs => T.Code.touches(Ks.Turn.tail(), 0, 0, 0, ws, cs), +xs => +e => dry(Ks.Turn.tail(), 0, 0, xs, e, {==}))))))

# what comes after a run that ends the same way
def go(+m: Ts.Mask(), +d: Sh.Code, +A: R.End(), +B: R.End(), +ws: Gt.Vars(), +u: Mm.Buffers, p: {A == Some{Me.St{ws, u}} : R.End()}, r: Ts.Same(m, B, Me.St{ws, u}),
  h: @+xs: Gt.Vars() -> @+q2: {Ts.Only(ws, m) == Ts.Only(xs, m) : Gt.Vars()} -> @+fw: Gt.Full(ws) -> @+fx: Gt.Full(xs) -> {T.Code.touches(d, 0, 0, 0, ws, u) == T.Code.touches(d, 0, 0, 0, xs, u) : To()}) -> {At(d, A) == At(d, B) : To()}:
  match r:
    case Tuple{+xs, Tuple{+e, Tuple{+q2, Tuple{+fw, +fx}}}}:
      after.eq(A, B, ws, xs, u, ws => cs => T.Code.touches(d, 0, 0, 0, ws, cs), ws => cs => T.Code.touches(d, 0, 0, 0, ws, cs), p, e, h(xs)(q2)(fw)(fx))

def ops.if(b: Bool, +k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == b : Bool}, +a: R.Is(Num(), xs, v, k), +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Gt.Vars()}, +fx: Gt.Full(xs), +fu: Gt.Full(us),
  +run: Gt.Runs(Ops(), k, 0, xs, v, ws, u), +last: {R.Run(Last(), 0, 0, ws, u) == Some{s} : R.End()}) -> {At(Last(), R.Run(Ops(), k, 0, xs, v)) == At(Last(), R.Run(Ops(), k, 0, us, v)) : To()}:
  match b:
    case True{}:
      go(Ts.Seen.test(), Last(), R.Run(Ops(), k, 0, xs, v), R.Run(Ops(), k, 0, us, v), ws, u, run, Ts.test(U32.to_nat(k), k, xs, us, v, Me.St{ws, u}, U321.back(k), Nt.to.fits(k), l, q, fx, fu, run), +zs => +q2 => +fw => +fz => code(Last(), 0, 0, Ts.Seen.test(), ws, zs, u, s, flow.test(), q2, fw, fz, last))
    case False{}:
      go(Ts.Seen(), Last(), R.Run(Ops(), k, 0, xs, v), R.Run(Ops(), k, 0, us, v), ws, u, run, Ts.same(Ops(), k, 0, Ts.Seen(), Ts.Seen(), xs, us, v, Me.St{ws, u}, Ts.flow.ops(), q, fx, fu, run), +zs => +q2 => +fw => +fz => last.no(ws, zs, u, s, not.small(k, ws, u, l, num.stays(k, xs, v, ws, u, a, run)), q2, fw, fz, last))

def sw(+xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Gt.Vars()}, +fx: Gt.Full(xs), +fu: Gt.Full(us), +run: {R.Run(Ks.Turn.sw(), 0, 0, xs, v) == Some{s} : R.End()}) -> {T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, v) == T.Code.touches(Ks.Turn.sw(), 0, 0, 0, us, v) : To()}:
  X.given(U32, Me.St, {T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, v) == T.Code.touches(Ks.Turn.sw(), 0, 0, 0, us, v) : To()}, Me.Exp.eval(Num(), 0, xs, v), k => R.Then(R.Run(Ops(), k, 0, xs, v), Last(), 0, 0), s, run, +k => +a => r2 =>
    C.ran({T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, v) == T.Code.touches(Ks.Turn.sw(), 0, 0, 0, us, v) : To()}, R.Run(Ops(), k, 0, xs, v), ws => ds => R.Run(Last(), 0, 0, ws, ds), s, r2, +ws => +u => +c => +r3 =>
      next.eq(Me.Exp.eval(Num(), 0, xs, v), Me.Exp.eval(Num(), 0, us, v), k, +k => T.Both(T.Code.touches(Ops(), 0, k, 0, xs, v), At(Last(), R.Run(Ops(), k, 0, xs, v))), +k => T.Both(T.Code.touches(Ops(), 0, k, 0, us, v), At(Last(), R.Run(Ops(), k, 0, us, v))), a, Ts.value(Num(), Ts.Seen(), xs, us, v, k, {==}, q, a),
        both.eq(T.Code.touches(Ops(), 0, k, 0, xs, v), T.Code.touches(Ops(), 0, k, 0, us, v), At(Last(), R.Run(Ops(), k, 0, xs, v)), At(Last(), R.Run(Ops(), k, 0, us, v)), code(Ops(), k, 0, Ts.Seen(), xs, us, v, Me.St{ws, u}, flow.ops(), q, fx, fu, c),
          ops.if(U32.is_lt(k, 6), k, xs, us, v, ws, u, s, {==}, a, q, fx, fu, c, r3)))))

def turn.split(+vs: Gt.Vars(), +v: Mm.Buffers) -> {T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v) == T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v))) : To()}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {T.Code.touches(_, 0, 0, 0, vs, v) == T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v))) : To()}
  split(Ks.Turn.head(), Ks.Turn.sw(), vs, v, {==})

def turn.only(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> {T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v) == T.Code.touches(Ma.Turn(), 0, 0, 0, us, v) : To()}:
  K.trans3(To(), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v))), T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, us, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, us, v))), T.Code.touches(Ma.Turn(), 0, 0, 0, us, v), turn.split(vs, v),
    C.ran({T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v))) == T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, us, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, us, v))) : To()}, R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
      Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run), +xs => +y => +h => +r =>
        both.eq(T.Code.touches(Ks.Turn.head(), 0, 0, 0, vs, v), T.Code.touches(Ks.Turn.head(), 0, 0, 0, us, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v)), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, us, v)), code(Ks.Turn.head(), 0, 0, Ts.Kept(), vs, us, v, Me.St{xs, y}, flow.head(), q, fv, fu, h),
          go(Ts.Seen(), Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, h, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, v, Me.St{xs, y}, Ts.flow.head(), q, fv, fu, h), +zs => +q2 => +fx => +fz => sw(xs, zs, y, s, q2, fx, fz, r)))),
    Equal.sym(To(), T.Code.touches(Ma.Turn(), 0, 0, 0, us, v), T.Both(T.Code.touches(Ks.Turn.head(), 0, 0, 0, us, v), At(Ks.Turn.sw(), R.Run(Ks.Turn.head(), 0, 0, us, v))), turn.split(us, v)))

# LEMMA: a turn from the registers d touches the same words, whatever is in the variables that hold no register
def turn(+two: Nat, +vs: Gt.Vars(), +us: Gt.Vars(), +d: S.Cpu, +v: Mm.Buffers, +s: Me.St, +f: Tr.From(two, vs, d), +g: Tr.From(two, us, d), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> {T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v) == T.Code.touches(Ma.Turn(), 0, 0, 0, us, v) : To()}:
  turn.only(vs, us, v, s, Fb.agree(two, vs, us, d, f, g), Fb.full.of(two, vs, d, f), Fb.full.of(two, us, d, g), run)

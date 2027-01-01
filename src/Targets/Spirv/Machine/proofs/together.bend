import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr

# Many lanes in one dispatch
# ==========================
#
# No lane of a dispatch waits for another one, and none uses an atomic. The model gives a run a meaning only when no two lanes
# touch the same word and one of them writes it (Model/shared/memory.bend). Then the order of the steps does not count: the dispatch does what the
# lanes do one after the other, and each lane sees the buffers as they were before the dispatch. All that
# a dispatch wrote is there in the next one (Mm.Buffers.settle). This is the only way in which the lanes speak with one another.

# What a lane touches
# -------------------

# the word i of the buffer b; w: whether the lane writes it
type Touch is Data:
  Touch{w: Bool, b: U32, i: U32}

def Touches() -> Data:
  List<&2, Touch>

def Both(a: Touches(), b: Touches()) -> Touches():
  List.append(&2, Touch, a, b)

# what comes after x, when x is there
def Next(x: Maybe<&2, U32>, f: U32 -> Touches()) -> Touches():
  match x:
    case None{}:
      Nil{}
    case Some{y}:
      f(y)

def After(s: Maybe<&2, Me.St>, f: List<&2, U32> -> Mm.Buffers -> Touches()) -> Touches():
  match s:
    case None{}:
      Nil{}
    case Some{Me.St{vs, bs}}:
      f(vs)(bs)

def Exp.touches(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Touches():
  match e:
    case Sh.Exp.at{+b, +i}:
      Both(Exp.touches(i, n, vs, bs), Next(Me.Exp.eval(i, n, vs, bs), j => [Touch{False{}, b, j}]))
    case Sh.Exp.op{_, x, y}:
      Both(Exp.touches(x, n, vs, bs), Exp.touches(y, n, vs, bs))
    case Sh.Exp.ones{x}:
      Exp.touches(x, n, vs, bs)
    case Sh.Exp.pick{c, x, y}:
      Both(Exp.touches(c, n, vs, bs), Both(Exp.touches(x, n, vs, bs), Exp.touches(y, n, vs, bs)))
    case _:
      Nil{}

# as Me.Code.run
def Code.touches(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Touches():
  match c:
    case Sh.Code.end{}:
      Nil{}
    case Sh.Code.set{+v, +e, +d}:
      Both(Exp.touches(e, n, vs, bs), Next(Me.Exp.eval(e, n, vs, bs), x => Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), bs)))
    case Sh.Code.put{+b, +at, +e, +d}:
      Both(Exp.touches(at, n, vs, bs), Both(Exp.touches(e, n, vs, bs), Next(Me.Exp.eval(at, n, vs, bs), +j => Con{Touch{True{}, b, j},
        Next(Me.Exp.eval(e, n, vs, bs), x => After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(bs, b, j, x)), ws => cs => Code.touches(d, n, k, i, ws, cs)))})))
    case Sh.Code.if{+t, +a, +b, +d}:
      Both(Exp.touches(t, n, vs, bs), Next(Me.Exp.eval(t, n, vs, bs), +x =>
        Both(Bool.pick(Touches(), U32.is_ne(x, 0), Code.touches(a, n, k, i, vs, bs), Code.touches(b, n, k, i, vs, bs)),
          After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Code.touches(d, n, k, i, ws, cs)))))
    case Sh.Code.switch{+e, +cs, +d}:
      Both(Exp.touches(e, n, vs, bs), Next(Me.Exp.eval(e, n, vs, bs), +x =>
        Both(Code.touches(cs, n, x, 0, vs, bs), After(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Code.touches(d, n, k, i, ws, ds)))))
    case Sh.Code.case{a, rest}:
      Bool.pick(Touches(), U32.is_eq(i, k), Code.touches(a, n, k, i, vs, bs), Code.touches(rest, n, k, U32.inc(i), vs, bs))

# as Loop.run of ../../Shader/proofs/loop.bend
def Loop.touches(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Touches():
  match k:
    case 0n:
      Exp.touches(t, n, vs, m)
    case 1n++p:
      Both(Exp.touches(t, n, vs, m), Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(Touches(), U32.is_ne(x, 0),
        Both(Code.touches(b, n, 0, 0, vs, m), After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Loop.touches(p, t, b, n, ws, ds))), Nil{})))

# A whole lane
# ------------

# The variables when the code of the shader begins, in a dispatch of w lanes where control has size words: Dispatch.start of ../../Shader/impl.bend puts
# these two numbers behind the variables of the shader, which are 0
def Vars(s: Sh.Shader, w: U32, size: U32) -> List<&2, U32>:
  match s:
    case Sh.Shader{vars, _, _, _, _}:
      List.append(&2, U32, S.Zeros(U32.to_nat(vars)), [w, size])

# what the lane n gives when it starts with the variables vs, and its loop ends in k turns at most
def Run(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  match s:
    case Sh.Shader{_, a, +t, +b, +c}:
      Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs))

# all that it touches then
def Touched(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers) -> Touches():
  match s:
    case Sh.Shader{_, +a, +t, +b, +c}:
      +x = Me.Code.run(a, n, 0, 0, vs, m)
      Both(Code.touches(a, n, 0, 0, vs, m), Both(After(x, ws => bs => Loop.touches(k, t, b, n, ws, bs)),
        After(Me.St.then(x, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Code.touches(c, n, 0, 0, ws, bs))))

# No two lanes touch one word
# ---------------------------

# two touches by two lanes that are no race
def Touch.is_apart(x: Touch, y: Touch) -> Bool:
  match x y:
    case Touch{v, b, i} Touch{w, c, j}:
      Bool.not(U32.is_eq(b, c)) || Bool.not(U32.is_eq(i, j)) || (Bool.not(v) && Bool.not(w))

def Touches.are_apart(+x: Touch, ys: Touches()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{y, rest}:
      K.P2({Touch.is_apart(x, y) == True{} : Bool}, Touches.are_apart(x, rest))

def Touches.apart(xs: Touches(), +ys: Touches()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(Touches.are_apart(x, ys), Touches.apart(rest, ys))

# whichever two of the first w lanes of the dispatch that starts with m
def Lanes.apart(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +w: Nat, +m: Mm.Buffers) -> Type:
  @+l: Nat -> @+h: Nat -> K.P2({Nat.is_lt(l, h) == True{} : Bool}, {Nat.is_lt(h, w) == True{} : Bool}) ->
    Touches.apart(Touched(s, vs, k, Gr.U(l), m), Touched(s, vs, k, Gr.U(h), m))

# The dispatch
# ------------

def St.buffers(x: Me.St) -> Mm.Buffers:
  match x:
    case Me.St{_, bs}:
      bs

# the lanes from the number l on, w of them, one after the other
def Runs(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  match w:
    case 0n:
      Some{m}
    case 1n++p:
      Maybe.bind(&2, Me.St, Mm.Buffers, Run(s, vs, k, Gr.U(l), m), x => Runs(p, 1n+l, s, vs, k, St.buffers(x)))

# each lane that is alone with m comes to its end
def Lanes.alone(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +w: Nat, +m: Mm.Buffers) -> Type:
  @+l: Nat -> {Nat.is_lt(l, w) == True{} : Bool} -> Sigma<Me.St, x => {Run(s, vs, k, Gr.U(l), m) == Some{x} : Maybe<&2, Me.St>}>

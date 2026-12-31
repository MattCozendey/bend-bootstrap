import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/loop.bend as Lo

# How many steps a lane takes
# ===========================
#
# Code.cost of ../../Shader/proofs/code.bend counts the dearer arm of each test. Here is the count of the arm that the lane takes: from the variables vs and the buffers m, and r steps after the code.

def On.word(m: Maybe<&2, U32>, f: U32 -> Nat) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: f(x)

def On.mem(m: Maybe<&2, Mm.Buffers>, f: Mm.Buffers -> Nat) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: f(x)

def On.state(m: Maybe<&2, Me.St>, f: List<&2, U32> -> Mm.Buffers -> Nat) -> Nat:
  match m:
    case None{}: 0n
    case Some{Me.St{vs, bs}}: f(vs)(bs)

def Code.took(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Nat:
  match c:
    case Sh.Code.end{}: r
    case Sh.Code.set{+v, +e, +d}: On.word(Me.Exp.eval(e, n, vs, m), +x => X.Exp.cost(e, 1n+Code.took(d, n, k, i, Me.With(U32, vs, v, 0, x), m, r)))
    case Sh.Code.put{+b, +y, +e, +d}:
      On.word(Me.Exp.eval(y, n, vs, m), +v => On.word(Me.Exp.eval(e, n, vs, m), +x => On.mem(Me.Write(m, b, v, x), +z => X.Exp.cost(y, X.Exp.cost(e, 2n+Code.took(d, n, k, i, vs, z, r))))))
    case Sh.Code.if{+e, +a, +b, +d}:
      On.word(Me.Exp.eval(e, n, vs, m), +x => X.Exp.cost(e, 2n+Bool.pick(Nat, U32.is_ne(x, 0),
        Code.took(a, n, k, i, vs, m, 1n+On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), +ws => +cs => Code.took(d, n, k, i, ws, cs, r))),
        Code.took(b, n, k, i, vs, m, 1n+On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), +ws => +cs => Code.took(d, n, k, i, ws, cs, r))))))
    case Sh.Code.switch{+e, +cs, +d}:
      On.word(Me.Exp.eval(e, n, vs, m), +x => X.Exp.cost(e, 1n+Code.took(cs, n, x, 0, vs, m, On.state(Me.Code.run(cs, n, x, 0, vs, m), +ws => +ds => Code.took(d, n, k, i, ws, ds, r)))))
    case Sh.Code.case{+a, +cs}:
      Bool.pick(Nat, U32.is_eq(i, k), Code.took(a, n, k, i, vs, m, 1n+r), Code.took(cs, n, k, U32.inc(i), vs, m, r))

# the loop with the test t and the code b, for k turns at most
def Loop.took(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Nat:
  match k:
    case 0n: On.word(Me.Exp.eval(t, n, vs, m), +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0), 0n, r)))
    case 1n+p:
      On.word(Me.Exp.eval(t, n, vs, m), +x => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(x, 0),
        Code.took(b, n, 0, 0, vs, m, 2n+On.state(Me.Code.run(b, n, 0, 0, vs, m), +ws => +ds => Loop.took(p, t, b, n, ws, ds, r))), r)))

# the code a, the loop, and the code c
def Shader.took(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Nat:
  Code.took(a, n, 0, 0, vs, m, 1n+On.state(Me.Code.run(a, n, 0, 0, vs, m), +us => +cs => Loop.took(k, t, b, n, us, cs, On.state(Lo.Loop.run(k, t, b, n, us, cs), +ws => +ds => Code.took(c, n, 0, 0, ws, ds, 1n)))))

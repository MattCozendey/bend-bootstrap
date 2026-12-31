import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./host/cost.bend as Co
import ./passes_code.bend as P
import ./passes_step.bend as S
import ./took.bend as Tk

# The steps that a lane takes are at most those of the dearer arms
# ================================================================

def exp.mono(+e: Sh.Exp, +x: Nat, +y: Nat, h: L.Le(x, y)) -> L.Le(X.Exp.cost(e, x), X.Exp.cost(e, y)):
  %K.add.zero(X.Exp.cost(e, y)) : L.Le(X.Exp.cost(e, x), _)
  Co.exp.by(e, x, y, 0n, (%Equal.sym(Nat, Nat.add(y, 0n), y, K.add.zero(y)) : L.Le(x, _); h))

def word.le(m: Maybe<&2, U32>, -f: U32 -> Nat, +b: Nat, h: @+x: U32 -> L.Le(f(x), b)) -> L.Le(Tk.On.word(m, f), b):
  match m:
    case None{}: K.le.of_zero(b)
    case Some{+x}: h(x)

def mem.le(m: Maybe<&2, Mm.Buffers>, -f: Mm.Buffers -> Nat, +b: Nat, h: @+x: Mm.Buffers -> L.Le(f(x), b)) -> L.Le(Tk.On.mem(m, f), b):
  match m:
    case None{}: K.le.of_zero(b)
    case Some{+x}: h(x)

def state.le(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Nat, +b: Nat, h: @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> L.Le(f(ws)(cs), b)) -> L.Le(Tk.On.state(m, f), b):
  match m:
    case None{}: K.le.of_zero(b)
    case Some{Me.St{+ws, +cs}}: h(ws)(cs)

def pick.le(b: Bool, +x: Nat, +y: Nat, +u: Nat, +v: Nat, h: L.Le(x, u), g: L.Le(y, v)) -> L.Le(Bool.pick(Nat, b, x, y), Nat.max(u, v)):
  match b:
    case True{}: K.le.trans(x, u, Nat.max(u, v), h, Co.max.l(u, v))
    case False{}: K.le.trans(y, v, Nat.max(u, v), g, Co.max.r(u, v))

# LEMMA: at most the static count
def code.le(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: Nat, +y: Nat, +h: L.Le(x, y)) -> L.Le(Tk.Code.took(c, n, k, i, vs, m, x), C.Code.cost(c, y)):
  match c:
    case Sh.Code.end{}: h
    case Sh.Code.set{+v, +e, +d}:
      word.le(Me.Exp.eval(e, n, vs, m), +a => X.Exp.cost(e, 1n+Tk.Code.took(d, n, k, i, Me.With(U32, vs, v, 0, a), m, x)), C.Code.cost(Sh.Code.set{v, e, d}, y),
        +a => exp.mono(e, 1n+Tk.Code.took(d, n, k, i, Me.With(U32, vs, v, 0, a), m, x), 1n+C.Code.cost(d, y), code.le(d, n, k, i, Me.With(U32, vs, v, 0, a), m, x, y, h)))
    case Sh.Code.put{+b, +u, +e, +d}:
      word.le(Me.Exp.eval(u, n, vs, m), +v => Tk.On.word(Me.Exp.eval(e, n, vs, m), +a => Tk.On.mem(Me.Write(m, b, v, a), +z => X.Exp.cost(u, X.Exp.cost(e, 2n+Tk.Code.took(d, n, k, i, vs, z, x))))), C.Code.cost(Sh.Code.put{b, u, e, d}, y),
        +v => word.le(Me.Exp.eval(e, n, vs, m), +a => Tk.On.mem(Me.Write(m, b, v, a), +z => X.Exp.cost(u, X.Exp.cost(e, 2n+Tk.Code.took(d, n, k, i, vs, z, x)))), C.Code.cost(Sh.Code.put{b, u, e, d}, y),
          +a => mem.le(Me.Write(m, b, v, a), +z => X.Exp.cost(u, X.Exp.cost(e, 2n+Tk.Code.took(d, n, k, i, vs, z, x))), C.Code.cost(Sh.Code.put{b, u, e, d}, y),
            +z => exp.mono(u, X.Exp.cost(e, 2n+Tk.Code.took(d, n, k, i, vs, z, x)), X.Exp.cost(e, 2n+C.Code.cost(d, y)), exp.mono(e, 2n+Tk.Code.took(d, n, k, i, vs, z, x), 2n+C.Code.cost(d, y), code.le(d, n, k, i, vs, z, x, y, h))))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +z = C.Code.cost(d, y)
      word.le(Me.Exp.eval(e, n, vs, m), +w => X.Exp.cost(e, 2n+Bool.pick(Nat, U32.is_ne(w, 0),
          Tk.Code.took(a, n, k, i, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(w, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), +ws => +cs => Tk.Code.took(d, n, k, i, ws, cs, x))),
          Tk.Code.took(b, n, k, i, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(w, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), +ws => +cs => Tk.Code.took(d, n, k, i, ws, cs, x))))),
        C.Code.cost(Sh.Code.if{e, a, b, d}, y),
        +w =>
          +r = Bool.pick(Maybe<&2, Me.St>, U32.is_ne(w, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))
          +t = Tk.On.state(r, +ws => +cs => Tk.Code.took(d, n, k, i, ws, cs, x))
          +g = {state.le(r, +ws => +cs => Tk.Code.took(d, n, k, i, ws, cs, x), z, +ws => +cs => code.le(d, n, k, i, ws, cs, x, y, h)) : L.Le(t, z)}
          exp.mono(e, 2n+Bool.pick(Nat, U32.is_ne(w, 0), Tk.Code.took(a, n, k, i, vs, m, 1n+t), Tk.Code.took(b, n, k, i, vs, m, 1n+t)), 2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)),
            pick.le(U32.is_ne(w, 0), Tk.Code.took(a, n, k, i, vs, m, 1n+t), Tk.Code.took(b, n, k, i, vs, m, 1n+t), C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z), code.le(a, n, k, i, vs, m, 1n+t, 1n+z, g), code.le(b, n, k, i, vs, m, 1n+t, 1n+z, g))))
    case Sh.Code.switch{+e, +cs, +d}:
      +z = C.Code.cost(d, y)
      word.le(Me.Exp.eval(e, n, vs, m), +w => X.Exp.cost(e, 1n+Tk.Code.took(cs, n, w, 0, vs, m, Tk.On.state(Me.Code.run(cs, n, w, 0, vs, m), +ws => +ds => Tk.Code.took(d, n, k, i, ws, ds, x)))), C.Code.cost(Sh.Code.switch{e, cs, d}, y),
        +w =>
          +r = Me.Code.run(cs, n, w, 0, vs, m)
          +t = Tk.On.state(r, +ws => +ds => Tk.Code.took(d, n, k, i, ws, ds, x))
          exp.mono(e, 1n+Tk.Code.took(cs, n, w, 0, vs, m, t), 1n+C.Code.cost(cs, z), code.le(cs, n, w, 0, vs, m, t, z, state.le(r, +ws => +ds => Tk.Code.took(d, n, k, i, ws, ds, x), z, +ws => +ds => code.le(d, n, k, i, ws, ds, x, y, h)))))
    case Sh.Code.case{+a, +cs}:
      pick.le(U32.is_eq(i, k), Tk.Code.took(a, n, k, i, vs, m, 1n+x), Tk.Code.took(cs, n, k, U32.inc(i), vs, m, x), C.Code.cost(a, 1n+y), C.Code.cost(cs, y), code.le(a, n, k, i, vs, m, 1n+x, 1n+y, h), code.le(cs, n, k, U32.inc(i), vs, m, x, y, h))

# the count of c alone
def Bd(+c: Sh.Code) -> Nat:
  C.Code.cost(c, 0n)

def bd(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> L.Le(Tk.Code.took(c, n, 0, 0, vs, m, r), Nat.add(Bd(c), r)):
  K.le.trans(Tk.Code.took(c, n, 0, 0, vs, m, r), C.Code.cost(c, r), Nat.add(Bd(c), r), code.le(c, n, 0, 0, vs, m, r, r, K.le.refl(r)), Co.code.by(c, r, 0n, r, K.le.refl(r)))

# One test
# --------

def same.state(m: Maybe<&2, Me.St>, +z: Me.St, +r: Nat, h: {m == Some{z} : Maybe<&2, Me.St>}) -> {Tk.On.state(m, _ => _ => r) == r : Nat}:
  match m:
    case None{}: K.none.some(Me.St, {0n == r : Nat}, z, h)
    case Some{Me.St{_, _}}: {==}

def arm.pick(b: Bool, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +z: Me.St, +r: Nat, h: P.Ran(S.Arm(b, a, d), n, 0, 0, vs, m, z)) ->
  {Bool.pick(Nat, b, Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)),
      Tk.Code.took(d, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)))
    == Tk.Code.took(S.Arm(b, a, d), n, 0, 0, vs, m, 1n+r) : Nat}:
  match b:
    case True{}: Equal.cong(Nat, Nat, x => Tk.Code.took(a, n, 0, 0, vs, m, 1n+x), Tk.On.state(Me.Code.run(a, n, 0, 0, vs, m), _ => _ => r), r, same.state(Me.Code.run(a, n, 0, 0, vs, m), z, r, h))
    case False{}: Equal.cong(Nat, Nat, x => Tk.Code.took(d, n, 0, 0, vs, m, 1n+x), Tk.On.state(Me.Code.run(d, n, 0, 0, vs, m), _ => _ => r), r, same.state(Me.Code.run(d, n, 0, 0, vs, m), z, r, h))

# LEMMA: a test takes its own steps, and those of the arm that it goes
def arm(+t: Sh.Exp, +a: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +z: Me.St, +x: U32, +b: Bool, +r: Nat, e: {Me.Exp.eval(t, n, vs, m) == Some{x} : Maybe<&2, U32>}, eb: {U32.is_ne(x, 0) == b : Bool}, h: P.Ran(S.Arm(b, a, d), n, 0, 0, vs, m, z)) ->
  {Tk.Code.took(Sh.Code.if{t, a, d, Sh.Code.end{}}, n, 0, 0, vs, m, r) == X.Exp.cost(t, 2n+Tk.Code.took(S.Arm(b, a, d), n, 0, 0, vs, m, 1n+r)) : Nat}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, e) : {Tk.On.word(_, +w => X.Exp.cost(t, 2n+Bool.pick(Nat, U32.is_ne(w, 0), Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(w, 0), Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)),
      Tk.Code.took(d, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(w, 0), Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r))))) == X.Exp.cost(t, 2n+Tk.Code.took(S.Arm(b, a, d), n, 0, 0, vs, m, 1n+r)) : Nat}
  %Equal.sym(Bool, U32.is_ne(x, 0), b, eb) : {X.Exp.cost(t, 2n+Bool.pick(Nat, _, Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)),
      Tk.Code.took(d, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)))) == X.Exp.cost(t, 2n+Tk.Code.took(S.Arm(b, a, d), n, 0, 0, vs, m, 1n+r)) : Nat}
  Equal.cong(Nat, Nat, w => X.Exp.cost(t, 2n+w), Bool.pick(Nat, b, Tk.Code.took(a, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r)),
      Tk.Code.took(d, n, 0, 0, vs, m, 1n+Tk.On.state(Bool.pick(Maybe<&2, Me.St>, b, Me.Code.run(a, n, 0, 0, vs, m), Me.Code.run(d, n, 0, 0, vs, m)), _ => _ => r))), Tk.Code.took(S.Arm(b, a, d), n, 0, 0, vs, m, 1n+r), arm.pick(b, a, d, n, vs, m, z, r, h))

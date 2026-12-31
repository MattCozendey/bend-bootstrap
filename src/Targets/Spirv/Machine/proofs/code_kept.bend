import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as Ss
import ../group.bend as G
import ../impl.bend as Ma
import ./together_same.bend as Sm
import ./touched.bend as To
import ./writes.bend as W

# A buffer that a code never puts a word into
# ===========================================
#
# The buffer of a put is written in the code, so a look at the code says it. LEMMA code: a run leaves this buffer as it was. LEMMA shader: so does a lane of a dispatch. LEMMAS machine, lanes: neither module writes the program
# (buffer 3).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Code.leaves(c: Sh.Code, +q: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Code.leaves(d, q)
    case Sh.Code.put{b, _, _, d}:
      Bool.not(U32.is_eq(q, b)) && Code.leaves(d, q)
    case Sh.Code.if{_, a, b, d}:
      Code.leaves(a, q) && (Code.leaves(b, q) && Code.leaves(d, q))
    case Sh.Code.switch{_, a, d}:
      Code.leaves(a, q) && Code.leaves(d, q)
    case Sh.Code.case{a, d}:
      Code.leaves(a, q) && Code.leaves(d, q)

# s has the buffer q of m
def Left(+q: U32, +m: Mm.Buffers, s: Me.St) -> Data:
  match s:
    case Me.St{_, u}:
      {Mm.Buffers.at(u, q) == Mm.Buffers.at(m, q) : MB()}

def then(+q: U32, +m: Mm.Buffers, +cs: Mm.Buffers, s: Me.St, a: {Mm.Buffers.at(cs, q) == Mm.Buffers.at(m, q) : MB()}, b: Left(q, cs, s)) -> Left(q, m, s):
  match s b:
    case Me.St{_, +u} b:
      Equal.trans(MB(), Mm.Buffers.at(u, q), Mm.Buffers.at(cs, q), Mm.Buffers.at(m, q), b, a)

def wrote(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +q: U32, n: {U32.is_eq(q, b) == False{} : Bool}, h: Sm.Wrote(m, b, i, x, m2)) -> {Mm.Buffers.at(m2, q) == Mm.Buffers.at(m, q) : MB()}:
  match h:
    case (+d, (e, g)):
      %g : {Mm.Buffers.at(_, q) == Mm.Buffers.at(m, q) : MB()}
      W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), q, n)

def not(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def write(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +q: U32, n: Yes(Bool.not(U32.is_eq(q, b))), h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> {Mm.Buffers.at(m2, q) == Mm.Buffers.at(m, q) : MB()}:
  wrote(m, b, i, x, m2, q, not(U32.is_eq(q, b), n), K.p2.fst(Sm.Wrote(m, b, i, x, m2), {Maybe.is_some(&2, U32, Me.Read(m, b, i)) == True{} : Bool}, Sm.wrote(Mm.Buffers.at(m, b), m, b, i, x, m2, {==}, h)))

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +q: U32, +s: Me.St, +y: Yes(Code.leaves(c, q)), h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}) -> Left(q, m, s):
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : Left(q, m, _)
      {==}
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, x => p => g => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, q, s, y, g))
    case Sh.Code.put{+b, +a, +e, +d}:
      +y1 = {K.and.l(Bool.not(U32.is_eq(q, b)), Code.leaves(d, q), y) : Yes(Bool.not(U32.is_eq(q, b)))}
      +y2 = {K.and.r(Bool.not(U32.is_eq(q, b)), Code.leaves(d, q), y) : Yes(Code.leaves(d, q))}
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(a, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => g =>
        X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, g, x => p2 => g2 =>
          X.given(Mm.Buffers, Me.St, Left(q, m, s), Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, g2, cs => p3 => g3 => then(q, m, cs, s, write(m, b, v, x, cs, q, y1, p3), code(d, n, k, i, vs, cs, q, s, y2, g3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +ya = {K.and.l(Code.leaves(a, q), Code.leaves(b, q) && Code.leaves(d, q), y) : Yes(Code.leaves(a, q))}
      +yr = {K.and.r(Code.leaves(a, q), Code.leaves(b, q) && Code.leaves(d, q), y) : Yes(Code.leaves(b, q) && Code.leaves(d, q))}
      +yb = {K.and.l(Code.leaves(b, q), Code.leaves(d, q), yr) : Yes(Code.leaves(b, q))}
      +yd = {K.and.r(Code.leaves(b, q), Code.leaves(d, q), yr) : Yes(Code.leaves(d, q))}
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Left(q, m, s), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 =>
          then(q, m, cs, s, To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Left(q, m, Me.St{us, cs}), Me.St{us, cs}, p2, f => code(a, n, k, i, vs, m, q, Me.St{us, cs}, ya, f), f => code(b, n, k, i, vs, m, q, Me.St{us, cs}, yb, f)), code(d, n, k, i, us, cs, q, s, yd, g2))))
    case Sh.Code.switch{+e, +a, +d}:
      +ya = {K.and.l(Code.leaves(a, q), Code.leaves(d, q), y) : Yes(Code.leaves(a, q))}
      +yd = {K.and.r(Code.leaves(a, q), Code.leaves(d, q), y) : Yes(Code.leaves(d, q))}
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Left(q, m, s), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 => then(q, m, cs, s, code(a, n, x, 0, vs, m, q, Me.St{us, cs}, ya, p2), code(d, n, k, i, us, cs, q, s, yd, g2))))
    case Sh.Code.case{+a, +d}:
      +ya = {K.and.l(Code.leaves(a, q), Code.leaves(d, q), y) : Yes(Code.leaves(a, q))}
      +yd = {K.and.r(Code.leaves(a, q), Code.leaves(d, q), y) : Yes(Code.leaves(d, q))}
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), Left(q, m, s), s, h, f => code(a, n, k, i, vs, m, q, s, ya, f), f => code(d, n, k, U32.inc(i), vs, m, q, s, yd, f))

def loop(p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +q: U32, +s: Me.St, +y: Yes(Code.leaves(b, q)), h: {Lo.Loop.run(p, t, b, n, vs, m) == Some{s} : Mst()}) -> Left(q, m, s):
  match p:
    case 0n:
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h, x => e => g =>
        To.pick.runs(U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}, Left(q, m, s), s, g, f => K.none.some(Me.St, Left(q, m, s), s, f), f => (%Tp.some.inj(Me.St, Me.St{vs, m}, s, f) : Left(q, m, _); {==})))
    case 1n++r:
      X.given(U32, Me.St, Left(q, m, s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h, x => e => g =>
        To.pick.runs(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds)), Some{Me.St{vs, m}}, Left(q, m, s), s, g,
          f => C.ran(Left(q, m, s), Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds), s, f, ws => ds => p2 => g2 => then(q, m, ds, s, code(b, n, 0, 0, vs, m, q, Me.St{ws, ds}, y, p2), loop(r, t, b, n, ws, ds, q, s, y, g2))),
          f => (%Tp.some.inj(Me.St, Me.St{vs, m}, s, f) : Left(q, m, _); {==})))

def Shader.leaves(s: Sh.Shader, +q: U32) -> Bool:
  match s:
    case Sh.Shader{_, a, _, b, c}:
      Code.leaves(a, q) && (Code.leaves(b, q) && Code.leaves(c, q))

# LEMMA
def shader(w: Sh.Shader, +k: Nat, +n: U32, +m: Mm.Buffers, +q: U32, +s: Me.St, +y: Yes(Shader.leaves(w, q)), h: {Ss.Shader.run(w, k, n, m) == Some{s} : Mst()}) -> Left(q, m, s):
  match w y h:
    case Sh.Shader{+z, +a, +t, +b, +c} +y e:
      +ya = {K.and.l(Code.leaves(a, q), Code.leaves(b, q) && Code.leaves(c, q), y) : Yes(Code.leaves(a, q))}
      +yr = {K.and.r(Code.leaves(a, q), Code.leaves(b, q) && Code.leaves(c, q), y) : Yes(Code.leaves(b, q) && Code.leaves(c, q))}
      +yb = {K.and.l(Code.leaves(b, q), Code.leaves(c, q), yr) : Yes(Code.leaves(b, q))}
      +yc = {K.and.r(Code.leaves(b, q), Code.leaves(c, q), yr) : Yes(Code.leaves(c, q))}
      +o = Ss.Zeros(U32.to_nat(z))
      C.ran(Left(q, m, s), Me.St.then(Me.Code.run(a, n, 0, 0, o, m), vs => bs => Lo.Loop.run(k, t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs), s, e, us => cs => p => g =>
        then(q, m, cs, s, C.ran(Left(q, m, Me.St{us, cs}), Me.Code.run(a, n, 0, 0, o, m), vs => bs => Lo.Loop.run(k, t, b, n, vs, bs), Me.St{us, cs}, p, vs => ds => p2 => g2 => then(q, m, ds, Me.St{us, cs}, code(a, n, 0, 0, o, m, q, Me.St{vs, ds}, ya, p2), loop(k, t, b, n, vs, ds, q, Me.St{us, cs}, yb, g2))),
          code(c, n, 0, 0, us, cs, q, s, yc, g)))

# LAW: the first module does not write the program
def machine(+k: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, h: {Ss.Shader.run(Ma.Machine.shader(), k, n, m) == Some{s} : Mst()}) -> Left(3, m, s):
  shader(Ma.Machine.shader(), k, n, m, 3, s, {==}, h)

# LAW: and no lane does
def lanes(+k: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, h: {Ss.Shader.run(G.Group.shader(), k, n, m) == Some{s} : Mst()}) -> Left(3, m, s):
  shader(G.Group.shader(), k, n, m, 3, s, {==}, h)

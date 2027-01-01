import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as Ss
import ./together_marks.bend as Mz
import ./touched.bend as To
import ./touched_there.bend as Tt

# A dispatch of one lane changes the size of no buffer
# ====================================================
#
# LEMMA shader: no code does (`sizes` of ./touched_there.bend), so no loop and no shader does.

def Mst() -> Data:
  Maybe<&2, Me.St>

def Zs() -> Data:
  Tr.Tree<U32>

def Same(+m: Mm.Buffers, s: Me.St) -> Data:
  match s:
    case Me.St{_, u}:
      {Mz.Sizes(u) == Mz.Sizes(m) : Zs()}

def then(+m: Mm.Buffers, +cs: Mm.Buffers, s: Me.St, a: {Mz.Sizes(cs) == Mz.Sizes(m) : Zs()}, b: Same(cs, s)) -> Same(m, s):
  match s b:
    case Me.St{_, +u} b:
      Equal.trans(Zs(), Mz.Sizes(u), Mz.Sizes(cs), Mz.Sizes(m), b, a)

def loop(p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Lo.Loop.run(p, t, b, n, vs, m) == Some{s} : Mst()}) -> Same(m, s):
  match p:
    case 0n:
      X.given(U32, Me.St, Same(m, s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h, x => e => g =>
        To.pick.runs(U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}, Same(m, s), s, g, f => K.none.some(Me.St, Same(m, s), s, f), f => (%Tp.some.inj(Me.St, Me.St{vs, m}, s, f) : Same(m, _); {==})))
    case 1n++r:
      X.given(U32, Me.St, Same(m, s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h, x => e => g =>
        To.pick.runs(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds)), Some{Me.St{vs, m}}, Same(m, s), s, g,
          f => C.ran(Same(m, s), Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(r, t, b, n, ws, ds), s, f, ws => ds => p2 => g2 => then(m, ds, s, Tt.sizes(b, n, 0, 0, vs, m, Mz.Sizes(m), Me.St{ws, ds}, p2, {==}), loop(r, t, b, n, ws, ds, s, g2))),
          f => (%Tp.some.inj(Me.St, Me.St{vs, m}, s, f) : Same(m, _); {==})))

def code(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, s: Me.St, h: {Me.Code.run(c, n, 0, 0, vs, m) == Some{s} : Mst()}) -> Same(m, s):
  match s h:
    case Me.St{+us, +u} +e:
      Tt.sizes(c, n, 0, 0, vs, m, Mz.Sizes(m), Me.St{us, u}, e, {==})

# LEMMA
def shader(w: Sh.Shader, +k: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, h: {Ss.Shader.run(w, k, n, m) == Some{s} : Mst()}) -> Same(m, s):
  match w h:
    case Sh.Shader{+z, +a, +t, +b, +c} e:
      +o = Ss.Zeros(U32.to_nat(z))
      C.ran(Same(m, s), Me.St.then(Me.Code.run(a, n, 0, 0, o, m), vs => bs => Lo.Loop.run(k, t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs), s, e, us => cs => p => g =>
        then(m, cs, s, C.ran(Same(m, Me.St{us, cs}), Me.Code.run(a, n, 0, 0, o, m), vs => bs => Lo.Loop.run(k, t, b, n, vs, bs), Me.St{us, cs}, p, vs => ds => p2 => g2 => then(m, ds, Me.St{us, cs}, code(a, n, o, m, Me.St{vs, ds}, p2), loop(k, t, b, n, vs, ds, Me.St{us, cs}, g2))),
          code(c, n, us, cs, s, g)))

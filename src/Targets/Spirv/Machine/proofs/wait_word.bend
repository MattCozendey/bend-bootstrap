import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./writes.bend as W
import ./run.bend as R
import ./slice.bend as Sc
import ./slice_view.bend as Sv
import ../../Link/proofs/frames.bend as Fr
import ./group_turn.bend as Gt
import ./together_same.bend as Sm
import ./wait.bend as Wa

# The word of control that names the next module
# ===============================================
#
# ./wait.bend compares a dispatch with one of the machine, but for the words of the question. Here the first of them: LEMMA word: after a question it is the answer of the host, and else it stays. Only Wait.start writes it.

def MU() -> Data:
  Maybe<&2, U32>

def MM() -> Data:
  Maybe<&2, Mm.Buffers>

def Mst() -> Data:
  Maybe<&2, Me.St>

# whether the put writes another word than i of control: the address is a number in the code
def Put.spares(b: U32, a: Sh.Exp, +i: U32) -> Bool:
  match a:
    case Sh.Exp.k{+j}:
      W.Apart(b, j, 0, i)
    case _:
      False{}

def Code.spares(c: Sh.Code, +i: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Code.spares(d, i)
    case Sh.Code.put{b, a, _, d}:
      Put.spares(b, a, i) && Code.spares(d, i)
    case Sh.Code.if{_, a, b, d}:
      Code.spares(a, i) && (Code.spares(b, i) && Code.spares(d, i))
    case _:
      False{}

def Same(+m: Mm.Buffers, s: Me.St, +i: U32) -> Data:
  match s:
    case Me.St{_, u}:
      {Me.Read(u, 0, i) == Me.Read(m, 0, i) : MU()}

def then(+m: Mm.Buffers, +cs: Mm.Buffers, s: Me.St, +i: U32, a: {Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, b: Same(cs, s, i)) -> Same(m, s, i):
  match s b:
    case Me.St{_, +u} b:
      Equal.trans(MU(), Me.Read(u, 0, i), Me.Read(cs, 0, i), Me.Read(m, 0, i), b, a)

def put(a: Sh.Exp, +b: U32, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +i: U32, +v: U32, +x: U32, +cs: Mm.Buffers, y: {Put.spares(b, a, i) == True{} : Bool}, e: {Me.Exp.eval(a, n, vs, m) == Some{v} : MU()}, +w: {Me.Write(m, b, v, x) == Some{cs} : MM()}) -> {Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}:
  match a y e:
    case Sh.Exp.k{+j} +y1 +e1:
      W.other(m, b, v, x, cs, 0, i, w, (%K.some.inj(U32, j, v, e1) : {W.Apart(b, _, 0, i) == True{} : Bool}; y1))
    case Sh.Exp.var{_} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)
    case Sh.Exp.at{_, _} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)
    case Sh.Exp.op{_, _, _} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)
    case Sh.Exp.ones{_} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)
    case Sh.Exp.pick{_, _, _} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)
    case Sh.Exp.lane{} y1 _:
      K.ff({Me.Read(cs, 0, i) == Me.Read(m, 0, i) : MU()}, y1)

def pick(-G: Type, b: Bool, +p: Mst(), +q: Mst(), +s: Me.St, h: {Bool.pick(Mst(), b, p, q) == Some{s} : Mst()}, f: {p == Some{s} : Mst()} -> G, g: {q == Some{s} : Mst()} -> G) -> G:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +l: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +i: U32, +s: Me.St, +y: {Code.spares(c, i) == True{} : Bool}, h: {Me.Code.run(c, n, k, l, vs, m) == Some{s} : Mst()}) -> Same(m, s, i):
  match c y h:
    case Sh.Code.end{} _ h1:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h1) : Same(m, _, i)
      {==}
    case Sh.Code.set{+v, +e, +d} +y1 h1:
      X.given(U32, Me.St, Same(m, s, i), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, l, Me.With(U32, vs, v, 0, x), m), s, h1, x => p => g => code(d, n, k, l, Me.With(U32, vs, v, 0, x), m, i, s, y1, g))
    case Sh.Code.put{+b, +a, +e, +d} +y1 h1:
      X.given(U32, Me.St, Same(m, s, i), Me.Exp.eval(a, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, l, vs, cs))), s, h1, v => p => g =>
        X.given(U32, Me.St, Same(m, s, i), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, l, vs, cs)), s, g, x => p2 => g2 =>
          X.given(Mm.Buffers, Me.St, Same(m, s, i), Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, l, vs, cs), s, g2, cs => p3 => g3 =>
            then(m, cs, s, i, put(a, b, n, vs, m, i, v, x, cs, K.and.l(Put.spares(b, a, i), Code.spares(d, i), y1), p, p3), code(d, n, k, l, vs, cs, i, s, K.and.r(Put.spares(b, a, i), Code.spares(d, i), y1), g3)))))
    case Sh.Code.if{+t, +a, +b, +d} +y1 h1:
      +yr = {K.and.r(Code.spares(a, i), Code.spares(b, i) && Code.spares(d, i), y1) : {(Code.spares(b, i) && Code.spares(d, i)) == True{} : Bool}}
      X.given(U32, Me.St, Same(m, s, i), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, l, vs, m), Me.Code.run(b, n, k, l, vs, m)), us => cs => Me.Code.run(d, n, k, l, us, cs)), s, h1, x => p => g =>
        C.ran(Same(m, s, i), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, l, vs, m), Me.Code.run(b, n, k, l, vs, m)), us => cs => Me.Code.run(d, n, k, l, us, cs), s, g, us => cs => p2 => g2 =>
          then(m, cs, s, i, pick(Same(m, Me.St{us, cs}, i), U32.is_ne(x, 0), Me.Code.run(a, n, k, l, vs, m), Me.Code.run(b, n, k, l, vs, m), Me.St{us, cs}, p2,
            f => code(a, n, k, l, vs, m, i, Me.St{us, cs}, K.and.l(Code.spares(a, i), Code.spares(b, i) && Code.spares(d, i), y1), f), f => code(b, n, k, l, vs, m, i, Me.St{us, cs}, K.and.l(Code.spares(b, i), Code.spares(d, i), yr), f)),
            code(d, n, k, l, us, cs, i, s, K.and.r(Code.spares(b, i), Code.spares(d, i), yr), g2))))
    case Sh.Code.switch{_, _, _} y1 _:
      K.ff(Same(m, s, i), y1)
    case Sh.Code.case{_, _} y1 _:
      K.ff(Same(m, s, i), y1)

# the word i of w1 is the word j of w
def Is(+w1: Mm.Buffers, +i: U32, +w: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(w1, 0, i) == Me.Read(w, 0, j) : MU()}

def From(a: Bool) -> U32:
  match a:
    case True{}:
      4
    case False{}:
      1

def Puts() -> Sh.Code:
  Ma.Put(0, Ma.K(4), Wa.Word0(47), Ma.Put(0, Ma.K(5), Wa.Word0(48), Ma.End()))

def gave(+w: Mm.Buffers, +vs: List<&2, U32>, +us: List<&2, U32>, +w1: Mm.Buffers, h: {Me.Code.run(Wa.Gave(), 0, 0, 0, vs, w) == Some{Me.St{us, w1}} : Mst()}) -> Is(w1, 1, w, 4):
  X.given(Mm.Buffers, Me.St, Is(w1, 1, w, 4), Me.Write(w, 0, 49, 0), cs => Me.Code.run(Ma.Put(0, Ma.K(1), Wa.Word0(4), Puts()), 0, 0, 0, vs, cs), Me.St{us, w1}, h, +cs => +p => g =>
    X.given(U32, Me.St, Is(w1, 1, w, 4), Me.Read(cs, 0, 4), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(cs, 0, 1, x), ds => Me.Code.run(Puts(), 0, 0, 0, vs, ds)), Me.St{us, w1}, g, +x => +q => g2 =>
      X.given(Mm.Buffers, Me.St, Is(w1, 1, w, 4), Me.Write(cs, 0, 1, x), ds => Me.Code.run(Puts(), 0, 0, 0, vs, ds), Me.St{us, w1}, g2, +ds => +r => g3 =>
        K.trans4(MU(), Me.Read(w1, 0, 1), Me.Read(ds, 0, 1), Some{x}, Me.Read(cs, 0, 4), Me.Read(w, 0, 4), code(Puts(), 0, 0, 0, vs, ds, 1, Me.St{us, w1}, {==}, g3), W.there(cs, 0, 1, x, ds, r), Equal.sym(MU(), Me.Read(cs, 0, 4), Some{x}, q), W.other(w, 0, 49, 0, cs, 0, 4, p, {==})))))

def start.of(+x: U32, +w: Mm.Buffers, +vs: List<&2, U32>, +us: List<&2, U32>, +w1: Mm.Buffers, +e: {Me.Read(w, 0, 49) == Some{x} : MU()}, r: {Me.Code.run(G.Wait.start(), 0, 0, 0, vs, w) == Some{Me.St{us, w1}} : Mst()}) ->
  {Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Wa.Gave(), 0, 0, 0, vs, w), Some{Me.St{vs, w}}), ws => cs => Some{Me.St{ws, cs}}) == Some{Me.St{us, w1}} : Mst()}:
  %e : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Wa.Gave(), 0, 0, 0, vs, w), Some{Me.St{vs, w}}), ws => cs => Some{Me.St{ws, cs}})) == Some{Me.St{us, w1}} : Mst()}
  r

def start(a: Bool, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +vs: List<&2, U32>, +us: List<&2, U32>, +w1: Mm.Buffers, s: Wa.Start(w, m, size, a), r: {Me.Code.run(G.Wait.start(), 0, 0, 0, vs, w) == Some{Me.St{us, w1}} : Mst()}) -> Is(w1, 1, w, From(a)):
  match a s:
    case False{} s1:
      (_, +z) = s1
      C.ran(Is(w1, 1, w, 1), Some{Me.St{vs, w}}, ws => cs => Some{Me.St{ws, cs}}, Me.St{us, w1}, start.of(0, w, vs, us, w1, z, r), ws => cs => p => q =>
        (%K.some.inj(Me.St, Me.St{ws, cs}, Me.St{us, w1}, q) : Same(w, _, 1); (%K.some.inj(Me.St, Me.St{vs, w}, Me.St{ws, cs}, p) : Same(w, _, 1); {==})))
    case True{} s1:
      (_, s2) = s1
      (+z, _) = s2
      C.ran(Is(w1, 1, w, 4), Me.Code.run(Wa.Gave(), 0, 0, 0, vs, w), ws => cs => Some{Me.St{ws, cs}}, Me.St{us, w1}, start.of(1, w, vs, us, w1, z, r), ws => cs => +p => q =>
        gave(w, vs, us, w1, Equal.trans(Mst(), Me.Code.run(Wa.Gave(), 0, 0, 0, vs, w), Some{Me.St{ws, cs}}, Some{Me.St{us, w1}}, p, q)))

def last(+w: Mm.Buffers, +w1: Mm.Buffers, +wb: Mm.Buffers, +w2: Mm.Buffers, +vs: List<&2, U32>, +j: U32, a: Is(w1, 1, w, j), b: {Me.Read(wb, 0, 1) == Me.Read(w1, 0, 1) : MU()}, r: {Me.Code.run(G.Wait.end(), 0, 0, 0, vs, wb) == Some{Me.St{vs, w2}} : Mst()}) -> Is(w2, 1, w, j):
  K.trans3(MU(), Me.Read(w2, 0, 1), Me.Read(wb, 0, 1), Me.Read(w1, 0, 1), Me.Read(w, 0, j), code(G.Wait.end(), 0, 0, 0, vs, wb, 1, Me.St{vs, w2}, {==}, r), b, a)

def ran(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +a: Bool, +vs: List<&2, U32>, +m2: Mm.Buffers, +w1: Mm.Buffers, +w2: Mm.Buffers, +r: Gt.Runs(G.Wait.start(), 0, 0, Wa.Zeros(), w, Wa.Zeros(), w1), s: Is(w1, 1, w, From(a)), +e: {S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : Mst()},
  g: Wa.Ran(S.Shader.run(Ma.Machine.shader(), k, 0, w1), w1, m2, size, Wa.Touches.left(Wa.Touched(k, m), Wa.Asks()), vs)) -> Is(w2, 1, w, From(a)):
  (+wb, g1) = g
  (+h, g2) = g1
  (_, o) = g2
  (o1, _) = o
  last(w, w1, wb, w2, vs, From(a), s, o1, Equal.trans(Mst(), Me.Code.run(G.Wait.end(), 0, 0, 0, vs, wb), S.Shader.run(G.Wait.shader(), k, 0, w), Some{Me.St{vs, w2}},
    Equal.sym(Mst(), S.Shader.run(G.Wait.shader(), k, 0, w), Me.Code.run(G.Wait.end(), 0, 0, 0, vs, wb), Equal.trans(Mst(), S.Shader.run(G.Wait.shader(), k, 0, w), R.Then(S.Shader.run(Ma.Machine.shader(), k, 0, w1), G.Wait.end(), 0, 0), Me.Code.run(G.Wait.end(), 0, 0, 0, vs, wb), Wa.whole(k, w, w1, r),
      R.then(q => {q == R.Run(G.Wait.end(), 0, 0, vs, wb) : Mst()}, S.Shader.run(Ma.Machine.shader(), k, 0, w1), G.Wait.end(), 0, 0, vs, wb, h, {==}))), e))

def word.of(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +a: Bool, +vs: List<&2, U32>, +m2: Mm.Buffers, +w2: Mm.Buffers, +ro: Wa.Room(size), +st: Wa.Start(w, m, size, a), +fine: Sc.Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())), +run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{vs, m2}} : Mst()},
  +e: {S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : Mst()}, b: Wa.Begun(w, m, size, Wa.Zeros())) -> Is(w2, 1, w, From(a)):
  (+w1, b1) = b
  (+r, b2) = b1
  (+l, _) = b2
  ran(k, w, m, size, a, vs, m2, w1, w2, r, start(a, w, m, size, Wa.Zeros(), Wa.Zeros(), w1, st, r), e, Wa.machine(k, w1, m, size, vs, m2, N.fits.more(Nu.n30(), 2n, size, K.p2.fst(Sc.Yes(N.fits(Nu.n30(), size)), {Nat.is_le(64n, size) == True{} : Bool}, ro)), l, fine, run))

# LEMMA, with the premises of `wait`. a: whether the last dispatch asked
def word(+k: Nat, +w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +a: Bool, +vs: List<&2, U32>, +m2: Mm.Buffers, +w2: Mm.Buffers, +ro: Wa.Room(size), +st: Wa.Start(w, m, size, a), +fine: Sc.Yes(Wa.Touches.are_fine(Wa.Touched(k, m), Wa.Asks())), +run: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{Me.St{vs, m2}} : Mst()},
  +e: {S.Shader.run(G.Wait.shader(), k, 0, w) == Some{Me.St{vs, w2}} : Mst()}) -> Is(w2, 1, w, From(a)):
  word.of(k, w, m, size, a, vs, m2, w2, ro, st, fine, run, e, Wa.begun(a, w, m, size, Wa.Zeros(), ro, st))

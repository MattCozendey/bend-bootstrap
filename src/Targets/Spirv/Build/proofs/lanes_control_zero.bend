import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as Ss
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/code_kept.bend as Ck
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/settle.bend as Se
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/boot.bend as Bt
import ./lanes_boots_host.bend as Bh

# Control behind its end
# ======================
#
# All words that a buffer does not have yet are 0 in the tree of its words, as no write goes past the end. So pages that the host gives later have only 0. This is for control; for the arrays cells.bend of ../../Link/proofs has it.
# LEMMA run: a run of any module keeps it. LEMMAS put, grow: an answer of the host does. LEMMA read: what the new pages have

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mst() -> Data:
  Maybe<&2, Me.St>

# behind the end of the buffer all is 0
def Whole(b: Maybe<&2, Mm.Buffer>) -> Data:
  match b:
    case None{}:
      Unit
    case Some{Mm.Buffer{+n, +ws, +cs}}:
      Ce.BufTreeZero(Some{Mm.Buffer{n, ws, cs}}, U32.to_nat(n))

def Zeros(+m: Mm.Buffers) -> Data:
  Whole(Mm.Buffers.at(m, 0))

def number(+i: U32) -> {i == Gr.U(U32.to_nat(i)) : U32}:
  Equal.trans(U32, i, U32.from_nat(U32.to_nat(i)), Gr.U(U32.to_nat(i)), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, U.back(i)), Nm.u32.from(U32.to_nat(i)))

def below(+i: U32, +n: U32, h: {U32.is_lt(i, n) == True{} : Bool}) -> Gc.Le(1n+U32.to_nat(i), U32.to_nat(n)):
  K.lt.le(U32.to_nat(i), U32.to_nat(n), (%Na.lt.to(i, n) : {_ == True{} : Bool}; h))

# A write
# -------

def word(d: Mm.Buffer, +i: U32, +x: U32, has: {Me.Has(d, i) == True{} : Bool}, h: Whole(Some{d})) -> Whole(Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}):
  match d has h:
    case Mm.Buffer{+n, +ws, +cs} has0 h0:
      Ce.buf.tree.zero.write.buf(Mm.Buffer{n, ws, cs}, i, x, U32.to_nat(i), U32.to_nat(n), U32.to_nat(n), number(i), Na.to.fits(i), K.le.refl(U32.to_nat(n)), below(i, n, K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, n), has0)), h0)

def same(+m: Mm.Buffers, +m2: Mm.Buffers, +e: {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(m, 0) : MB()}, h: Zeros(m)) -> Zeros(m2):
  %Equal.sym(MB(), Mm.Buffers.at(m2, 0), Mm.Buffers.at(m, 0), e) : Whole(_)
  h

def wrote(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, z: Zeros(m), h: W.Changed(m, 0, i, x, m2)) -> Zeros(m2):
  match h:
    case (+d, (+hat, (+has, +em))):
      %em : Zeros(_)
      %Equal.sym(MB(), Mm.Buffers.at(W.Written(m, 0, i, x, d), 0), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) : Whole(_)
      word(d, i, x, has, (%hat : Whole(_); z))

def write.of(t: Bool, +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +q: {U32.is_eq(0, b) == t : Bool}, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, z: Zeros(m)) -> Zeros(m2):
  match t:
    case False{}:
      same(m, m2, Ck.write(m, b, i, x, m2, 0, (%Equal.sym(Bool, U32.is_eq(0, b), False{}, q) : {Bool.not(_) == True{} : Bool}; {==}), h), z)
    case True{}:
      wrote(m, i, x, m2, z, W.changed(m, 0, i, x, m2, (%Equal.sym(U32, 0, b, Q.eq.of(0, b, q)) : {Me.Write(m, _, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}; h)))

def write(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, z: Zeros(m)) -> Zeros(m2):
  write.of(U32.is_eq(0, b), m, b, i, x, m2, {==}, h, z)

# A run
# -----

def Held(s: Me.St) -> Data:
  match s:
    case Me.St{_, +u}:
      Zeros(u)

def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +z: Zeros(m)) -> Held(s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Held(_)
      z
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, x => p => g => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, s, g, z))
    case Sh.Code.put{+b, +a, +e, +d}:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(a, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => g =>
        X.given(U32, Me.St, Held(s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, g, x => p2 => g2 =>
          X.given(Mm.Buffers, Me.St, Held(s), Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, g2, cs => p3 => g3 => code(d, n, k, i, vs, cs, s, g3, write(m, b, v, x, cs, p3, z)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Held(s), Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 =>
          code(d, n, k, i, us, cs, s, g2, To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Held(Me.St{us, cs}), Me.St{us, cs}, p2, f => code(a, n, k, i, vs, m, Me.St{us, cs}, f, z), f => code(b, n, k, i, vs, m, Me.St{us, cs}, f, z)))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => g =>
        C.ran(Held(s), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, g, us => cs => p2 => g2 => code(d, n, k, i, us, cs, s, g2, code(a, n, x, 0, vs, m, Me.St{us, cs}, p2, z))))
    case Sh.Code.case{+a, +d}:
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), Held(s), s, h, f => code(a, n, k, i, vs, m, s, f, z), f => code(d, n, k, U32.inc(i), vs, m, s, f, z))

def loop(j: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Lo.Loop.run(j, t, b, n, vs, m) == Some{s} : Mst()}, +z: Zeros(m)) -> Held(s):
  match j:
    case 0n:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h, x => p => g =>
        To.pick.runs(U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}, Held(s), s, g, f => K.none.some(Me.St, Held(s), s, f), f => (%K.some.inj(Me.St, Me.St{vs, m}, s, f) : Held(_); z)))
    case 1n++p:
      X.given(U32, Me.St, Held(s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h, x => q => g =>
        To.pick.runs(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}, Held(s), s, g, f =>
          C.ran(Held(s), Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, f, ws => ds => p2 => g2 => loop(p, t, b, n, ws, ds, s, g2, code(b, n, 0, 0, vs, m, Me.St{ws, ds}, p2, z))),
          f => (%K.some.inj(Me.St, Me.St{vs, m}, s, f) : Held(_); z)))

# LEMMA
def run(w: Sh.Shader, +j: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, h: {Ss.Shader.run(w, j, n, m) == Some{s} : Mst()}, +z: Zeros(m)) -> Held(s):
  match w:
    case Sh.Shader{+v, +a, +t, +b, +c}:
      +vz = {Ss.Zeros(U32.to_nat(v)) : List<&2, U32>}
      C.ran(Held(s), Me.St.then(Me.Code.run(a, n, 0, 0, vz, m), us => bs => Lo.Loop.run(j, t, b, n, us, bs)), us => bs => Me.Code.run(c, n, 0, 0, us, bs), s, h, us => bs => p => g =>
        code(c, n, 0, 0, us, bs, s, g, C.ran(Held(Me.St{us, bs}), Me.Code.run(a, n, 0, 0, vz, m), xs => ds => Lo.Loop.run(j, t, b, n, xs, ds), Me.St{us, bs}, p, xs => ds => p2 => g2 =>
          loop(j, t, b, n, xs, ds, Me.St{us, bs}, g2, code(a, n, 0, 0, vz, m, Me.St{xs, ds}, p2, z)))))

def first(+cs: List<&2, U32>) -> Zeros(Sv.Spirv.first(cs)):
  Unit{}

def settled.of(b: MB(), h: Whole(b)) -> Whole(Maybe.map(&2, Mm.Buffer, Mm.Buffer, d => Mm.Buffer.settle(d), b)):
  match b h:
    case None{} _:
      Unit{}
    case Some{Mm.Buffer{+n, +ws, +cs}} h0:
      h0

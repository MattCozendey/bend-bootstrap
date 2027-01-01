# What no lane changes
# ====================
#
# Keeps: the buffer 3 (the program) is the same, and the buffers 0, 1 and 2 are as long as before. Free: a code never puts a word in the buffer 3. LEMMA code: then Keeps holds after it, whatever it reads. LAW runs: and after the lanes of a shader, one after the other.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./writes.bend as W

def Keeps(+u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(v, 3) == Mm.Buffers.at(u, 3) : Maybe<&2, Mm.Buffer>}, K.P2({W.Size(v, 0) == W.Size(u, 0) : Maybe<&2, U32>}, K.P2({W.Size(v, 1) == W.Size(u, 1) : Maybe<&2, U32>}, {W.Size(v, 2) == W.Size(u, 2) : Maybe<&2, U32>})))

def keeps.refl(+u: Mm.Buffers) -> Keeps(u, u):
  ({==}, ({==}, ({==}, {==})))

def size.trans(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +x: {W.Size(v, b) == W.Size(u, b) : Maybe<&2, U32>}, +y: {W.Size(w, b) == W.Size(v, b) : Maybe<&2, U32>}) -> {W.Size(w, b) == W.Size(u, b) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(w, b), W.Size(v, b), W.Size(u, b), y, x)

def keeps.trans(+u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, x: Keeps(u, v), y: Keeps(v, w)) -> Keeps(u, w):
  (+a, (+b, (+c, +d))) = x
  (+e, (+f, (+g, +h))) = y
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(u, 3), e, a), (size.trans(u, v, w, 0, b, f), (size.trans(u, v, w, 1, c, g), size.trans(u, v, w, 2, d, h))))

# a code that never puts a word in the buffer 3
def Free(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Free(d)
    case Sh.Code.put{b, _, _, d}:
      Bool.not(U32.is_eq(3, b)) && Free(d)
    case Sh.Code.if{_, a, b, d}:
      Free(a) && (Free(b) && Free(d))
    case Sh.Code.switch{_, cs, d}:
      Free(cs) && Free(d)
    case Sh.Code.case{a, rest}:
      Free(a) && Free(rest)

def Fine(+c: Sh.Code) -> Data:
  {Free(c) == True{} : Bool}

# what it leaves, when it comes to its end
def Ends(+u: Mm.Buffers, x: Maybe<&2, Me.St>) -> Data:
  match x:
    case None{}:
      Unit
    case Some{Me.St{_, +v}}:
      Keeps(u, v)

def ends.word(-u: Mm.Buffers, q: Maybe<&2, U32>, -f: U32 -> Maybe<&2, Me.St>, h: @+x: U32 -> Ends(u, f(x))) -> Ends(u, Maybe.bind(&2, U32, Me.St, q, f)):
  match q:
    case None{}:
      Unit{}
    case Some{+x}:
      h(x)

def ends.then(-u: Mm.Buffers, q: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, k: Ends(u, q), h: @+ws: List<&2, U32> -> @+v: Mm.Buffers -> Keeps(u, v) -> Ends(u, f(ws)(v))) -> Ends(u, Me.St.then(q, f)):
  match q k:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +v}} k0:
      h(ws)(v)(k0)

def ends.pick(b: Bool, +u: Mm.Buffers, -x: Maybe<&2, Me.St>, -y: Maybe<&2, Me.St>, p: Ends(u, x), q: Ends(u, y)) -> Ends(u, Bool.pick(Maybe<&2, Me.St>, b, x, y)):
  match b:
    case True{}:
      p
    case False{}:
      q

def not.is(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b h:
    case True{} e:
      K.ff({True{} == False{} : Bool}, e)
    case False{} _:
      {==}

def put(+bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, +cs: Mm.Buffers, +n: {U32.is_eq(3, b) == False{} : Bool}, +e: {Me.Write(bs, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, h: W.Changed(bs, b, j, x, cs)) -> Keeps(bs, cs):
  match h:
    case (+d, (+a, (_, +g))):
      ((%g : {Mm.Buffers.at(_, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>}; W.with.other(bs, b, Mm.Buffer.with_word(d, j, Me.Word.of(x)), 3, n)), (W.size(bs, b, j, x, cs, 0, e), (W.size(bs, b, j, x, cs, 1, e), W.size(bs, b, j, x, cs, 2, e))))

def ends.put(q: Maybe<&2, Mm.Buffers>, +u: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, -f: Mm.Buffers -> Maybe<&2, Me.St>, +n: {U32.is_eq(3, b) == False{} : Bool}, +e: {Me.Write(bs, b, j, x) == q : Maybe<&2, Mm.Buffers>}, +k: Keeps(u, bs), h: @+cs: Mm.Buffers -> Keeps(u, cs) -> Ends(u, f(cs))) -> Ends(u, Maybe.bind(&2, Mm.Buffers, Me.St, q, f)):
  match q e:
    case None{} _:
      Unit{}
    case Some{+cs} +e0:
      h(cs)(keeps.trans(u, bs, cs, k, put(bs, b, j, x, cs, n, e0, W.changed(bs, b, j, x, cs, e0))))

# LEMMA
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +f: Fine(c), +h: Keeps(u, bs)) -> Ends(u, Me.Code.run(c, n, k, i, vs, bs)):
  match c f:
    case Sh.Code.end{} _:
      h
    case Sh.Code.set{+v, +e, +d} +g:
      ends.word(u, Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), bs), +x => code(d, n, k, i, Me.With(U32, vs, v, 0, x), u, bs, g, h))
    case Sh.Code.put{+b, +at, +e, +d} +g:
      +nb = {not.is(U32.is_eq(3, b), K.and.l(Bool.not(U32.is_eq(3, b)), Free(d), g)) : {U32.is_eq(3, b) == False{} : Bool}}
      +fd = {K.and.r(Bool.not(U32.is_eq(3, b)), Free(d), g) : Fine(d)}
      ends.word(u, Me.Exp.eval(at, n, vs, bs), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))),
        +j => ends.word(u, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)),
          +x => ends.put(Me.Write(bs, b, j, x), u, bs, b, j, x, cs => Me.Code.run(d, n, k, i, vs, cs), nb, {==}, h, +cs => +y => code(d, n, k, i, vs, u, cs, fd, y))))
    case Sh.Code.if{+t, +a, +b, +d} +g:
      +fa = {K.and.l(Free(a), Free(b) && Free(d), g) : Fine(a)}
      +fb = {K.and.l(Free(b), Free(d), K.and.r(Free(a), Free(b) && Free(d), g)) : Fine(b)}
      +fd = {K.and.r(Free(b), Free(d), K.and.r(Free(a), Free(b) && Free(d), g)) : Fine(d)}
      ends.word(u, Me.Exp.eval(t, n, vs, bs), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)),
        +x => ends.then(u, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs)), ws => cs => Me.Code.run(d, n, k, i, ws, cs),
          ends.pick(U32.is_ne(x, 0), u, Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(b, n, k, i, vs, bs), code(a, n, k, i, vs, u, bs, fa, h), code(b, n, k, i, vs, u, bs, fb, h)), +ws => +cs => +y => code(d, n, k, i, ws, u, cs, fd, y)))
    case Sh.Code.switch{+e, +cs, +d} +g:
      ends.word(u, Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds)),
        +x => ends.then(u, Me.Code.run(cs, n, x, 0, vs, bs), ws => ds => Me.Code.run(d, n, k, i, ws, ds), code(cs, n, x, 0, vs, u, bs, K.and.l(Free(cs), Free(d), g), h), +ws => +ds => +y => code(d, n, k, i, ws, u, ds, K.and.r(Free(cs), Free(d), g), y)))
    case Sh.Code.case{+a, +rest} +g:
      ends.pick(U32.is_eq(i, k), u, Me.Code.run(a, n, k, i, vs, bs), Me.Code.run(rest, n, k, U32.inc(i), vs, bs), code(a, n, k, i, vs, u, bs, K.and.l(Free(a), Free(rest), g), h), code(rest, n, k, U32.inc(i), vs, u, bs, K.and.r(Free(a), Free(rest), g), h))

def loop(r: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +bs: Mm.Buffers, +f: Fine(b), +h: Keeps(u, bs)) -> Ends(u, Lo.Loop.run(r, t, b, n, vs, bs)):
  match r:
    case 0n:
      ends.word(u, Me.Exp.eval(t, n, vs, bs), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, bs}}), +x => ends.pick(U32.is_ne(x, 0), u, None{}, Some{Me.St{vs, bs}}, Unit{}, h))
    case 1n+p:
      ends.word(u, Me.Exp.eval(t, n, vs, bs), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, bs}}),
        +x => ends.pick(U32.is_ne(x, 0), u, Me.St.then(Me.Code.run(b, n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, bs}},
          ends.then(u, Me.Code.run(b, n, 0, 0, vs, bs), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), code(b, n, 0, 0, vs, u, bs, f, h), +ws => +ds => +y => loop(p, t, b, n, ws, u, ds, f, y)), h))

def Shader.free(s: Sh.Shader) -> Bool:
  match s:
    case Sh.Shader{_, a, _, b, c}:
      Free(a) && (Free(b) && Free(c))

def run(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +u: Mm.Buffers, +bs: Mm.Buffers, +f: {Shader.free(s) == True{} : Bool}, +h: Keeps(u, bs)) -> Ends(u, T.Run(s, vs, k, n, bs)):
  match s f:
    case Sh.Shader{_, +a, +t, +b, +c} +g:
      +fb = {K.and.l(Free(b), Free(c), K.and.r(Free(a), Free(b) && Free(c), g)) : Fine(b)}
      +fc = {K.and.r(Free(b), Free(c), K.and.r(Free(a), Free(b) && Free(c), g)) : Fine(c)}
      ends.then(u, Me.St.then(Me.Code.run(a, n, 0, 0, vs, bs), ws => cs => Lo.Loop.run(k, t, b, n, ws, cs)), ws => cs => Me.Code.run(c, n, 0, 0, ws, cs),
        ends.then(u, Me.Code.run(a, n, 0, 0, vs, bs), ws => cs => Lo.Loop.run(k, t, b, n, ws, cs), code(a, n, 0, 0, vs, u, bs, K.and.l(Free(a), Free(b) && Free(c), g), h), +ws => +cs => +y => loop(k, t, b, n, ws, u, cs, fb, y)), +ws => +cs => +y => code(c, n, 0, 0, ws, u, cs, fc, y))

def Left(+u: Mm.Buffers, x: Maybe<&2, Mm.Buffers>) -> Data:
  match x:
    case None{}:
      Unit
    case Some{+v}:
      Keeps(u, v)

def left.lane(-u: Mm.Buffers, q: Maybe<&2, Me.St>, -f: Me.St -> Maybe<&2, Mm.Buffers>, k: Ends(u, q), h: @+ws: List<&2, U32> -> @+v: Mm.Buffers -> Keeps(u, v) -> Left(u, f(Me.St{ws, v}))) -> Left(u, Maybe.bind(&2, Me.St, Mm.Buffers, q, f)):
  match q k:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +v}} k0:
      h(ws)(v)(k0)

# LAW
def runs(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +u: Mm.Buffers, +bs: Mm.Buffers, +f: {Shader.free(s) == True{} : Bool}, +h: Keeps(u, bs)) -> Left(u, T.Runs(w, l, s, vs, k, bs)):
  match w:
    case 0n:
      h
    case 1n++p:
      left.lane(u, T.Run(s, vs, k, Gr.U(l), bs), x => T.Runs(p, 1n+l, s, vs, k, T.St.buffers(x)), run(s, vs, k, Gr.U(l), u, bs, f, h), +ws => +v => +y => runs(p, 1n+l, s, vs, k, u, v, f, y))

def runs.to(+w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +f: {Shader.free(s) == True{} : Bool}, +e: {T.Runs(w, l, s, vs, k, bs) == Some{v} : Maybe<&2, Mm.Buffers>}) -> Keeps(bs, v):
  (%e : Left(bs, _); runs(w, l, s, vs, k, bs, bs, f, keeps.refl(bs)))

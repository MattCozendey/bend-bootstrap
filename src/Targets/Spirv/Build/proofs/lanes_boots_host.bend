# An answer of the host keeps the state before the first call
# ===========================================================
#
# Host.law of lanes_boots.bend. The host does on control what the Road says that it does on the view of the first lane. So the Road goes on from there, and nothing else changes (lanes_boots_act.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Bt
import ../../Model/proofs/pages.bend as Pg
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/state_key.bend as Sk
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_view.bend as Sw
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A

# One act
# -------

def never(-G: Type, h: Empty) -> G:
  Empty.absurd(G, h)

# a word of the first lane from the fifth one on
def word(+a: A.Act, +v: Mm.Buffers, +i: U32, +x: U32, fine: A.Act.fine(a, v), l: {U32.is_lt(i, 5) == False{} : Bool}, h: S.Control.is(v, i, x)) -> S.Control.is(A.Act.do(a, v), i, x):
  Equal.trans(Maybe<&2, U32>, Me.Read(A.Act.do(a, v), 0, i), Me.Read(v, 0, i), Some{x}, A.same(a, v, i, fine, l), h)

def saved(+a: A.Act, z: S.Cpu, +v: Mm.Buffers, +fine: A.Act.fine(a, v), h: S.Cpu.saved(z, v)) -> S.Cpu.saved(z, A.Act.do(a, v)):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      (word(a, v, 6, pc, fine, {==}, h1), (word(a, v, 7, fp, fine, {==}, h2), (word(a, v, 8, alt, fine, {==}, h3), (word(a, v, 9, sp, fine, {==}, h4), word(a, v, 10, acc, fine, {==}, h5)))))

def quiet(+a: A.Act, +two: Nat, +e: U32, +v: Mm.Buffers, +fine: A.Act.fine(a, v), +f: A.Fits(two), h: B.Root.quiet(two, e, v)) -> B.Root.quiet(two, e, A.Act.do(a, v)):
  ((h1, (h2, (h3, (h5, h6)))), (((h7, he), ((+m0, (h8, cm)), (h9, l))), ((+c, (h10, m)), (h11, (h12, (h13, (h80, (h84, (+ln, (h57, l6)))))))))) = h
  ((A.root(a, v, two, 17, 0, fine, f, {==}, h1), (A.root(a, v, two, 20, 0, fine, f, {==}, h2), (A.root(a, v, two, 21, 0, fine, f, {==}, h3), (A.root(a, v, two, 44, 0, fine, f, {==}, h5), A.root(a, v, two, 45, 0, fine, f, {==}, h6))))),
    (((A.root(a, v, two, G.At.park(), 0, fine, f, {==}, h7), A.root(a, v, two, G.At.echo(), 0, fine, f, {==}, he)), ((m0, (A.root(a, v, two, G.At.mode(), m0, fine, f, {==}, h8), cm)), (A.root(a, v, two, G.At.epoch(), e, fine, f, {==}, h9), l))),
      ((c, (A.root(a, v, two, G.At.class(), c, fine, f, {==}, h10), m)), (A.root(a, v, two, G.At.ground(), 0, fine, f, {==}, h11), (A.root(a, v, two, G.At.hole(), 0, fine, f, {==}, h12), (A.root(a, v, two, G.At.last(), 0, fine, f, {==}, h13), (A.root(a, v, two, G.At.used(), 0, fine, f, {==}, h80), (A.root(a, v, two, G.At.away.now(), 0, fine, f, {==}, h84), (ln, (A.root(a, v, two, G.At.less(), ln, fine, f, {==}, h57), l6))))))))))

# What Boots says but for the Road and the memory: v is the view of the first lane, and cs all buffers
def Side(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(S.View.of(cs, 0n, N.Prog.two(g), v), Gc.And(S.Cpu.saved(z, v), Gc.And(B.Root.quiet(N.Prog.two(g), e, v), A.Rest(g, r, e, w, cs))))

def side.fits(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, h: Side(g, r, e, w, z, v, cs)) -> A.Fits(N.Prog.two(g)):
  (_, (_, (_, (((f, _), _), _)))) = h
  f

# whether it is an act at all: a word of the first five, or another buffer than control
def Is(a: A.Act) -> Data:
  match a:
    case A.Act.word{i, _}:
      S.Yes(U32.is_lt(i, 5))
    case A.Act.buffer{b, _}:
      {U32.is_eq(0, b) == False{} : Bool}

def fine.root(a: A.Act, +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, f: A.Fits(two), h: S.View.of(cs, 0n, two, v), x: Is(a)) -> A.Act.fine(a, cs):
  match a x:
    case A.Act.word{+i, _} +l:
      (l, A.in.root(v, cs, two, i, l, f, h))
    case A.Act.buffer{_, _} o:
      o

def fine.view(a: A.Act, +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, f: A.Fits(two), h: S.View.of(cs, 0n, two, v), x: Is(a)) -> A.Act.fine(a, v):
  match a x:
    case A.Act.word{+i, _} +l:
      (l, A.in.view(v, cs, two, i, l, f, h))
    case A.Act.buffer{_, _} o:
      o

def side.of(+a: A.Act, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +f: A.Fits(N.Prog.two(g)), +fv: A.Act.fine(a, v), +fc: A.Act.fine(a, cs), h: Side(g, r, e, w, z, v, cs)) -> Side(g, r, e, w, z, A.Act.do(a, v), A.Act.do(a, cs)):
  (x, (y, (q, t))) = h
  (A.first(a, cs, v, N.Prog.two(g), fc, fv, x), (saved(a, z, v, fv, y), (quiet(a, N.Prog.two(g), e, v, fv, f, q), A.rest(a, g, r, e, w, cs, fc, t))))

def side.view(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, h: Side(g, r, e, w, z, v, cs)) -> S.View.of(cs, 0n, N.Prog.two(g), v):
  (x, _) = h
  x

# LEMMA: an act on both
def side(+a: A.Act, +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +i: Is(a), +h: Side(g, r, e, w, z, v, cs)) -> Side(g, r, e, w, z, A.Act.do(a, v), A.Act.do(a, cs)):
  +f = side.fits(g, r, e, w, z, v, cs, h)
  +x = side.view(g, r, e, w, z, v, cs, h)
  side.of(a, g, r, e, w, z, v, cs, f, fine.view(a, v, cs, N.Prog.two(g), f, x, i), fine.root(a, v, cs, N.Prog.two(g), f, x, i), h)

# Some acts, one after the other
# ------------------------------

def Acts() -> Data:
  List<&2, A.Act>

def Acts.do(as: Acts(), +v: Mm.Buffers) -> Mm.Buffers:
  match as:
    case Nil{}:
      v
    case Con{a, rest}:
      Acts.do(rest, A.Act.do(a, v))

def All(as: Acts()) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{+a, rest}:
      Gc.And(Is(a), All(rest))

# LEMMA
def sides(as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, i: All(as), h: Side(g, r, e, w, z, v, cs)) -> Side(g, r, e, w, z, Acts.do(as, v), Acts.do(as, cs)):
  match as i:
    case Nil{} _:
      h
    case Con{+a, +rest} Tuple{x, y}:
      sides(rest, g, r, e, w, z, A.Act.do(a, v), A.Act.do(a, cs), y, side(a, g, r, e, w, z, v, cs, x, h))

# LEMMA: the acts leave the size of control
def acts.size(+as: Acts(), +as2: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: All(as), +x2: All(as2), +h: Side(g, r, e, w, z, v, cs)) -> B.Same.size(Acts.do(as, v), Acts.do(as2, v), 0):
  B.size.views(N.Prog.two(g), Acts.do(as, cs), Acts.do(as2, cs), Acts.do(as, v), Acts.do(as2, v), side.view(g, r, e, w, z, Acts.do(as, v), Acts.do(as, cs), sides(as, g, r, e, w, z, v, cs, x, h)), side.view(g, r, e, w, z, Acts.do(as2, v), Acts.do(as2, cs), sides(as2, g, r, e, w, z, v, cs, x2, h)))

# a word of control from the fifth one on, with the acts on any view of the first lane
def words(as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, i: All(as), +h: Side(g, r, e, w, z, v, cs), +l: {U32.is_lt(j, 5) == False{} : Bool}, c: S.Control.is(v, j, x)) -> S.Control.is(Acts.do(as, v), j, x):
  match as i:
    case Nil{} _:
      c
    case Con{+a, +rest} Tuple{+x1, y}:
      words(rest, g, r, e, w, z, A.Act.do(a, v), A.Act.do(a, cs), j, x, y, side(a, g, r, e, w, z, v, cs, x1, h), l,
        word(a, v, j, x, fine.view(a, v, cs, N.Prog.two(g), side.fits(g, r, e, w, z, v, cs, h), side.view(g, r, e, w, z, v, cs, h), x1), l, c))

# the same for a word behind the machine
def links(+as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, i: All(as), +h: Side(g, r, e, w, z, v, cs), +l: A.Near.link(j), c: S.Link.is(v, N.Prog.two(g), j, x)) -> S.Link.is(Acts.do(as, v), N.Prog.two(g), j, x):
  words(as, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(N.Prog.two(g))), j), x, i, h, A.link.far(j, N.Prog.two(g), side.fits(g, r, e, w, z, v, cs, h), l), c)

# What the host writes
# --------------------

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def word.size(b: Mm.Buffer, +i: U32, +x: Word(32n)) -> {Mm.Buffer.size(Mm.Buffer.with_word(b, i, x)) == Mm.Buffer.size(b) : U32}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def write.size(xs: List<&2, Word(8n)>, +at: U32, +b: Mm.Buffer) -> {Mm.Buffer.size(Sv.Spirv.write(xs, at, b)) == Mm.Buffer.size(b) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, Nil{}}:
      word.size(b, at, Sd.Word.pad(8n, 24n, x))
    case Con{+x, Con{+y, Nil{}}}:
      word.size(b, at, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, x, y)))
    case Con{+x, Con{+y, Con{+z, Nil{}}}}:
      word.size(b, at, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, x, Sd.Word.cat(8n, 8n, y, z))))
    case Con{+x, Con{+y, Con{+z, Con{+t, rest}}}}:
      +d = Mm.Buffer.with_word(b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t))))
      Equal.trans(U32, Mm.Buffer.size(Sv.Spirv.write(rest, U32.inc(at), d)), Mm.Buffer.size(d), Mm.Buffer.size(b), write.size(rest, U32.inc(at), d), word.size(b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t)))))

def control.stay(m: MB(), +bs: Mm.Buffers, +n: U32, +x: U32, +c: U32, h: {U32.is_eq(c, 0) == False{} : Bool}) ->
  {Mm.Buffers.at(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(bs, 0, Sv.Spirv.with_word(b, n, x)), m), bs), c) == Mm.Buffers.at(bs, c) : MB()}:
  match m:
    case None{}:
      {==}
    case Some{+b}:
      W.with.other(bs, 0, Sv.Spirv.with_word(b, n, x), c, h)

# control is no other buffer
def other(+bs: Mm.Buffers, +n: U32, +x: U32, +c: U32, h: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Sv.Spirv.with_control(bs, n, x), c) == Mm.Buffers.at(bs, c) : MB()}:
  control.stay(Mm.Buffers.at(bs, 0), bs, n, x, c, h)

# the answer is the same acts on the view and on control, and the memory is as long as it was
def Twin(+w: Mm.Buffers, +m: MS(), +v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Sigma<&2, &2, Acts(), as => Gc.And(All(as), Gc.And({w == Acts.do(as, v) : Mm.Buffers}, Gc.And({m == Some{Acts.do(as, cs)} : MS()}, {W.Size(w, 1) == W.Size(v, 1) : Maybe<&2, U32>})))>

def put.has(b: Bool, +v1: Mm.Buffers, +c1: Mm.Buffers, +v: Mm.Buffers, +cs: Mm.Buffers, +k: U32, +d: Mm.Buffer, +w: Mm.Buffers, +ev: {A.Act.do(A.Act.word{4, k}, v) == v1 : Mm.Buffers}, +ec: {A.Act.do(A.Act.word{4, k}, cs) == c1 : Mm.Buffers}, +z: {W.Size(Mm.Buffers.with(v1, 1, d), 1) == W.Size(v, 1) : Maybe<&2, U32>},
  h: {Bool.pick(MS(), b, Some{Mm.Buffers.with(v1, 1, d)}, None{}) == Some{w} : MS()}) -> Twin(w, Bool.pick(MS(), b, Some{Mm.Buffers.with(c1, 1, d)}, None{}), v, cs):
  match b h:
    case True{} e:
      %K.some.inj(Mm.Buffers, Mm.Buffers.with(v1, 1, d), w, e) : Twin(_, Some{Mm.Buffers.with(c1, 1, d)}, v, cs)
      ([A.Act.word{4, k}, A.Act.buffer{1, d}], (({==}, ({==}, Unit{})), ((%ev : {Mm.Buffers.with(_, 1, d) == Mm.Buffers.with(A.Act.do(A.Act.word{4, k}, v), 1, d) : Mm.Buffers}; {==}),
        ((%ec : {Some{Mm.Buffers.with(_, 1, d)} == Some{Mm.Buffers.with(A.Act.do(A.Act.word{4, k}, cs), 1, d)} : MS()}; {==}), z))))
    case False{} e:
      K.none.some(Mm.Buffers, Twin(w, None{}, v, cs), w, e)

def Input(+c1: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, m: MB()) -> MS():
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, m, +b => Bool.pick(MS(), Sv.Spirv.has(b, a, k), Some{Mm.Buffers.with(c1, 1, Sv.Spirv.write(xs, Ln.U32.div4(a), b))}, None{}))

def put.of(m: MB(), +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +w: Mm.Buffers, +em: {Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, v), 1) == m : MB()}, h: {Input(A.Act.do(A.Act.word{4, k}, v), a, k, xs, m) == Some{w} : MS()}) -> Twin(w, Input(A.Act.do(A.Act.word{4, k}, cs), a, k, xs, m), v, cs):
  match m em h:
    case None{} _ e:
      K.none.some(Mm.Buffers, Twin(w, None{}, v, cs), w, e)
    case Some{+b} +eb e:
      +d = Sv.Spirv.write(xs, Ln.U32.div4(a), b)
      +v1 = A.Act.do(A.Act.word{4, k}, v)
      put.has(Sv.Spirv.has(b, a, k), A.Act.do(A.Act.word{4, k}, v), A.Act.do(A.Act.word{4, k}, cs), v, cs, k, d, w, {==}, {==},
        Equal.trans(Maybe<&2, U32>, W.Size(Mm.Buffers.with(v1, 1, d), 1), Some{Mm.Buffer.size(d)}, W.Size(v, 1), Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(Mm.Buffers.with(v1, 1, d), 1), Some{d}, W.with.same(v1, 1, d)),
          Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(d)}, Some{Mm.Buffer.size(b)}, W.Size(v, 1), Equal.cong(U32, Maybe<&2, U32>, n => Some{n}, Mm.Buffer.size(d), Mm.Buffer.size(b), write.size(xs, Ln.U32.div4(a), b)),
            Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Some{b}, Mm.Buffers.at(v, 1), Equal.trans(MB(), Some{b}, Mm.Buffers.at(v1, 1), Mm.Buffers.at(v, 1), Equal.sym(MB(), Mm.Buffers.at(v1, 1), Some{b}, eb), other(v, 4, k, 1, {==}))))), e)

def put.if(b: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +k: U32, +xs: List<&2, Word(8n)>, +w: Mm.Buffers, +s: {Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, v), 1) == Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, cs), 1) : MB()},
  h: {Bool.pick(MS(), b, Some{A.Act.do(A.Act.word{4, k}, v)}, Input(A.Act.do(A.Act.word{4, k}, v), a, k, xs, Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, v), 1))) == Some{w} : MS()}) ->
  Twin(w, Bool.pick(MS(), b, Some{A.Act.do(A.Act.word{4, k}, cs)}, Input(A.Act.do(A.Act.word{4, k}, cs), a, k, xs, Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, cs), 1))), v, cs):
  match b h:
    case True{} e:
      %K.some.inj(Mm.Buffers, A.Act.do(A.Act.word{4, k}, v), w, e) : Twin(_, Some{A.Act.do(A.Act.word{4, k}, cs)}, v, cs)
      ([A.Act.word{4, k}], (({==}, Unit{}), ({==}, ({==}, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, v), 1), Mm.Buffers.at(v, 1), other(v, 4, k, 1, {==}))))))
    case False{} e:
      %s : Twin(w, Input(A.Act.do(A.Act.word{4, k}, cs), a, k, xs, _), v, cs)
      put.of(Mm.Buffers.at(A.Act.do(A.Act.word{4, k}, v), 1), v, cs, a, k, xs, w, {==}, e)

def memory.same(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: S.View.of(cs, 0n, two, v)) -> {Mm.Buffers.at(v, 1) == Mm.Buffers.at(cs, 1) : MB()}:
  (_, (_, (x, _))) = h
  x

def both.other(+v: Mm.Buffers, +cs: Mm.Buffers, +n: U32, +x: U32, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}, h: {Mm.Buffers.at(v, c) == Mm.Buffers.at(cs, c) : MB()}) -> {Mm.Buffers.at(Sv.Spirv.with_control(v, n, x), c) == Mm.Buffers.at(Sv.Spirv.with_control(cs, n, x), c) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Sv.Spirv.with_control(v, n, x), c), Mm.Buffers.at(v, c), Mm.Buffers.at(Sv.Spirv.with_control(cs, n, x), c), other(v, n, x, c, o),
    Equal.trans(MB(), Mm.Buffers.at(v, c), Mm.Buffers.at(cs, c), Mm.Buffers.at(Sv.Spirv.with_control(cs, n, x), c), h, Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(cs, n, x), c), Mm.Buffers.at(cs, c), other(cs, n, x, c, o))))

# LEMMA: the input on control is that on the view
def put(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +a: U32, +n: U32, +xs: List<&2, Word(8n)>, +w: Mm.Buffers, x: S.View.of(cs, 0n, two, v), h: {Sv.Spirv.put(v, a, n, xs) == Some{w} : MS()}) -> Twin(w, Sv.Spirv.put(cs, a, n, xs), v, cs):
  +k = U32.from_nat(List.length(&2, Word(8n), xs))
  put.if(U32.is_lt(n, k), v, cs, a, k, xs, w, both.other(v, cs, 4, k, 1, {==}, memory.same(v, cs, two, x)), h)

# More pages
# ----------

def Page(b: Mm.Buffer, +p: U32) -> Mm.Buffer:
  match b:
    case Mm.Buffer{_, ws, cs}:
      Mm.Buffer{U32.mul(p, 16384), ws, cs}

def Grown(+x: Maybe<&2, Nat>, +n: U32, +most: U32, +b: Mm.Buffer) -> U32:
  Sv.Spirv.grown(x, Sv.Spirv.pages(b), n, most)

def pages.acts(b: Mm.Buffer, +v: Mm.Buffers, +a: U32, +p: U32) -> {Sv.Spirv.with_pages(v, a, b, p) == Acts.do([A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}], v) : Mm.Buffers}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def Grow(+bs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, m: MB()) -> MS():
  Maybe.map(&2, Mm.Buffer, Mm.Buffers, +b => Sv.Spirv.with_pages(bs, a, b, Grown(x, n, most, b)), m)

# with the buffer that it was, too
def Wider(+w: Mm.Buffers, +m: MS(), +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32) -> Data:
  Sigma<&2, &2, Mm.Buffer, b => Gc.And({Mm.Buffers.at(v, a) == Some{b} : MB()}, Gc.And({w == Acts.do([A.Act.buffer{a, Page(b, Grown(x, n, most, b))}, A.Act.word{4, Grown(x, n, most, b)}], v) : Mm.Buffers},
    {m == Some{Acts.do([A.Act.buffer{a, Page(b, Grown(x, n, most, b))}, A.Act.word{4, Grown(x, n, most, b)}], cs)} : MS()}))>

def grow.of(m: MB(), +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +em: {Mm.Buffers.at(v, a) == m : MB()}, h: {Grow(v, a, n, x, most, m) == Some{w} : MS()}) -> Wider(w, Grow(cs, a, n, x, most, m), v, cs, a, n, x, most):
  match m em h:
    case None{} _ e:
      K.none.some(Mm.Buffers, Wider(w, None{}, v, cs, a, n, x, most), w, e)
    case Some{+b} +eb e:
      +p = Grown(x, n, most, b)
      (b, (eb, (Equal.trans(Mm.Buffers, w, Sv.Spirv.with_pages(v, a, b, p), Acts.do([A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}], v), Equal.sym(Mm.Buffers, Sv.Spirv.with_pages(v, a, b, p), w, K.some.inj(Mm.Buffers, Sv.Spirv.with_pages(v, a, b, p), w, e)), pages.acts(b, v, a, p)),
        Equal.cong(Mm.Buffers, MS(), y => Some{y}, Sv.Spirv.with_pages(cs, a, b, p), Acts.do([A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}], cs), pages.acts(b, cs, a, p)))))

def grow.if(t: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +s: {Mm.Buffers.at(v, a) == Mm.Buffers.at(cs, a) : MB()}, h: {Bool.pick(MS(), t, Grow(v, a, n, x, most, Mm.Buffers.at(v, a)), None{}) == Some{w} : MS()}) ->
  Wider(w, Bool.pick(MS(), t, Grow(cs, a, n, x, most, Mm.Buffers.at(cs, a)), None{}), v, cs, a, n, x, most):
  match t h:
    case True{} e:
      %s : Wider(w, Grow(cs, a, n, x, most, _), v, cs, a, n, x, most)
      grow.of(Mm.Buffers.at(v, a), v, cs, a, n, x, most, w, {==}, e)
    case False{} e:
      K.none.some(Mm.Buffers, Wider(w, None{}, v, cs, a, n, x, most), w, e)

# LEMMA: more pages on control are those on the view
def grow(+v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +w: Mm.Buffers, +s: {Mm.Buffers.at(v, a) == Mm.Buffers.at(cs, a) : MB()}, h: {Sv.Spirv.grow(v, a, n, x, most) == Some{w} : MS()}) -> Wider(w, Sv.Spirv.grow(cs, a, n, x, most), v, cs, a, n, x, most):
  grow.if(U32.is_lt(a, 3), v, cs, a, n, x, most, w, s, h)

# The status is 0 again
# ---------------------

def Zero() -> A.Act:
  A.Act.word{0, 0}

def zero.read(+v: Mm.Buffers, i: W.In(v, 0, 0)) -> S.Control.is(B.Served(v), 0, 0):
  W.there(v, 0, 0, 0, B.Served(v), Wh.puts(v, 0, 0, i))

def zero.memory(+v: Mm.Buffers, h: B.Memory(v)) -> B.Memory(B.Served(v)):
  (+n, (s, p)) = h
  (n, (Equal.trans(Maybe<&2, U32>, W.Size(B.Served(v), 1), W.Size(v, 1), Some{n}, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(B.Served(v), 1), Mm.Buffers.at(v, 1), other(v, 0, 0, 1, {==})), s), p))

# the word i of the buffer b, which is not control
def far(+v: Mm.Buffers, +b: U32, +i: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}) -> {Me.Read(B.Served(v), b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(B.Served(v), b), Mm.Buffers.at(v, b), other(v, 0, 0, b, o))

# the arrays that are the same have their first word still
def arrays.there(+v: Mm.Buffers, +u: Mm.Buffers, +e: {Mm.Buffers.at(u, 2) == Mm.Buffers.at(v, 2) : MB()}, h: Hp.Ex(U32, x => {Me.Read(v, 2, 0) == Some{x} : Maybe<&2, U32>})) -> Hp.Ex(U32, x => {Me.Read(u, 2, 0) == Some{x} : Maybe<&2, U32>}):
  (+x, r) = h
  (x, Equal.trans(Maybe<&2, U32>, Me.Read(u, 2, 0), Me.Read(v, 2, 0), Some{x}, Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 0)), Mm.Buffers.at(u, 2), Mm.Buffers.at(v, 2), e), r))

def arrays.view(+v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: S.View.of(cs, 0n, two, v)) -> {Mm.Buffers.at(v, 2) == Mm.Buffers.at(cs, 2) : MB()}:
  (_, (_, (_, (x, _)))) = h
  x

def zero.count(+v: Mm.Buffers, +fine: A.Act.fine(Zero(), v), h: B.Count.zero(v)) -> B.Count.zero(B.Served(v)):
  match h:
    case Inl{z}:
      Inl{word(Zero(), v, G.Reg.start(), 0, fine, {==}, z)}
    case Inr{Tuple{z, Tuple{m, y}}}:
      Inr{(word(Zero(), v, G.Reg.base(), G.Start.bytes(), fine, {==}, z), (Equal.trans(Maybe<&2, U32>, Me.Read(B.Served(v), 1, 128), Me.Read(v, 1, 128), Some{0}, far(v, 1, 128, {==}), m), arrays.there(v, B.Served(v), other(v, 0, 0, 2, {==}), y)))}

# the first lane is the view v of the buffers cs
def view.in(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs), +i: U32, l: S.Yes(U32.is_lt(i, 5))) -> W.In(v, 0, i):
  A.in.view(v, cs, N.Prog.two(g), i, l, side.fits(g, r, e, w, z, v, cs, h), side.view(g, r, e, w, z, v, cs, h))

# The Road goes on
# ----------------

def both(n: Nat, +v: Mm.Buffers, +b: U32, +i: Nat) -> S.Words.both(n, v, b, i, v, b, i):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, both(p, v, b, i))

def near.kept(keep: Bool, +v: Mm.Buffers, h: B.Kept(keep, v)) -> Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, v, 0, 3n), Gc.And(S.Control.is(v, 5, 0), B.Same.size(v, v, 1)))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{z}:
      Inr{(both(2n, v, 0, 3n), (z, {==}))}

def near.refl(+keep: Bool, +two: Nat, +v: Mm.Buffers, sh: B.Short.is(two, v, False{}), h: B.Kept(keep, v)) -> B.Near(keep, two, v, v):
  (({==}, {==}), (near.kept(keep, v, h), ((both(18n, v, 0, 16n), (both(3n, v, 0, 35n), both(Nat.sub(Sl.Slice.links(two), 39n), v, 0, 39n))),
    ((Inr{({==}, Inl{({==}, Inl{sh})})}, Inl{{==}}), ((both(4n, v, 0, Nat.add(Sl.Slice.links(two), 96n)), {==}), (Inl{{==}}, ({==}, {==})))))))

def Later(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => v => B.Road(k, dr, g, fx, s, keep, o, xs, z, v)

# the state on the buffers of a dispatch
def Body(+said: Bool, +k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers) -> Type:
  B.Root(said, k, dr, g, fx, s, e, o, xs, cs) & A.Rest(g, r, e, w, cs)

# as B.Host.does, before the host writes how many turns the next dispatch has
def Host.on(m: MS(), +o: B.Says, +xs: Md.Bytes()) -> B.Served.to:
  match m:
    case Some{+w}:
      B.Served.on{o, xs, B.Served(w)}
    case None{}:
      B.Served.bad{}

def Host.input(+bs: Mm.Buffers, +a: U32, +n: U32, xs: Md.Bytes()) -> B.Served.to:
  match xs:
    case Nil{}:
      B.Served.end{}
    case Con{+x, +rest}:
      Bool.pick(B.Served.to, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), Host.on(Sv.Spirv.put(bs, a, n, x), B.Wants(x, n), B.Inputs(x, n, rest)), B.Served.end{})

def Host.does(q: Nat, +bs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32) -> B.Served.to:
  match q:
    case 0n:
      B.Served.on{o, xs, B.Served(bs)}
    case 1n:
      Host.input(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), xs)
    case 3n:
      B.Served.on{B.Says.wants{}, xs, B.Served(bs)}
    case 4n:
      Host.on(Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most), o, xs)
    case 2n:
      B.Served.end{}
    case 5n:
      B.Served.end{}
    case 6n:
      B.Served.end{}
    case _:
      B.Served.bad{}

def Answer(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, h: B.Served.to) -> Type:
  match h:
    case B.Served.on{+o, +xs, +cs}:
      Sigma<Nat, j => Gc.Le(j, k) & Body(True{}, j, o, dr, g, fx, s, r, e, w, xs, cs)>
    case B.Served.end{}:
      Unit
    case B.Served.bad{}:
      Empty

# after the acts and the status 0
def Told(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(B.Asks.said(two, v), Gc.Alt(B.Short.is(two, v, False{}), B.Pages.said(v, 1)))

def ready.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, st: S.Control.is(v, 0, 0), told: Told(N.Prog.two(g), v), kept: B.Kept(keep, v), m: B.Memory(v), c: B.Count.zero(v),
  h: Side(g, r, e, w, z, v, cs), road: B.Road(k, dr, g, fx, s, keep, o, xs, z, v)) -> Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, cs):
  (told1, told2) = told
  (x, (y, (q, t))) = h
  ((v, (z, ((x, (y, (q, (m, c)))), ((st, (told1, told2)), (keep, (kept, road)))))), t)

def zero.side(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs)) -> Side(g, r, e, w, z, B.Served(v), B.Served(cs)):
  side(Zero(), g, r, e, w, z, v, cs, {==}, h)

def zero.fine(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs)) -> A.Act.fine(Zero(), v):
  ({==}, view.in(g, r, e, w, z, v, cs, h, 0, {==}))

def zero.kept(+keep: Bool, +v: Mm.Buffers, fine: A.Act.fine(Zero(), v), h: B.Kept(keep, v)) -> B.Kept(keep, B.Served(v)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{z}:
      Inr{word(Zero(), v, 5, 0, fine, {==}, z)}

# LEMMA: the answer v of the host on the view, before the status is 0
def ready(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, told: Told(N.Prog.two(g), B.Served(v)), kept: B.Kept(keep, v), m: B.Memory(v), c: B.Count.zero(v),
  +h: Side(g, r, e, w, z, v, cs), road: B.Road(k, dr, g, fx, s, keep, o, xs, z, B.Served(v))) -> Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, B.Served(cs)):
  +fine = {zero.fine(g, r, e, w, z, v, cs, h) : A.Act.fine(Zero(), v)}
  ready.of(k, o, dr, g, fx, s, r, e, w, xs, z, B.Served(v), B.Served(cs), keep, zero.read(v, K.p2.snd(S.Yes(U32.is_lt(0, 5)), W.In(v, 0, 0), fine)), told, zero.kept(keep, v, fine, kept), zero.memory(v, m), zero.count(v, fine, c),
    zero.side(g, r, e, w, z, v, cs, h), road)

# The words of the question
# -------------------------

def word.is(b: Bool, +y: U32, +x: U32, h: {Bool.pick(Maybe<&2, U32>, b, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}) -> {y == x : U32}:
  match b h:
    case True{} e:
      K.some.inj(U32, y, x, e)
    case False{} e:
      K.none.some(U32, {y == x : U32}, x, e)

def control.of(m: MB(), +i: U32, +x: U32, h: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)) == Some{x} : Maybe<&2, U32>}) -> {Maybe.default(&2, U32, Maybe.map(&2, Mm.Buffer, U32, b => U32{Mm.Buffer.word(b, i)}, m), 0) == x : U32}:
  match m h:
    case None{} e:
      K.none.some(U32, {0 == x : U32}, x, e)
    case Some{+b} e:
      word.is(Me.Has(b, i), U32{Mm.Buffer.word(b, i)}, x, e)

def control(+cs: Mm.Buffers, +i: U32, +x: U32, h: S.Control.is(cs, i, x)) -> {Sv.Spirv.control(cs, i) == x : U32}:
  control.of(Mm.Buffers.at(cs, 0), i, x, h)

# the word i of the view, as the host reads it
def asked(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs), +i: U32, +x: U32, c: S.Control.is(v, i, x)) -> {Sv.Spirv.control(cs, i) == x : U32}:
  control(cs, i, x, A.view.read(v, cs, N.Prog.two(g), i, x, side.fits(g, r, e, w, z, v, cs, h), side.view(g, r, e, w, z, v, cs, h), c))

# The input
# ---------

# the program does not ask for pages, and neither does the first lane
def Calm(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, two, G.At.asks(), 0), B.Short.is(two, v, False{}))

def calm.told(+two: Nat, +v: Mm.Buffers, h: Calm(two, v)) -> Told(two, v):
  (a, b) = h
  ((0, (a, Inl{{==}})), Inl{b})

def calm.acts(+as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +i: All(as), +h: Side(g, r, e, w, z, v, cs), c: Calm(N.Prog.two(g), v)) -> Calm(N.Prog.two(g), Acts.do(as, v)):
  (a, (+y, (b, n))) = c
  (links(as, g, r, e, w, z, v, cs, G.At.asks(), 0, i, h, {==}, a), (y, (links(as, g, r, e, w, z, v, cs, G.At.short(), y, i, h, {==}, b), n)))

def Fed(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +m: MS()) -> Type:
  Answer(k, dr, g, fx, s, r, e, w, Host.on(m, o, xs))

def memory.size(+w: Mm.Buffers, +v: Mm.Buffers, e: {W.Size(w, 1) == W.Size(v, 1) : Maybe<&2, U32>}, h: B.Memory(v)) -> B.Memory(w):
  (+n, (s, p)) = h
  (n, (Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(v, 1), Some{n}, e, s), p))

def fed.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +as: Acts(), +i: All(as), +h: Side(g, r, e, w, z, v, cs), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), m: B.Memory(Acts.do(as, v)),
  c: B.Count.zero(Acts.do(as, v)), road: B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(Acts.do(as, v)))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Some{Acts.do(as, cs)}):
  +side2 = {sides(as, g, r, e, w, z, v, cs, i, h) : Side(g, r, e, w, z, Acts.do(as, v), Acts.do(as, cs))}
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), ready(k, o, dr, g, fx, s, r, e, w, xs, z, Acts.do(as, v), Acts.do(as, cs), True{},
    calm.told(N.Prog.two(g), B.Served(Acts.do(as, v)), calm.acts([Zero()], g, r, e, w, z, Acts.do(as, v), Acts.do(as, cs), ({==}, Unit{}), side2, calm.acts(as, g, r, e, w, z, v, cs, i, h, calm))),
    Inr{words(as, g, r, e, w, z, v, cs, 5, 0, i, h, {==}, five)}, m, c, side2, road)))

# what stands before each answer
def Base(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Side(g, r, e, w, z, v, cs), Gc.And(B.Memory(v), B.Count.zero(v)))

def fed(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +m: MS(), h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: Twin(u, m, v, cs), c: B.Count.zero(u), road: B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, m):
  (+as, (i, (+ew, (+em, es)))) = t
  %Equal.sym(MS(), m, Some{Acts.do(as, cs)}, em) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, _)
  fed.of(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, as, i, h, calm, five, (%ew : B.Memory(_); memory.size(u, v, es, mem)), (%ew : B.Count.zero(_); c), (%ew : B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(_)); road))

def input.asked(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(B.Asked(v, a, n), Gc.And({Sv.Spirv.put(v, a, n, x) == Some{u} : MS()}, B.Count.zero(u))) & B.Road(k, dr, g, fx, s, True{}, B.Wants(x, n), B.Inputs(x, n, rest), z, B.Served(u))>>>) ->
  Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest), Sv.Spirv.put(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x)):
  (+a, (+n, (+u, (((h3, h4), (ep, c)), road)))) = t
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), a, asked(g, r, e, w, z, v, cs, h, 3, a, h3)) : Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest), Sv.Spirv.put(cs, _, Sv.Spirv.control(cs, 4), x))
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : Fed(1n+k, dr, g, fx, s, r, e, w, B.Wants(x, _), B.Inputs(x, _, rest), Sv.Spirv.put(cs, a, _, x))
  fed(k, B.Wants(x, n), dr, g, fx, s, r, e, w, B.Inputs(x, n, rest), z, v, cs, u, Sv.Spirv.put(cs, a, n, x), h, mem, calm, five, put(v, cs, N.Prog.two(g), a, n, x, u, side.view(g, r, e, w, z, v, cs, h), ep), c, road)

def input.fits(b: Bool, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +eb: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == b : Bool}, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  f: B.Road.input(Later(k, dr, g, fx, s), Con{x, rest}, z, v)) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, Bool.pick(B.Served.to, b, Host.on(Sv.Spirv.put(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x), B.Wants(x, Sv.Spirv.control(cs, 4)), B.Inputs(x, Sv.Spirv.control(cs, 4), rest)), B.Served.end{})):
  match b:
    case True{}:
      input.asked(k, dr, g, fx, s, r, e, w, z, v, cs, x, rest, h, mem, calm, five, f(eb))
    case False{}:
      Unit{}

# LEMMA: the input
def input(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0), f: B.Road.input(Later(k, dr, g, fx, s), xs, z, v)) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, Host.input(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), xs)):
  match xs f:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} f0:
      input.fits(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), k, dr, g, fx, s, r, e, w, z, v, cs, x, rest, {==}, h, mem, calm, five, f0)

# More pages
# ----------

def two.nat(n: Nat, -P: U32 -> Data, h: {Nat.is_lt(0n, n) == True{} : Bool}, g: {Nat.is_lt(n, 3n) == True{} : Bool}, a: P(1), b: P(2)) -> P(U32.from_nat(n)):
  match n:
    case 0n:
      K.ff(P(0), h)
    case 1n:
      a
    case 2n:
      b
    case 3n++p:
      K.lt.zero(P(U32.from_nat(3n+p)), p, g)

# the memory or the arrays
def two.of(+a: U32, -P: U32 -> Data, h: S.Yes(U32.is_lt(0, a)), g: S.Yes(U32.is_lt(a, 3)), p: P(1), q: P(2)) -> P(a):
  %Na.from.to(a) : P(_)
  two.nat(U32.to_nat(a), P, Q.lt.nat(0, a, h), Q.lt.nat(a, 3, g), p, q)

def pick.true(b: Bool, +m: MS(), +w: Mm.Buffers, h: {Bool.pick(MS(), b, m, None{}) == Some{w} : MS()}) -> {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} e:
      K.none.some(Mm.Buffers, {False{} == True{} : Bool}, w, e)

def shared(+a: U32, +v: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: S.Yes(U32.is_lt(0, a)), g: S.Yes(U32.is_lt(a, 3)), x: S.View.of(cs, 0n, two, v)) -> {Mm.Buffers.at(v, a) == Mm.Buffers.at(cs, a) : MB()}:
  (_, (_, (s1, (s2, _)))) = x
  two.of(a, a => {Mm.Buffers.at(v, a) == Mm.Buffers.at(cs, a) : MB()}, h, g, s1, s2)

def More(+a: U32, +b: Mm.Buffer, +p: U32) -> Acts():
  [A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}]

def more.all(+a: U32, +b: Mm.Buffer, +p: U32, h: S.Yes(U32.is_lt(0, a)), g: S.Yes(U32.is_lt(a, 3))) -> All(More(a, b, p)):
  (two.of(a, a => {U32.is_eq(0, a) == False{} : Bool}, h, g, {==}, {==}), ({==}, Unit{}))

def page.size(b: Mm.Buffer, +p: U32) -> {Mm.Buffer.size(Page(b, p)) == U32.mul(p, 16384) : U32}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def two.ne(+a: U32, h: S.Yes(U32.is_lt(0, a)), g: S.Yes(U32.is_lt(a, 3))) -> {U32.is_eq(a, 0) == False{} : Bool}:
  two.of(a, a => {U32.is_eq(a, 0) == False{} : Bool}, h, g, {==}, {==})

def size.at(+v: Mm.Buffers, +a: U32, +b: Mm.Buffer, h: {Mm.Buffers.at(v, a) == Some{b} : MB()}) -> {W.Size(v, a) == Some{Mm.Buffer.size(b)} : Maybe<&2, U32>}:
  Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, a), Some{b}, h)

# the buffer a has p pages now
def more.at(+v: Mm.Buffers, +a: U32, +b: Mm.Buffer, +p: U32, +ne: {U32.is_eq(a, 0) == False{} : Bool}) -> {W.Size(Acts.do(More(a, b, p), v), a) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, W.Size(Acts.do(More(a, b, p), v), a), Some{Mm.Buffer.size(Page(b, p))}, Some{U32.mul(p, 16384)},
    size.at(Acts.do(More(a, b, p), v), a, Page(b, p), Equal.trans(MB(), Mm.Buffers.at(Acts.do(More(a, b, p), v), a), Mm.Buffers.at(Mm.Buffers.with(v, a, Page(b, p)), a), Some{Page(b, p)}, other(Mm.Buffers.with(v, a, Page(b, p)), 4, p, a, ne), W.with.same(v, a, Page(b, p)))),
    Equal.cong(U32, Maybe<&2, U32>, n => Some{n}, Mm.Buffer.size(Page(b, p)), U32.mul(p, 16384), page.size(b, p)))

def more.one(+v: Mm.Buffers, +a: U32, +b: Mm.Buffer, +p: U32, +e: {a == 1 : U32}) -> {W.Size(Acts.do(More(a, b, p), v), 1) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}:
  %Equal.sym(U32, a, 1, e) : {W.Size(Acts.do(More(_, b, p), v), 1) == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}
  more.at(v, 1, b, p, {==})

# LEMMA: the memory has whole pages still
def more.memory(q: Bool, +v: Mm.Buffers, +a: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +eq: {U32.is_eq(1, a) == q : Bool}, +eb: {Mm.Buffers.at(v, a) == Some{b} : MB()}, +hm: S.Yes(U32.is_lt(most, 65536)), h: B.Memory(v)) -> B.Memory(Acts.do(More(a, b, Grown(x, n, most, b)), v)):
  match q h:
    case True{} Tuple{+u, Tuple{+s, +pu}}:
      +p = Grown(x, n, most, b)
      +e1 : {a == 1 : U32} = Equal.sym(U32, 1, a, Q.eq.of(1, a, eq))
      +eu : {Mm.Buffer.size(b) == u : U32} = K.some.inj(U32, Mm.Buffer.size(b), u, Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(b)}, W.Size(v, a), Some{u}, Equal.sym(Maybe<&2, U32>, W.Size(v, a), Some{Mm.Buffer.size(b)}, size.at(v, a, b, eb)),
        (%Equal.sym(U32, a, 1, e1) : {W.Size(v, _) == Some{u} : Maybe<&2, U32>}; s)))
      (U32.mul(p, 16384), (more.one(v, a, b, p, e1),
        K.p2.snd({Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)), Pg.grown(x, Mm.Buffer.size(b), n, most, (%Equal.sym(U32, Mm.Buffer.size(b), u, eu) : Up.Paged(_); pu), hm))))
    case False{} Tuple{+u, Tuple{+s, +pu}}:
      +p = Grown(x, n, most, b)
      +d = Mm.Buffers.with(v, a, Page(b, p))
      (u, (Equal.trans(Maybe<&2, U32>, W.Size(Acts.do(More(a, b, p), v), 1), W.Size(v, 1), Some{u}, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(Acts.do(More(a, b, p), v), 1), Mm.Buffers.at(v, 1),
        Equal.trans(MB(), Mm.Buffers.at(Acts.do(More(a, b, p), v), 1), Mm.Buffers.at(d, 1), Mm.Buffers.at(v, 1), other(d, 4, p, 1, {==}), W.with.other(v, a, Page(b, p), 1, eq))), s), pu))

# and there are fewer than 2^16 pages
def more.low(+v: Mm.Buffers, +a: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +eb: {Mm.Buffers.at(v, a) == Some{b} : MB()}, +hm: S.Yes(U32.is_lt(most, 65536)), h: B.Whole(v, a)) -> S.Yes(U32.is_lt(Grown(x, n, most, b), 65536)):
  match h:
    case Tuple{+u, Tuple{+s, +pu}}:
      +eu : {Mm.Buffer.size(b) == u : U32} = K.some.inj(U32, Mm.Buffer.size(b), u, Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(b)}, W.Size(v, a), Some{u}, Equal.sym(Maybe<&2, U32>, W.Size(v, a), Some{Mm.Buffer.size(b)}, size.at(v, a, b, eb)), s))
      +o = Sv.Spirv.pages(b)
      +pb : Up.Paged(Mm.Buffer.size(b)) = (%Equal.sym(U32, Mm.Buffer.size(b), u, eu) : Up.Paged(_); pu)
      K.p2.snd({U32.is_le(o, Grown(x, n, most, b)) == True{} : Bool}, {U32.is_lt(Grown(x, n, most, b), 65536) == True{} : Bool}, Bt.grown.ge.lt(x, o, n, most, K.p2.fst({U32.is_lt(o, 65536) == True{} : Bool}, {U32.mul(o, 16384) == Mm.Buffer.size(b) : U32}, pb), hm))

# the word 4 says it, also when the status is 0 again
# the answer
def more.four(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +b: Mm.Buffer, +p: U32, +i: All(More(a, b, p)), +h: Side(g, r, e, w, z, v, cs)) -> S.Control.is(B.Served(Acts.do(More(a, b, p), v)), 4, p):
  +d = Mm.Buffers.with(v, a, Page(b, p))
  +u = Acts.do(More(a, b, p), v)
  +side1 = {side(A.Act.buffer{a, Page(b, p)}, g, r, e, w, z, v, cs, K.p2.fst(Is(A.Act.buffer{a, Page(b, p)}), All([A.Act.word{4, p}]), i), h) : Side(g, r, e, w, z, d, Mm.Buffers.with(cs, a, Page(b, p)))}
  +side2 = {sides(More(a, b, p), g, r, e, w, z, v, cs, i, h) : Side(g, r, e, w, z, u, Acts.do(More(a, b, p), cs))}
  Equal.trans(Maybe<&2, U32>, Me.Read(B.Served(u), 0, 4), Me.Read(u, 0, 4), Some{p}, Wh.kept(u, 0, 0, 4, view.in(g, r, e, w, z, u, Acts.do(More(a, b, p), cs), side2, 0, {==}), {==}),
    W.there(d, 0, 4, p, u, Wh.puts(d, 4, p, view.in(g, r, e, w, z, d, Mm.Buffers.with(cs, a, Page(b, p)), side1, 4, {==}))))

def more.said(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +b: Mm.Buffer, +p: U32, +lp: S.Yes(U32.is_lt(p, 65536)), +ne: {U32.is_eq(a, 0) == False{} : Bool}, +i: All(More(a, b, p)), +h: Side(g, r, e, w, z, v, cs)) -> B.Pages.said(B.Served(Acts.do(More(a, b, p), v)), a):
  +d = Mm.Buffers.with(v, a, Page(b, p))
  +u = Acts.do(More(a, b, p), v)
  (p, (more.four(g, r, e, w, z, v, cs, a, b, p, i, h),
    (lp, Equal.trans(Maybe<&2, U32>, W.Size(B.Served(u), a), W.Size(u, a), Some{U32.mul(p, 16384)}, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(B.Served(u), a), Mm.Buffers.at(u, a), other(u, 0, 0, a, ne)), more.at(v, a, b, p, ne)))))

# what the first lane knows of the question for the buffer a: the program asked for a, or the first lane asked for the memory itself
def Asking(+two: Nat, +v: Mm.Buffers, +a: U32) -> Data:
  Gc.Alt(Gc.And(B.Short.is(two, v, False{}), Sigma<&2, &2, U32, x => Gc.And(S.Link.is(v, two, G.At.asks(), x), Gc.Alt({x == 0 : U32}, {x == a : U32}))>), Gc.And(S.Link.is(v, two, G.At.asks(), 0), {a == 1 : U32}))

def said.if(+two: Nat, +v: Mm.Buffers, +a: U32, +x: U32, +g: S.Yes(U32.is_lt(a, 3)), l: S.Link.is(v, two, G.At.asks(), x), h: Gc.Alt({x == 0 : U32}, {x == a : U32}), p: B.Pages.said(v, a)) -> B.Asks.said(two, v):
  match h:
    case Inl{z}:
      (x, (l, Inl{z}))
    case Inr{+q}:
      (x, (l, Inr{(%Equal.sym(U32, x, a, q) : Gc.And(S.Yes(U32.is_lt(_, 3)), B.Pages.said(v, _)); (g, p))}))

def asking.told(+as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +l3: S.Yes(U32.is_lt(a, 3)), +i: All(as), +h: Side(g, r, e, w, z, v, cs), q: Asking(N.Prog.two(g), v, a), +p: B.Pages.said(Acts.do(as, v), a)) -> Told(N.Prog.two(g), Acts.do(as, v)):
  match q:
    case Inl{Tuple{Tuple{+y, Tuple{s, n}}, Tuple{+x, Tuple{k, d}}}}:
      (said.if(N.Prog.two(g), Acts.do(as, v), a, x, l3, links(as, g, r, e, w, z, v, cs, G.At.asks(), x, i, h, {==}, k), d, p), Inl{(y, (links(as, g, r, e, w, z, v, cs, G.At.short(), y, i, h, {==}, s), n))})
    case Inr{Tuple{k, +d}}:
      ((0, (links(as, g, r, e, w, z, v, cs, G.At.asks(), 0, i, h, {==}, k), Inl{{==}})), Inr{(%d : B.Pages.said(Acts.do(as, v), _); p)})

# LEMMA: the answer with pages, for any road
def more(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +a: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +n: U32, +most: U32, +h0: S.Yes(U32.is_lt(0, a)), +h3: S.Yes(U32.is_lt(a, 3)), +hm: S.Yes(U32.is_lt(most, 65536)),
  +eb: {Mm.Buffers.at(v, a) == Some{b} : MB()}, +h: Side(g, r, e, w, z, v, cs), +wh: B.Whole(v, a), mem: B.Memory(v), q: Asking(N.Prog.two(g), v, a), kept: B.Kept(keep, Acts.do(More(a, b, Grown(x, n, most, b)), v)), c: B.Count.zero(Acts.do(More(a, b, Grown(x, n, most, b)), v)),
  road: B.Road(k, dr, g, fx, s, keep, o, xs, z, B.Served(Acts.do(More(a, b, Grown(x, n, most, b)), v)))) -> Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, B.Served(Acts.do(More(a, b, Grown(x, n, most, b)), cs))):
  +p = Grown(x, n, most, b)
  +i : All(More(a, b, p)) = more.all(a, b, p, h0, h3)
  +i2 : All([A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}, Zero()]) = (K.p2.fst(Is(A.Act.buffer{a, Page(b, p)}), All([A.Act.word{4, p}]), i), ({==}, ({==}, Unit{})))
  ready(k, o, dr, g, fx, s, r, e, w, xs, z, Acts.do(More(a, b, p), v), Acts.do(More(a, b, p), cs), keep,
    asking.told([A.Act.buffer{a, Page(b, p)}, A.Act.word{4, p}, Zero()], g, r, e, w, z, v, cs, a, h3, i2, h, q, more.said(g, r, e, w, z, v, cs, a, b, p, more.low(v, a, b, x, n, most, eb, hm, wh), two.ne(a, h0, h3), i, h)),
    kept, more.memory(U32.is_eq(1, a), v, a, b, x, n, most, {==}, eb, hm, mem), c, sides(More(a, b, p), g, r, e, w, z, v, cs, i, h), road)

# LEMMA: the program asked
def pages(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +a: U32, +n: U32, +u: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h0: S.Yes(U32.is_lt(0, a)), +h3: S.Yes(U32.is_lt(a, 3)), +hm: S.Yes(U32.is_lt(most, 65536)), +m: MS(),
  +h: Side(g, r, e, w, z, v, cs), +wh: B.Whole(v, a), mem: B.Memory(v), q: Asking(N.Prog.two(g), v, a), five: S.Control.is(v, 5, 0), t: Wider(u, m, v, cs, a, n, x, most), c: B.Count.zero(u), road: B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))) -> Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, m):
  (+b, (+eb, (+eu, +em))) = t
  +p = Grown(x, n, most, b)
  %Equal.sym(MS(), m, Some{Acts.do(More(a, b, p), cs)}, em) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, _)
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), more(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, True{}, a, b, x, n, most, h0, h3, hm, eb, h, wh, mem, q,
    Inr{words(More(a, b, p), g, r, e, w, z, v, cs, 5, 0, more.all(a, b, p, h0, h3), h, {==}, five)}, (%eu : B.Count.zero(_); c), (%eu : B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(_)); road))))

# The first lane asked for itself
# -------------------------------
#
# The program does not know of it. So the Road must hold on the longer memory: it does, as each step of it is for all such changes (Near).

def wider.if(q: Bool, t: Bool, +c: Bool, +y: U32, +x: U32, l: {t == True{} : Bool} -> {c == True{} : Bool}, h: {Bool.pick(Maybe<&2, U32>, q && t, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}) -> {Bool.pick(Maybe<&2, U32>, q && c, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}:
  match q t h:
    case True{} True{} e:
      %Equal.sym(Bool, c, True{}, l({==})) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}
      e
    case True{} False{} e:
      K.none.some(U32, {Bool.pick(Maybe<&2, U32>, c, Some{y}, None{}) == Some{x} : Maybe<&2, U32>}, x, e)
    case False{} _ e:
      K.none.some(U32, {None{} == Some{x} : Maybe<&2, U32>}, x, e)

def le.size(+a: U32, +b: U32, h: Gc.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), True{}, Na.le.to(a, b), h)

# a word of a buffer is there in the longer one
def wider(b: Mm.Buffer, +p: U32, +i: U32, +x: U32, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))), h: {Me.Read.of(b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read.of(Page(b, p), i) == Some{x} : Maybe<&2, U32>}:
  match b le h:
    case Mm.Buffer{+s, +ws, +cs} +l e:
      wider.if(U32.is_lt(i, 1073741824), U32.is_lt(i, s), U32.is_lt(i, U32.mul(p, 16384)), U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}, x, g => Q.lt.le.trans(i, s, U32.mul(p, 16384), g, le.size(s, U32.mul(p, 16384), l)), e)

def read.some(+v: Mm.Buffers, +b: U32, +d: Mm.Buffer, +i: U32, e: {Mm.Buffers.at(v, b) == Some{d} : MB()}) -> {Me.Read(v, b, i) == Me.Read.of(d, i) : Maybe<&2, U32>}:
  Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, i)), Mm.Buffers.at(v, b), Some{d}, e)

# v2 is v with the longer memory
def Long(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32) -> Data:
  Gc.And({Mm.Buffers.at(v, 1) == Some{b} : MB()}, Gc.And({Mm.Buffers.at(v2, 1) == Some{Page(b, p)} : MB()}, Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384)))))

def long.first(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32, l: Long(v, v2, b, p)) -> {Mm.Buffers.at(v, 1) == Some{b} : MB()}:
  (x, _) = l
  x

def long.second(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32, l: Long(v, v2, b, p)) -> {Mm.Buffers.at(v2, 1) == Some{Page(b, p)} : MB()}:
  (_, (x, _)) = l
  x

def long.third(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32, l: Long(v, v2, b, p)) -> Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))):
  (_, (_, x)) = l
  x

def long.read(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32, l: Long(v, v2, b, p), +i: U32, +x: U32, h: {Me.Read(v, 1, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v2, 1, i) == Some{x} : Maybe<&2, U32>}:
  (e1, (e2, le)) = l
  Equal.trans(Maybe<&2, U32>, Me.Read(v2, 1, i), Me.Read.of(Page(b, p), i), Some{x}, read.some(v2, 1, Page(b, p), i, e2),
    wider(b, p, i, x, le, Equal.trans(Maybe<&2, U32>, Me.Read.of(b, i), Me.Read(v, 1, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 1, i), Me.Read.of(b, i), read.some(v, 1, b, i, e1)), h)))

# the word i < n of the lists of words
def both.at.if(t: Bool, +p: Nat, +i: Nat, +v: Mm.Buffers, +b: U32, +j: Nat, +u: Mm.Buffers, +e: {Nat.is_eq(i, p) == t : Bool}, x: {Me.Read(v, b, Gr.U(Nat.add(j, p))) == Me.Read(u, b, Gr.U(Nat.add(j, p))) : Maybe<&2, U32>}, h: {Nat.is_lt(i, 1n+p) == True{} : Bool},
  r: {Nat.is_lt(i, p) == True{} : Bool} -> {Me.Read(v, b, Gr.U(Nat.add(j, i))) == Me.Read(u, b, Gr.U(Nat.add(j, i))) : Maybe<&2, U32>}) -> {Me.Read(v, b, Gr.U(Nat.add(j, i))) == Me.Read(u, b, Gr.U(Nat.add(j, i))) : Maybe<&2, U32>}:
  match t:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Me.Read(v, b, Gr.U(Nat.add(j, _))) == Me.Read(u, b, Gr.U(Nat.add(j, _))) : Maybe<&2, U32>}
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def both.at(n: Nat, +i: Nat, +v: Mm.Buffers, +b: U32, +j: Nat, +u: Mm.Buffers, h: {Nat.is_lt(i, n) == True{} : Bool}, w: S.Words.both(n, v, b, j, u, b, j)) -> {Me.Read(v, b, Gr.U(Nat.add(j, i))) == Me.Read(u, b, Gr.U(Nat.add(j, i))) : Maybe<&2, U32>}:
  match n w:
    case 0n _:
      K.lt.zero({Me.Read(v, b, Gr.U(Nat.add(j, i))) == Me.Read(u, b, Gr.U(Nat.add(j, i))) : Maybe<&2, U32>}, i, h)
    case 1n++p Tuple{x, rest}:
      both.at.if(Nat.is_eq(i, p), p, i, v, b, j, u, {==}, x, h, l => both.at(p, i, v, b, j, u, l, rest))

def long.if(q: Bool, +t: Bool, +c: Bool, +y: U32, +et: {t == True{} : Bool}, +ec: {c == True{} : Bool}) -> {Bool.pick(Maybe<&2, U32>, q && t, Some{y}, None{}) == Bool.pick(Maybe<&2, U32>, q && c, Some{y}, None{}) : Maybe<&2, U32>}:
  %Equal.sym(Bool, t, True{}, et) : {Bool.pick(Maybe<&2, U32>, q && _, Some{y}, None{}) == Bool.pick(Maybe<&2, U32>, q && c, Some{y}, None{}) : Maybe<&2, U32>}
  %Equal.sym(Bool, c, True{}, ec) : {Bool.pick(Maybe<&2, U32>, q && True{}, Some{y}, None{}) == Bool.pick(Maybe<&2, U32>, q && _, Some{y}, None{}) : Maybe<&2, U32>}
  {==}

def long.of(b: Mm.Buffer, +p: U32, +i: U32, +l: {U32.is_lt(i, Mm.Buffer.size(b)) == True{} : Bool}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384)))) -> {Me.Read.of(b, i) == Me.Read.of(Page(b, p), i) : Maybe<&2, U32>}:
  match b l le:
    case Mm.Buffer{+s, +ws, +cs} +l0 +le0:
      long.if(U32.is_lt(i, 1073741824), U32.is_lt(i, s), U32.is_lt(i, U32.mul(p, 16384)), U32{Mm.Buffer.word(Mm.Buffer{s, ws, cs}, i)}, l0, Q.lt.le.trans(i, s, U32.mul(p, 16384), l0, le.size(s, U32.mul(p, 16384), le0)))

# a word before the old end is the same in both
def long.eq(+v: Mm.Buffers, +v2: Mm.Buffers, +b: Mm.Buffer, +p: U32, l: Long(v, v2, b, p), +i: U32, +h: {U32.is_lt(i, Mm.Buffer.size(b)) == True{} : Bool}) -> {Me.Read(v, 1, i) == Me.Read(v2, 1, i) : Maybe<&2, U32>}:
  (e1, (e2, +le)) = l
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, i), Me.Read.of(b, i), Me.Read(v2, 1, i), read.some(v, 1, b, i, e1),
    Equal.trans(Maybe<&2, U32>, Me.Read.of(b, i), Me.Read.of(Page(b, p), i), Me.Read(v2, 1, i), long.of(b, p, i, h, le), Equal.sym(Maybe<&2, U32>, Me.Read(v2, 1, i), Me.Read.of(Page(b, p), i), read.some(v2, 1, Page(b, p), i, e2))))

def before.size(+q: Nat, +n: U32, +h: {Nat.is_lt(q, U32.to_nat(n)) == True{} : Bool}) -> {U32.is_lt(Gr.U(q), n) == True{} : Bool}:
  %Na.from.to(n) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(n)), Gr.U(U32.to_nat(n)), Nm.u32.from(U32.to_nat(n))) : {U32.is_lt(Gr.U(q), _) == True{} : Bool}
  Sw.u.lt(q, U32.to_nat(n), Nm.fits.le(Nu.n32(), q, U32.to_nat(n), K.lt.weak(q, U32.to_nat(n), h), Na.to.fits(n)), Na.to.fits(n), h)

# the same place and the same mode for the word of the cap
def Same.cap(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 0, G.Reg.base()) == Me.Read(v2, 0, G.Reg.base()) : Maybe<&2, U32>}, {S.Link(v, two, G.At.mode()) == S.Link(v2, two, G.At.mode()) : Maybe<&2, U32>})

# the word of the mode, from the word at its place
def mode.same(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(1n, v, 0, Nat.add(Sl.Slice.links(two), 49n), u, 0, Nat.add(Sl.Slice.links(two), 49n))) -> {S.Link(v, two, G.At.mode()) == S.Link(u, two, G.At.mode()) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      +o = Sl.Slice.links(two)
      %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(49n)), Gr.U(Nat.add(o, 49n)), Gr.add.nat(o, 49n)) : {Me.Read(v, 0, _) == Me.Read(u, 0, _) : Maybe<&2, U32>}
      %K.add.zero(Nat.add(o, 49n)) : {Me.Read(v, 0, Gr.U(_)) == Me.Read(u, 0, Gr.U(_)) : Maybe<&2, U32>}
      e

def most.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +x: Maybe<&2, U32>, s: Same.cap(two, v, v2), h: B.Spare.most(two, v2, x)) -> B.Spare.most(two, v, x):
  (_, sm) = s
  (+o, (c, e)) = h
  (o, (Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.mode()), S.Link(v2, two, G.At.mode()), Some{o}, sm, c), e))

def spare.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +i: U32, s: Same.cap(two, v, v2), h: B.Spare.is(v2, i)) -> B.Spare.is(v, i):
  (sb, _) = s
  (+b, (c, e)) = h
  (b, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, G.Reg.base()), Me.Read(v2, 0, G.Reg.base()), Some{b}, sb, c), e))

# the word q of the memory of u, as it was in v or the number of roots
def At(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat) -> Data:
  Gc.Alt({Me.Read(v, 1, Gr.U(q)) == Me.Read(u, 1, Gr.U(q)) : Maybe<&2, U32>}, Gc.And(B.Spare.is(v, Gr.U(q)), B.Spare.most(two, v, Me.Read(u, 1, Gr.U(q)))))

def at.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +s: Same.cap(two, v, v2), +y: {Me.Read(v, 1, Gr.U(q)) == Me.Read(v2, 1, Gr.U(q)) : Maybe<&2, U32>}, h: At(two, v2, u, q)) -> At(two, v, u, q):
  match h:
    case Inl{e}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 1, Gr.U(q)), Me.Read(v2, 1, Gr.U(q)), Me.Read(u, 1, Gr.U(q)), y, e)}
    case Inr{Tuple{c, e}}:
      Inr{(spare.back(two, v, v2, Gr.U(q), s, c), most.back(two, v, v2, Me.Read(u, 1, Gr.U(q)), s, e))}

def memory.at.if(t: Bool, +two: Nat, +p: Nat, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: {Nat.is_eq(i, p) == t : Bool}, x: At(two, v, u, p), h: {Nat.is_lt(i, 1n+p) == True{} : Bool}, r: {Nat.is_lt(i, p) == True{} : Bool} -> At(two, v, u, i)) -> At(two, v, u, i):
  match t:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : At(two, v, u, _)
      x
    case False{}:
      r(K.lt.before(i, p, h, e))

def memory.at(n: Nat, +two: Nat, +i: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: {Nat.is_lt(i, n) == True{} : Bool}, w: B.Memory.words(n, two, v, u)) -> At(two, v, u, i):
  match n w:
    case 0n _:
      K.lt.zero(At(two, v, u, i), i, h)
    case 1n++p Tuple{x, rest}:
      memory.at.if(Nat.is_eq(i, p), two, p, i, v, u, {==}, x, h, l => memory.at(p, two, i, v, u, l, rest))

def grown.at(+two: Nat, +v2: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +q: Nat, +e2: {Mm.Buffers.at(v2, 1) == Some{Page(b, p)} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))), +h: {Nat.is_lt(q, U32.to_nat(Mm.Buffer.size(b))) == True{} : Bool}, g: B.Memory.near(two, v2, u)) -> At(two, v2, u, q):
  match g:
    case Inl{e}:
      Inl{Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, Gr.U(q))), Mm.Buffers.at(v2, 1), Mm.Buffers.at(u, 1), e)}
    case Inr{Tuple{+n, Tuple{+s, Tuple{_, w}}}}:
      +en : {U32.mul(p, 16384) == n : U32} = K.some.inj(U32, U32.mul(p, 16384), n, Equal.trans(Maybe<&2, U32>, Some{U32.mul(p, 16384)}, W.Size(v2, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(v2, 1), Some{U32.mul(p, 16384)},
        Equal.trans(Maybe<&2, U32>, W.Size(v2, 1), Some{Mm.Buffer.size(Page(b, p))}, Some{U32.mul(p, 16384)}, size.at(v2, 1, Page(b, p), e2), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Mm.Buffer.size(Page(b, p)), U32.mul(p, 16384), page.size(b, p)))), s))
      memory.at(U32.to_nat(n), two, q, v2, u, K.lt.le.lt(q, U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(n), h, (%en : Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(_)); le)), w)

def long.words(n: Nat, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +l: Long(v, v2, b, p), +s: Same.cap(two, v, v2), +hn: Gc.Le(n, U32.to_nat(Mm.Buffer.size(b))), +g: B.Memory.near(two, v2, u)) -> B.Memory.words(n, two, v, u):
  match n:
    case 0n:
      Unit{}
    case 1n++q:
      +lt = K.le.lt(q, U32.to_nat(Mm.Buffer.size(b)), hn)
      (at.back(two, v, v2, u, q, s, long.eq(v, v2, b, p, l, Gr.U(q), before.size(q, Mm.Buffer.size(b), lt)), grown.at(two, v2, u, b, p, q, long.second(v, v2, b, p, l), long.third(v, v2, b, p, l), lt, g)),
        long.words(q, two, v, v2, u, b, p, l, s, K.lt.weak(q, U32.to_nat(Mm.Buffer.size(b)), lt), g))

# the longer memory has whole pages
def long.whole(+v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +l: Long(v, v2, b, p), +pg: Up.Paged(U32.mul(p, 16384)), +e: {W.Size(u, 1) == W.Size(v2, 1) : Maybe<&2, U32>}) -> B.Whole(u, 1):
  (U32.mul(p, 16384), (Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v2, 1), Some{U32.mul(p, 16384)}, e, Equal.trans(Maybe<&2, U32>, W.Size(v2, 1), Some{Mm.Buffer.size(Page(b, p))}, Some{U32.mul(p, 16384)}, size.at(v2, 1, Page(b, p), long.second(v, v2, b, p, l)), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Mm.Buffer.size(Page(b, p)), U32.mul(p, 16384), page.size(b, p)))), pg))

def long.sized(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +l: Long(v, v2, b, p), +pg: Up.Paged(U32.mul(p, 16384)), g: B.Memory.near(two, v2, u)) -> B.Sized(v, u, 1):
  match g:
    case Inl{+e}:
      Inr{long.whole(v, v2, u, b, p, l, pg, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(u, 1), Mm.Buffers.at(v2, 1), Equal.sym(MB(), Mm.Buffers.at(v2, 1), Mm.Buffers.at(u, 1), e)))}
    case Inr{Tuple{_, Tuple{_, Tuple{Inl{+e}, _}}}}:
      Inr{long.whole(v, v2, u, b, p, l, pg, e)}
    case Inr{Tuple{_, Tuple{_, Tuple{Inr{w}, _}}}}:
      Inr{w}

# LEMMA: what has all that the longer memory has, has all that the memory had
def long.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +l: Long(v, v2, b, p), +s: Same.cap(two, v, v2), +pg: Up.Paged(U32.mul(p, 16384)), +g: B.Memory.near(two, v2, u)) -> B.Memory.near(two, v, u):
  Inr{(Mm.Buffer.size(b), (size.at(v, 1, b, long.first(v, v2, b, p, l)), (long.sized(two, v, v2, u, b, p, l, pg, g), long.words(U32.to_nat(Mm.Buffer.size(b)), two, v, v2, u, b, p, l, s, K.le.refl(U32.to_nat(Mm.Buffer.size(b))), g))))}

# the acts change no word of control from the fifth one on
def reads(as: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +j: U32, i: All(as), +h: Side(g, r, e, w, z, v, cs), +l: {U32.is_lt(j, 5) == False{} : Bool}) -> {Me.Read(Acts.do(as, v), 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}:
  match as i:
    case Nil{} _:
      {==}
    case Con{+a, +rest} Tuple{+x1, y}:
      Equal.trans(Maybe<&2, U32>, Me.Read(Acts.do(rest, A.Act.do(a, v)), 0, j), Me.Read(A.Act.do(a, v), 0, j), Me.Read(v, 0, j), reads(rest, g, r, e, w, z, A.Act.do(a, v), A.Act.do(a, cs), j, y, side(a, g, r, e, w, z, v, cs, x1, h), l),
        A.same(a, v, j, fine.view(a, v, cs, N.Prog.two(g), side.fits(g, r, e, w, z, v, cs, h), side.view(g, r, e, w, z, v, cs, h), x1), l))

def Whole(+two: Nat, +i: Nat, +n: Nat) -> Data:
  Gc.And(Gc.Le(5n, i), Gc.Le(Nat.add(i, n), Sl.Slice.size(two)))

def whole.far(+two: Nat, +i: Nat, +n: Nat, +q: Nat, +f: A.Fits(two), h: Whole(two, i, n), +l: {Nat.is_lt(q, n) == True{} : Bool}) -> {U32.is_lt(Gr.U(Nat.add(i, q)), 5) == False{} : Bool}:
  (five, le) = h
  A.num.far(Nat.add(i, q), Nm.fits.le(Nu.n32(), Nat.add(i, q), Sl.Slice.size(two), K.le.trans(Nat.add(i, q), Nat.add(i, n), Sl.Slice.size(two), K.le.mono(i, q, n, K.lt.weak(q, n, l)), le), A.size.fits(two, f)), K.le.trans(5n, i, Nat.add(i, q), five, K.le.add(i, q)))

def read.two(+as: Acts(), +as2: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +j: U32, x: All(as), x2: All(as2), +h: Side(g, r, e, w, z, v, cs), +l: {U32.is_lt(j, 5) == False{} : Bool}) -> {Me.Read(Acts.do(as2, v), 0, j) == Me.Read(Acts.do(as, v), 0, j) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(Acts.do(as2, v), 0, j), Me.Read(v, 0, j), Me.Read(Acts.do(as, v), 0, j), reads(as2, g, r, e, w, z, v, cs, j, x2, h, l), Equal.sym(Maybe<&2, U32>, Me.Read(Acts.do(as, v), 0, j), Me.Read(v, 0, j), reads(as, g, r, e, w, z, v, cs, j, x, h, l)))

# LEMMA: the words that are the same after the acts as are the same after the acts as2
def both.back(n: Nat, +as: Acts(), +as2: Acts(), +g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +m: Nat, +x: All(as), +x2: All(as2), +h: Side(g, r, e, w, z, v, cs), +a: Whole(N.Prog.two(g), i, m), +le: Gc.Le(n, m), b: S.Words.both(n, Acts.do(as, v), 0, i, u, 0, i)) ->
  S.Words.both(n, Acts.do(as2, v), 0, i, u, 0, i):
  match n b:
    case 0n _:
      Unit{}
    case 1n++q Tuple{y, rest}:
      +j = Gr.U(Nat.add(i, q))
      +l = K.le.lt(q, m, le)
      (Equal.trans(Maybe<&2, U32>, Me.Read(Acts.do(as2, v), 0, j), Me.Read(Acts.do(as, v), 0, j), Me.Read(u, 0, j), read.two(as, as2, g, r, e, w, z, v, cs, j, x, x2, h, whole.far(N.Prog.two(g), i, m, q, side.fits(g, r, e, w, z, v, cs, h), a, l)), y),
        both.back(q, as, as2, g, r, e, w, z, v, cs, u, i, m, x, x2, h, a, K.lt.weak(q, m, l), rest))

def pages.back.of(+v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +i: U32, +b: U32, +s: {Me.Read(v, 0, i) == Me.Read(v2, 0, i) : Maybe<&2, U32>}, n: B.Pages.near(v2, u, i, b)) -> B.Pages.near(v, u, i, b):
  match n:
    case Inl{e}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, i), Me.Read(v2, 0, i), Me.Read(u, 0, i), s, e)}
    case Inr{c}:
      Inr{c}

# the same for the memory. W2, W: why the word 34 is as it was
def over.back(+v: Mm.Buffers, +v2: Mm.Buffers, +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, +e: {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}, o: B.Over(v2)) -> B.Over(v):
  (+x, (+p, (+n, ((+a, +l), (+f, (+z, +le)))))) = o
  (x, (p, (n, ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Some{x}, s, a), l), (f, (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(v2, 1), Some{n}, e, z), le))))))

def count.back(-W2: Data, -W: Data, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, +e: {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}, f: W2 -> W, n: B.Memory.pages(W2, v2, u)) -> B.Memory.pages(W, v, u):
  match n:
    case Inl{c}:
      Inl{c}
    case Inr{Tuple{+a, Inl{Tuple{+b, y}}}}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Me.Read(u, 0, 34), s, a), Inl{(Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v2, 1), W.Size(v, 1), b, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), W.Size(v2, 1), e)), f(y))})}
    case Inr{Tuple{+a, Inr{+o}}}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Me.Read(u, 0, 34), s, a), Inr{over.back(v, v2, s, e, o)})}

def told.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, +e4: {Me.Read(v, 0, 4) == Me.Read(v2, 0, 4) : Maybe<&2, U32>}, +l: {S.Link(v, two, G.At.short()) == S.Link(v2, two, G.At.short()) : Maybe<&2, U32>}, h: B.Told.all(two, v2)) -> B.Told.all(two, v):
  match h:
    case Inl{Tuple{+x, Tuple{+a, +n}}}:
      Inl{(x, (Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.short()), S.Link(v2, two, G.At.short()), Some{x}, l, a), n))}
    case Inr{Tuple{+x, Tuple{+y, Tuple{+a, Tuple{+b, +n}}}}}:
      Inr{(x, (y, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Some{x}, s, a), (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 4), Me.Read(v2, 0, 4), Some{y}, e4, b), n))))}

def same.words(n: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(v, b) == Mm.Buffers.at(v2, b) : MB()}, h: S.Words.both(n, v2, b, 0n, u, b, 0n)) -> S.Words.both(n, v, b, 0n, u, b, 0n):
  match n h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{x, rest}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(v, b, Gr.U(q)), Me.Read(v2, b, Gr.U(q)), Me.Read(u, b, Gr.U(q)), Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, Gr.U(q))), Mm.Buffers.at(v, b), Mm.Buffers.at(v2, b), e), x), same.words(q, v, v2, u, b, e, rest))

def sized.back(+v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: {W.Size(v, b) == W.Size(v2, b) : Maybe<&2, U32>}, g: B.Sized(v2, u, b)) -> B.Sized(v, u, b):
  match g:
    case Inl{x}:
      Inl{Equal.trans(Maybe<&2, U32>, W.Size(u, b), W.Size(v2, b), W.Size(v, b), x, Equal.sym(Maybe<&2, U32>, W.Size(v, b), W.Size(v2, b), e))}
    case Inr{w}:
      Inr{w}

def arrays.back(+v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +e: {Mm.Buffers.at(v, 2) == Mm.Buffers.at(v2, 2) : MB()}, g: {Mm.Buffers.at(v2, 2) == Mm.Buffers.at(u, 2) : MB()}) -> {Mm.Buffers.at(v, 2) == Mm.Buffers.at(u, 2) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(v, 2), Mm.Buffers.at(v2, 2), Mm.Buffers.at(u, 2), e, g)

def whole.regs(+two: Nat) -> Whole(two, 39n, Nat.sub(Sl.Slice.links(two), 39n)):
  ({==}, (%Equal.sym(Nat, Nat.add(39n, Nat.sub(Sl.Slice.links(two), 39n)), Sl.Slice.links(two), K.le.sub(39n, Sl.Slice.links(two), {==})) : Gc.Le(_, Sl.Slice.size(two)); A.link.all(two)))

def whole.bulk(+two: Nat) -> Whole(two, Nat.add(Sl.Slice.links(two), 96n), 4n):
  ({==}, (%Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n), Nat.add(Sl.Slice.links(two), 100n), K.add.assoc(Sl.Slice.links(two), 96n, 4n)) : Gc.Le(_, Sl.Slice.size(two)); A.link.in(100n, two, {==})))

# the memory has the pages p now
def Wide(+b: Mm.Buffer, +p: U32) -> Acts():
  [A.Act.buffer{1, Page(b, p)}, A.Act.word{4, p}, Zero()]

def wide.long(+v: Mm.Buffers, +b: Mm.Buffer, +p: U32, +eb: {Mm.Buffers.at(v, 1) == Some{b} : MB()}, le: Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384)))) -> Long(B.Served(v), Acts.do(Wide(b, p), v), b, p):
  +d = Mm.Buffers.with(v, 1, Page(b, p))
  +u = Acts.do(More(1, b, p), v)
  (Equal.trans(MB(), Mm.Buffers.at(B.Served(v), 1), Mm.Buffers.at(v, 1), Some{b}, other(v, 0, 0, 1, {==}), eb), (Equal.trans(MB(), Mm.Buffers.at(B.Served(u), 1), Mm.Buffers.at(u, 1), Some{Page(b, p)}, other(u, 0, 0, 1, {==}),
    Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(d, 1), Some{Page(b, p)}, other(d, 4, p, 1, {==}), W.with.same(v, 1, Page(b, p)))), le))

def wide.other(+v: Mm.Buffers, +b: Mm.Buffer, +p: U32, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}, +o1: {U32.is_eq(c, 1) == False{} : Bool}) -> {Mm.Buffers.at(B.Served(v), c) == Mm.Buffers.at(Acts.do(Wide(b, p), v), c) : MB()}:
  +d = Mm.Buffers.with(v, 1, Page(b, p))
  +u = Acts.do(More(1, b, p), v)
  Equal.trans(MB(), Mm.Buffers.at(B.Served(v), c), Mm.Buffers.at(v, c), Mm.Buffers.at(B.Served(u), c), other(v, 0, 0, c, o), Equal.sym(MB(), Mm.Buffers.at(B.Served(u), c), Mm.Buffers.at(v, c),
    Equal.trans(MB(), Mm.Buffers.at(B.Served(u), c), Mm.Buffers.at(u, c), Mm.Buffers.at(v, c), other(u, 0, 0, c, o), Equal.trans(MB(), Mm.Buffers.at(u, c), Mm.Buffers.at(d, c), Mm.Buffers.at(v, c), other(d, 4, p, c, o), W.with.other(v, 1, Page(b, p), c, o1)))))

def le.of(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> Gc.Le(U32.to_nat(b), U32.to_nat(a)):
  K.lt.not(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Na.lt.to(a, b)), h))

def same.two(m: Maybe<&2, U32>, +a: U32, +b: U32, +ea: {m == Some{a} : Maybe<&2, U32>}, eb: {m == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  K.some.inj(U32, a, b, Equal.trans(Maybe<&2, U32>, Some{a}, m, Some{b}, Equal.sym(Maybe<&2, U32>, m, Some{a}, ea), eb))

# x: the word 34 of both, p: the pages of the longer memory. The answer was p, and x is as much at least
def wide.more(-W: Data, b: Bool, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +p: U32, +x: U32, +eb: {U32.is_lt(p, x) == b : Bool}, +l: Long(v, v2, d, p), +lp: S.Yes(U32.is_lt(p, 65536)), +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, +a: {Me.Read(v2, 0, 34) == Me.Read(u, 0, 34) : Maybe<&2, U32>}, +z: B.Same.size(v2, u, 1), +ax: S.Control.is(v2, 34, x), +no: {U32.is_lt(x, p) == False{} : Bool}) -> B.Memory.pages(W, v, u):
  match b:
    case True{}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Me.Read(u, 0, 34), s, a), Inr{(x, (p, (Mm.Buffer.size(d), ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Some{x}, s, ax), eb), (lp, (size.at(v, 1, d, long.first(v, v2, d, p, l)), long.third(v, v2, d, p, l)))))))})}
    case False{}:
      Inl{(p, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(v2, 0, 34), Some{p}, Equal.sym(Maybe<&2, U32>, Me.Read(v2, 0, 34), Me.Read(u, 0, 34), a), (%Sk.nat.inj(x, p, Li.le.eq(U32.to_nat(x), U32.to_nat(p), le.of(p, x, eb), le.of(x, p, no))) : {Me.Read(v2, 0, 34) == Some{_} : Maybe<&2, U32>}; ax)),
        (lp, Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v2, 1), Some{U32.mul(p, 16384)}, z, Equal.trans(Maybe<&2, U32>, W.Size(v2, 1), Some{Mm.Buffer.size(Page(d, p))}, Some{U32.mul(p, 16384)}, size.at(v2, 1, Page(d, p), long.second(v, v2, d, p, l)), Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, Mm.Buffer.size(Page(d, p)), U32.mul(p, 16384), page.size(d, p)))))))}

def over.long(+v: Mm.Buffers, +v2: Mm.Buffers, +d: Mm.Buffer, +p: U32, +l: Long(v, v2, d, p), +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, o: B.Over(v2)) -> B.Over(v):
  (+x, (+q, (+n, ((+a, +lx), (+f, (+z, +le)))))) = o
  +en = {same.two(W.Size(v2, 1), Mm.Buffer.size(Page(d, p)), n, size.at(v2, 1, Page(d, p), long.second(v, v2, d, p, l)), z) : {Mm.Buffer.size(Page(d, p)) == n : U32}}
  (x, (q, (Mm.Buffer.size(d), ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Some{x}, s, a), lx), (f, (size.at(v, 1, d, long.first(v, v2, d, p, l)),
    K.le.trans(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384)), U32.to_nat(U32.mul(q, 16384)), long.third(v, v2, d, p, l), (%page.size(d, p) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(q, 16384))); %Equal.sym(U32, Mm.Buffer.size(Page(d, p)), n, en) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(q, 16384))); le))))))))

def wide.pages(-W: Data, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +p: U32, +l: Long(v, v2, d, p), +lp: S.Yes(U32.is_lt(p, 65536)), +s: {Me.Read(v, 0, 34) == Me.Read(v2, 0, 34) : Maybe<&2, U32>}, +c4: S.Control.is(v2, 4, p), +sh: S.Link.is(v2, two, G.At.short(), 2), n: B.Memory.pages(B.Told.all(two, v2), v2, u)) -> B.Memory.pages(W, v, u):
  match n:
    case Inl{+c}:
      Inl{c}
    case Inr{Tuple{+a, Inl{Tuple{+z, Inl{Tuple{+x, Tuple{+k, +no}}}}}}}:
      K.ft(B.Memory.pages(W, v, u), (%Equal.sym(U32, 2, x, same.two(S.Link(v2, two, G.At.short()), 2, x, sh, k)) : {U32.is_eq(_, 2) == False{} : Bool}; no))
    case Inr{Tuple{+a, Inl{Tuple{+z, Inr{Tuple{+x, Tuple{+y, Tuple{+ax, Tuple{+b, +no}}}}}}}}}:
      wide.more(W, U32.is_lt(p, x), v, v2, u, d, p, x, {==}, l, lp, s, a, z, ax, (%same.two(Me.Read(v2, 0, 4), y, p, b, c4) : {U32.is_lt(x, _) == False{} : Bool}; no))
    case Inr{Tuple{+a, Inr{+o}}}:
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 34), Me.Read(v2, 0, 34), Me.Read(u, 0, 34), s, a), Inr{over.long(v, v2, d, p, l, s, o)})}

# LEMMA: what may come after the longer memory may come before it
def near.back(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +b: Mm.Buffer, +p: U32, +h: Side(g, r, e, w, z, v, cs), +l: Long(B.Served(v), Acts.do(Wide(b, p), v), b, p), +z1: S.Control.is(B.Served(v), 0, 0), +z2: S.Control.is(Acts.do(Wide(b, p), v), 0, 0), +pg: Up.Paged(U32.mul(p, 16384)), +lp: S.Yes(U32.is_lt(p, 65536)), +c4: S.Control.is(Acts.do(Wide(b, p), v), 4, p), +sh: S.Link.is(v, N.Prog.two(g), G.At.short(), 2),
  n: B.Near(False{}, N.Prog.two(g), Acts.do(Wide(b, p), v), u)) -> B.Near(False{}, N.Prog.two(g), B.Served(v), u):
  ((e0, sz), (_, ((a1, (a2, a3)), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +as = Wide(b, p)
  +as2 : Acts() = [Zero()]
  +two = N.Prog.two(g)
  +x : All(as) = ({==}, ({==}, ({==}, Unit{})))
  +x2 : All(as2) = ({==}, Unit{})
  +v2 = Acts.do(as, v)
  ((Equal.trans(Maybe<&2, U32>, Me.Read(B.Served(v), 0, 0), Some{0}, Me.Read(u, 0, 0), z1, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(v2, 0, 0), Me.Read(u, 0, 0), Equal.sym(Maybe<&2, U32>, Me.Read(v2, 0, 0), Some{0}, z2), e0)), B.size.back(B.Served(v), v2, u, 0, acts.size(as2, as, g, r, e, w, z, v, cs, x2, x, h), sz)),
    (Inl{{==}}, ((both.back(18n, as, as2, g, r, e, w, z, v, cs, u, 16n, 18n, x, x2, h, ({==}, {==}), {==}, a1), (both.back(3n, as, as2, g, r, e, w, z, v, cs, u, 35n, 3n, x, x2, h, ({==}, {==}), {==}, a2),
        both.back(Nat.sub(Sl.Slice.links(two), 39n), as, as2, g, r, e, w, z, v, cs, u, 39n, Nat.sub(Sl.Slice.links(two), 39n), x, x2, h, whole.regs(two), K.le.refl(Nat.sub(Sl.Slice.links(two), 39n)), a3))),
      ((wide.pages(B.Told.all(two, B.Served(v)), two, B.Served(v), v2, u, b, p, l, lp, read.two(as, as2, g, r, e, w, z, v, cs, 34, x, x2, h, {==}), c4, links(as, g, r, e, w, z, v, cs, G.At.short(), 2, x, h, {==}, sh), p1), pages.back.of(B.Served(v), v2, u, 38, 2, read.two(as, as2, g, r, e, w, z, v, cs, 38, x, x2, h, {==}), p2)),
        ((both.back(4n, as, as2, g, r, e, w, z, v, cs, u, Nat.add(Sl.Slice.links(two), 96n), 4n, x, x2, h, whole.bulk(two), {==}, l4), Equal.trans(Maybe<&2, U32>, S.Link(B.Served(v), two, G.At.mode()), S.Link(v2, two, G.At.mode()), S.Link(u, two, G.At.mode()), read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, side.fits(g, r, e, w, z, v, cs, h), {==})), lm)),
          (long.back(two, B.Served(v), v2, u, b, p, l, (read.two(as, as2, g, r, e, w, z, v, cs, G.Reg.base(), x, x2, h, {==}), read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, side.fits(g, r, e, w, z, v, cs, h), {==}))), pg, g1), (arrays.back(B.Served(v), v2, u, wide.other(v, b, p, 2, {==}, {==}), g2), Equal.trans(MB(), Mm.Buffers.at(B.Served(v), 3), Mm.Buffers.at(v2, 3), Mm.Buffers.at(u, 3), wide.other(v, b, p, 3, {==}, {==}), e3))))))))

# LEMMA: so the Road goes on from the longer memory
def road.wide(k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +b: Mm.Buffer, +p: U32, +h: Side(g, r, e, w, z, v, cs), +l: Long(B.Served(v), Acts.do(Wide(b, p), v), b, p), +z1: S.Control.is(B.Served(v), 0, 0),
  +z2: S.Control.is(Acts.do(Wide(b, p), v), 0, 0), +pg: Up.Paged(U32.mul(p, 16384)), +lp: S.Yes(U32.is_lt(p, 65536)), +c4: S.Control.is(Acts.do(Wide(b, p), v), 4, p), +sh: S.Link.is(v, N.Prog.two(g), G.At.short(), 2), road: B.Road(k, dr, g, fx, s, False{}, o, xs, z, B.Served(v))) -> B.Road(k, dr, g, fx, s, False{}, o, xs, z, Acts.do(Wide(b, p), v)):
  match k road:
    case 0n x:
      x
    case 1n+q Tuple{t, f}:
      (t, +u => n => f(u)(near.back(g, r, e, w, z, v, cs, u, b, p, h, l, z1, z2, pg, lp, c4, sh, n)))

def buffer.of(m: MB(), +n: U32, +em: {W.Size.of(m) == Some{n} : Maybe<&2, U32>}) -> Sigma<&2, &2, Mm.Buffer, b => {m == Some{b} : MB()}>:
  match m em:
    case None{} e:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, b => {None{} == Some{b} : MB()}>, n, e)
    case Some{+b} _:
      (b, {==})

def there(+v: Mm.Buffers, h: B.Memory(v)) -> Sigma<&2, &2, Mm.Buffer, b => {Mm.Buffers.at(v, 1) == Some{b} : MB()}>:
  (+n, (s, _)) = h
  buffer.of(Mm.Buffers.at(v, 1), n, s)

def paged(+v: Mm.Buffers, +b: Mm.Buffer, +eb: {Mm.Buffers.at(v, 1) == Some{b} : MB()}, h: B.Memory(v)) -> Up.Paged(Mm.Buffer.size(b)):
  (+n, (s, p)) = h
  %Equal.sym(U32, Mm.Buffer.size(b), n, K.some.inj(U32, Mm.Buffer.size(b), n, Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(b)}, W.Size(v, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{Mm.Buffer.size(b)}, size.at(v, 1, b, eb)), s))) : Up.Paged(_)
  p

# the count of watched frames is in the memory that there was
def count.more(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +b: Mm.Buffer, +p: U32, +i: All(More(1, b, p)), +h: Side(g, r, e, w, z, v, cs), l: Long(v, Acts.do(More(1, b, p), v), b, p), c: B.Count.zero(v)) -> B.Count.zero(Acts.do(More(1, b, p), v)):
  match c:
    case Inl{y}:
      Inl{words(More(1, b, p), g, r, e, w, z, v, cs, G.Reg.start(), 0, i, h, {==}, y)}
    case Inr{Tuple{y, Tuple{m, q}}}:
      Inr{(words(More(1, b, p), g, r, e, w, z, v, cs, G.Reg.base(), G.Start.bytes(), i, h, {==}, y), (long.read(v, Acts.do(More(1, b, p), v), b, p, l, 128, 0, m), arrays.there(v, Acts.do(More(1, b, p), v), Equal.trans(MB(), Mm.Buffers.at(Acts.do(More(1, b, p), v), 2), Mm.Buffers.at(Mm.Buffers.with(v, 1, Page(b, p)), 2), Mm.Buffers.at(v, 2), other(Mm.Buffers.with(v, 1, Page(b, p)), 4, p, 2, {==}), W.with.other(v, 1, Page(b, p), 2, {==})), q)))}

def grow.root(+cs: Mm.Buffers, +b: Mm.Buffer, +n: U32, +x: Maybe<&2, Nat>, +most: U32, e: {Mm.Buffers.at(cs, 1) == Some{b} : MB()}) -> {Sv.Spirv.grow(cs, 1, n, x, most) == Some{Acts.do(More(1, b, Grown(x, n, most, b)), cs)} : MS()}:
  Equal.trans(MS(), Sv.Spirv.grow(cs, 1, n, x, most), Some{Sv.Spirv.with_pages(cs, 1, b, Grown(x, n, most, b))}, Some{Acts.do(More(1, b, Grown(x, n, most, b)), cs)}, Equal.cong(MB(), MS(), m => Grow(cs, 1, n, x, most, m), Mm.Buffers.at(cs, 1), Some{b}, e),
    Equal.cong(Mm.Buffers, MS(), y => Some{y}, Sv.Spirv.with_pages(cs, 1, b, Grown(x, n, most, b)), Acts.do(More(1, b, Grown(x, n, most, b)), cs), pages.acts(b, cs, 1, Grown(x, n, most, b))))

def own.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +n: U32, +b: Mm.Buffer, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Side(g, r, e, w, z, v, cs),
  +eb: {Mm.Buffers.at(v, 1) == Some{b} : MB()}, +mem: B.Memory(v), c: B.Count.zero(v), a: S.Link.is(v, N.Prog.two(g), G.At.asks(), 0), +sh: S.Link.is(v, N.Prog.two(g), G.At.short(), 2), road: B.Road(k, dr, g, fx, s, False{}, o, xs, z, B.Served(v))) -> Fed(k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, 1, n, x, most)):
  +p = Grown(x, n, most, b)
  +i : All(More(1, b, p)) = ({==}, ({==}, Unit{}))
  +lg = {Pg.grown(x, Mm.Buffer.size(b), n, most, paged(v, b, eb, mem), hm) : K.P2(Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))), Up.Paged(U32.mul(p, 16384)))}
  +le = {K.p2.fst(Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))), Up.Paged(U32.mul(p, 16384)), lg) : Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384)))}
  +u = Acts.do(More(1, b, p), v)
  +side2 = {sides(More(1, b, p), g, r, e, w, z, v, cs, i, h) : Side(g, r, e, w, z, u, Acts.do(More(1, b, p), cs))}
  %Equal.sym(MS(), Sv.Spirv.grow(cs, 1, n, x, most), Some{Acts.do(More(1, b, p), cs)}, grow.root(cs, b, n, x, most, Equal.trans(MB(), Mm.Buffers.at(cs, 1), Mm.Buffers.at(v, 1), Some{b}, Equal.sym(MB(), Mm.Buffers.at(v, 1), Mm.Buffers.at(cs, 1), memory.same(v, cs, N.Prog.two(g), side.view(g, r, e, w, z, v, cs, h))), eb))) : Fed(k, dr, g, fx, s, r, e, w, o, xs, _)
  (k, (K.le.refl(k), more(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, False{}, 1, b, x, n, most, {==}, {==}, hm, eb, h, mem, mem, Inr{(a, {==})}, Inl{{==}},
    count.more(g, r, e, w, z, v, cs, b, p, i, h, (eb, (Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(Mm.Buffers.with(v, 1, Page(b, p)), 1), Some{Page(b, p)}, other(Mm.Buffers.with(v, 1, Page(b, p)), 4, p, 1, {==}), W.with.same(v, 1, Page(b, p))), le)), c),
    road.wide(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, b, p, h, wide.long(v, b, p, eb, le), zero.read(v, view.in(g, r, e, w, z, v, cs, h, 0, {==})), zero.read(u, view.in(g, r, e, w, z, u, Acts.do(More(1, b, p), cs), side2, 0, {==})), K.p2.snd(Gc.Le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(U32.mul(p, 16384))), Up.Paged(U32.mul(p, 16384)), lg), more.low(v, 1, b, x, n, most, eb, hm, mem), more.four(g, r, e, w, z, v, cs, 1, b, p, i, h), sh, road))))

# A word of the first five that the program does not look at
# ---------------------------------------------------------

def Quiet.act(a: A.Act) -> Data:
  match a:
    case A.Act.word{i, _}:
      S.Yes(U32.is_lt(i, 5))
    case A.Act.buffer{_, _}:
      Empty

# the status and the word 4 are as they were, and so are the words of an open question
def Low.same(+keep: Bool, +v: Mm.Buffers, +v2: Mm.Buffers) -> Data:
  Gc.And({Me.Read(v, 0, 0) == Me.Read(v2, 0, 0) : Maybe<&2, U32>}, Gc.And({Me.Read(v, 0, 4) == Me.Read(v2, 0, 4) : Maybe<&2, U32>}, Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, v, 0, 3n, v2, 0, 3n))))

def act.is(a: A.Act, h: Quiet.act(a)) -> Is(a):
  match a h:
    case A.Act.word{_, _} l:
      l
    case A.Act.buffer{+b, _} no:
      never({U32.is_eq(0, b) == False{} : Bool}, no)

def act.other(a: A.Act, +v: Mm.Buffers, +c: U32, +o: {U32.is_eq(c, 0) == False{} : Bool}, h: Quiet.act(a)) -> {Mm.Buffers.at(v, c) == Mm.Buffers.at(A.Act.do(a, v), c) : MB()}:
  match a h:
    case A.Act.word{+i, +x} _:
      Equal.sym(MB(), Mm.Buffers.at(Sv.Spirv.with_control(v, i, x), c), Mm.Buffers.at(v, c), other(v, i, x, c, o))
    case A.Act.buffer{+b, +d} no:
      never({Mm.Buffers.at(v, c) == Mm.Buffers.at(Mm.Buffers.with(v, b, d), c) : MB()}, no)

def memory.words.back(n: Nat, +two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +s: Same.cap(two, v, v2), +e: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(v2, 1) : MB()}, h: B.Memory.words(n, two, v2, u)) -> B.Memory.words(n, two, v, u):
  match n h:
    case 0n _:
      Unit{}
    case 1n++q Tuple{x, rest}:
      (at.back(two, v, v2, u, q, s, Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, Gr.U(q))), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), e), x), memory.words.back(q, two, v, v2, u, s, e, rest))

def memory.back(+two: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +s: Same.cap(two, v, v2), +e: {Mm.Buffers.at(v, 1) == Mm.Buffers.at(v2, 1) : MB()}, g: B.Memory.near(two, v2, u)) -> B.Memory.near(two, v, u):
  match g:
    case Inl{x}:
      Inl{Equal.trans(MB(), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), Mm.Buffers.at(u, 1), e, x)}
    case Inr{Tuple{+n, Tuple{z, Tuple{+y, w}}}}:
      +es = {Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), e) : {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}}
      Inr{(n, (Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(v2, 1), Some{n}, es, z), (sized.back(v, v2, u, 1, es, y), memory.words.back(U32.to_nat(n), two, v, v2, u, s, e, w))))}

def both.trans(n: Nat, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +i: Nat, a: S.Words.both(n, v, 0, i, v2, 0, i), b: S.Words.both(n, v2, 0, i, u, 0, i)) -> S.Words.both(n, v, 0, i, u, 0, i):
  match n a b:
    case 0n _ _:
      Unit{}
    case 1n++q Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(Nat.add(i, q))), Me.Read(v2, 0, Gr.U(Nat.add(i, q))), Me.Read(u, 0, Gr.U(Nat.add(i, q))), x, y), both.trans(q, v, v2, u, i, xs, ys))

def low.back(keep: Bool, +v: Mm.Buffers, +v2: Mm.Buffers, +u: Mm.Buffers, +es: {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}, l: Gc.Alt({keep == False{} : Bool}, S.Words.both(2n, v, 0, 3n, v2, 0, 3n)), k: Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v2, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v2, u, 1))))) ->
  Gc.Alt({keep == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1)))):
  match l k:
    case Inl{e} _:
      Inl{e}
    case Inr{_} Inl{e}:
      Inl{e}
    case Inr{a} Inr{Tuple{b, Tuple{z, y}}}:
      Inr{(both.trans(2n, v, v2, u, 3n, a, b), (z, Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v2, 1), W.Size(v, 1), y, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), W.Size(v2, 1), es))))}

# LEMMA: what may come after such an act may come before it
def near.act(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +u: Mm.Buffers, +keep: Bool, +a: A.Act, +q: Quiet.act(a), +h: Side(g, r, e, w, z, v, cs), low: Low.same(keep, v, A.Act.do(a, v)), n: B.Near(keep, N.Prog.two(g), A.Act.do(a, v), u)) -> B.Near(keep, N.Prog.two(g), v, u):
  (f0, (+f4, f1)) = low
  ((e0, sz), (k, ((a1, (a2, a3)), ((p1, p2), ((l4, lm), (g1, (g2, e3))))))) = n
  +as : Acts() = [a]
  +as2 : Acts() = Nil{}
  +two = N.Prog.two(g)
  +x : All(as) = (act.is(a, q), Unit{})
  +x2 : All(as2) = Unit{}
  +v2 = A.Act.do(a, v)
  +es = {Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(v, 1), Mm.Buffers.at(v2, 1), act.other(a, v, 1, {==}, q)) : {W.Size(v, 1) == W.Size(v2, 1) : Maybe<&2, U32>}}
  ((Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Me.Read(v2, 0, 0), Me.Read(u, 0, 0), f0, e0), B.size.back(v, v2, u, 0, acts.size(as2, as, g, r, e, w, z, v, cs, x2, x, h), sz)),
    (low.back(keep, v, v2, u, es, f1, k), ((both.back(18n, as, as2, g, r, e, w, z, v, cs, u, 16n, 18n, x, x2, h, ({==}, {==}), {==}, a1), (both.back(3n, as, as2, g, r, e, w, z, v, cs, u, 35n, 3n, x, x2, h, ({==}, {==}), {==}, a2),
        both.back(Nat.sub(Sl.Slice.links(two), 39n), as, as2, g, r, e, w, z, v, cs, u, 39n, Nat.sub(Sl.Slice.links(two), 39n), x, x2, h, whole.regs(two), K.le.refl(Nat.sub(Sl.Slice.links(two), 39n)), a3))),
      ((count.back(B.Told.all(two, v2), B.Told.all(two, v), v, v2, u, read.two(as, as2, g, r, e, w, z, v, cs, 34, x, x2, h, {==}), es, t => told.back(two, v, v2, read.two(as, as2, g, r, e, w, z, v, cs, 34, x, x2, h, {==}), f4, read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.short()), x, x2, h, A.link.far(G.At.short(), two, side.fits(g, r, e, w, z, v, cs, h), {==})), t), p1), pages.back.of(v, v2, u, 38, 2, read.two(as, as2, g, r, e, w, z, v, cs, 38, x, x2, h, {==}), p2)),
        ((both.back(4n, as, as2, g, r, e, w, z, v, cs, u, Nat.add(Sl.Slice.links(two), 96n), 4n, x, x2, h, whole.bulk(two), {==}, l4), Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.mode()), S.Link(v2, two, G.At.mode()), S.Link(u, two, G.At.mode()), read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, side.fits(g, r, e, w, z, v, cs, h), {==})), lm)),
          (memory.back(two, v, v2, u, (read.two(as, as2, g, r, e, w, z, v, cs, G.Reg.base(), x, x2, h, {==}), read.two(as, as2, g, r, e, w, z, v, cs, U32.add(Gr.U(Sl.Slice.links(two)), G.At.mode()), x, x2, h, A.link.far(G.At.mode(), two, side.fits(g, r, e, w, z, v, cs, h), {==}))), act.other(a, v, 1, {==}, q), g1), (arrays.back(v, v2, u, act.other(a, v, 2, {==}, q), g2), Equal.trans(MB(), Mm.Buffers.at(v, 3), Mm.Buffers.at(v2, 3), Mm.Buffers.at(u, 3), act.other(a, v, 3, {==}, q), e3))))))))

# LEMMA: so the Road goes on after it
def road.act(k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +a: A.Act, +q: Quiet.act(a), +h: Side(g, r, e, w, z, v, cs), +low: Low.same(keep, v, A.Act.do(a, v)),
  road: B.Road(k, dr, g, fx, s, keep, o, xs, z, v)) -> B.Road(k, dr, g, fx, s, keep, o, xs, z, A.Act.do(a, v)):
  match k road:
    case 0n x:
      x
    case 1n+p Tuple{t, f}:
      (t, +u => n => f(u)(near.act(g, r, e, w, z, v, cs, u, keep, a, q, h, low, n)))

# Each status
# -----------

def Done(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, +o: B.Says, +xs: Md.Bytes(), +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32) -> Type:
  B.Host.fits(n, o, dr, g, s, B.Host.said(cs)) & Answer(k, dr, g, fx, s, r, e, w, Host.does(n, cs, o, xs, x, most))

# the question is not for pages
def open.calm(+two: Nat, +v: Mm.Buffers, +q: U32, +n: {U32.is_eq(q, 4) == False{} : Bool}, s: B.Short.is(two, v, False{}), h: B.Asks.open(two, v, q)) -> Calm(two, v):
  match h:
    case Tuple{+x, Tuple{l, Inl{Tuple{+z, _}}}}:
      ((%z : S.Link.is(v, two, G.At.asks(), _); l), s)
    case Tuple{+x, Tuple{l, Inr{Tuple{_, Tuple{+e, _}}}}}:
      Sc.no(U32.is_eq(q, 4), Calm(two, v), (%Equal.sym(U32, q, 4, e) : {U32.is_eq(_, 4) == True{} : Bool}; {==}), n)

def said.of(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +y: List<&2, Word(8n)>, +h: Side(g, r, e, w, z, v, cs), q: B.Saying(v, y)) -> {B.Host.said(cs) == Some{y} : Maybe<&2, List<&2, Word(8n)>>}:
  (+a, (+n, ((h3, h4), e1))) = q
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), a, asked(g, r, e, w, z, v, cs, h, 3, a, h3)) : {Sv.Spirv.said(cs, _, Sv.Spirv.control(cs, 4)) == Some{y} : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : {Sv.Spirv.said(cs, a, _) == Some{y} : Maybe<&2, List<&2, Word(8n)>>}
  %memory.same(v, cs, N.Prog.two(g), side.view(g, r, e, w, z, v, cs, h)) : {Maybe.bind(&2, Mm.Buffer, List<&2, Word(8n)>, _, b => Sv.Spirv.read(b, a, n)) == Some{y} : Maybe<&2, List<&2, Word(8n)>>}
  e1

# what the first lane was asked for, and what the program asked for, is the same buffer
def open.asking(+two: Nat, +v: Mm.Buffers, +q: U32, +a: U32, +c: S.Control.is(v, 3, a), s: B.Short.is(two, v, False{}), h: B.Asks.open(two, v, q)) -> Asking(two, v, a):
  match h:
    case Tuple{+x, Tuple{l, Inl{Tuple{z, _}}}}:
      Inl{(s, (x, (l, Inl{z})))}
    case Tuple{+x, Tuple{l, Inr{Tuple{_, Tuple{_, d}}}}}:
      Inl{(s, (x, (l, Inr{K.some.inj(U32, x, a, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(v, 0, 3), Some{a}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 3), Some{x}, d), c))})))}

def asks.pages(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +q: U32, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), short: B.Short.is(N.Prog.two(g), v, False{}), op: B.Asks.open(N.Prog.two(g), v, q),
  five: S.Control.is(v, 5, 0), t: Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(v, a)), B.Asked(v, a, n)), Gc.And({Sv.Spirv.grow(v, a, n, x, most) == Some{u} : MS()}, B.Count.zero(u))) & B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))>>>) ->
  Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, Sv.Spirv.control(cs, 3), Sv.Spirv.control(cs, 4), x, most)):
  (+a, (+n, (+u, ((((+h0, +wh), (+h3, h4)), (+eg, c)), road)))) = t
  +l3 = {pick.true(U32.is_lt(a, 3), Grow(v, a, n, x, most, Mm.Buffers.at(v, a)), u, eg) : S.Yes(U32.is_lt(a, 3))}
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), a, asked(g, r, e, w, z, v, cs, h, 3, a, h3)) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, _, Sv.Spirv.control(cs, 4), x, most))
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : Fed(1n+k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, a, _, x, most))
  pages(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, a, n, u, x, most, h0, l3, hm, Sv.Spirv.grow(cs, a, n, x, most), h, wh, mem, open.asking(N.Prog.two(g), v, q, a, h3, short, op), five,
    grow(v, cs, a, n, x, most, u, shared(a, v, cs, N.Prog.two(g), h0, l3, side.view(g, r, e, w, z, v, cs, h)), eg), c, road)

def not.four.if(b: Bool, +q: U32, +n: Nat, e: {U32.to_nat(q) == n : Nat}, h: {Nat.is_eq(n, 4n) == False{} : Bool}, eb: {U32.is_eq(q, 4) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(Nat.is_eq(n, 4n), {True{} == False{} : Bool}, (%e : {Nat.is_eq(_, 4n) == True{} : Bool}; %Equal.sym(U32, q, 4, Q.eq.of(q, 4, eb)) : {Nat.is_eq(U32.to_nat(_), 4n) == True{} : Bool}; {==}), h)

def not.four(+q: U32, +n: Nat, e: {U32.to_nat(q) == n : Nat}, h: {Nat.is_eq(n, 4n) == False{} : Bool}) -> {U32.is_eq(q, 4) == False{} : Bool}:
  not.four.if(U32.is_eq(q, 4), q, n, e, h, {==})

def asks.input(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), calm: Calm(N.Prog.two(g), v), five: S.Control.is(v, 5, 0),
  t: B.Road.at(Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 1n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 1n, o, xs, cs, x, most):
  match o t:
    case B.Says.wants{} f:
      (Unit{}, input(k, dr, g, fx, s, r, e, w, xs, z, v, cs, h, mem, calm, five, f))
    case B.Says.has{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 1n, B.Says.has{}, xs, cs, x, most), no)
    case B.Says.gives{+y} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 1n, B.Says.gives{y}, xs, cs, x, most), no)

def asks.halt(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Side(g, r, e, w, z, v, cs), t: B.Road.at(Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 2n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 2n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.halt{+out}} f:
      (said.of(g, r, e, w, z, v, cs, out, h, f), Unit{})
    case B.Says.gives{Fs.Turn.ask{+req, +f}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.ask{req, f}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.none{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.none{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 2n, B.Says.has{}, xs, cs, x, most), no)

# the host has the request
def asks.says(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Calm(N.Prog.two(g), v), road: B.Road(k, dr, g, fx, s, False{}, B.Says.wants{}, xs, z, B.Served(v))) ->
  Answer(1n+k, dr, g, fx, s, r, e, w, B.Served.on{B.Says.wants{}, xs, B.Served(cs)}):
  (k, (K.lt.weak(k, 1n+k, K.le.lt(k, 1n+k, K.le.refl(1n+k))), ready(k, B.Says.wants{}, dr, g, fx, s, r, e, w, xs, z, v, cs, False{}, calm.told(N.Prog.two(g), B.Served(v), calm.acts([Zero()], g, r, e, w, z, v, cs, ({==}, Unit{}), h, calm)), Inl{{==}}, mem, c, h, road)))

def asks.ask(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), calm: Calm(N.Prog.two(g), v),
  t: B.Road.at(Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 3n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 3n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.ask{+req, +f}} Tuple{y, road}:
      (said.of(g, r, e, w, z, v, cs, req, h, y), asks.says(k, dr, g, fx, s, r, e, w, xs, z, v, cs, h, mem, c, calm, road))
    case B.Says.gives{Fs.Turn.halt{+out}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.halt{out}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.none{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.none{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 3n, B.Says.has{}, xs, cs, x, most), no)

def asks.none(o: B.Says, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, t: B.Road.at(Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 6n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 6n, o, xs, cs, x, most):
  match o t:
    case B.Says.gives{Fs.Turn.none{}} _:
      (Unit{}, Unit{})
    case B.Says.gives{Fs.Turn.halt{+out}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.halt{out}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.ask{+req, +f}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.ask{req, f}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.wrong{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.wrong{}}, xs, cs, x, most), no)
    case B.Says.gives{Fs.Turn.more{}} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.gives{Fs.Turn.more{}}, xs, cs, x, most), no)
    case B.Says.wants{} no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 6n, B.Says.wants{}, xs, cs, x, most), no)
    case B.Says.has{} f:
      (f, Unit{})

def go(n: Nat, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +q: U32, +eq: {U32.to_nat(q) == 1n+n : Nat}, +h: Side(g, r, e, w, z, v, cs),
  mem: B.Memory(v), c: B.Count.zero(v), short: B.Short.is(N.Prog.two(g), v, False{}), op: B.Asks.open(N.Prog.two(g), v, q), five: S.Control.is(v, 5, 0), t: B.Road.at(Later(k, dr, g, fx, s), dr, g, fx, s, xs, z, v, 1n+n, o)) -> Done(1n+k, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most):
  match n eq t:
    case 0n +e1 f:
      asks.input(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, mem, open.calm(N.Prog.two(g), v, q, not.four(q, 1n, e1, {==}), short, op), five, f)
    case 1n _ f:
      asks.halt(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, f)
    case 2n +e1 f:
      asks.ask(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, h, mem, c, open.calm(N.Prog.two(g), v, q, not.four(q, 3n, e1, {==}), short, op), f)
    case 3n _ f:
      (Unit{}, asks.pages(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, q, h, mem, short, op, five, (%em : Sigma<U32, a => Sigma<U32, n => Sigma<Mm.Buffers, u => Gc.And(Gc.And(Gc.And(S.Yes(U32.is_lt(0, a)), B.Whole(v, a)), B.Asked(v, a, n)), Gc.And({Sv.Spirv.grow(v, a, n, x, _) == Some{u} : MS()}, B.Count.zero(u))) & B.Road(k, dr, g, fx, s, True{}, o, xs, z, B.Served(u))>>>; f(x)(gv))))
    case 4n _ f:
      (f, Unit{})
    case 5n _ f:
      asks.none(o, k, dr, g, fx, s, r, e, w, xs, z, v, cs, x, most, f)
    case 6n++p _ no:
      never(Done(1n+k, dr, g, fx, s, r, e, w, 7n+p, o, xs, cs, x, most), no)

# the status is 0: the host only starts the next dispatch
def rests(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), st: S.Control.is(v, 0, 0), calm: Calm(N.Prog.two(g), v),
  road: B.Road(k, dr, g, fx, s, False{}, o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, 0n, o, xs, cs, x, most):
  (Unit{}, (k, (K.le.refl(k), ready(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, False{}, calm.told(N.Prog.two(g), B.Served(v), calm.acts([Zero()], g, r, e, w, z, v, cs, ({==}, Unit{}), h, calm)), Inl{{==}}, mem, c, h,
    road.act(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, False{}, Zero(), {==}, h, (Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{0}, Me.Read(B.Served(v), 0, 0), st, Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(v), 0, 0), Some{0}, zero.read(v, view.in(g, r, e, w, z, v, cs, h, 0, {==})))), (Equal.sym(Maybe<&2, U32>, Me.Read(B.Served(v), 0, 4), Me.Read(v, 0, 4), Wh.kept(v, 0, 0, 4, view.in(g, r, e, w, z, v, cs, h, 0, {==}), {==})), Inl{{==}})), road)))))

def Keep(+q: U32) -> Bool:
  Bool.not(U32.is_eq(q, 0))

def by.steps(k: Nat, +n: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +q: U32, +eq: {U32.to_nat(q) == 1n+n : Nat}, +ek: {Keep(q) == True{} : Bool}, +ev: {Sv.Spirv.control(v, 0) == q : U32},
  +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), +short: B.Short.is(N.Prog.two(g), v, False{}), op: B.Asks.open(N.Prog.two(g), v, q), +five: S.Control.is(v, 5, 0), road: B.Road(k, dr, g, fx, s, True{}, o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most):
  match k road:
    case 0n no:
      never(Done(0n, dr, g, fx, s, r, e, w, 1n+n, o, xs, cs, x, most), no)
    case 1n++p Tuple{_, f}:
      go(n, p, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, q, eq, h, mem, c, short, op, five,
        (%Equal.trans(Nat, B.Status(v), U32.to_nat(q), 1n+n, Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(v, 0), q, ev), eq) : B.Road.at(Later(p, dr, g, fx, s), dr, g, fx, s, xs, z, v, _, o); f(v)(near.refl(True{}, N.Prog.two(g), v, short, Inr{five}))))

def keep.if(b: Bool, +q: U32, +n: Nat, +eq: {U32.to_nat(q) == 1n+n : Nat}, eb: {U32.is_eq(q, 0) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(Nat.is_eq(1n+n, 0n), {True{} == False{} : Bool}, (%eq : {Nat.is_eq(_, 0n) == True{} : Bool}; %Equal.sym(U32, q, 0, Q.eq.of(q, 0, eb)) : {Nat.is_eq(U32.to_nat(_), 0n) == True{} : Bool}; {==}), {==})

def keep.yes(+q: U32, +n: Nat, +eq: {U32.to_nat(q) == 1n+n : Nat}) -> {Keep(q) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(q, 0), False{}, keep.if(U32.is_eq(q, 0), q, n, eq, {==})) : {Bool.not(_) == True{} : Bool}
  {==}

def kept.yes(+q: U32, +v: Mm.Buffers, e: {Keep(q) == True{} : Bool}, h: B.Kept(Keep(q), v)) -> S.Control.is(v, 5, 0):
  match h:
    case Inl{n}:
      Sc.no(Keep(q), S.Control.is(v, 5, 0), e, n)
    case Inr{z}:
      z

# the program has the status q
def by.status(n: Nat, +k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +q: U32, +eq: {U32.to_nat(q) == n : Nat}, +st: S.Control.is(v, 0, q),
  +h: Side(g, r, e, w, z, v, cs), mem: B.Memory(v), c: B.Count.zero(v), short: B.Short.is(N.Prog.two(g), v, False{}), op: B.Asks.open(N.Prog.two(g), v, q), kept: B.Kept(Keep(q), v), road: B.Road(k, dr, g, fx, s, Keep(q), o, xs, z, v)) -> Done(k, dr, g, fx, s, r, e, w, n, o, xs, cs, x, most):
  match n eq:
    case 0n +e0:
      +q0 : {q == 0 : U32} = Equal.trans(U32, q, U32.from_nat(U32.to_nat(q)), 0, Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, Na.from.to(q)), Equal.cong(Nat, U32, m => U32.from_nat(m), U32.to_nat(q), 0n, e0))
      rests(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, h, mem, c, (%q0 : S.Control.is(v, 0, _); st), open.calm(N.Prog.two(g), v, 0, {==}, short, (%q0 : B.Asks.open(N.Prog.two(g), v, _); op)), (%q0 : B.Road(k, dr, g, fx, s, Keep(_), o, xs, z, v); road))
    case 1n++m +e1:
      +ek = {keep.yes(q, m, e1) : {Keep(q) == True{} : Bool}}
      by.steps(k, m, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, q, e1, ek, control(v, 0, q, st), h, mem, c, short, op, kept.yes(q, v, ek, kept), (%ek : B.Road(k, dr, g, fx, s, _, o, xs, z, v); road))

# the first lane has asked
def by.own(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +n: U32, +h3: S.Control.is(v, 3, 1), +h4: S.Control.is(v, 4, n),
  +h: Side(g, r, e, w, z, v, cs), +mem: B.Memory(v), c: B.Count.zero(v), a: S.Link.is(v, N.Prog.two(g), G.At.asks(), 0), +sh: S.Link.is(v, N.Prog.two(g), G.At.short(), 2), road: B.Road(k, dr, g, fx, s, False{}, o, xs, z, B.Served(v)), t: Sigma<&2, &2, Mm.Buffer, b => {Mm.Buffers.at(v, 1) == Some{b} : MB()}>) -> Done(k, dr, g, fx, s, r, e, w, 4n, o, xs, cs, x, most):
  (+b, +eb) = t
  %Equal.sym(U32, Sv.Spirv.control(cs, 3), 1, asked(g, r, e, w, z, v, cs, h, 3, 1, h3)) : Unit & Fed(k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, _, Sv.Spirv.control(cs, 4), x, most))
  %Equal.sym(U32, Sv.Spirv.control(cs, 4), n, asked(g, r, e, w, z, v, cs, h, 4, n, h4)) : Unit & Fed(k, dr, g, fx, s, r, e, w, o, xs, Sv.Spirv.grow(cs, 1, _, x, most))
  (Unit{}, own.of(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, n, b, x, most, hm, h, eb, mem, c, a, sh, road))

def Now(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32) -> Type:
  Done(k, dr, g, fx, s, r, e, w, B.Status(cs), o, xs, cs, x, most)

def status.at(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +h: Side(g, r, e, w, z, v, cs), +q: U32, c: S.Control.is(v, 0, q)) -> {U32.to_nat(q) == B.Status(cs) : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), q, Sv.Spirv.control(cs, 0), Equal.sym(U32, Sv.Spirv.control(cs, 0), q, asked(g, r, e, w, z, v, cs, h, 0, q, c)))

# who asked
def by.now(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), +h: Side(g, r, e, w, z, v, cs), +mem: B.Memory(v), +c: B.Count.zero(v),
  n: B.Root.now(False{}, k, dr, g, fx, s, o, xs, z, v)) -> Now(k, dr, g, fx, s, r, e, w, o, xs, cs, x, most):
  match n:
    case Inl{Tuple{Tuple{short, Tuple{+q, Tuple{+st, Tuple{kept, op}}}}, road}}:
      %status.at(g, r, e, w, z, v, cs, h, q, st) : Done(k, dr, g, fx, s, r, e, w, _, o, xs, cs, x, most)
      by.status(U32.to_nat(q), k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, q, {==}, st, h, mem, c, short, op, kept, (%control(v, 0, q, st) : B.Road(k, dr, g, fx, s, Keep(_), o, xs, z, v); road))
    case Inr{Tuple{Tuple{Tuple{+sh, Tuple{+st, Tuple{_, Tuple{+m, Tuple{+h3, +h4}}}}}, a}, road}}:
      %status.at(g, r, e, w, z, v, cs, h, 4, st) : Done(k, dr, g, fx, s, r, e, w, _, o, xs, cs, x, most)
      by.own(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, m, h3, h4, h, mem, c, a, sh, road, there(v, mem))

def settled(+k: Nat, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +cs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +em: {B.Driver.most(dr) == most : U32}, +gv: B.Driver.gives(dr, x), h: Body(False{}, k, o, dr, g, fx, s, r, e, w, xs, cs)) -> Now(k, dr, g, fx, s, r, e, w, o, xs, cs, x, most):
  ((+v, (+z, ((+a, (+b, (+q, (+m, +c)))), n))), +t) = h
  by.now(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, x, most, hm, em, gv, (a, (b, (q, t))), m, c, n)

# Without the marks
# -----------------

def Plain(h: B.Served.to) -> B.Served.to:
  match h:
    case B.Served.on{o, xs, bs}:
      B.Served.on{o, xs, Mm.Buffers.settle(bs)}
    case B.Served.end{}:
      B.Served.end{}
    case B.Served.bad{}:
      B.Served.bad{}

def on.plain(m: MS(), +o: B.Says, +xs: Md.Bytes()) -> {Host.on(Se.Still(m), o, xs) == Plain(Host.on(m, o, xs)) : B.Served.to}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      Equal.cong(Mm.Buffers, B.Served.to, y => B.Served.on{o, xs, y}, B.Served(Mm.Buffers.settle(w)), Mm.Buffers.settle(B.Served(w)), Se.with_control(w, 0, 0))

def pick.plain(b: Bool, +h: B.Served.to, +i: B.Served.to, e: {h == Plain(i) : B.Served.to}) -> {Bool.pick(B.Served.to, b, h, B.Served.end{}) == Plain(Bool.pick(B.Served.to, b, i, B.Served.end{})) : B.Served.to}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def put.plain(+bs: Mm.Buffers, +a: U32, +n: U32, +x: List<&2, Word(8n)>, +o: B.Says, +xs: Md.Bytes()) -> {Host.on(Sv.Spirv.put(Mm.Buffers.settle(bs), a, n, x), o, xs) == Plain(Host.on(Sv.Spirv.put(bs, a, n, x), o, xs)) : B.Served.to}:
  %Equal.sym(MS(), Sv.Spirv.put(Mm.Buffers.settle(bs), a, n, x), Se.Still(Sv.Spirv.put(bs, a, n, x)), Se.put(bs, a, n, x)) : {Host.on(_, o, xs) == Plain(Host.on(Sv.Spirv.put(bs, a, n, x), o, xs)) : B.Served.to}
  on.plain(Sv.Spirv.put(bs, a, n, x), o, xs)

def input.plain(xs: Md.Bytes(), +bs: Mm.Buffers, +a: U32, +n: U32) -> {Host.input(Mm.Buffers.settle(bs), a, n, xs) == Plain(Host.input(bs, a, n, xs)) : B.Served.to}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      pick.plain(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), Host.on(Sv.Spirv.put(Mm.Buffers.settle(bs), a, n, x), B.Wants(x, n), B.Inputs(x, n, rest)), Host.on(Sv.Spirv.put(bs, a, n, x), B.Wants(x, n), B.Inputs(x, n, rest)), put.plain(bs, a, n, x, B.Wants(x, n), B.Inputs(x, n, rest)))

def grow.plain(+bs: Mm.Buffers, +a: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +o: B.Says, +xs: Md.Bytes()) -> {Host.on(Sv.Spirv.grow(Mm.Buffers.settle(bs), a, n, x, most), o, xs) == Plain(Host.on(Sv.Spirv.grow(bs, a, n, x, most), o, xs)) : B.Served.to}:
  %Equal.sym(MS(), Sv.Spirv.grow(Mm.Buffers.settle(bs), a, n, x, most), Se.Still(Sv.Spirv.grow(bs, a, n, x, most)), Se.grow(bs, a, n, x, most)) : {Host.on(_, o, xs) == Plain(Host.on(Sv.Spirv.grow(bs, a, n, x, most), o, xs)) : B.Served.to}
  on.plain(Sv.Spirv.grow(bs, a, n, x, most), o, xs)

def does.plain(n: Nat, +bs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32) -> {Host.does(n, Mm.Buffers.settle(bs), o, xs, x, most) == Plain(Host.does(n, bs, o, xs, x, most)) : B.Served.to}:
  match n:
    case 0n:
      Equal.cong(Mm.Buffers, B.Served.to, y => B.Served.on{o, xs, y}, B.Served(Mm.Buffers.settle(bs)), Mm.Buffers.settle(B.Served(bs)), Se.with_control(bs, 0, 0))
    case 1n:
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), Sv.Spirv.control(bs, 3), Se.control(bs, 3)) : {Host.input(Mm.Buffers.settle(bs), _, Sv.Spirv.control(Mm.Buffers.settle(bs), 4), xs) == Plain(Host.does(1n, bs, o, xs, x, most)) : B.Served.to}
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 4), Sv.Spirv.control(bs, 4), Se.control(bs, 4)) : {Host.input(Mm.Buffers.settle(bs), Sv.Spirv.control(bs, 3), _, xs) == Plain(Host.does(1n, bs, o, xs, x, most)) : B.Served.to}
      input.plain(xs, bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4))
    case 2n:
      {==}
    case 3n:
      Equal.cong(Mm.Buffers, B.Served.to, y => B.Served.on{B.Says.wants{}, xs, y}, B.Served(Mm.Buffers.settle(bs)), Mm.Buffers.settle(B.Served(bs)), Se.with_control(bs, 0, 0))
    case 4n:
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), Sv.Spirv.control(bs, 3), Se.control(bs, 3)) : {Host.on(Sv.Spirv.grow(Mm.Buffers.settle(bs), _, Sv.Spirv.control(Mm.Buffers.settle(bs), 4), x, most), o, xs) == Plain(Host.does(4n, bs, o, xs, x, most)) : B.Served.to}
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 4), Sv.Spirv.control(bs, 4), Se.control(bs, 4)) : {Host.on(Sv.Spirv.grow(Mm.Buffers.settle(bs), Sv.Spirv.control(bs, 3), _, x, most), o, xs) == Plain(Host.does(4n, bs, o, xs, x, most)) : B.Served.to}
      grow.plain(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most, o, xs)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n++p:
      {==}

def said.plain(+bs: Mm.Buffers) -> {B.Host.said(Mm.Buffers.settle(bs)) == B.Host.said(bs) : Maybe<&2, List<&2, Word(8n)>>}:
  %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 3), Sv.Spirv.control(bs, 3), Se.control(bs, 3)) : {Sv.Spirv.said(Mm.Buffers.settle(bs), _, Sv.Spirv.control(Mm.Buffers.settle(bs), 4)) == B.Host.said(bs) : Maybe<&2, List<&2, Word(8n)>>}
  %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(bs), 4), Sv.Spirv.control(bs, 4), Se.control(bs, 4)) : {Sv.Spirv.said(Mm.Buffers.settle(bs), Sv.Spirv.control(bs, 3), _) == B.Host.said(bs) : Maybe<&2, List<&2, Word(8n)>>}
  Se.said(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4))

def status.plain(+bs: Mm.Buffers) -> {B.Status(Mm.Buffers.settle(bs)) == B.Status(bs) : Nat}:
  Equal.cong(U32, Nat, y => U32.to_nat(y), Sv.Spirv.control(Mm.Buffers.settle(bs), 0), Sv.Spirv.control(bs, 0), Se.control(bs, 0))

# How many turns the next dispatch has
# ------------------------------------

def Turns(+t: U32) -> A.Act:
  A.Act.word{2, t}

def told.pages(+v: Mm.Buffers, +t: U32, +a: U32, +o: {U32.is_eq(a, 0) == False{} : Bool}, +i: W.In(v, 0, 2), h: B.Pages.said(v, a)) -> B.Pages.said(A.Act.do(Turns(t), v), a):
  (+p, (c, (lt, s))) = h
  (p, (Equal.trans(Maybe<&2, U32>, Me.Read(A.Act.do(Turns(t), v), 0, 4), Me.Read(v, 0, 4), Some{p}, Wh.kept(v, 2, t, 4, i, {==}), c),
    (lt, Equal.trans(Maybe<&2, U32>, W.Size(A.Act.do(Turns(t), v), a), W.Size(v, a), Some{U32.mul(p, 16384)}, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(A.Act.do(Turns(t), v), a), Mm.Buffers.at(v, a), other(v, 2, t, a, o)), s))))

def three(b: Bool, +x: U32, +e: {U32.is_eq(x, 0) == b : Bool}, +lt: S.Yes(U32.is_lt(x, 3)), +v: Mm.Buffers, +t: U32, +i: W.In(v, 0, 2), p: B.Pages.said(v, x)) -> Gc.Alt({x == 0 : U32}, Gc.And(S.Yes(U32.is_lt(x, 3)), B.Pages.said(A.Act.do(Turns(t), v), x))):
  match b:
    case True{}:
      Inl{Q.eq.of(x, 0, e)}
    case False{}:
      Inr{(lt, told.pages(v, t, x, e, i, p))}

def told.asks(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +i: W.In(v, 0, 2), +h: Side(g, r, e, w, z, v, cs), a: B.Asks.said(N.Prog.two(g), v)) -> B.Asks.said(N.Prog.two(g), A.Act.do(Turns(t), v)):
  match a:
    case Tuple{+x, Tuple{l, Inl{y}}}:
      (x, (links([Turns(t)], g, r, e, w, z, v, cs, G.At.asks(), x, ({==}, Unit{}), h, {==}, l), Inl{y}))
    case Tuple{+x, Tuple{l, Inr{Tuple{+lt, p}}}}:
      (x, (links([Turns(t)], g, r, e, w, z, v, cs, G.At.asks(), x, ({==}, Unit{}), h, {==}, l), three(U32.is_eq(x, 0), x, {==}, lt, v, t, i, p)))

def told.short(+g: N.Prog, +r: U32, +e: U32, +w: Nat, +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +i: W.In(v, 0, 2), +h: Side(g, r, e, w, z, v, cs), a: Gc.Alt(B.Short.is(N.Prog.two(g), v, False{}), B.Pages.said(v, 1))) ->
  Gc.Alt(B.Short.is(N.Prog.two(g), A.Act.do(Turns(t), v), False{}), B.Pages.said(A.Act.do(Turns(t), v), 1)):
  match a:
    case Inl{Tuple{+y, Tuple{l, n}}}:
      Inl{(y, (links([Turns(t)], g, r, e, w, z, v, cs, G.At.short(), y, ({==}, Unit{}), h, {==}, l), n))}
    case Inr{p}:
      Inr{told.pages(v, t, 1, {==}, i, p)}

def turns.kept(+keep: Bool, +t: U32, +v: Mm.Buffers, fine: A.Act.fine(Turns(t), v), h: B.Kept(keep, v)) -> B.Kept(keep, A.Act.do(Turns(t), v)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{z}:
      Inr{word(Turns(t), v, 5, 0, fine, {==}, z)}

def turns.memory(+t: U32, +v: Mm.Buffers, h: B.Memory(v)) -> B.Memory(A.Act.do(Turns(t), v)):
  memory.size(A.Act.do(Turns(t), v), v, Equal.cong(MB(), Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(A.Act.do(Turns(t), v), 1), Mm.Buffers.at(v, 1), other(v, 2, t, 1, {==})), h)

def turns.count(+t: U32, +v: Mm.Buffers, +fine: A.Act.fine(Turns(t), v), h: B.Count.zero(v)) -> B.Count.zero(A.Act.do(Turns(t), v)):
  match h:
    case Inl{z}:
      Inl{word(Turns(t), v, G.Reg.start(), 0, fine, {==}, z)}
    case Inr{Tuple{z, Tuple{m, y}}}:
      Inr{(word(Turns(t), v, G.Reg.base(), G.Start.bytes(), fine, {==}, z), (Equal.trans(Maybe<&2, U32>, Me.Read(A.Act.do(Turns(t), v), 1, 128), Me.Read(v, 1, 128), Some{0},
        Equal.cong(MB(), Maybe<&2, U32>, m => Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 128)), Mm.Buffers.at(A.Act.do(Turns(t), v), 1), Mm.Buffers.at(v, 1), other(v, 2, t, 1, {==})), m), arrays.there(v, A.Act.do(Turns(t), v), other(v, 2, t, 2, {==}), y)))}

def turns.low(+keep: Bool, +t: U32, +v: Mm.Buffers, +i: W.In(v, 0, 2)) -> Low.same(keep, v, A.Act.do(Turns(t), v)):
  +u = A.Act.do(Turns(t), v)
  (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Wh.kept(v, 2, t, 0, i, {==})),
    (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 4), Me.Read(v, 0, 4), Wh.kept(v, 2, t, 4, i, {==})), Inr{(Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 4), Me.Read(v, 0, 4), Wh.kept(v, 2, t, 4, i, {==})), (Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, 3), Me.Read(v, 0, 3), Wh.kept(v, 2, t, 3, i, {==})), Unit{}))}))

def fresh.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +z: S.Cpu, +v: Mm.Buffers, +cs: Mm.Buffers, +t: U32, +keep: Bool, st: S.Control.is(v, 0, 0), told: Told(N.Prog.two(g), v), kept: B.Kept(keep, v), m: B.Memory(v), c: B.Count.zero(v),
  +h: Side(g, r, e, w, z, v, cs), road: B.Road(k, dr, g, fx, s, keep, o, xs, z, v)) -> Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, A.Act.do(Turns(t), cs)):
  (told1, told2) = told
  +i = {view.in(g, r, e, w, z, v, cs, h, 2, {==}) : W.In(v, 0, 2)}
  +fine = {({==}, i) : A.Act.fine(Turns(t), v)}
  ready.of(k, o, dr, g, fx, s, r, e, w, xs, z, A.Act.do(Turns(t), v), A.Act.do(Turns(t), cs), keep, Equal.trans(Maybe<&2, U32>, Me.Read(A.Act.do(Turns(t), v), 0, 0), Me.Read(v, 0, 0), Some{0}, Wh.kept(v, 2, t, 0, i, {==}), st),
    (told.asks(g, r, e, w, z, v, cs, t, i, h, told1), told.short(g, r, e, w, z, v, cs, t, i, h, told2)), turns.kept(keep, t, v, fine, kept), turns.memory(t, v, m), turns.count(t, v, fine, c), side(Turns(t), g, r, e, w, z, v, cs, {==}, h),
    road.act(k, dr, g, fx, s, r, e, w, o, xs, z, v, cs, keep, Turns(t), {==}, h, turns.low(keep, t, v, i), road))

# LEMMA: the host may write any number of turns
def fresh(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +cs: Mm.Buffers, +t: U32, h: Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, cs)) -> Body(True{}, k, o, dr, g, fx, s, r, e, w, xs, A.Act.do(Turns(t), cs)):
  ((+v, (+z, ((+a, (+b, (+q, (m, c)))), ((st, told), (+keep, (kept, road)))))), +y) = h
  fresh.of(k, o, dr, g, fx, s, r, e, w, xs, z, v, cs, t, keep, st, told, kept, m, c, (a, (b, (q, y))), road)

def Again(h: B.Served.to, +n: Nat) -> B.Served.to:
  match h:
    case B.Served.on{o, xs, bs}:
      B.Served.on{o, xs, Sv.Spirv.with_control(bs, 2, U32.from_nat(n))}
    case B.Served.end{}:
      B.Served.end{}
    case B.Served.bad{}:
      B.Served.bad{}

def on.again(m: MS(), +o: B.Says, +xs: Md.Bytes(), +n: Nat) -> {Again(Host.on(m, o, xs), n) == B.Host.on(m, o, xs, n) : B.Served.to}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      {==}

def pick.again(b: Bool, +h: B.Served.to, +i: B.Served.to, +n: Nat, e: {Again(h, n) == i : B.Served.to}) -> {Again(Bool.pick(B.Served.to, b, h, B.Served.end{}), n) == Bool.pick(B.Served.to, b, i, B.Served.end{}) : B.Served.to}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

def input.again(xs: Md.Bytes(), +bs: Mm.Buffers, +a: U32, +i: U32, +n: Nat) -> {Again(Host.input(bs, a, i, xs), n) == B.Host.input(bs, a, i, xs, n) : B.Served.to}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      pick.again(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), Host.on(Sv.Spirv.put(bs, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest)), B.Host.on(Sv.Spirv.put(bs, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest), n), n, on.again(Sv.Spirv.put(bs, a, i, x), B.Wants(x, i), B.Inputs(x, i, rest), n))

def does.again(q: Nat, +bs: Mm.Buffers, +o: B.Says, +xs: Md.Bytes(), +x: Maybe<&2, Nat>, +most: U32, +n: Nat) -> {Again(Host.does(q, bs, o, xs, x, most), n) == B.Host.does(q, bs, o, xs, x, most, n) : B.Served.to}:
  match q:
    case 0n:
      {==}
    case 1n:
      input.again(xs, bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), n)
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      on.again(Sv.Spirv.grow(bs, Sv.Spirv.control(bs, 3), Sv.Spirv.control(bs, 4), x, most), o, xs, n)
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n++p:
      {==}

# The law
# -------

# the state in the words of lanes_boots.bend
def boots.to(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers, h: Body(True{}, k, o, dr, g, q, s, r, e, w, xs, Mm.Buffers.settle(bs))) -> B.Boots(True{}, k, dr, o, N.Turn{g, q, s, r, e, w}, xs, bs):
  (a, b) = h
  (a, A.rest.to(N.Turn{g, q, s, r, e, w}, g, r, e, w, Mm.Buffers.settle(bs), b))

def boots.of(+k: Nat, +o: B.Says, +dr: B.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +xs: Md.Bytes(), +bs: Mm.Buffers, h: B.Boots(False{}, k, dr, o, N.Turn{g, q, s, r, e, w}, xs, bs)) -> Body(False{}, k, o, dr, g, q, s, r, e, w, xs, Mm.Buffers.settle(bs)):
  (a, b) = h
  (a, A.rest.of(N.Turn{g, q, s, r, e, w}, g, r, e, w, Mm.Buffers.settle(bs), b))

def keeps.of(h: B.Served.to, +k: Nat, +dr: B.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +n: Nat, a: Answer(k, dr, g, q, s, r, e, w, Plain(h))) -> B.Host.keeps(Again(h, n), k, dr, N.Turn{g, q, s, r, e, w}):
  match h a:
    case B.Served.on{+o, +xs, +bs} Tuple{+j, Tuple{l, b}}:
      (j, (l, boots.to(j, o, dr, g, q, s, r, e, w, xs, Sv.Spirv.with_control(bs, 2, U32.from_nat(n)), (%Se.with_control(bs, 2, U32.from_nat(n)) : Body(True{}, j, o, dr, g, q, s, r, e, w, xs, _); fresh(j, o, dr, g, q, s, r, e, w, xs, Mm.Buffers.settle(bs), U32.from_nat(n), b)))))
    case B.Served.end{} _:
      Unit{}
    case B.Served.bad{} no:
      no

def keeps(+k: Nat, +dr: B.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +n: Nat, d: Done(k, dr, g, q, s, r, e, w, B.Status(bs), o, xs, Mm.Buffers.settle(bs), x, most)) ->
  B.Host.fits(B.Status(bs), o, dr, g, s, B.Host.said(bs)) & B.Host.keeps(B.Host.does(B.Status(bs), bs, o, xs, x, most, n), k, dr, N.Turn{g, q, s, r, e, w}):
  (f, a) = d
  ((%said.plain(bs) : B.Host.fits(B.Status(bs), o, dr, g, s, _); f), (%does.again(B.Status(bs), bs, o, xs, x, most, n) : B.Host.keeps(_, k, dr, N.Turn{g, q, s, r, e, w});
    keeps.of(Host.does(B.Status(bs), bs, o, xs, x, most), k, dr, g, q, s, r, e, w, n, (%does.plain(B.Status(bs), bs, o, xs, x, most) : Answer(k, dr, g, q, s, r, e, w, _); a))))

def host.of(t: N.Turn, +k: Nat, +dr: B.Driver, +o: B.Says, +xs: Md.Bytes(), +bs: Mm.Buffers, +x: Maybe<&2, Nat>, +n: Nat, +hm: S.Yes(U32.is_lt(B.Driver.most(dr), 65536)), +gv: B.Driver.gives(dr, x), h: B.Boots(False{}, k, dr, o, t, xs, bs)) ->
  B.Host.told(t, B.Status(bs), o, dr, B.Host.said(bs)) & B.Host.keeps(B.Host.does(B.Status(bs), bs, o, xs, x, B.Driver.most(dr), n), k, dr, t):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} b:
      keeps(k, dr, g, q, s, r, e, w, o, xs, bs, x, B.Driver.most(dr), n, (%status.plain(bs) : Done(k, dr, g, q, s, r, e, w, _, o, xs, Mm.Buffers.settle(bs), x, B.Driver.most(dr)); settled(k, dr, g, q, s, r, e, w, o, xs, Mm.Buffers.settle(bs), x, B.Driver.most(dr), hm, {==}, gv, boots.of(k, o, dr, g, q, s, r, e, w, xs, bs, b))))

# LAW: an answer of the host keeps the state between the last call of a turn and the first call of the next one
def host() -> B.Host.law():
  +t => +k => +d => +o => +xs => +bs => +x => +n => +hm => +gv => h => host.of(t, k, d, o, xs, bs, x, n, hm, gv, h)

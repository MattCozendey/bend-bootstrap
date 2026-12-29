import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ../../../shared/place.bend as Pl
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./layout.bend as La
import ./host_step.bend as Hs

# L8 simulation of one session turn (`Turn.out`)
# ==============================================
#
# Proves simulation of `Lk.Turn.out()` parameterized by abstract call hypotheses
# for `Rt.alloc` and `Rt.run` (no dependency on `ins.bend`):
#   - `turn.yield`: empty input list -> `Outcome.yield{reverse(qs)}`
#   - `turn.step`: non-empty input `Con{x, rest}` (handling both `x = Nil{}` and non-empty `x`),
#     `Rt.alloc(len(x))` -> OOM on `Wd.none{}` or trap, optional `at(len, 7)` + status-1 copy
#     into buffer 1 updating `St.Words` to `Nt.Mem.put(Nt.Bytes.words(x), ws, a)`,
#     `Rt.run(a, len)` -> load `(out_a, out_n)` from memory word 0 (`load 0`, `load 4`),
#     dispatch on status local 2: `0` -> halt, `1` -> OOM, `3` -> ask + jump to `Fn.turn()`,
#     other -> `no_result`.

# Basic helpers: Out.xs, Number, Tree overwrite, arithmetic
# ---------------------------------------------------------

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def num.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def fn.number.eq(n: Re.Nums, +f: Nt.Fn, +at_f: U32, hpl: Re.Place.at(n, f, at_f)) ->
  {Re.Number(n, Cd.Word32.fn{f}) == at_f : U32}:
  match n hpl:
    case Re.Nums{+ps, _} +hpl0:
      %Equal.sym(Maybe<&2, U32>, Pl.Places.get(ps, Lk.Fn.key(f), 5), Some{at_f}, hpl0) : {Lk.Found(_) == at_f : U32}
      {==}

def tree.set.twice.go(-V: Data, d: Nat, k: Word(d), +x: V, +y: V, t: Tr.Tree<V>) ->
  {Tr.Tree.set.go(V, d, k, y, Tr.Tree.set.go(V, d, k, x, t)) == Tr.Tree.set.go(V, d, k, y, t) : Tr.Tree<V>}:
  match d k t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{z, Tr.Tree.none{}},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{}),
        tree.set.twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{z, Tr.Tree.none{}},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{}),
        tree.set.twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+lo, +hi}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{z, hi},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, lo)), Tr.Tree.set.go(V, p, r, y, lo),
        tree.set.twice.go(V, p, r, x, y, lo))
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{Tr.Tree.none{}, z},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{}),
        tree.set.twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{Tr.Tree.none{}, z},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, Tr.Tree.none{})), Tr.Tree.set.go(V, p, r, y, Tr.Tree.none{}),
        tree.set.twice.go(V, p, r, x, y, Tr.Tree.none{}))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+lo, +hi}:
      Equal.cong(Tr.Tree<V>, Tr.Tree<V>, z => Tr.Tree.node{lo, z},
        Tr.Tree.set.go(V, p, r, y, Tr.Tree.set.go(V, p, r, x, hi)), Tr.Tree.set.go(V, p, r, y, hi),
        tree.set.twice.go(V, p, r, x, y, hi))

def tree.set.twice(-V: Data, k: U32, +x: V, +y: V, +t: Tr.Tree<V>) ->
  {Tr.Tree.set(V, Tr.Tree.set(V, t, k, x), k, y) == Tr.Tree.set(V, t, k, y) : Tr.Tree<V>}:
  match k:
    case U32{w}:
      tree.set.twice.go(V, 32n, w, x, y, t)

def buffers.with.twice(m: Mm.Buffers, +b: U32, +x: Mm.Buffer, +y: Mm.Buffer) ->
  {Mm.Buffers.with(Mm.Buffers.with(m, b, x), b, y) == Mm.Buffers.with(m, b, y) : Mm.Buffers}:
  match m:
    case Mm.Buffers{+t}:
      Equal.cong(Tr.Tree<Mm.Buffer>, Mm.Buffers, r => Mm.Buffers{r},
        Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, t, b, x), b, y), Tr.Tree.set(Mm.Buffer, t, b, y),
        tree.set.twice(Mm.Buffer, b, x, y, t))

def buffers.with.same(m: Mm.Buffers, +b: U32, +x: Mm.Buffer,
  hat: {Mm.Buffers.at(m, b) == Some{x} : Maybe<&2, Mm.Buffer>}) ->
  {Mm.Buffers.with(m, b, x) == m : Mm.Buffers}:
  match m hat:
    case Mm.Buffers{+t} hat0:
      Equal.cong(Tr.Tree<Mm.Buffer>, Mm.Buffers, r => Mm.Buffers{r},
        Tr.Tree.set(Mm.Buffer, t, b, x), t, Tp.same(Mm.Buffer, b, x, t, hat0))

def nat.lt.le.inv(+a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(a, b):
  Li.le([a, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (h, Unit{}), {==})

def u32.le.of.nat(+a: U32, +b: U32, h: Li.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, b), Nat.is_le(U32.to_nat(a), U32.to_nat(b)), Na.le.to(a, b)) : {_ == True{} : Bool}
  h

def u32.not.lt.zero(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Q.le.not(0, x, u32.le.of.nat(0, x, K.le.of_zero(U32.to_nat(x))))

def u32.inc.eq.add1(+x: U32) -> {U32.inc(x) == U32.add(x, 1) : U32}:
  +nx = U32.to_nat(x)
  %Equal.sym(U32, x, Gr.U(nx), Nu.of(x)) : {U32.inc(_) == U32.add(_, 1) : U32}
  Gr.eq([nx], [], Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, {==})

def le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h1: L.Le(a, b), h2: L.Le(c, d)) -> L.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le([a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (h1, (h2, Unit{})), {==})

# Buffer 2 untouched and buffer 1 size preserved (preserves FlatZero and SizeMost across Turn.out steps)
def SameMem(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>},
       {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})

def same_mem.refl(+m: Mm.Buffers) -> SameMem(m, m):
  ({==}, {==})

def same_mem.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, h1: SameMem(m, m1), h2: SameMem(m1, m2)) -> SameMem(m, m2):
  (a1, b1) = h1
  (a2, b2) = h2
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), a2, a1),
   Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), b2, b1))

def same2.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +d: Mm.Buffer, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  (_, em) = hm
  %em : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), 2, hne)

def same2.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  match a w:
    case None{} w0:
      K.none.some(Mm.Buffers, {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, m2, w0)
    case Some{+d} w0:
      same2.write.made(m, b, j, v, d, m2, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w0))

def same2.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(2, b) == False{} : Bool}) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  same2.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, hne, w)

def same2.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool}, f: W.First(m, b, j, l0, h0, m2)) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  (+c, (w1, w2)) = f
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(c, 2), Mm.Buffers.at(m, 2),
    same2.write(c, b, U32.add(j, 1), h0, m2, w2, hne), same2.write(m, b, j, l0, c, w1, hne))

def same_mem.put(+m: Mm.Buffers, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +p: W.Put(m, 0, j, l0, h0, m2)) -> SameMem(m, m2):
  (same2.put.of(m, 0, j, l0, h0, m2, {==}, W.first(m, 0, j, l0, h0, m2, p)),
   W.puts.size(m, 0, j, l0, h0, m2, 1, p))

def same2.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  match vs l:
    case Nil{} e:
      %e : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2),
        same2.low(rest, m1, m2, more), same2.write(m, 0, i, x, m1, w, {==}))

def same_mem.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameMem(m, m2):
  (same2.low(vs, m, m2, l), Lo.size(vs, m, m2, 1, l))

# Byte packing & Re.Four roundtrips
# ---------------------------------

def cat.assoc8(+b: Nat, +c: Nat, x: Word(8n), +y: Word(b), +z: Word(c)) ->
  {Sd.Word.cat(8n, Nat.add(b, c), x, Sd.Word.cat(b, c, y, z)) ==
   Sd.Word.cat(Nat.add(8n, b), c, Sd.Word.cat(8n, b, x, y), z) : Word(Nat.add(8n, Nat.add(b, c)))}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def four4(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))}, r) == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}:
  +w = Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, d)))
  +ew : {w == Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d)) : Word(32n)} =
    cat.assoc8(8n, 16n, a, b, Sd.Word.cat(8n, 8n, c, d))
  +el : {Sd.Word.low(16n, 16n, w) == Sd.Word.cat(8n, 8n, a, b) : Word(16n)} =
    Equal.trans(Word(16n), Sd.Word.low(16n, 16n, w), Sd.Word.low(16n, 16n, Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d))), Sd.Word.cat(8n, 8n, a, b),
      Equal.cong(Word(32n), Word(16n), v => Sd.Word.low(16n, 16n, v), w, Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d)), ew),
      Wd.low.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d)))
  +eh : {Sd.Word.high(16n, 16n, w) == Sd.Word.cat(8n, 8n, c, d) : Word(16n)} =
    Equal.trans(Word(16n), Sd.Word.high(16n, 16n, w), Sd.Word.high(16n, 16n, Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d))), Sd.Word.cat(8n, 8n, c, d),
      Equal.cong(Word(32n), Word(16n), v => Sd.Word.high(16n, 16n, v), w, Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d)), ew),
      Wd.high.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, c, d)))
  %Equal.sym(Word(16n), Sd.Word.low(16n, 16n, w), Sd.Word.cat(8n, 8n, a, b), el) :
    {Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), Con{Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w)), Con{Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w)), r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  %Equal.sym(Word(16n), Sd.Word.high(16n, 16n, w), Sd.Word.cat(8n, 8n, c, d), eh) :
    {Con{Sd.Word.low(8n, 8n, Sd.Word.cat(8n, 8n, a, b)), Con{Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, a, b)), Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.cat(8n, 8n, a, b)), a, Wd.low.cat(8n, 8n, a, b)) :
    {Con{_, Con{Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, a, b)), Con{Sd.Word.low(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), Con{Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, a, b)), b, Wd.high.cat(8n, 8n, a, b)) :
    {Con{a, Con{_, Con{Sd.Word.low(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), Con{Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), c, Wd.low.cat(8n, 8n, c, d)) :
    {Con{a, Con{b, Con{_, Con{Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.cat(8n, 8n, c, d)), d, Wd.high.cat(8n, 8n, c, d)) :
    {Con{a, Con{b, Con{c, Con{_, r}}}} == Con{a, Con{b, Con{c, Con{d, r}}}} : Re.Bs()}
  {==}

def four3(+a: Word(8n), +b: Word(8n), +c: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c)))}, r) == Con{a, Con{b, Con{c, Con{Word.zero(8n), r}}}} : Re.Bs()}:
  +z = Word.zero(8n)
  +ep = Wd.pad.cat(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c)))
  +ea1 = Equal.sym(Word(32n), Sd.Word.cat(8n, 24n, a, Sd.Word.cat(16n, 8n, Sd.Word.cat(8n, 8n, b, c), z)),
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c)), z),
    cat.assoc8(16n, 8n, a, Sd.Word.cat(8n, 8n, b, c), z))
  +ea2 = Equal.cong(Word(24n), Word(32n), v => Sd.Word.cat(8n, 24n, a, v),
    Sd.Word.cat(16n, 8n, Sd.Word.cat(8n, 8n, b, c), z), Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, z)),
    Equal.sym(Word(24n), Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, z)), Sd.Word.cat(16n, 8n, Sd.Word.cat(8n, 8n, b, c), z),
      cat.assoc8(8n, 8n, b, c, z)))
  +ew = Equal.trans(Word(32n), Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c))),
    Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c)), z),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, z))),
    ep, Equal.trans(Word(32n), Sd.Word.cat(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c)), z),
      Sd.Word.cat(8n, 24n, a, Sd.Word.cat(16n, 8n, Sd.Word.cat(8n, 8n, b, c), z)),
      Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, z))), ea1, ea2))
  %Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, a, Sd.Word.cat(8n, 8n, b, c))),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, c, z))), ew) :
    {Re.Four(U32{_}, r) == Con{a, Con{b, Con{c, Con{z, r}}}} : Re.Bs()}
  four4(a, b, c, z, r)

def four2(+a: Word(8n), +b: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, a, b))}, r) == Con{a, Con{b, Con{Word.zero(8n), Con{Word.zero(8n), r}}}} : Re.Bs()}:
  +z = Word.zero(8n)
  +ep = Wd.pad.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b))
  +ez = Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, z, z), Word.zero(16n), Wd.zero.cat(8n, 8n))
  +ew1 = Equal.trans(Word(32n), Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, a, b)),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Word.zero(16n)),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, z, z)), ep,
    Equal.cong(Word(16n), Word(32n), v => Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), v), Word.zero(16n), Sd.Word.cat(8n, 8n, z, z), ez))
  +ew = Equal.trans(Word(32n), Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, a, b)),
    Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, z, z)),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, z, z))), ew1,
    Equal.sym(Word(32n), Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, z, z))),
      Sd.Word.cat(16n, 16n, Sd.Word.cat(8n, 8n, a, b), Sd.Word.cat(8n, 8n, z, z)),
      cat.assoc8(8n, 16n, a, b, Sd.Word.cat(8n, 8n, z, z))))
  %Equal.sym(Word(32n), Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, a, b)),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, b, Sd.Word.cat(8n, 8n, z, z))), ew) :
    {Re.Four(U32{_}, r) == Con{a, Con{b, Con{z, Con{z, r}}}} : Re.Bs()}
  four4(a, b, z, z, r)

def four1(+a: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Sd.Word.pad(8n, 24n, a)}, r) == Con{a, Con{Word.zero(8n), Con{Word.zero(8n), Con{Word.zero(8n), r}}}} : Re.Bs()}:
  +z = Word.zero(8n)
  +ep = Wd.pad.cat(8n, 24n, a)
  +ez2 = Equal.sym(Word(16n), Sd.Word.cat(8n, 8n, z, z), Word.zero(16n), Wd.zero.cat(8n, 8n))
  +ez3 = Equal.trans(Word(24n), Word.zero(24n), Sd.Word.cat(8n, 16n, z, Word.zero(16n)), Sd.Word.cat(8n, 16n, z, Sd.Word.cat(8n, 8n, z, z)),
    Equal.sym(Word(24n), Sd.Word.cat(8n, 16n, z, Word.zero(16n)), Word.zero(24n), Wd.zero.cat(8n, 16n)),
    Equal.cong(Word(16n), Word(24n), v => Sd.Word.cat(8n, 16n, z, v), Word.zero(16n), Sd.Word.cat(8n, 8n, z, z), ez2))
  +ew = Equal.trans(Word(32n), Sd.Word.pad(8n, 24n, a), Sd.Word.cat(8n, 24n, a, Word.zero(24n)),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, z, Sd.Word.cat(8n, 8n, z, z))), ep,
    Equal.cong(Word(24n), Word(32n), v => Sd.Word.cat(8n, 24n, a, v), Word.zero(24n), Sd.Word.cat(8n, 16n, z, Sd.Word.cat(8n, 8n, z, z)), ez3))
  %Equal.sym(Word(32n), Sd.Word.pad(8n, 24n, a),
    Sd.Word.cat(8n, 24n, a, Sd.Word.cat(8n, 16n, z, Sd.Word.cat(8n, 8n, z, z))), ew) :
    {Re.Four(U32{_}, r) == Con{a, Con{z, Con{z, Con{z, r}}}} : Re.Bs()}
  four4(a, z, z, z, r)

# Shift, mask, and rounding arithmetic for Spirv.has / at(size, 7) / Spirv.read
# -----------------------------------------------------------------------------

def shrn.comm(k: Nat, w: Word(32n)) -> {Word.shr(32n, Sd.Word.shr_by(32n, k, w)) == Sd.Word.shr_by(32n, 1n+k, w) : Word(32n)}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      shrn.comm(p, Word.shr(32n, w))

def u32.shr.right(+p: Nat, x: U32) -> {U32.shr(O.Right(x, p)) == O.Right(x, 1n+p) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.shr(32n, Sd.Word.shr_by(32n, p, w)), Sd.Word.shr_by(32n, 1n+p, w), shrn.comm(p, w))

def u32.shrn.eq(k: Nat, +x: U32) -> {U32.shrn(x, k) == O.Right(x, k) : U32}:
  match k:
    case 0n:
      match x:
        case U32{_}:
          {==}
    case 1n++p:
      %Equal.sym(U32, U32.shrn(x, p), O.Right(x, p), u32.shrn.eq(p, x)) : {U32.shr(_) == O.Right(x, 1n+p) : U32}
      u32.shr.right(p, x)

def div4.right2(x: U32) -> {Ln.U32.div4(x) == O.Right(x, 2n) : U32}:
  match x:
    case U32{_}:
      {==}

def div4.low8(+a: Nat, +hf8: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}) ->
  {Ln.U32.div4(Cd.Low8(a)) == St.At(a) : U32}:
  Equal.trans(U32, Ln.U32.div4(Cd.Low8(a)), O.Right(Cd.Low8(a), 2n), St.At(a),
    div4.right2(Cd.Low8(a)), Rf.low8.right2(a, hf8))

def low8.fits3.go(w: Word(32n)) -> {Word.and(32n, Word.shl(32n, Word.shl(32n, Word.shl(32n, w))), N.from(32n, 3n)) == Word.zero(32n) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, _}}}:
      +w3 = Word.shl(32n, Word.shl(32n, Word.shl(32n, w)))
      %Equal.sym(Word(29n), Word.and(29n, Sd.Word.high(3n, 29n, w3), Word.zero(29n)), Word.zero(29n), Wd.and.zero(29n, Sd.Word.high(3n, 29n, w3))) :
        {WCon{False{}, WCon{False{}, WCon{False{}, _}}} == Word.zero(32n) : Word(32n)}
      {==}

def fits.low8_3.of(u: U32) -> {Ln.U32.fits(U32.shln(u, 3n), 3) == True{} : Bool}:
  match u:
    case U32{+w}:
      +ew = low8.fits3.go(w)
      %Equal.sym(Word(32n), Word.and(32n, Word.shl(32n, Word.shl(32n, Word.shl(32n, w))), N.from(32n, 3n)), Word.zero(32n), ew) :
        {U32.is_eq(U32{_}, 0) == True{} : Bool}
      {==}

def fits.low8_3(+a: Nat) -> {Ln.U32.fits(Cd.Low8(a), 3) == True{} : Bool}:
  fits.low8_3.of(U32.from_nat(a))

def and.mask.cat(+k: Nat, +m: Nat, +x: Word(Nat.add(k, m))) ->
  {Word.and(Nat.add(k, m), x, Sd.Word.cat(k, m, Word.zero(k), Wd.ones(m))) == Sd.Word.cat(k, m, Word.zero(k), Sd.Word.high(k, m, x)) : Word(Nat.add(k, m))}:
  %Wd.cat.eta(k, m, x) : {Word.and(Nat.add(k, m), _, Sd.Word.cat(k, m, Word.zero(k), Wd.ones(m))) == Sd.Word.cat(k, m, Word.zero(k), Sd.Word.high(k, m, x)) : Word(Nat.add(k, m))}
  Equal.trans(Word(Nat.add(k, m)),
    Word.and(Nat.add(k, m), Sd.Word.cat(k, m, Sd.Word.low(k, m, x), Sd.Word.high(k, m, x)), Sd.Word.cat(k, m, Word.zero(k), Wd.ones(m))),
    Sd.Word.cat(k, m, Word.and(k, Sd.Word.low(k, m, x), Word.zero(k)), Word.and(m, Sd.Word.high(k, m, x), Wd.ones(m))),
    Sd.Word.cat(k, m, Word.zero(k), Sd.Word.high(k, m, x)),
    Wd.and.cat(k, m, Sd.Word.low(k, m, x), Word.zero(k), Sd.Word.high(k, m, x), Wd.ones(m)),
    (%Equal.sym(Word(k), Word.and(k, Sd.Word.low(k, m, x), Word.zero(k)), Word.zero(k), Wd.and.zero(k, Sd.Word.low(k, m, x))) :
      {Sd.Word.cat(k, m, _, Word.and(m, Sd.Word.high(k, m, x), Wd.ones(m))) == Sd.Word.cat(k, m, Word.zero(k), Sd.Word.high(k, m, x)) : Word(Nat.add(k, m))};
     Equal.cong(Word(m), Word(Nat.add(k, m)), v => Sd.Word.cat(k, m, Word.zero(k), v),
       Word.and(m, Sd.Word.high(k, m, x), Wd.ones(m)), Sd.Word.high(k, m, x), Wd.and.ones(m, Sd.Word.high(k, m, x)))))

def from.high(k: Nat, +m: Nat, +x: Nat) ->
  {Sd.Word.high(k, m, N.from(Nat.add(k, m), x)) == N.from(m, Q.halved(k, x)) : Word(m)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), x), WCon{Q.odd(x), N.from(Nat.add(p, m), Q.half(x))}, Q.from.half(x, Nat.add(p, m))) :
        {Sd.Word.high(1n+p, m, _) == N.from(m, Q.halved(p, Q.half(x))) : Word(m)}
      from.high(p, m, Q.half(x))

def shl.from.cat(k: Nat, +m: Nat, +y: Nat) ->
  {Sd.Word.cat(k, m, Word.zero(k), N.from(m, y)) == N.from(Nat.add(k, m), Q.times2(k, y)) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, y) : {WCon{False{}, Sd.Word.cat(p, m, Word.zero(p), N.from(m, y))} == N.from(1n+Nat.add(p, m), _) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), Nat.double(Q.times2(p, y))), WCon{False{}, N.from(Nat.add(p, m), Q.times2(p, y))}, Q.from.double(Q.times2(p, y), Nat.add(p, m))) :
        {WCon{False{}, Sd.Word.cat(p, m, Word.zero(p), N.from(m, y))} == _ : Word(1n+Nat.add(p, m))}
      Wd.con.eq(Nat.add(p, m), False{}, Sd.Word.cat(p, m, Word.zero(p), N.from(m, y)), N.from(Nat.add(p, m), Q.times2(p, y)), shl.from.cat(p, m, y))

def u32.and.mask3(+x: Nat) -> {U32.and(Gr.U(x), 4294967288) == Gr.U(Q.times2(3n, Q.halved(3n, x))) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.and(32n, N.from(32n, x), Sd.Word.cat(3n, 29n, Word.zero(3n), Wd.ones(29n))),
    N.from(32n, Q.times2(3n, Q.halved(3n, x))),
    Equal.trans(Word(32n),
      Word.and(32n, N.from(32n, x), Sd.Word.cat(3n, 29n, Word.zero(3n), Wd.ones(29n))),
      Sd.Word.cat(3n, 29n, Word.zero(3n), Sd.Word.high(3n, 29n, N.from(32n, x))),
      N.from(32n, Q.times2(3n, Q.halved(3n, x))),
      and.mask.cat(3n, 29n, N.from(32n, x)),
      Equal.trans(Word(32n),
        Sd.Word.cat(3n, 29n, Word.zero(3n), Sd.Word.high(3n, 29n, N.from(32n, x))),
        Sd.Word.cat(3n, 29n, Word.zero(3n), N.from(29n, Q.halved(3n, x))),
        N.from(32n, Q.times2(3n, Q.halved(3n, x))),
        Equal.cong(Word(29n), Word(32n), v => Sd.Word.cat(3n, 29n, Word.zero(3n), v),
          Sd.Word.high(3n, 29n, N.from(32n, x)), N.from(29n, Q.halved(3n, x)), from.high(3n, 29n, x)),
        shl.from.cat(3n, 29n, Q.halved(3n, x)))))

def u32.and.mask2(+x: Nat) -> {U32.and(Gr.U(x), 4294967292) == Gr.U(Q.times2(2n, Q.halved(2n, x))) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.and(32n, N.from(32n, x), Sd.Word.cat(2n, 30n, Word.zero(2n), Wd.ones(30n))),
    N.from(32n, Q.times2(2n, Q.halved(2n, x))),
    Equal.trans(Word(32n),
      Word.and(32n, N.from(32n, x), Sd.Word.cat(2n, 30n, Word.zero(2n), Wd.ones(30n))),
      Sd.Word.cat(2n, 30n, Word.zero(2n), Sd.Word.high(2n, 30n, N.from(32n, x))),
      N.from(32n, Q.times2(2n, Q.halved(2n, x))),
      and.mask.cat(2n, 30n, N.from(32n, x)),
      Equal.trans(Word(32n),
        Sd.Word.cat(2n, 30n, Word.zero(2n), Sd.Word.high(2n, 30n, N.from(32n, x))),
        Sd.Word.cat(2n, 30n, Word.zero(2n), N.from(30n, Q.halved(2n, x))),
        N.from(32n, Q.times2(2n, Q.halved(2n, x))),
        Equal.cong(Word(30n), Word(32n), v => Sd.Word.cat(2n, 30n, Word.zero(2n), v),
          Sd.Word.high(2n, 30n, N.from(32n, x)), N.from(30n, Q.halved(2n, x)), from.high(2n, 30n, x)),
        shl.from.cat(2n, 30n, Q.halved(2n, x)))))

def halved3.add7(k: Nat) -> {Q.halved(3n, Nat.add(k, 7n)) == Nt.Byte.words(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Q.halved(3n, Nat.add(p, 7n)), Nt.Byte.words(p), halved3.add7(p))

def len.le.byte_words8(k: Nat) -> Li.Le(k, Q.times2(3n, Nt.Byte.words(k))):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n++p:
      +ih = len.le.byte_words8(p)
      %Fr.mul.times2(3n, 1n+Nt.Byte.words(p)) : Li.Le(8n+p, _)
      +e : {Nat.mul(1n+Nt.Byte.words(p), 8n) == Nat.add(8n, Q.times2(3n, Nt.Byte.words(p))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.mul(Nt.Byte.words(p), 8n), Q.times2(3n, Nt.Byte.words(p)), Fr.mul.times2(3n, Nt.Byte.words(p)))
      %Equal.sym(Nat, Nat.mul(1n+Nt.Byte.words(p), 8n), Nat.add(8n, Q.times2(3n, Nt.Byte.words(p))), e) : Li.Le(8n+p, _)
      Li.le([p, Q.times2(3n, Nt.Byte.words(p))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}, (ih, Unit{}), {==})

def mask4.le.byte_words8(k: Nat) -> Li.Le(Q.times2(2n, Q.halved(2n, Nat.add(k, 3n))), Q.times2(3n, Nt.Byte.words(k))):
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n++p:
      +ih = mask4.le.byte_words8(p)
      %Fr.mul.times2(2n, 2n+Q.halved(2n, Nat.add(p, 3n))) : Li.Le(_, Q.times2(3n, 1n+Nt.Byte.words(p)))
      %Fr.mul.times2(3n, 1n+Nt.Byte.words(p)) : Li.Le(Nat.mul(2n+Q.halved(2n, Nat.add(p, 3n)), 4n), _)
      +e1 : {Nat.mul(2n+Q.halved(2n, Nat.add(p, 3n)), 4n) == Nat.add(8n, Q.times2(2n, Q.halved(2n, Nat.add(p, 3n)))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.mul(Q.halved(2n, Nat.add(p, 3n)), 4n), Q.times2(2n, Q.halved(2n, Nat.add(p, 3n))), Fr.mul.times2(2n, Q.halved(2n, Nat.add(p, 3n))))
      +e2 : {Nat.mul(1n+Nt.Byte.words(p), 8n) == Nat.add(8n, Q.times2(3n, Nt.Byte.words(p))) : Nat} =
        Equal.cong(Nat, Nat, z => Nat.add(8n, z), Nat.mul(Nt.Byte.words(p), 8n), Q.times2(3n, Nt.Byte.words(p)), Fr.mul.times2(3n, Nt.Byte.words(p)))
      %Equal.sym(Nat, Nat.mul(2n+Q.halved(2n, Nat.add(p, 3n)), 4n), Nat.add(8n, Q.times2(2n, Q.halved(2n, Nat.add(p, 3n)))), e1) : Li.Le(_, Nat.mul(1n+Nt.Byte.words(p), 8n))
      %Equal.sym(Nat, Nat.mul(1n+Nt.Byte.words(p), 8n), Nat.add(8n, Q.times2(3n, Nt.Byte.words(p))), e2) : Li.Le(Nat.add(8n, Q.times2(2n, Q.halved(2n, Nat.add(p, 3n)))), _)
      Li.le([Q.times2(2n, Q.halved(2n, Nat.add(p, 3n))), Q.times2(3n, Nt.Byte.words(p))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}, (ih, Unit{}), {==})

def add3.le.byte_words8(+k: Nat) -> Li.Le(Nat.add(k, 3n), Nat.add(3n, Q.times2(3n, Nt.Byte.words(k)))):
  Li.le([k, Q.times2(3n, Nt.Byte.words(k))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Li.E.a{Li.E.k{3n}, Li.E.v{1n}}, (len.le.byte_words8(k), Unit{}), {==})

def at7.eq(+k: Nat) -> {U32.and(U32.add(U32.from_nat(k), 7), 4294967288) == U32.from_nat(Q.times2(3n, Nt.Byte.words(k))) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.and(U32.add(_, 7), 4294967288) == U32.from_nat(Q.times2(3n, Nt.Byte.words(k))) : U32}
  %Equal.sym(U32, U32.from_nat(Q.times2(3n, Nt.Byte.words(k))), Gr.U(Q.times2(3n, Nt.Byte.words(k))), N.u32.from(Q.times2(3n, Nt.Byte.words(k)))) :
    {U32.and(U32.add(Gr.U(k), 7), 4294967288) == _ : U32}
  %Gr.nat(k, 7n) : {U32.and(_, 4294967288) == Gr.U(Q.times2(3n, Nt.Byte.words(k))) : U32}
  %halved3.add7(k) : {U32.and(Gr.U(Nat.add(k, 7n)), 4294967288) == Gr.U(Q.times2(3n, _)) : U32}
  u32.and.mask3(Nat.add(k, 7n))

def mask4.eq(+k: Nat) -> {U32.and(U32.add(U32.from_nat(k), 3), 4294967292) == Gr.U(Q.times2(2n, Q.halved(2n, Nat.add(k, 3n)))) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.and(U32.add(_, 3), 4294967292) == Gr.U(Q.times2(2n, Q.halved(2n, Nat.add(k, 3n)))) : U32}
  %Gr.nat(k, 3n) : {U32.and(_, 4294967292) == Gr.U(Q.times2(2n, Q.halved(2n, Nat.add(k, 3n)))) : U32}
  u32.and.mask2(Nat.add(k, 3n))

def page.mul.eq(+pg: Nat) -> {Nat.mul(pg, Nt.Page.words()) == Q.times2(13n, pg) : Nat}:
  Fr.mul.times2(13n, pg)

# 8192 * q <= 8192 * 65535 => 8 * 8192 * q + 7 < 2^32
def q.times8.fits(+q: Nat, +hq_lt: {Nat.is_lt(q, 65536n) == True{} : Bool}) ->
  {N.fits(32n, Nat.add(7n, Q.times2(3n, Q.times2(13n, q)))) == True{} : Bool}:
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hq_lt))
  +x = Q.times2(13n, q)
  +f29 = Fr.fits.times2(13n, 16n, q, fq)
  +f30 = Q.fits.bit(True{}, x, 29n, f29)
  +f31 = Q.fits.bit(True{}, 1n+Nat.double(x), 30n, f30)
  Q.fits.bit(True{}, 3n+Nat.double(Nat.double(x)), 31n, f31)

def has_bytes.q(+a: Nat, +len: Nat, +pg: Nat, +q: Nat,
  +hle_pq: Li.Le(pg, q), +hhb: {Nt.Mem.has_bytes(a, len, pg) == True{} : Bool}) ->
  K.P2({N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, q))):
  +hf8 = Rf.fits8.fits(a, K.and.l(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(len), a), Nat.mul(pg, Nt.Page.words())), hhb))
  +hle_pg : Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, pg)) =
    (%page.mul.eq(pg) : Li.Le(Nat.add(Nt.Byte.words(len), a), _);
     K.and.r(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(len), a), Nat.mul(pg, Nt.Page.words())), hhb))
  (hf8,
   K.le.trans(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, pg), Q.times2(13n, q), hle_pg,
     (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
      %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
      Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq))))

# LAW: Mem.has_bytes(a, len, pg) and pg <= q < 65536 imply Spirv.has(buf, Low8(a), n_u) == True
def spirv.has.ok.in(+b: Mm.Buffer, +a: Nat, +len: Nat, +pg: Nat, +q: Nat, +n_nat: Nat,
  +hsz: {Mm.Buffer.size(b) == U32.mul(U32.from_nat(q), 16384) : U32},
  +hq_lt: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hn_le: Li.Le(n_nat, Q.times2(3n, Nt.Byte.words(len))),
  hbq: K.P2({N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, q)))) ->
  {Sv.Spirv.has(b, Cd.Low8(a), Gr.U(n_nat)) == True{} : Bool}:
  (+hf8, +hle_q) = hbq
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hq_lt))
  +f30q = Fr.fits.times2(14n, 16n, q, fq)
  +f32q = Nu.small(30n, Q.times2(14n, q), {==}, f30q)
  +f32_8q = N.fits.le(32n, Q.times2(3n, Q.times2(13n, q)), Nat.add(7n, Q.times2(3n, Q.times2(13n, q))),
    Li.le([Q.times2(3n, Q.times2(13n, q))], [], Li.E.v{0n}, Li.E.a{Li.E.k{7n}, Li.E.v{0n}}, Unit{}, {==}), q.times8.fits(q, hq_lt))
  +ha_le_q : Li.Le(a, Q.times2(13n, q)) =
    Li.le([Nt.Byte.words(len), a, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{1n}, Li.E.v{2n}, (hle_q, Unit{}), {==})
  +h2a_le_2q : Li.Le(Nat.double(a), Q.times2(14n, q)) =
    (%Q.times2.out(13n, q) : Li.Le(Nat.double(a), _);
     %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Fr.dbl.add(a)) : Li.Le(_, Nat.double(Q.times2(13n, q)));
     %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), Fr.dbl.add(Q.times2(13n, q))) : Li.Le(Nat.add(a, a), _);
     Li.le([a, Q.times2(13n, q)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
       Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (ha_le_q, (ha_le_q, Unit{})), {==}))
  +f32_2a = N.fits.le(32n, Nat.double(a), Q.times2(14n, q), h2a_le_2q, f32q)
  +esz_u : {Mm.Buffer.size(b) == Gr.U(Q.times2(14n, q)) : U32} =
    Equal.trans(U32, Mm.Buffer.size(b), U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), hsz, Fr.u32.mul.page(q, fq))
  +ediv4 : {Ln.U32.div4(Cd.Low8(a)) == Gr.U(Nat.double(a)) : U32} =
    Equal.trans(U32, Ln.U32.div4(Cd.Low8(a)), St.At(a), Gr.U(Nat.double(a)), div4.low8(a, hf8), St.at.u(a))
  +hc1 : {Ln.U32.fits(Cd.Low8(a), 3) == True{} : Bool} = fits.low8_3(a)
  +h2a_le_u : {U32.is_le(Gr.U(Nat.double(a)), Gr.U(Q.times2(14n, q))) == True{} : Bool} =
    Equal.trans(Bool, U32.is_le(Gr.U(Nat.double(a)), Gr.U(Q.times2(14n, q))), Nat.is_le(Nat.double(a), Q.times2(14n, q)), True{},
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(Gr.U(Nat.double(a)), Gr.U(Q.times2(14n, q))), Nat.cmp(Nat.double(a), Q.times2(14n, q)),
        Nu.cmp(Nat.double(a), Q.times2(14n, q), f32_2a, f32q)), h2a_le_2q)
  +hc2 : {Bool.not(U32.is_lt(Mm.Buffer.size(b), Ln.U32.div4(Cd.Low8(a)))) == True{} : Bool} =
    (%Equal.sym(U32, Mm.Buffer.size(b), Gr.U(Q.times2(14n, q)), esz_u) : {Bool.not(U32.is_lt(_, Ln.U32.div4(Cd.Low8(a)))) == True{} : Bool};
     %Equal.sym(U32, Ln.U32.div4(Cd.Low8(a)), Gr.U(Nat.double(a)), ediv4) : {Bool.not(U32.is_lt(Gr.U(Q.times2(14n, q)), _)) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(Q.times2(14n, q)), Gr.U(Nat.double(a))), False{}, Q.le.not(Gr.U(Nat.double(a)), Gr.U(Q.times2(14n, q)), h2a_le_u)) : {Bool.not(_) == True{} : Bool}; {==})
  +diff = Nat.sub(Q.times2(13n, q), a)
  +hdiff_eq = K.le.sub(a, Q.times2(13n, q), ha_le_q)
  +e2q : {Q.times2(14n, q) == Nat.add(Nat.double(a), Nat.double(diff)) : Nat} =
    (%Q.times2.out(13n, q) : {_ == Nat.add(Nat.double(a), Nat.double(diff)) : Nat};
     %hdiff_eq : {Nat.double(_) == Nat.add(Nat.double(a), Nat.double(diff)) : Nat};
     Rf.double.add(a, diff))
  +ediff_2 : {Nat.sub(Q.times2(14n, q), Nat.double(a)) == Nat.double(diff) : Nat} =
    (%Equal.sym(Nat, Q.times2(14n, q), Nat.add(Nat.double(a), Nat.double(diff)), e2q) : {Nat.sub(_, Nat.double(a)) == Nat.double(diff) : Nat};
     K.sub.add(Nat.double(a), Nat.double(diff)))
  +esub_u : {U32.sub(Gr.U(Q.times2(14n, q)), Gr.U(Nat.double(a))) == Gr.U(Nat.double(diff)) : U32} =
    (%Equal.sym(Nat, Q.times2(14n, q), Nat.add(Nat.double(a), Nat.double(diff)), e2q) :
      {U32.sub(Gr.U(_), Gr.U(Nat.double(a))) == Gr.U(Nat.double(diff)) : U32};
     Gr.eq([Nat.double(a), Nat.double(diff)], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}, {==}))
  +e4 : {U32.mul(Gr.U(Nat.double(diff)), 4) == Gr.U(Nat.mul(Nat.double(diff), 4n)) : U32} =
    (%N.u32.from(Nat.double(diff)) : {U32.mul(_, 4) == Gr.U(Nat.mul(Nat.double(diff), 4n)) : U32};
     %N.u32.from(4n) : {U32.mul(U32.from_nat(Nat.double(diff)), _) == Gr.U(Nat.mul(Nat.double(diff), 4n)) : U32};
     Wr.u32.mul.nat(Nat.double(diff), 4n, N.fits.le(32n, Nat.double(diff), Q.times2(14n, q),
       (%Q.times2.out(13n, q) : Li.Le(Nat.double(diff), _);
        %hdiff_eq : Li.Le(Nat.double(diff), Nat.double(_));
        %Equal.sym(Nat, Nat.double(Nat.add(a, diff)), Nat.add(Nat.double(a), Nat.double(diff)), Rf.double.add(a, diff)) : Li.Le(Nat.double(diff), _);
        Li.le([Nat.double(a), Nat.double(diff)], [], Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), f32q)))
  +e8 : {Nat.mul(Nat.double(diff), 4n) == Q.times2(3n, diff) : Nat} =
    Equal.trans(Nat, Nat.mul(Nat.double(diff), 4n), Q.times2(2n, Nat.double(diff)), Q.times2(3n, diff),
      Fr.mul.times2(2n, Nat.double(diff)), {==})
  +emul4_u : {U32.mul(Gr.U(Nat.double(diff)), 4) == Gr.U(Q.times2(3n, diff)) : U32} =
    Equal.trans(U32, U32.mul(Gr.U(Nat.double(diff)), 4), Gr.U(Nat.mul(Nat.double(diff), 4n)), Gr.U(Q.times2(3n, diff)),
      e4, Equal.cong(Nat, U32, z => Gr.U(z), Nat.mul(Nat.double(diff), 4n), Q.times2(3n, diff), e8))
  +hbw_le_diff : Li.Le(Nt.Byte.words(len), diff) =
    Li.le([Nt.Byte.words(len), a, diff], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}],
      Li.E.v{0n}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(a, diff), Q.times2(13n, q), hdiff_eq) : Li.Le(Nat.add(Nt.Byte.words(len), a), _); hle_q), Unit{}), {==})
  +h8bw_le_8diff : Li.Le(Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, diff)) =
    (%Fr.mul.times2(3n, Nt.Byte.words(len)) : Li.Le(_, Q.times2(3n, diff));
     %Fr.mul.times2(3n, diff) : Li.Le(Nat.mul(Nt.Byte.words(len), 8n), _);
     Fr.mul.le.l(Nt.Byte.words(len), diff, 8n, hbw_le_diff))
  +hn_le_8diff = K.le.trans(n_nat, Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, diff), hn_le, h8bw_le_8diff)
  +hdiff_le_q : Li.Le(diff, Q.times2(13n, q)) =
    (%hdiff_eq : Li.Le(diff, _); Li.le([a, diff], [], Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}))
  +h8diff_le_8q : Li.Le(Q.times2(3n, diff), Q.times2(3n, Q.times2(13n, q))) =
    (%Fr.mul.times2(3n, diff) : Li.Le(_, Q.times2(3n, Q.times2(13n, q)));
     %Fr.mul.times2(3n, Q.times2(13n, q)) : Li.Le(Nat.mul(diff, 8n), _);
     Fr.mul.le.l(diff, Q.times2(13n, q), 8n, hdiff_le_q))
  +f32_8diff = N.fits.le(32n, Q.times2(3n, diff), Q.times2(3n, Q.times2(13n, q)), h8diff_le_8q, f32_8q)
  +f32_n = N.fits.le(32n, n_nat, Q.times2(3n, diff), hn_le_8diff, f32_8diff)
  +hn_le_u : {U32.is_le(Gr.U(n_nat), Gr.U(Q.times2(3n, diff))) == True{} : Bool} =
    Equal.trans(Bool, U32.is_le(Gr.U(n_nat), Gr.U(Q.times2(3n, diff))), Nat.is_le(n_nat, Q.times2(3n, diff)), True{},
      Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(Gr.U(n_nat), Gr.U(Q.times2(3n, diff))), Nat.cmp(n_nat, Q.times2(3n, diff)),
        Nu.cmp(n_nat, Q.times2(3n, diff), f32_n, f32_8diff)), hn_le_8diff)
  +hc3 : {Bool.not(U32.is_lt(U32.mul(U32.sub(Mm.Buffer.size(b), Ln.U32.div4(Cd.Low8(a))), 4), Gr.U(n_nat))) == True{} : Bool} =
    (%Equal.sym(U32, Mm.Buffer.size(b), Gr.U(Q.times2(14n, q)), esz_u) : {Bool.not(U32.is_lt(U32.mul(U32.sub(_, Ln.U32.div4(Cd.Low8(a))), 4), Gr.U(n_nat))) == True{} : Bool};
     %Equal.sym(U32, Ln.U32.div4(Cd.Low8(a)), Gr.U(Nat.double(a)), ediv4) : {Bool.not(U32.is_lt(U32.mul(U32.sub(Gr.U(Q.times2(14n, q)), _), 4), Gr.U(n_nat))) == True{} : Bool};
     %Equal.sym(U32, U32.sub(Gr.U(Q.times2(14n, q)), Gr.U(Nat.double(a))), Gr.U(Nat.double(diff)), esub_u) : {Bool.not(U32.is_lt(U32.mul(_, 4), Gr.U(n_nat))) == True{} : Bool};
     %Equal.sym(U32, U32.mul(Gr.U(Nat.double(diff)), 4), Gr.U(Q.times2(3n, diff)), emul4_u) : {Bool.not(U32.is_lt(_, Gr.U(n_nat))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(Gr.U(Q.times2(3n, diff)), Gr.U(n_nat)), False{}, Q.le.not(Gr.U(n_nat), Gr.U(Q.times2(3n, diff)), hn_le_u)) : {Bool.not(_) == True{} : Bool}; {==})
  K.and.i(Ln.U32.fits(Cd.Low8(a), 3) && Bool.not(U32.is_lt(Mm.Buffer.size(b), Ln.U32.div4(Cd.Low8(a)))),
    Bool.not(U32.is_lt(U32.mul(U32.sub(Mm.Buffer.size(b), Ln.U32.div4(Cd.Low8(a))), 4), Gr.U(n_nat))),
    K.and.i(Ln.U32.fits(Cd.Low8(a), 3), Bool.not(U32.is_lt(Mm.Buffer.size(b), Ln.U32.div4(Cd.Low8(a)))), hc1, hc2), hc3)

def spirv.has.ok(+b: Mm.Buffer, +a: Nat, +len: Nat, +pg: Nat, +q: Nat, +n_nat: Nat,
  +hsz: {Mm.Buffer.size(b) == U32.mul(U32.from_nat(q), 16384) : U32},
  +hle_pq: Li.Le(pg, q), +hq_lt: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hhb: {Nt.Mem.has_bytes(a, len, pg) == True{} : Bool},
  +hn_le: Li.Le(n_nat, Q.times2(3n, Nt.Byte.words(len)))) ->
  {Sv.Spirv.has(b, Cd.Low8(a), Gr.U(n_nat)) == True{} : Bool}:
  spirv.has.ok.in(b, a, len, pg, q, n_nat, hsz, hq_lt, hn_le, has_bytes.q(a, len, pg, q, hle_pq, hhb))

# Deriving len(ws) <= 8192*q (and N.fits(31n, len(ws))) from St.Words + W.Size
# -----------------------------------------------------------------------------

def read.some.lt(ok: Bool, +b: Mm.Buffer, +j: U32, +x: U32,
  eok: {Me.Has(b, j) == ok : Bool},
  h: {Bool.pick(Maybe<&2, U32>, ok, Some{U32{Mm.Buffer.word(b, j)}}, None{}) == Some{x} : Maybe<&2, U32>}) ->
  {U32.is_lt(j, Mm.Buffer.size(b)) == True{} : Bool}:
  match ok eok h:
    case True{} eok1 _:
      K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, Mm.Buffer.size(b)), eok1)
    case False{} _ h0:
      K.none.some(U32, {U32.is_lt(j, Mm.Buffer.size(b)) == True{} : Bool}, x, h0)

def read.lt.size.of(mb: Maybe<&2, Mm.Buffer>, +j: U32, +sz: U32, +x: U32,
  hsz: {Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb) == Some{sz} : Maybe<&2, U32>},
  hr: {Maybe.bind(&2, Mm.Buffer, U32, mb, b => Me.Read.of(b, j)) == Some{x} : Maybe<&2, U32>}) ->
  {U32.is_lt(j, sz) == True{} : Bool}:
  match mb hsz hr:
    case None{} hsz0 _:
      K.none.some(U32, {U32.is_lt(j, sz) == True{} : Bool}, sz, hsz0)
    case Some{+b} hsz0 hr0:
      %K.some.inj(U32, Mm.Buffer.size(b), sz, hsz0) : {U32.is_lt(j, _) == True{} : Bool}
      read.some.lt(Me.Has(b, j), b, j, x, {==}, hr0)

def words.len.le.go(ws: List<&2, Nt.Wd>, +i: Nat, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +q: Nat,
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hsz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +hle_i: Li.Le(i, Q.times2(13n, q)),
  hw: St.Words(ws, n, m, b, i)) -> Li.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), Q.times2(13n, q)):
  match ws hw:
    case Nil{} _:
      hle_i
    case Con{_, +rest} Tuple{Tuple{+lo, Tuple{_, Tuple{_, Tuple{hr0, _}}}}, more}:
      +f30q = Fr.fits.times2(14n, 16n, q, fq)
      +f32q = Nu.small(30n, Q.times2(14n, q), {==}, f30q)
      +h2i_le : Li.Le(Nat.double(i), Q.times2(14n, q)) =
        (%Q.times2.out(13n, q) : Li.Le(Nat.double(i), _);
         %Equal.sym(Nat, Nat.double(i), Nat.add(i, i), Fr.dbl.add(i)) : Li.Le(_, Nat.double(Q.times2(13n, q)));
         %Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Nat.add(Q.times2(13n, q), Q.times2(13n, q)), Fr.dbl.add(Q.times2(13n, q))) : Li.Le(Nat.add(i, i), _);
         Li.le([i, Q.times2(13n, q)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
           Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, (hle_i, (hle_i, Unit{})), {==}))
      +f32_2i = N.fits.le(32n, Nat.double(i), Q.times2(14n, q), h2i_le, f32q)
      +hlt_u : {U32.is_lt(Gr.U(Nat.double(i)), Gr.U(Q.times2(14n, q))) == True{} : Bool} =
        (%St.at.u(i) : {U32.is_lt(_, Gr.U(Q.times2(14n, q))) == True{} : Bool};
         %Fr.u32.mul.page(q, fq) : {U32.is_lt(St.At(i), _) == True{} : Bool};
         read.lt.size.of(Mm.Buffers.at(m, b), St.At(i), U32.mul(U32.from_nat(q), 16384), lo, hsz, hr0))
      +hlt_2 : Li.Le(1n+Nat.double(i), Q.times2(14n, q)) =
        K.lt.le(Nat.double(i), Q.times2(14n, q),
          Equal.trans(Bool, Nat.is_lt(Nat.double(i), Q.times2(14n, q)), U32.is_lt(Gr.U(Nat.double(i)), Gr.U(Q.times2(14n, q))), True{},
            Equal.sym(Bool, U32.is_lt(Gr.U(Nat.double(i)), Gr.U(Q.times2(14n, q))), Nat.is_lt(Nat.double(i), Q.times2(14n, q)),
              Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(Nat.double(i)), Gr.U(Q.times2(14n, q))), Nat.cmp(Nat.double(i), Q.times2(14n, q)),
                Nu.cmp(Nat.double(i), Q.times2(14n, q), f32_2i, f32q))), hlt_u))
      +hlt_i : Li.Le(1n+i, Q.times2(13n, q)) =
        Wr.le.half(i, Q.times2(13n, q), (%Equal.sym(Nat, Nat.double(Q.times2(13n, q)), Q.times2(14n, q), Q.times2.out(13n, q)) : Li.Le(1n+Nat.double(i), _); hlt_2))
      %K.add.succ(List.length(&2, Nt.Wd, rest), i) :
        Li.Le(_, Q.times2(13n, q))
      words.len.le.go(rest, 1n+i, n, m, b, q, fq, hsz, hlt_i, more)

def words.len.fits31(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +q: Nat,
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hsz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hw: St.Words(ws, n, m, b, 0n)) -> {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}:
  +hle : Li.Le(List.length(&2, Nt.Wd, ws), Q.times2(13n, q)) =
    (%K.add.zero(List.length(&2, Nt.Wd, ws)) : Li.Le(_, Q.times2(13n, q));
     words.len.le.go(ws, 0n, n, m, b, q, fq, hsz, K.le.of_zero(Q.times2(13n, q)), hw))
  N.fits.le(31n, List.length(&2, Nt.Wd, ws), Q.times2(13n, q), hle, N.fits.more(29n, 2n, Q.times2(13n, q), Fr.fits.times2(13n, 16n, q, fq)))

# Single-word write to buffer 1 at At(2 + a) (for 1..4 byte tail of Spirv.write)
# ------------------------------------------------------------------------------

def Wrote(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers) -> Data:
  {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}

def puts.of(+m: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +m2: Mm.Buffers,
  hw1: Wrote(m, b, j, lo, m1), hw2: Wrote(m1, b, U32.add(j, 1), hi, m2)) -> W.Put(m, b, j, lo, hi, m2):
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, b, j, lo), Some{m1}, hw1) :
    {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +c => Me.Write(c, b, U32.add(j, 1), hi)) == Some{m2} : Maybe<&2, Mm.Buffers>}
  hw2

def holds.write.other(+m: Mm.Buffers, +b0: U32, +j0: U32, +v: U32, +m2: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32,
  +hw: Wrote(m, b0, j0, v, m2),
  +d1: {W.Apart(b0, j0, b, j) == True{} : Bool}, +d2: {W.Apart(b0, j0, b, U32.add(j, 1)) == True{} : Bool},
  h: W.Holds(m, b, j, lo, hi)) -> W.Holds(m2, b, j, lo, hi):
  (r0, r1) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, W.other(m, b0, j0, v, m2, b, j, hw, d1), r0),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(j, 1)), Me.Read(m, b, U32.add(j, 1)), Some{hi}, W.other(m, b0, j0, v, m2, b, U32.add(j, 1), hw, d2), r1))

def words.write.buf(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b0: U32, +j0: U32, +v: U32, +m2: Mm.Buffers, +n: Re.Nums, +b: U32, +i: Nat,
  +hw: Wrote(m, b0, j0, v, m2), +hne: {U32.is_eq(b, b0) == False{} : Bool}, h: St.Words(ws, n, m, b, i)) ->
  St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, hh}}}, more}:
      ((lo, (hi, (hr, holds.write.other(m, b0, j0, v, m2, b, St.At(i), lo, hi, hw,
        St.apart.buf(b0, j0, b, St.At(i), hne), St.apart.buf(b0, j0, b, U32.add(St.At(i), 1), hne), hh)))),
       words.write.buf(rest, m, b0, j0, v, m2, n, b, 1n+i, hw, hne, more))

def calm.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v: U32, +m2: Mm.Buffers, +two: U32,
  +hw: Wrote(m, b0, j0, v, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, +hb3: {U32.is_eq(3, b0) == False{} : Bool},
  h: Aw.Calm(m, two)) -> Aw.Calm(m2, two):
  (bg, (r0, (r1, r4))) = h
  (Lo.big.move(m, m2, bg, W.size(m, b0, j0, v, m2, 0, hw)),
   (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, W.other(m, b0, j0, v, m2, 0, 0, hw, St.apart.buf(b0, j0, 0, 0, hb0)), r0),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, W.other(m, b0, j0, v, m2, 0, 1, hw, St.apart.buf(b0, j0, 0, 1, hb0)), r1),
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two}, W.other(m, b0, j0, v, m2, 3, 4, hw, St.apart.buf(b0, j0, 3, 4, hb3)), r4))))

def counts.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v: U32, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +hw: Wrote(m, b0, j0, v, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: St.Counts(m, b, i, pg)) ->
  St.Counts(m2, b, i, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(m, b0, j0, v, m2, b, hw), sz),
    (holds.write.other(m, b0, j0, v, m2, 0, St.At(i), U32.from_nat(pg), 0, hw,
      St.apart.buf(b0, j0, 0, St.At(i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(i), 1), hb0), hp),
     holds.write.other(m, b0, j0, v, m2, 0, St.At(1n+i), U32.from_nat(q), 0, hw,
      St.apart.buf(b0, j0, 0, St.At(1n+i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(1n+i), 1), hb0), hq))))))

def calls.write.buf(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b0: U32, +j0: U32, +v: U32, +m2: Mm.Buffers,
  +hw: Wrote(m, b0, j0, v, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hws}}, more}:
      +d = List.length(&2, Fr.Saved, rest)
      ((hwle,
        (holds.write.other(m, b0, j0, v, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), hw,
          St.apart.buf(b0, j0, 0, St.At(Nat.add(32n, d)), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(Nat.add(32n, d)), 1), hb0), hh),
         words.write.buf(ws, m, b0, j0, v, m2, n, 0, Fr.Fp(d, top, bank), hw, hb0, hws))),
       calls.write.buf(rest, n, top, m, b0, j0, v, m2, hw, hb0, more))

def words.write1.below(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +k: Nat, +lo: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +hw: Wrote(m, b, St.At(k), lo, m2), +hk: {N.fits(31n, k) == True{} : Bool},
  +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), i)) == True{} : Bool},
  +hlt: Li.Le(1n+k, i), h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Tuple{+wl, Tuple{+wh, Tuple{hr, hh}}}, more}:
      +hi = N.fits.le(31n, i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i),
        Li.le([i, List.length(&2, Nt.Wd, rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, k), Nat.is_eq(k, i), False{}, Q.neq.sym(i, k), K.lt.ne(k, i, K.le.lt(k, i, hlt)))
      +hf2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf)
      ((wl, (wh, (hr, holds.write.other(m, b, St.At(k), lo, m2, b, St.At(i), wl, wh, hw,
        St.apart.at.ll(b, k, i, hk, hi, hne), St.apart.at.lh(b, k, i, hk, hi), hh)))),
       words.write1.below(rest, m, b, k, lo, m2, n, 1n+i, hw, hk, hf2, K.le.succ(1n+k, i, hlt), more))

def words.write1.set.go(ws: List<&2, Nt.Wd>, k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +lo: U32, +hi: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +hw: Wrote(m, b, St.At(Nat.add(k, i)), lo, m2),
  +hr1: Ov.Reads(m, b, U32.add(St.At(Nat.add(k, i)), 1), hi),
  +sz: {W.Size(m2, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +f31q: {N.fits(31n, Q.times2(13n, q)) == True{} : Bool},
  +hfk: {N.fits(31n, Nat.add(k, i)) == True{} : Bool},
  +hki: Li.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), i)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w), n, m2, b, i):
  match ws k h:
    case Nil{} 0n _:
      +r0 = W.there(m, b, St.At(i), lo, m2, hw)
      +r1 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(St.At(i), 1)), Me.Read(m, b, U32.add(St.At(i), 1)), Some{hi},
        W.other(m, b, St.At(i), lo, m2, b, U32.add(St.At(i), 1), hw, St.apart.at.lh(b, i, i, hfk, hfk)), hr1)
      ((lo, (hi, (hr, (r0, r1)))), Unit{})
    case Nil{} 1n++j _:
      +hi_lt = Li.le([i, j, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hki, Unit{}), {==})
      +ek = K.add.succ(j, i)
      (Rf.raw.nil.in(n, m2, b, i, Rf.buf.in.slot(m2, b, q, i, sz, fq, hi_lt)),
       words.write1.set.go(Nil{}, j, m, b, q, lo, hi, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Wrote(m, b, St.At(_), lo, m2); hw),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Ov.Reads(m, b, U32.add(St.At(_), 1), hi); hr1),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q), hr, Unit{}))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf)
      +r0 = W.there(m, b, St.At(i), lo, m2, hw)
      +r1 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(St.At(i), 1)), Me.Read(m, b, U32.add(St.At(i), 1)), Some{hi},
        W.other(m, b, St.At(i), lo, m2, b, U32.add(St.At(i), 1), hw, St.apart.at.lh(b, i, i, hfk, hfk)), hr1)
      ((lo, (hi, (hr, (r0, r1)))),
       words.write1.below(rest, m, b, i, lo, m2, n, 1n+i, hw, hfk, hf2, K.le.refl(1n+i), more))
    case Con{_, +rest} 1n++j Tuple{Tuple{+wl, Tuple{+wh, Tuple{hwr, hh}}}, more}:
      +hi0 = N.fits.le(31n, i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})))
      +ek = K.add.succ(j, i)
      +hf2 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool} =
        (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf)
      ((wl, (wh, (hwr, holds.write.other(m, b, St.At(1n+Nat.add(j, i)), lo, m2, b, St.At(i), wl, wh, hw,
        St.apart.at.ll(b, 1n+Nat.add(j, i), i, hfk, hi0, hne), St.apart.at.lh(b, 1n+Nat.add(j, i), i, hfk, hi0), hh)))),
       words.write1.set.go(rest, j, m, b, q, lo, hi, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Wrote(m, b, St.At(_), lo, m2); hw),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Ov.Reads(m, b, U32.add(St.At(_), 1), hi); hr1),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         hf2, hr, more))

def inv.put.mem1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +hw: Wrote(m, 1, St.At(2n+a), lo, m2),
  +hr1: Ov.Reads(m, 1, U32.add(St.At(2n+a), 1), hi),
  +ha: Li.Le(1n+(2n+a), Q.times2(13n, pg)),
  hr: Re.Is(n, w, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, 2n+a, w), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (+hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +f29q = Fr.fits.times2(13n, 16n, q, fq)
  +f31q : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool} = N.fits.more(29n, 2n, Q.times2(13n, q), f29q)
  +hle_q : Li.Le(1n+(2n+a), Q.times2(13n, q)) =
    K.le.trans(1n+(2n+a), Q.times2(13n, pg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hfk = N.fits.le(31n, 2n+a, Q.times2(13n, q), nat.lt.le.inv(2n+a, Q.times2(13n, q), hle_q), f31q)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(m, 1, St.At(2n+a), lo, m2, 1, hw), hsz)
  +hws = words.len.fits31(ws, n, m, 1, q, fq, hsz, hmem)
  +hws0 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), 0n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, ws), 0n), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : {N.fits(31n, _) == True{} : Bool}; hws)
  +hw0 : Wrote(m, 1, St.At(Nat.add(2n+a, 0n)), lo, m2) = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : Wrote(m, 1, St.At(_), lo, m2); hw)
  +hr1_0 : Ov.Reads(m, 1, U32.add(St.At(Nat.add(2n+a, 0n)), 1), hi) = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : Ov.Reads(m, 1, U32.add(St.At(_), 1), hi); hr1)
  +hfk0 : {N.fits(31n, Nat.add(2n+a, 0n)) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : {N.fits(31n, _) == True{} : Bool}; hfk)
  +hle_q0 : Li.Le(1n+Nat.add(2n+a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(2n+a, 0n), 2n+a, K.add.zero(2n+a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, 2n+a, w), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, 2n+a, w), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), Wr.mem.get.set.gt1(ws, a, w)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       +fws => fa => words.write.buf(fws, m, 1, St.At(2n+a), lo, m2, n, 2, 0n, hw, {==}, fa),
       +fpg => fc => counts.write.buf(m, 1, St.At(2n+a), lo, m2, 2, 18n, fpg, hw, {==}, fc)))
  (calm.write.buf(m, 1, St.At(2n+a), lo, m2, two, hw, {==}, {==}, hcalm),
   (Fr.room.move(m, m2, top, W.size(m, 1, St.At(2n+a), lo, m2, 0, hw), hroom),
    ((words.write.buf(gs, m, 1, St.At(2n+a), lo, m2, n, 0, 8n, hw, {==}, hgs),
      (words.write1.set.go(ws, 2n+a, m, 1, q, lo, hi, m2, n, w, 0n, hw0, hr1_0, hsz2, fq, f31q, hfk0, hle_q0, hws0, hr, hmem),
       (counts.write.buf(m, 1, St.At(2n+a), lo, m2, 1, 16n, pg, hw, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (words.write.buf(vs, m, 1, St.At(2n+a), lo, m2, n, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), hw, {==}, hvs),
      calls.write.buf(cs, n, top, m, 1, St.At(2n+a), lo, m2, hw, {==}, hcalls)))))

# Spirv.write updates Sp.Inv to Nt.Mem.put(Nt.Bytes.words(x), ws, 2 + a)
# ----------------------------------------------------------------------

def write.eq.with(+m: Mm.Buffers, +b1: Mm.Buffer, +j: U32, +w: Word(32n),
  +hat: {Mm.Buffers.at(m, 1) == Some{b1} : Maybe<&2, Mm.Buffer>},
  +hin: W.In(m, 1, j)) ->
  Wrote(m, 1, j, U32{w}, Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, j, w))):
  (+sz, (hsz, hlt)) = hin
  +hsz_b1 : {Mm.Buffer.size(b1) == sz : U32} =
    K.some.inj(U32, Mm.Buffer.size(b1), sz,
      Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(b1)}, W.Size(m, 1), Some{sz},
        Equal.sym(Maybe<&2, U32>, W.Size(m, 1), Some{Mm.Buffer.size(b1)},
          Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, c => Mm.Buffer.size(c), mb), Mm.Buffers.at(m, 1), Some{b1}, hat)), hsz))
  +hhas : {Me.Has(b1, j) == True{} : Bool} = (%Equal.sym(U32, Mm.Buffer.size(b1), sz, hsz_b1) : {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, _)) == True{} : Bool}; hlt)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 1), Some{b1}, hat) :
    {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(m, 1, j, U32{w}, c)) == Some{Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, j, w))} : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Bool, Me.Has(b1, j), True{}, hhas) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, j, w))}, None{}) == Some{Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, j, w))} : Maybe<&2, Mm.Buffers>}
  {==}

def put.eq.with2(+m: Mm.Buffers, +b1: Mm.Buffer, +j: U32, +lo: Word(32n), +hi: Word(32n),
  +hat: {Mm.Buffers.at(m, 1) == Some{b1} : Maybe<&2, Mm.Buffer>},
  +in0: W.In(m, 1, j), +in1: W.In(m, 1, U32.add(j, 1))) ->
  W.Put(m, 1, j, U32{lo}, U32{hi}, Mm.Buffers.with(m, 1, Mm.Buffer.with_word(Mm.Buffer.with_word(b1, j, lo), U32.inc(j), hi))):
  (+sz, (hsz, hlt)) = in1
  +b1a = Mm.Buffer.with_word(b1, j, lo)
  +m1 = Mm.Buffers.with(m, 1, b1a)
  +hw1 = write.eq.with(m, b1, j, lo, hat, in0)
  +hat1 : {Mm.Buffers.at(m1, 1) == Some{b1a} : Maybe<&2, Mm.Buffer>} = W.with.same(m, 1, b1a)
  +in1_m1 : W.In(m1, 1, U32.add(j, 1)) = (sz, (Equal.trans(Maybe<&2, U32>, W.Size(m1, 1), W.Size(m, 1), Some{sz}, W.size(m, 1, j, U32{lo}, m1, 1, hw1), hsz), hlt))
  +hw2_0 = write.eq.with(m1, b1a, U32.add(j, 1), hi, hat1, in1_m1)
  +hw2 : Wrote(m1, 1, U32.add(j, 1), U32{hi}, Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1a, U32.inc(j), hi))) =
    (%Equal.sym(U32, U32.inc(j), U32.add(j, 1), u32.inc.eq.add1(j)) : Wrote(m1, 1, U32.add(j, 1), U32{hi}, Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1a, _, hi)));
     %buffers.with.twice(m, 1, b1a, Mm.Buffer.with_word(b1a, U32.add(j, 1), hi)) : Wrote(m1, 1, U32.add(j, 1), U32{hi}, _); hw2_0)
  puts.of(m, 1, j, U32{lo}, U32{hi}, m1, Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1a, U32.inc(j), hi)), hw1, hw2)

def inv.put.mem1.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +bs: List<&2, Word(8n)>, +lo: U32,
  +hw: Wrote(m, 1, St.At(2n+a), lo, m2),
  +ha: Li.Le(1n+(2n+a), Q.times2(13n, pg)),
  hfin: @+hi: U32 -> Re.Is(n, Nt.Wd.raw{bs}, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hr1: Sigma<&2, &2, U32, hi => Ov.Reads(m, 1, U32.add(St.At(2n+a), 1), hi)>) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, 2n+a, Nt.Wd.raw{bs}), gs, pg, cap, ok}, vs, cs, bank, m2):
  (+hi, r1) = hr1
  inv.put.mem1(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, Nt.Wd.raw{bs}, lo, hi, hw, r1, ha, hfin(hi), hinv)

def inv.slot.in(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +k: Nat,
  +hk: Li.Le(1n+k, Q.times2(13n, pg)),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.P2(W.In(m, 1, St.At(k)), W.In(m, 1, U32.add(St.At(k), 1))):
  (_, (_, ((_, (_, ((+q, (+hle_pq, (+hlt_q, (+hsz, _)))), _))), _))) = hinv
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q = K.le.trans(1n+k, Q.times2(13n, pg), Q.times2(13n, q), hk,
    (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
     %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
     Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  Rf.buf.in.slot(m, 1, q, k, hsz, fq, hle_q)

def inv.words.fits31(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}:
  (_, (_, ((_, (hmem, ((+q, (_, (+hlt_q, (+hsz, _)))), _))), _))) = hinv
  words.len.fits31(ws, n, m, 1, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)), hsz, hmem)

def at.inc2(+k: Nat) -> {U32.inc(U32.inc(St.At(k))) == St.At(1n+k) : U32}:
  %Equal.sym(U32, U32.inc(U32.inc(St.At(k))), U32.add(U32.inc(St.At(k)), 1), u32.inc.eq.add1(U32.inc(St.At(k)))) : {_ == St.At(1n+k) : U32}
  %Equal.sym(U32, U32.inc(St.At(k)), U32.add(St.At(k), 1), u32.inc.eq.add1(St.At(k))) : {U32.add(_, 1) == St.At(1n+k) : U32}
  %Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {U32.add(U32.add(_, 1), 1) == St.At(1n+k) : U32}
  %Equal.sym(U32, St.At(1n+k), Gr.U(2n+Nat.double(k)), St.at.u(1n+k)) : {U32.add(U32.add(Gr.U(Nat.double(k)), 1), 1) == _ : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, {==})

# LAW: Spirv.write(x, At(2+a), b1) updates Sp.Inv to Mem.put(Bytes.words(x), ws, 2+a) and preserves Same3 and word 5 == 0
def spirv.write.inv(x: List<&2, Word(8n)>, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +b1: Mm.Buffer, +a: Nat,
  +hat: {Mm.Buffers.at(m, 1) == Some{b1} : Maybe<&2, Mm.Buffer>},
  +hle: Li.Le(Nat.add(Nt.Byte.words(List.length(&2, Word(8n), x)), 2n+a), Q.times2(13n, pg)),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.P2(Bl.Same3(m, Mm.Buffers.with(m, 1, Sv.Spirv.write(x, St.At(2n+a), b1))),
    K.P2(Ov.Reads(Mm.Buffers.with(m, 1, Sv.Spirv.write(x, St.At(2n+a), b1)), 0, 5, 0),
      Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a), gs, pg, cap, ok}, vs, cs, bank, Mm.Buffers.with(m, 1, Sv.Spirv.write(x, St.At(2n+a), b1))))):
  match x hle:
    case Nil{} _:
      +em = buffers.with.same(m, 1, b1, hat)
      %Equal.sym(Mm.Buffers, Mm.Buffers.with(m, 1, b1), m, em) :
        K.P2(Bl.Same3(m, _), K.P2(Ov.Reads(_, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, _)))
      ({==}, (r5, hinv))
    case Con{+b0, Nil{}} +hle0:
      +w0 = Sd.Word.pad(8n, 24n, b0)
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hw = write.eq.with(m, b1, St.At(2n+a), w0, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, St.At(2n+a), w0))
      (Bl.same3.write(m, 1, St.At(2n+a), U32{w0}, m2, hw, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0}, W.other(m, 1, St.At(2n+a), U32{w0}, m2, 0, 5, hw, St.apart.buf(1, St.At(2n+a), 0, 5, {==})), r5),
        inv.put.mem1.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, [b0], U32{w0}, hw, hle0,
          +hi => (%Equal.sym(Re.Bs(), Re.Four(U32{w0}, Re.Four(hi, Nil{})), Con{b0, Con{Word.zero(8n), Con{Word.zero(8n), Con{Word.zero(8n), Re.Four(hi, Nil{})}}}}, four1(b0, Re.Four(hi, Nil{}))) :
            Re.Starts([b0], _); ({==}, Unit{})),
          hinv, Rf.read.in(m, 1, U32.add(St.At(2n+a), 1), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin)))))
    case Con{+b0, Con{+b1b, Nil{}}} +hle0:
      +w0 = Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1b))
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hw = write.eq.with(m, b1, St.At(2n+a), w0, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, St.At(2n+a), w0))
      (Bl.same3.write(m, 1, St.At(2n+a), U32{w0}, m2, hw, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0}, W.other(m, 1, St.At(2n+a), U32{w0}, m2, 0, 5, hw, St.apart.buf(1, St.At(2n+a), 0, 5, {==})), r5),
        inv.put.mem1.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, [b0, b1b], U32{w0}, hw, hle0,
          +hi => (%Equal.sym(Re.Bs(), Re.Four(U32{w0}, Re.Four(hi, Nil{})), Con{b0, Con{b1b, Con{Word.zero(8n), Con{Word.zero(8n), Re.Four(hi, Nil{})}}}}, four2(b0, b1b, Re.Four(hi, Nil{}))) :
            Re.Starts([b0, b1b], _); ({==}, ({==}, Unit{}))),
          hinv, Rf.read.in(m, 1, U32.add(St.At(2n+a), 1), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin)))))
    case Con{+b0, Con{+b1b, Con{+b2b, Nil{}}}} +hle0:
      +w0 = Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1b, b2b)))
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hw = write.eq.with(m, b1, St.At(2n+a), w0, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, St.At(2n+a), w0))
      (Bl.same3.write(m, 1, St.At(2n+a), U32{w0}, m2, hw, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0}, W.other(m, 1, St.At(2n+a), U32{w0}, m2, 0, 5, hw, St.apart.buf(1, St.At(2n+a), 0, 5, {==})), r5),
        inv.put.mem1.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, [b0, b1b, b2b], U32{w0}, hw, hle0,
          +hi => (%Equal.sym(Re.Bs(), Re.Four(U32{w0}, Re.Four(hi, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{Word.zero(8n), Re.Four(hi, Nil{})}}}}, four3(b0, b1b, b2b, Re.Four(hi, Nil{}))) :
            Re.Starts([b0, b1b, b2b], _); ({==}, ({==}, ({==}, Unit{})))),
          hinv, Rf.read.in(m, 1, U32.add(St.At(2n+a), 1), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin)))))
    case Con{+b0, Con{+b1b, Con{+b2b, Con{+b3b, Nil{}}}}} +hle0:
      +w0 = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1b, Sd.Word.cat(8n, 8n, b2b, b3b)))
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hw = write.eq.with(m, b1, St.At(2n+a), w0, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(b1, St.At(2n+a), w0))
      (Bl.same3.write(m, 1, St.At(2n+a), U32{w0}, m2, hw, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0}, W.other(m, 1, St.At(2n+a), U32{w0}, m2, 0, 5, hw, St.apart.buf(1, St.At(2n+a), 0, 5, {==})), r5),
        inv.put.mem1.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, [b0, b1b, b2b, b3b], U32{w0}, hw, hle0,
          +hi => (%Equal.sym(Re.Bs(), Re.Four(U32{w0}, Re.Four(hi, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{b3b, Re.Four(hi, Nil{})}}}}, four4(b0, b1b, b2b, b3b, Re.Four(hi, Nil{}))) :
            Re.Starts([b0, b1b, b2b, b3b], _); ({==}, ({==}, ({==}, ({==}, Unit{}))))),
          hinv, Rf.read.in(m, 1, U32.add(St.At(2n+a), 1), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin)))))
    case Con{+b0, Con{+b1b, Con{+b2b, Con{+b3b, Con{+b4b, Nil{}}}}}} +hle0:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1b, Sd.Word.cat(8n, 8n, b2b, b3b)))
      +hi = Sd.Word.pad(8n, 24n, b4b)
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hp = put.eq.with2(m, b1, St.At(2n+a), lo, hi, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(Mm.Buffer.with_word(b1, St.At(2n+a), lo), U32.inc(St.At(2n+a)), hi))
      +hre : Re.Is(n, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b]}, U32{lo}, U32{hi}) =
        (%Equal.sym(Re.Bs(), Re.Four(U32{lo}, Re.Four(U32{hi}, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{b3b, Re.Four(U32{hi}, Nil{})}}}}, four4(b0, b1b, b2b, b3b, Re.Four(U32{hi}, Nil{}))) : Re.Starts([b0, b1b, b2b, b3b, b4b], _);
         %Equal.sym(Re.Bs(), Re.Four(U32{hi}, Nil{}), Con{b4b, Con{Word.zero(8n), Con{Word.zero(8n), Con{Word.zero(8n), Nil{}}}}}, four1(b4b, Nil{})) : Re.Starts([b0, b1b, b2b, b3b, b4b], Con{b0, Con{b1b, Con{b2b, Con{b3b, _}}}});
         ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))
      (Bl.same3.put(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, hp, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
          W.puts.other(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, 0, 5, hp, St.apart.buf(1, St.At(2n+a), 0, 5, {==}), St.apart.buf(1, U32.add(St.At(2n+a), 1), 0, 5, {==})), r5),
        Wr.inv.put.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b]}, U32{lo}, U32{hi}, hp, hle0, inv.words.fits31(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hinv), hre, hinv)))
    case Con{+b0, Con{+b1b, Con{+b2b, Con{+b3b, Con{+b4b, Con{+b5b, Nil{}}}}}}} +hle0:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1b, Sd.Word.cat(8n, 8n, b2b, b3b)))
      +hi = Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b4b, b5b))
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hp = put.eq.with2(m, b1, St.At(2n+a), lo, hi, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(Mm.Buffer.with_word(b1, St.At(2n+a), lo), U32.inc(St.At(2n+a)), hi))
      +hre : Re.Is(n, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b]}, U32{lo}, U32{hi}) =
        (%Equal.sym(Re.Bs(), Re.Four(U32{lo}, Re.Four(U32{hi}, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{b3b, Re.Four(U32{hi}, Nil{})}}}}, four4(b0, b1b, b2b, b3b, Re.Four(U32{hi}, Nil{}))) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b], _);
         %Equal.sym(Re.Bs(), Re.Four(U32{hi}, Nil{}), Con{b4b, Con{b5b, Con{Word.zero(8n), Con{Word.zero(8n), Nil{}}}}}, four2(b4b, b5b, Nil{})) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b], Con{b0, Con{b1b, Con{b2b, Con{b3b, _}}}});
         ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))
      (Bl.same3.put(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, hp, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
          W.puts.other(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, 0, 5, hp, St.apart.buf(1, St.At(2n+a), 0, 5, {==}), St.apart.buf(1, U32.add(St.At(2n+a), 1), 0, 5, {==})), r5),
        Wr.inv.put.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b]}, U32{lo}, U32{hi}, hp, hle0, inv.words.fits31(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hinv), hre, hinv)))
    case Con{+b0, Con{+b1b, Con{+b2b, Con{+b3b, Con{+b4b, Con{+b5b, Con{+b6b, Nil{}}}}}}}} +hle0:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1b, Sd.Word.cat(8n, 8n, b2b, b3b)))
      +hi = Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b4b, Sd.Word.cat(8n, 8n, b5b, b6b)))
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, hle0, hinv)
      +hp = put.eq.with2(m, b1, St.At(2n+a), lo, hi, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +m2 = Mm.Buffers.with(m, 1, Mm.Buffer.with_word(Mm.Buffer.with_word(b1, St.At(2n+a), lo), U32.inc(St.At(2n+a)), hi))
      +hre : Re.Is(n, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b]}, U32{lo}, U32{hi}) =
        (%Equal.sym(Re.Bs(), Re.Four(U32{lo}, Re.Four(U32{hi}, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{b3b, Re.Four(U32{hi}, Nil{})}}}}, four4(b0, b1b, b2b, b3b, Re.Four(U32{hi}, Nil{}))) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b, b6b], _);
         %Equal.sym(Re.Bs(), Re.Four(U32{hi}, Nil{}), Con{b4b, Con{b5b, Con{b6b, Con{Word.zero(8n), Nil{}}}}}, four3(b4b, b5b, b6b, Nil{})) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b, b6b], Con{b0, Con{b1b, Con{b2b, Con{b3b, _}}}});
         ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))
      (Bl.same3.put(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, hp, {==}),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
          W.puts.other(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m2, 0, 5, hp, St.apart.buf(1, St.At(2n+a), 0, 5, {==}), St.apart.buf(1, U32.add(St.At(2n+a), 1), 0, 5, {==})), r5),
        Wr.inv.put.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m2, a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b]}, U32{lo}, U32{hi}, hp, hle0, inv.words.fits31(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hinv), hre, hinv)))
    case Con{+b0, Con{+b1b, Con{+b2b, Con{+b3b, Con{+b4b, Con{+b5b, Con{+b6b, Con{+b7b, +rest}}}}}}}} +hle0:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1b, Sd.Word.cat(8n, 8n, b2b, b3b)))
      +hi = Sd.Word.cat(8n, 24n, b4b, Sd.Word.cat(8n, 16n, b5b, Sd.Word.cat(8n, 8n, b6b, b7b)))
      +ha1 : Li.Le(1n+(2n+a), Q.times2(13n, pg)) =
        Li.le([Nt.Byte.words(List.length(&2, Word(8n), rest)), 2n+a, Q.times2(13n, pg)],
          [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hle0, Unit{}), {==})
      +hin = inv.slot.in(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, 2n+a, ha1, hinv)
      +hp = put.eq.with2(m, b1, St.At(2n+a), lo, hi, hat, K.p2.fst(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin), K.p2.snd(W.In(m, 1, St.At(2n+a)), W.In(m, 1, U32.add(St.At(2n+a), 1)), hin))
      +b1_next = Mm.Buffer.with_word(Mm.Buffer.with_word(b1, St.At(2n+a), lo), U32.inc(St.At(2n+a)), hi)
      +m1 = Mm.Buffers.with(m, 1, b1_next)
      +hre : Re.Is(n, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b]}, U32{lo}, U32{hi}) =
        (%Equal.sym(Re.Bs(), Re.Four(U32{lo}, Re.Four(U32{hi}, Nil{})), Con{b0, Con{b1b, Con{b2b, Con{b3b, Re.Four(U32{hi}, Nil{})}}}}, four4(b0, b1b, b2b, b3b, Re.Four(U32{hi}, Nil{}))) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b], _);
         %Equal.sym(Re.Bs(), Re.Four(U32{hi}, Nil{}), Con{b4b, Con{b5b, Con{b6b, Con{b7b, Nil{}}}}}, four4(b4b, b5b, b6b, b7b, Nil{})) : Re.Starts([b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b], Con{b0, Con{b1b, Con{b2b, Con{b3b, _}}}});
         ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))
      +s3_1 = Bl.same3.put(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m1, hp, {==})
      +r5_1 = Equal.trans(Maybe<&2, U32>, Me.Read(m1, 0, 5), Me.Read(m, 0, 5), Some{0},
        W.puts.other(m, 1, St.At(2n+a), U32{lo}, U32{hi}, m1, 0, 5, hp, St.apart.buf(1, St.At(2n+a), 0, 5, {==}), St.apart.buf(1, U32.add(St.At(2n+a), 1), 0, 5, {==})), r5)
      +hinv1 = Wr.inv.put.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, m1, a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b]}, U32{lo}, U32{hi}, hp, ha1, inv.words.fits31(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hinv), hre, hinv)
      +hle_next : Li.Le(Nat.add(Nt.Byte.words(List.length(&2, Word(8n), rest)), 2n+(1n+a)), Q.times2(13n, pg)) =
        (%Equal.sym(Nat, Nat.add(Nt.Byte.words(List.length(&2, Word(8n), rest)), 3n+a), 1n+Nat.add(Nt.Byte.words(List.length(&2, Word(8n), rest)), 2n+a), K.add.succ(Nt.Byte.words(List.length(&2, Word(8n), rest)), 2n+a)) : Li.Le(_, Q.times2(13n, pg)); hle0)
      +m1_wr = Mm.Buffers.with(m1, 1, Sv.Spirv.write(rest, St.At(2n+(1n+a)), b1_next))
      +ws_next = Nt.Wds.set(ws, 2n+a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b]})
      +ih = spirv.write.inv(rest, n, top, two, ws_next, gs, pg, cap, ok, vs, cs, bank,
        m1, b1_next, 1n+a, W.with.same(m, 1, b1_next), hle_next, r5_1, hinv1)
      +s3_2 = K.p2.fst(Bl.Same3(m1, m1_wr), K.P2(Ov.Reads(m1_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(rest), ws_next, 2n+(1n+a)), gs, pg, cap, ok}, vs, cs, bank, m1_wr)), ih)
      +ih_r = K.p2.snd(Bl.Same3(m1, m1_wr), K.P2(Ov.Reads(m1_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(rest), ws_next, 2n+(1n+a)), gs, pg, cap, ok}, vs, cs, bank, m1_wr)), ih)
      +r5_2 = K.p2.fst(Ov.Reads(m1_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(rest), ws_next, 2n+(1n+a)), gs, pg, cap, ok}, vs, cs, bank, m1_wr), ih_r)
      +hinv2 = K.p2.snd(Ov.Reads(m1_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(rest), ws_next, 2n+(1n+a)), gs, pg, cap, ok}, vs, cs, bank, m1_wr), ih_r)
      +m_fin = Mm.Buffers.with(m, 1, Sv.Spirv.write(rest, U32.inc(U32.inc(St.At(2n+a))), b1_next))
      +em : {Mm.Buffers.with(m1, 1, Sv.Spirv.write(rest, St.At(2n+(1n+a)), b1_next)) == m_fin : Mm.Buffers} =
        Equal.trans(Mm.Buffers, Mm.Buffers.with(m1, 1, Sv.Spirv.write(rest, St.At(2n+(1n+a)), b1_next)),
          Mm.Buffers.with(m, 1, Sv.Spirv.write(rest, St.At(2n+(1n+a)), b1_next)), m_fin,
          buffers.with.twice(m, 1, b1_next, Sv.Spirv.write(rest, St.At(2n+(1n+a)), b1_next)),
          Equal.cong(U32, Mm.Buffers, j => Mm.Buffers.with(m, 1, Sv.Spirv.write(rest, j, b1_next)),
            St.At(2n+(1n+a)), U32.inc(U32.inc(St.At(2n+a))), Equal.sym(U32, U32.inc(U32.inc(St.At(2n+a))), St.At(2n+(1n+a)), at.inc2(2n+a))))
      (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), (%em : Bl.Same3(m1, _); s3_2), s3_1),
       ((%em : Ov.Reads(_, 0, 5, 0); r5_2),
        (%em : Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(rest), Nt.Wds.set(ws, 2n+a, Nt.Wd.raw{[b0, b1b, b2b, b3b, b4b, b5b, b6b, b7b]}), 1n+(2n+a)), gs, pg, cap, ok}, vs, cs, bank, _); hinv2)))

# Output reading: Nt.Mem.read(ws, pg, Wd.slot{a, len}) == Some{out} -> Sv.Spirv.said(m, Low8(a), len) == Some{out}
# ---------------------------------------------------------------------------------------------------------------

def starts.get(bs: Re.Bs(), ys: Re.Bs(), i: Nat, +b: Word(8n),
  hs: Re.Starts(bs, ys), hg: {List.get(&2, Word(8n), bs, i) == Some{b} : Maybe<&2, Word(8n)>}) ->
  {List.get(&2, Word(8n), ys, i) == Some{b} : Maybe<&2, Word(8n)>}:
  match bs ys i hs hg:
    case Nil{} _ _ _ h0:
      K.none.some(Word(8n), {List.get(&2, Word(8n), ys, i) == Some{b} : Maybe<&2, Word(8n)>}, b, h0)
    case Con{_, _} Nil{} _ hbad _:
      Empty.absurd({None{} == Some{b} : Maybe<&2, Word(8n)>}, hbad)
    case Con{+x, _} Con{+y, _} 0n Tuple{exy, _} h0:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, v => Some{v}, y, b,
        Equal.trans(Word(8n), y, x, b, Equal.sym(Word(8n), x, y, exy), K.some.inj(Word(8n), x, b, h0)))
    case Con{_, +br} Con{_, +yr} 1n+p Tuple{_, hr} h0:
      starts.get(br, yr, p, b, hr, h0)

def read.of.word.eq(ok: Bool, +buf: Mm.Buffer, +j: U32, +v: U32,
  h: {Bool.pick(Maybe<&2, U32>, ok, Some{U32{Mm.Buffer.word(buf, j)}}, None{}) == Some{v} : Maybe<&2, U32>}) ->
  {U32{Mm.Buffer.word(buf, j)} == v : U32}:
  match ok h:
    case True{} rt:
      K.some.inj(U32, U32{Mm.Buffer.word(buf, j)}, v, rt)
    case False{} rf:
      K.none.some(U32, {U32{Mm.Buffer.word(buf, j)} == v : U32}, v, rf)

def raw.word8(w: Nt.Wd, +d: Word(8n)) -> Word(8n):
  match w:
    case Nt.Wd.word{8n, v}:
      v
    case _:
      d

def raw.map.some(mb: Maybe<&2, Word(8n)>, +b: Word(8n),
  h: {Maybe.map(&2, Word(8n), Nt.Wd, v => Nt.Wd.word{8n, v}, mb) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) ->
  {mb == Some{b} : Maybe<&2, Word(8n)>}:
  match mb h:
    case None{} hn:
      K.none.some(Nt.Wd, {None{} == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hn)
    case Some{+b1} hsome:
      +ewd = K.some.inj(Nt.Wd, Nt.Wd.word{8n, b1}, Nt.Wd.word{8n, b}, hsome)
      +eb : {b1 == b : Word(8n)} = Equal.cong(Nt.Wd, Word(8n), w => raw.word8(w, b), Nt.Wd.word{8n, b1}, Nt.Wd.word{8n, b}, ewd)
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, v => Some{v}, b1, b, eb)

def mem.byte.eq.word(+bs: Re.Bs(), +a: Nat, +i: Nat, +b: Word(8n), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  h2: {Maybe.map(&2, Word(8n), Nt.Wd, v => Nt.Wd.word{8n, v}, List.get(&2, Word(8n), bs, i)) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>},
  hwg: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, Nt.Wd.raw{bs}, lo, hi), W.Holds(m, 1, St.At(Nat.add(a, 0n)), lo, hi))>>) ->
  {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}:
  (+lo, (+hi, (hs, (r0, r1)))) = hwg
  +r0a : {Me.Read.of(buf, St.At(a)) == Some{lo} : Maybe<&2, U32>} =
    (%hat : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, St.At(a))) == Some{lo} : Maybe<&2, U32>};
     %K.add.zero(a) : {Me.Read(m, 1, St.At(_)) == Some{lo} : Maybe<&2, U32>}; r0)
  +r1a : {Me.Read.of(buf, U32.add(St.At(a), 1)) == Some{hi} : Maybe<&2, U32>} =
    (%hat : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, U32.add(St.At(a), 1))) == Some{hi} : Maybe<&2, U32>};
     %K.add.zero(a) : {Me.Read(m, 1, U32.add(St.At(_), 1)) == Some{hi} : Maybe<&2, U32>}; r1)
  +elo = read.of.word.eq(Me.Has(buf, St.At(a)), buf, St.At(a), lo, r0a)
  +ehi : {U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))} == hi : U32} =
    (%Equal.sym(U32, U32.inc(St.At(a)), U32.add(St.At(a), 1), u32.inc.eq.add1(St.At(a))) : {U32{Mm.Buffer.word(buf, _)} == hi : U32};
     read.of.word.eq(Me.Has(buf, U32.add(St.At(a), 1)), buf, U32.add(St.At(a), 1), hi, r1a))
  +hg_bs = raw.map.some(List.get(&2, Word(8n), bs, i), b, h2)
  %Equal.sym(U32, U32{Mm.Buffer.word(buf, St.At(a))}, lo, elo) :
    {List.get(&2, Word(8n), Re.Four(_, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}
  %Equal.sym(U32, U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, hi, ehi) :
    {List.get(&2, Word(8n), Re.Four(lo, Re.Four(_, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}
  starts.get(bs, Re.Four(lo, Re.Four(hi, Nil{})), i, b, hs, hg_bs)

def list.get.nil(i: Nat) -> {List.get(&2, Word(8n), Nil{}, i) == None{} : Maybe<&2, Word(8n)>}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def mem.byte.eq.some(w0: Nt.Wd, +ws: List<&2, Nt.Wd>, +a: Nat, +i: Nat, +b: Word(8n), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  +hw: St.Words(ws, n, m, 1, 0n),
  eg0: {List.get(&2, Nt.Wd, ws, a) == Some{w0} : Maybe<&2, Nt.Wd>},
  h1a: {Nt.Raw.get(Some{w0}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) ->
  {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}:
  match w0 eg0 h1a:
    case Nt.Wd.raw{+bs} eg1 h2:
      mem.byte.eq.word(bs, a, i, b, n, m, buf, hat, h2, St.word.get(ws, a, n, m, 1, 0n, Nt.Wd.raw{bs}, hw, eg1))
    case Nt.Wd.ptr{_, _, _, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.ctor{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.odd{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.lab{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.rfl{} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.opq{} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.nil{} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.nat{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.word{_, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.u32{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.fun{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.exp{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.none{} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.hdr{_, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.fwd{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.adr{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.num{_} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.arr{_, _, _, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.flat{_, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)
    case Nt.Wd.slot{_, _} _ hbad:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, hbad)

def mem.byte.eq.get(mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +a: Nat, +i: Nat, +b: Word(8n), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  +hw: St.Words(ws, n, m, 1, 0n),
  +eg: {List.get(&2, Nt.Wd, ws, a) == mw : Maybe<&2, Nt.Wd>},
  h0: {Nt.Raw.get(Some{Maybe.default(&2, Nt.Wd, Nt.Wds.get(ws, a), Nt.Wd.raw{Nil{}})}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) ->
  {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}:
  match mw eg h0:
    case None{} eg0 h1:
      +hget : {Nt.Wds.get(ws, a) == None{} : Maybe<&2, Nt.Wd>} =
        Equal.trans(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, a), List.get(&2, Nt.Wd, ws, a), None{}, Rf.wds.get.eq(ws, a), eg0)
      +h1a : {Nt.Raw.get(Some{Nt.Wd.raw{Nil{}}}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} =
        (%hget : {Nt.Raw.get(Some{Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}})}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}; h1)
      +h1b : {None{} == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} =
        (%list.get.nil(i) : {Maybe.map(&2, Word(8n), Nt.Wd, v => Nt.Wd.word{8n, v}, _) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}; h1a)
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, h1b)
    case Some{w0} +eg0 h1:
      +hget : {Nt.Wds.get(ws, a) == Some{w0} : Maybe<&2, Nt.Wd>} =
        Equal.trans(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, a), List.get(&2, Nt.Wd, ws, a), Some{w0}, Rf.wds.get.eq(ws, a), eg0)
      +h1a : {Nt.Raw.get(Some{w0}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} =
        (%hget : {Nt.Raw.get(Some{Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}})}, i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}; h1)
      mem.byte.eq.some(w0, ws, a, i, b, n, m, buf, hat, hw, eg0, h1a)

def mem.byte.eq.has(ok: Bool, +ws: List<&2, Nt.Wd>, +a: Nat, +i: Nat, +b: Word(8n), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  +hw: St.Words(ws, n, m, 1, 0n),
  hb: {Nt.Raw.get(Nt.Mem.load.if(ok, ws, a), i) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) ->
  {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}:
  match ok hb:
    case False{} h0:
      K.none.some(Nt.Wd, {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}, Nt.Wd.word{8n, b}, h0)
    case True{} h0:
      mem.byte.eq.get(List.get(&2, Nt.Wd, ws, a), ws, a, i, b, n, m, buf, hat, hw, {==}, h0)

def mem.byte.eq(+ws: List<&2, Nt.Wd>, +pg: Nat, +a: Nat, +i: Nat, +b: Word(8n), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  +hw: St.Words(ws, n, m, 1, 0n),
  hb: {Nt.Mem.byte(ws, pg, Nt.Place{a, i}) == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}) ->
  {List.get(&2, Word(8n), Re.Four(U32{Mm.Buffer.word(buf, St.At(a))}, Re.Four(U32{Mm.Buffer.word(buf, U32.inc(St.At(a)))}, Nil{})), i) == Some{b} : Maybe<&2, Word(8n)>}:
  mem.byte.eq.has(Nt.Mem.has(a, pg), ws, a, i, b, n, m, buf, hat, hw, hb)

def bytes.con.word(-R: Type, k: Nat, v: Word(k), bs: Maybe<&2, Re.Bs()>, +out: Re.Bs(),
  h: {Nt.Bytes.con(Some{Nt.Wd.word{k, v}}, bs) == Some{out} : Maybe<&2, Re.Bs()>},
  go: @+b: Word(8n) -> @+rest: Re.Bs() -> {Some{Nt.Wd.word{k, v}} == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} -> {bs == Some{rest} : Maybe<&2, Re.Bs()>} -> {out == Con{b, rest} : Re.Bs()} -> R) -> R:
  match k v bs h go:
    case 8n +b Some{+rest} h0 g0:
      g0(b)(rest)({==})({==})(Equal.sym(Re.Bs(), Con{b, rest}, out, K.some.inj(Re.Bs(), Con{b, rest}, out, h0)))
    case 8n _ None{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 0n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 1n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 2n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 3n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 4n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 5n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 6n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 7n _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case 9n+_ _ _ h0 _:
      K.none.some(Re.Bs(), R, out, h0)

def bytes.con.wd(-R: Type, w0: Nt.Wd, bs: Maybe<&2, Re.Bs()>, +out: Re.Bs(),
  h: {Nt.Bytes.con(Some{w0}, bs) == Some{out} : Maybe<&2, Re.Bs()>},
  go: @+b: Word(8n) -> @+rest: Re.Bs() -> {Some{w0} == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} -> {bs == Some{rest} : Maybe<&2, Re.Bs()>} -> {out == Con{b, rest} : Re.Bs()} -> R) -> R:
  match w0 h go:
    case Nt.Wd.word{k, v} h0 g0:
      bytes.con.word(R, k, v, bs, out, h0, g0)
    case Nt.Wd.ptr{_, _, _, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.ctor{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.odd{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.lab{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.rfl{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.opq{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.nil{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.nat{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.u32{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.fun{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.exp{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.none{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.hdr{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.fwd{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.adr{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.num{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.arr{_, _, _, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.flat{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.slot{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.raw{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)

def bytes.con.split(-R: Type, w: Maybe<&2, Nt.Wd>, bs: Maybe<&2, Re.Bs()>, +out: Re.Bs(),
  h: {Nt.Bytes.con(w, bs) == Some{out} : Maybe<&2, Re.Bs()>},
  go: @+b: Word(8n) -> @+rest: Re.Bs() -> {w == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>} -> {bs == Some{rest} : Maybe<&2, Re.Bs()>} -> {out == Con{b, rest} : Re.Bs()} -> R) -> R:
  match w h go:
    case None{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Some{w0} h0 g0:
      bytes.con.wd(R, w0, bs, out, h0, g0)

def four.get0(+lo: U32, +r: Re.Bs()) -> Sigma<&2, &2, Word(8n), b0 => Sigma<&2, &2, Word(8n), b1 => Sigma<&2, &2, Word(8n), b2 => Sigma<&2, &2, Word(8n), b3 =>
  {Re.Four(lo, r) == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}>>>>:
  match lo:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      (Sd.Word.low(8n, 8n, l), (Sd.Word.high(8n, 8n, l), (Sd.Word.low(8n, 8n, h), (Sd.Word.high(8n, 8n, h), {==}))))

def mem.bytes.shift(k: Nat, +x: Nat, +a: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat) ->
  {Nt.Mem.bytes(k, 8n+x, a, ws, pg) == Nt.Mem.bytes(k, x, 1n+a, ws, pg) : Maybe<&2, Re.Bs()>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Maybe<&2, Re.Bs()>, Maybe<&2, Re.Bs()>, r => Nt.Bytes.con(Nt.Mem.byte(ws, pg, Nt.Place.of(x, 1n+a)), r),
        Nt.Mem.bytes(p, 8n+(1n+x), a, ws, pg), Nt.Mem.bytes(p, 1n+x, 1n+a, ws, pg), mem.bytes.shift(p, 1n+x, a, ws, pg))

def spirv.bytes.step(+k: Nat, +at: U32, +buf: Mm.Buffer) ->
  {Sv.Spirv.bytes(1n+k, at, buf) == Re.Four(U32{Mm.Buffer.word(buf, at)}, Sv.Spirv.bytes(k, U32.inc(at), buf)) : Re.Bs()}:
  {==}

def take.bytes.eq(len: Nat, +a: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: Re.Bs(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer,
  +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>},
  +hw: St.Words(ws, n, m, 1, 0n),
  hmb: {Nt.Mem.bytes(len, 0n, a, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>}) ->
  {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(len, 3n)), St.At(a), buf), len) == out : Re.Bs()}:
  match len hmb:
    case 0n h0:
      K.some.inj(Re.Bs(), Nil{}, out, h0)
    case 1n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 1n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Some{Nil{}}, out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
        %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0] == _ : Re.Bs()}
        %Equal.sym(Re.Bs(), r0, Nil{}, Equal.sym(Re.Bs(), Nil{}, r0, K.some.inj(Re.Bs(), Nil{}, r0, er0))) : {[c0] == Con{b0, _} : Re.Bs()}
        Equal.cong(Word(8n), Re.Bs(), v => [v], c0, b0, ec0))
    case 2n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 2n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(1n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 2n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Some{Nil{}}, r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
          +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
          %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1] == _ : Re.Bs()}
          %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1] == Con{b0, _} : Re.Bs()}
          %Equal.sym(Re.Bs(), r1, Nil{}, Equal.sym(Re.Bs(), Nil{}, r1, K.some.inj(Re.Bs(), Nil{}, r1, er1))) : {[c0, c1] == Con{b0, Con{b1, _}} : Re.Bs()}
          %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1] == [b0, b1] : Re.Bs()}
          Equal.cong(Word(8n), Re.Bs(), v => [b0, v], c1, b1, ec1)))
    case 3n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 3n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(2n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 3n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(1n, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 3n) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Some{Nil{}}, r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
            +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
            +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
            %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1, c2] == _ : Re.Bs()}
            %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1, c2] == Con{b0, _} : Re.Bs()}
            %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {[c0, c1, c2] == Con{b0, Con{b1, _}} : Re.Bs()}
            %Equal.sym(Re.Bs(), r2, Nil{}, Equal.sym(Re.Bs(), Nil{}, r2, K.some.inj(Re.Bs(), Nil{}, r2, er2))) : {[c0, c1, c2] == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
            %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1, c2] == [b0, b1, b2] : Re.Bs()}
            %Equal.sym(Word(8n), c1, b1, ec1) : {[b0, _, c2] == [b0, b1, b2] : Re.Bs()}
            Equal.cong(Word(8n), Re.Bs(), v => [b0, b1, v], c2, b2, ec2))))
    case 4n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c3 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wl))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 4n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(3n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 4n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(2n, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 4n) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Nt.Mem.bytes(1n, 3n, a, ws, pg), r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(1n, St.At(a), buf), 4n) == out : Re.Bs()},
              Nt.Mem.byte(ws, pg, Nt.Place{a, 3n}), Some{Nil{}}, r2, er2, +b3 => +r3 => eb3 => er3 => er2eq =>
              +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
              +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
              +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
              +ec3 = K.some.inj(Word(8n), c3, b3, mem.byte.eq(ws, pg, a, 3n, b3, n, m, buf, hat, hw, eb3))
              %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1, c2, c3] == _ : Re.Bs()}
              %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1, c2, c3] == Con{b0, _} : Re.Bs()}
              %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {[c0, c1, c2, c3] == Con{b0, Con{b1, _}} : Re.Bs()}
              %Equal.sym(Re.Bs(), r2, Con{b3, r3}, er2eq) : {[c0, c1, c2, c3] == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
              %Equal.sym(Re.Bs(), r3, Nil{}, Equal.sym(Re.Bs(), Nil{}, r3, K.some.inj(Re.Bs(), Nil{}, r3, er3))) : {[c0, c1, c2, c3] == Con{b0, Con{b1, Con{b2, Con{b3, _}}}} : Re.Bs()}
              %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1, c2, c3] == [b0, b1, b2, b3] : Re.Bs()}
              %Equal.sym(Word(8n), c1, b1, ec1) : {[b0, _, c2, c3] == [b0, b1, b2, b3] : Re.Bs()}
              %Equal.sym(Word(8n), c2, b2, ec2) : {[b0, b1, _, c3] == [b0, b1, b2, b3] : Re.Bs()}
              Equal.cong(Word(8n), Re.Bs(), v => [b0, b1, b2, v], c3, b3, ec3)))))
    case 5n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +wh = Mm.Buffer.word(buf, U32.inc(St.At(a)))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c3 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c4 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wh))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 5n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(4n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 5n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(3n, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 5n) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Nt.Mem.bytes(2n, 3n, a, ws, pg), r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 5n) == out : Re.Bs()},
              Nt.Mem.byte(ws, pg, Nt.Place{a, 3n}), Nt.Mem.bytes(1n, 4n, a, ws, pg), r2, er2, +b3 => +r3 => eb3 => er3 => er2eq =>
              bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 5n) == out : Re.Bs()},
                Nt.Mem.byte(ws, pg, Nt.Place{a, 4n}), Some{Nil{}}, r3, er3, +b4 => +r4 => eb4 => er4 => er3eq =>
                +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
                +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
                +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
                +ec3 = K.some.inj(Word(8n), c3, b3, mem.byte.eq(ws, pg, a, 3n, b3, n, m, buf, hat, hw, eb3))
                +ec4 = K.some.inj(Word(8n), c4, b4, mem.byte.eq(ws, pg, a, 4n, b4, n, m, buf, hat, hw, eb4))
                %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1, c2, c3, c4] == _ : Re.Bs()}
                %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1, c2, c3, c4] == Con{b0, _} : Re.Bs()}
                %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {[c0, c1, c2, c3, c4] == Con{b0, Con{b1, _}} : Re.Bs()}
                %Equal.sym(Re.Bs(), r2, Con{b3, r3}, er2eq) : {[c0, c1, c2, c3, c4] == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
                %Equal.sym(Re.Bs(), r3, Con{b4, r4}, er3eq) : {[c0, c1, c2, c3, c4] == Con{b0, Con{b1, Con{b2, Con{b3, _}}}} : Re.Bs()}
                %Equal.sym(Re.Bs(), r4, Nil{}, Equal.sym(Re.Bs(), Nil{}, r4, K.some.inj(Re.Bs(), Nil{}, r4, er4))) : {[c0, c1, c2, c3, c4] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, _}}}}} : Re.Bs()}
                %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1, c2, c3, c4] == [b0, b1, b2, b3, b4] : Re.Bs()}
                %Equal.sym(Word(8n), c1, b1, ec1) : {[b0, _, c2, c3, c4] == [b0, b1, b2, b3, b4] : Re.Bs()}
                %Equal.sym(Word(8n), c2, b2, ec2) : {[b0, b1, _, c3, c4] == [b0, b1, b2, b3, b4] : Re.Bs()}
                %Equal.sym(Word(8n), c3, b3, ec3) : {[b0, b1, b2, _, c4] == [b0, b1, b2, b3, b4] : Re.Bs()}
                Equal.cong(Word(8n), Re.Bs(), v => [b0, b1, b2, b3, v], c4, b4, ec4))))))
    case 6n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +wh = Mm.Buffer.word(buf, U32.inc(St.At(a)))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c3 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c4 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wh))
      +c5 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wh))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(5n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(4n, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Nt.Mem.bytes(3n, 3n, a, ws, pg), r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
              Nt.Mem.byte(ws, pg, Nt.Place{a, 3n}), Nt.Mem.bytes(2n, 4n, a, ws, pg), r2, er2, +b3 => +r3 => eb3 => er3 => er2eq =>
              bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
                Nt.Mem.byte(ws, pg, Nt.Place{a, 4n}), Nt.Mem.bytes(1n, 5n, a, ws, pg), r3, er3, +b4 => +r4 => eb4 => er4 => er3eq =>
                bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 6n) == out : Re.Bs()},
                  Nt.Mem.byte(ws, pg, Nt.Place{a, 5n}), Some{Nil{}}, r4, er4, +b5 => +r5 => eb5 => er5 => er4eq =>
                  +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
                  +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
                  +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
                  +ec3 = K.some.inj(Word(8n), c3, b3, mem.byte.eq(ws, pg, a, 3n, b3, n, m, buf, hat, hw, eb3))
                  +ec4 = K.some.inj(Word(8n), c4, b4, mem.byte.eq(ws, pg, a, 4n, b4, n, m, buf, hat, hw, eb4))
                  +ec5 = K.some.inj(Word(8n), c5, b5, mem.byte.eq(ws, pg, a, 5n, b5, n, m, buf, hat, hw, eb5))
                  %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1, c2, c3, c4, c5] == _ : Re.Bs()}
                  %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1, c2, c3, c4, c5] == Con{b0, _} : Re.Bs()}
                  %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {[c0, c1, c2, c3, c4, c5] == Con{b0, Con{b1, _}} : Re.Bs()}
                  %Equal.sym(Re.Bs(), r2, Con{b3, r3}, er2eq) : {[c0, c1, c2, c3, c4, c5] == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
                  %Equal.sym(Re.Bs(), r3, Con{b4, r4}, er3eq) : {[c0, c1, c2, c3, c4, c5] == Con{b0, Con{b1, Con{b2, Con{b3, _}}}} : Re.Bs()}
                  %Equal.sym(Re.Bs(), r4, Con{b5, r5}, er4eq) : {[c0, c1, c2, c3, c4, c5] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, _}}}}} : Re.Bs()}
                  %Equal.sym(Re.Bs(), r5, Nil{}, Equal.sym(Re.Bs(), Nil{}, r5, K.some.inj(Re.Bs(), Nil{}, r5, er5))) : {[c0, c1, c2, c3, c4, c5] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, _}}}}}} : Re.Bs()}
                  %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1, c2, c3, c4, c5] == [b0, b1, b2, b3, b4, b5] : Re.Bs()}
                  %Equal.sym(Word(8n), c1, b1, ec1) : {[b0, _, c2, c3, c4, c5] == [b0, b1, b2, b3, b4, b5] : Re.Bs()}
                  %Equal.sym(Word(8n), c2, b2, ec2) : {[b0, b1, _, c3, c4, c5] == [b0, b1, b2, b3, b4, b5] : Re.Bs()}
                  %Equal.sym(Word(8n), c3, b3, ec3) : {[b0, b1, b2, _, c4, c5] == [b0, b1, b2, b3, b4, b5] : Re.Bs()}
                  %Equal.sym(Word(8n), c4, b4, ec4) : {[b0, b1, b2, b3, _, c5] == [b0, b1, b2, b3, b4, b5] : Re.Bs()}
                  Equal.cong(Word(8n), Re.Bs(), v => [b0, b1, b2, b3, b4, v], c5, b5, ec5)))))))
    case 7n h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +wh = Mm.Buffer.word(buf, U32.inc(St.At(a)))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c3 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c4 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wh))
      +c5 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wh))
      +c6 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wh))
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(6n, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(5n, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Nt.Mem.bytes(4n, 3n, a, ws, pg), r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
              Nt.Mem.byte(ws, pg, Nt.Place{a, 3n}), Nt.Mem.bytes(3n, 4n, a, ws, pg), r2, er2, +b3 => +r3 => eb3 => er3 => er2eq =>
              bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
                Nt.Mem.byte(ws, pg, Nt.Place{a, 4n}), Nt.Mem.bytes(2n, 5n, a, ws, pg), r3, er3, +b4 => +r4 => eb4 => er4 => er3eq =>
                bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
                  Nt.Mem.byte(ws, pg, Nt.Place{a, 5n}), Nt.Mem.bytes(1n, 6n, a, ws, pg), r4, er4, +b5 => +r5 => eb5 => er5 => er4eq =>
                  bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(2n, St.At(a), buf), 7n) == out : Re.Bs()},
                    Nt.Mem.byte(ws, pg, Nt.Place{a, 6n}), Some{Nil{}}, r5, er5, +b6 => +r6 => eb6 => er6 => er5eq =>
                    +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
                    +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
                    +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
                    +ec3 = K.some.inj(Word(8n), c3, b3, mem.byte.eq(ws, pg, a, 3n, b3, n, m, buf, hat, hw, eb3))
                    +ec4 = K.some.inj(Word(8n), c4, b4, mem.byte.eq(ws, pg, a, 4n, b4, n, m, buf, hat, hw, eb4))
                    +ec5 = K.some.inj(Word(8n), c5, b5, mem.byte.eq(ws, pg, a, 5n, b5, n, m, buf, hat, hw, eb5))
                    +ec6 = K.some.inj(Word(8n), c6, b6, mem.byte.eq(ws, pg, a, 6n, b6, n, m, buf, hat, hw, eb6))
                    %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {[c0, c1, c2, c3, c4, c5, c6] == _ : Re.Bs()}
                    %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, _} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, _}} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r2, Con{b3, r3}, er2eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r3, Con{b4, r4}, er3eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, Con{b2, Con{b3, _}}}} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r4, Con{b5, r5}, er4eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, _}}}}} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r5, Con{b6, r6}, er5eq) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, _}}}}}} : Re.Bs()}
                    %Equal.sym(Re.Bs(), r6, Nil{}, Equal.sym(Re.Bs(), Nil{}, r6, K.some.inj(Re.Bs(), Nil{}, r6, er6))) : {[c0, c1, c2, c3, c4, c5, c6] == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, _}}}}}}} : Re.Bs()}
                    %Equal.sym(Word(8n), c0, b0, ec0) : {[_, c1, c2, c3, c4, c5, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    %Equal.sym(Word(8n), c1, b1, ec1) : {[b0, _, c2, c3, c4, c5, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    %Equal.sym(Word(8n), c2, b2, ec2) : {[b0, b1, _, c3, c4, c5, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    %Equal.sym(Word(8n), c3, b3, ec3) : {[b0, b1, b2, _, c4, c5, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    %Equal.sym(Word(8n), c4, b4, ec4) : {[b0, b1, b2, b3, _, c5, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    %Equal.sym(Word(8n), c5, b5, ec5) : {[b0, b1, b2, b3, b4, _, c6] == [b0, b1, b2, b3, b4, b5, b6] : Re.Bs()}
                    Equal.cong(Word(8n), Re.Bs(), v => [b0, b1, b2, b3, b4, b5, v], c6, b6, ec6))))))))
    case 8n++p h0:
      +wl = Mm.Buffer.word(buf, St.At(a))
      +wh = Mm.Buffer.word(buf, U32.inc(St.At(a)))
      +c0 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c1 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wl))
      +c2 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c3 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wl))
      +c4 = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, wh))
      +c5 = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, wh))
      +c6 = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, wh))
      +c7 = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, wh))
      +tl = Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(St.At(a))), buf)
      bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
        Nt.Mem.byte(ws, pg, Nt.Place{a, 0n}), Nt.Mem.bytes(7n+p, 1n, a, ws, pg), out, h0, +b0 => +r0 => eb0 => er0 => eout =>
        bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
          Nt.Mem.byte(ws, pg, Nt.Place{a, 1n}), Nt.Mem.bytes(6n+p, 2n, a, ws, pg), r0, er0, +b1 => +r1 => eb1 => er1 => er0eq =>
          bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
            Nt.Mem.byte(ws, pg, Nt.Place{a, 2n}), Nt.Mem.bytes(5n+p, 3n, a, ws, pg), r1, er1, +b2 => +r2 => eb2 => er2 => er1eq =>
            bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
              Nt.Mem.byte(ws, pg, Nt.Place{a, 3n}), Nt.Mem.bytes(4n+p, 4n, a, ws, pg), r2, er2, +b3 => +r3 => eb3 => er3 => er2eq =>
              bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
                Nt.Mem.byte(ws, pg, Nt.Place{a, 4n}), Nt.Mem.bytes(3n+p, 5n, a, ws, pg), r3, er3, +b4 => +r4 => eb4 => er4 => er3eq =>
                bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
                  Nt.Mem.byte(ws, pg, Nt.Place{a, 5n}), Nt.Mem.bytes(2n+p, 6n, a, ws, pg), r4, er4, +b5 => +r5 => eb5 => er5 => er4eq =>
                  bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
                    Nt.Mem.byte(ws, pg, Nt.Place{a, 6n}), Nt.Mem.bytes(1n+p, 7n, a, ws, pg), r5, er5, +b6 => +r6 => eb6 => er6 => er5eq =>
                    bytes.con.split({List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(8n+p, 3n)), St.At(a), buf), 8n+p) == out : Re.Bs()},
                      Nt.Mem.byte(ws, pg, Nt.Place{a, 7n}), Nt.Mem.bytes(p, 8n, a, ws, pg), r6, er6, +b7 => +r7 => eb7 => er7 => er6eq =>
                      +ec0 = K.some.inj(Word(8n), c0, b0, mem.byte.eq(ws, pg, a, 0n, b0, n, m, buf, hat, hw, eb0))
                      +ec1 = K.some.inj(Word(8n), c1, b1, mem.byte.eq(ws, pg, a, 1n, b1, n, m, buf, hat, hw, eb1))
                      +ec2 = K.some.inj(Word(8n), c2, b2, mem.byte.eq(ws, pg, a, 2n, b2, n, m, buf, hat, hw, eb2))
                      +ec3 = K.some.inj(Word(8n), c3, b3, mem.byte.eq(ws, pg, a, 3n, b3, n, m, buf, hat, hw, eb3))
                      +ec4 = K.some.inj(Word(8n), c4, b4, mem.byte.eq(ws, pg, a, 4n, b4, n, m, buf, hat, hw, eb4))
                      +ec5 = K.some.inj(Word(8n), c5, b5, mem.byte.eq(ws, pg, a, 5n, b5, n, m, buf, hat, hw, eb5))
                      +ec6 = K.some.inj(Word(8n), c6, b6, mem.byte.eq(ws, pg, a, 6n, b6, n, m, buf, hat, hw, eb6))
                      +ec7 = K.some.inj(Word(8n), c7, b7, mem.byte.eq(ws, pg, a, 7n, b7, n, m, buf, hat, hw, eb7))
                      +er7s : {Nt.Mem.bytes(p, 0n, 1n+a, ws, pg) == Some{r7} : Maybe<&2, Re.Bs()>} =
                        Equal.trans(Maybe<&2, Re.Bs()>, Nt.Mem.bytes(p, 0n, 1n+a, ws, pg), Nt.Mem.bytes(p, 8n, a, ws, pg), Some{r7},
                          Equal.sym(Maybe<&2, Re.Bs()>, Nt.Mem.bytes(p, 8n, a, ws, pg), Nt.Mem.bytes(p, 0n, 1n+a, ws, pg), mem.bytes.shift(p, 0n, a, ws, pg)), er7)
                      +ih = take.bytes.eq(p, 1n+a, ws, pg, r7, n, m, buf, hat, hw, er7s)
                      +etl : {List.take(&2, Word(8n), tl, p) == r7 : Re.Bs()} =
                        (%Equal.sym(U32, U32.inc(U32.inc(St.At(a))), St.At(1n+a), at.inc2(a)) : {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), _, buf), p) == r7 : Re.Bs()}; ih)
                      %Equal.sym(Re.Bs(), out, Con{b0, r0}, eout) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == _ : Re.Bs()}
                      %Equal.sym(Re.Bs(), r0, Con{b1, r1}, er0eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, _} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r1, Con{b2, r2}, er1eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, _}} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r2, Con{b3, r3}, er2eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, _}}} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r3, Con{b4, r4}, er3eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, _}}}} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r4, Con{b5, r5}, er4eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, _}}}}} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r5, Con{b6, r6}, er5eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, _}}}}}} : Re.Bs()}
                      %Equal.sym(Re.Bs(), r6, Con{b7, r7}, er6eq) : {Con{c0, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, _}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c0, b0, ec0) : {Con{_, Con{c1, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c1, b1, ec1) : {Con{b0, Con{_, Con{c2, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c2, b2, ec2) : {Con{b0, Con{b1, Con{_, Con{c3, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c3, b3, ec3) : {Con{b0, Con{b1, Con{b2, Con{_, Con{c4, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c4, b4, ec4) : {Con{b0, Con{b1, Con{b2, Con{b3, Con{_, Con{c5, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c5, b5, ec5) : {Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{_, Con{c6, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c6, b6, ec6) : {Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{_, Con{c7, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      %Equal.sym(Word(8n), c7, b7, ec7) : {Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{_, List.take(&2, Word(8n), tl, p)}}}}}}}} == Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r7}}}}}}}} : Re.Bs()}
                      Equal.cong(Re.Bs(), Re.Bs(), r => Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, r}}}}}}}}, List.take(&2, Word(8n), tl, p), r7, etl)))))))))

def mem.read.split.has(-R: Type, ok: Bool, +ws: List<&2, Nt.Wd>, +pg: Nat, +a: Nat, +len: Nat, +out: Re.Bs(),
  eok: {Nt.Mem.has_bytes(a, len, pg) == ok : Bool},
  h0: {Nt.State.read.if(ok, Nt.Mem.bytes(len, 0n, a, ws, pg)) == Some{out} : Maybe<&2, Re.Bs()>},
  g0: @+a0: Nat -> @+len0: Nat -> @+eg0: {Nt.Wd.slot{a, len} == Nt.Wd.slot{a0, len0} : Nt.Wd} -> {Nt.Mem.has_bytes(a0, len0, pg) == True{} : Bool} ->
    {Nt.Mem.bytes(len0, 0n, a0, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>} -> R) -> R:
  match ok eok h0 g0:
    case True{} ht h1 g1:
      g1(a)(len)({==})(ht)(h1)
    case False{} _ h1 _:
      K.none.some(Re.Bs(), R, out, h1)

def mem.read.split(-R: Type, +ws: List<&2, Nt.Wd>, +pg: Nat, w: Nt.Wd, +out: Re.Bs(),
  h: {Nt.Mem.read(ws, pg, w) == Some{out} : Maybe<&2, Re.Bs()>},
  go: @+a: Nat -> @+len: Nat -> @+eg0: {w == Nt.Wd.slot{a, len} : Nt.Wd} -> {Nt.Mem.has_bytes(a, len, pg) == True{} : Bool} ->
    {Nt.Mem.bytes(len, 0n, a, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>} -> R) -> R:
  match w h go:
    case Nt.Wd.slot{+a, +len} h0 g0:
      mem.read.split.has(R, Nt.Mem.has_bytes(a, len, pg), ws, pg, a, len, out, {==}, h0, g0)
    case Nt.Wd.ptr{_, _, _, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.ctor{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.odd{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.lab{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.rfl{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.opq{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.nil{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.nat{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.word{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.u32{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.fun{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.exp{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.none{} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.hdr{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.fwd{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.adr{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.num{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.arr{_, _, _, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.flat{_, _} h0 _:
      K.none.some(Re.Bs(), R, out, h0)
    case Nt.Wd.raw{_} h0 _:
      K.none.some(Re.Bs(), R, out, h0)

def buf1.of.size(mb: Maybe<&2, Mm.Buffer>, +sz: U32,
  h: {Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb) == Some{sz} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Mm.Buffer, b => K.P2({mb == Some{b} : Maybe<&2, Mm.Buffer>}, {Mm.Buffer.size(b) == sz : U32})>:
  match mb h:
    case None{} h0:
      K.none.some(U32, Sigma<&2, &2, Mm.Buffer, b => K.P2({None{} == Some{b} : Maybe<&2, Mm.Buffer>}, {Mm.Buffer.size(b) == sz : U32})>, sz, h0)
    case Some{+b} h0:
      (b, ({==}, K.some.inj(U32, Mm.Buffer.size(b), sz, h0)))

def output.said.in(+ws: List<&2, Nt.Wd>, +pg: Nat, +a: Nat, +len: Nat, +out: Re.Bs(), +n: Re.Nums, +m: Mm.Buffers, +q: Nat,
  +hle_pq: Li.Le(pg, q), +hq_lt: {Nat.is_lt(q, 65536n) == True{} : Bool},
  hw: St.Words(ws, n, m, 1, 0n),
  hhb: {Nt.Mem.has_bytes(a, len, pg) == True{} : Bool},
  hmb: {Nt.Mem.bytes(len, 0n, a, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>},
  hb1: Sigma<&2, &2, Mm.Buffer, b => K.P2({Mm.Buffers.at(m, 1) == Some{b} : Maybe<&2, Mm.Buffer>}, {Mm.Buffer.size(b) == U32.mul(U32.from_nat(q), 16384) : U32})>,
  hbq: K.P2({N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, q)))) ->
  {Sv.Spirv.said(m, Cd.Low8(a), U32.from_nat(len)) == Some{out} : Maybe<&2, Re.Bs()>}:
  (+buf, (+hat, +hsz_b)) = hb1
  (+hf8, +hle_q) = hbq
  +hbw_le_q : Li.Le(Nt.Byte.words(len), Q.times2(13n, q)) =
    Li.le([Nt.Byte.words(len), a, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hle_q, Unit{}), {==})
  +h8bw_le_8q : Li.Le(Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, Q.times2(13n, q))) =
    (%Fr.mul.times2(3n, Nt.Byte.words(len)) : Li.Le(_, Q.times2(3n, Q.times2(13n, q)));
     %Fr.mul.times2(3n, Q.times2(13n, q)) : Li.Le(Nat.mul(Nt.Byte.words(len), 8n), _);
     Fr.mul.le.l(Nt.Byte.words(len), Q.times2(13n, q), 8n, hbw_le_q))
  +f32_7_8q = q.times8.fits(q, hq_lt)
  +f32_len3 : {N.fits(32n, Nat.add(len, 3n)) == True{} : Bool} =
    N.fits.le(32n, Nat.add(len, 3n), Nat.add(7n, Q.times2(3n, Q.times2(13n, q))),
      Li.le([len, Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, Q.times2(13n, q))],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}],
        Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Li.E.a{Li.E.k{7n}, Li.E.v{2n}}, (len.le.byte_words8(len), (h8bw_le_8q, Unit{})), {==}), f32_7_8q)
  +f32_len = N.fits.le(32n, len, Nat.add(len, 3n), Li.le([len], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Unit{}, {==}), f32_len3)
  +hhas : {Sv.Spirv.has(buf, Cd.Low8(a), U32.from_nat(len)) == True{} : Bool} =
    (%Equal.sym(U32, U32.from_nat(len), Gr.U(len), N.u32.from(len)) : {Sv.Spirv.has(buf, Cd.Low8(a), _) == True{} : Bool};
     spirv.has.ok(buf, a, len, pg, q, len, hsz_b, hle_pq, hq_lt, hhb, len.le.byte_words8(len)))
  +eadd : {U32.add(U32.from_nat(len), 3) == Gr.U(Nat.add(len, 3n)) : U32} =
    (%Equal.sym(U32, U32.from_nat(len), Gr.U(len), N.u32.from(len)) : {U32.add(_, 3) == Gr.U(Nat.add(len, 3n)) : U32};
     Equal.sym(U32, Gr.U(Nat.add(len, 3n)), U32.add(Gr.U(len), 3), Gr.nat(len, 3n)))
  +er : {Ln.U32.div4(U32.add(U32.from_nat(len), 3)) == Gr.U(Q.halved(2n, Nat.add(len, 3n))) : U32} =
    Equal.trans(U32, Ln.U32.div4(U32.add(U32.from_nat(len), 3)), O.Right(Gr.U(Nat.add(len, 3n)), 2n), Gr.U(Q.halved(2n, Nat.add(len, 3n))),
      (%Equal.sym(U32, U32.add(U32.from_nat(len), 3), Gr.U(Nat.add(len, 3n)), eadd) : {Ln.U32.div4(_) == O.Right(Gr.U(Nat.add(len, 3n)), 2n) : U32};
       div4.right2(Gr.U(Nat.add(len, 3n)))),
      Nu.right(2n, Nat.add(len, 3n), f32_len3))
  +f32_h = N.fits.le(32n, Q.halved(2n, Nat.add(len, 3n)), Nat.add(len, 3n),
    K.le.trans(Q.halved(2n, Nat.add(len, 3n)), Q.half(Nat.add(len, 3n)), Nat.add(len, 3n), Q.half.le(Q.half(Nat.add(len, 3n))), Q.half.le(Nat.add(len, 3n))), f32_len3)
  +ediv4_n : {U32.to_nat(Ln.U32.div4(U32.add(U32.from_nat(len), 3))) == Q.halved(2n, Nat.add(len, 3n)) : Nat} =
    Equal.trans(Nat, U32.to_nat(Ln.U32.div4(U32.add(U32.from_nat(len), 3))), U32.to_nat(Gr.U(Q.halved(2n, Nat.add(len, 3n)))), Q.halved(2n, Nat.add(len, 3n)),
      Equal.cong(U32, Nat, u => U32.to_nat(u), Ln.U32.div4(U32.add(U32.from_nat(len), 3)), Gr.U(Q.halved(2n, Nat.add(len, 3n))), er),
      Nu.to(Q.halved(2n, Nat.add(len, 3n)), f32_h))
  +elen_to : {U32.to_nat(U32.from_nat(len)) == len : Nat} = U321.to.from(len, f32_len)
  +ediv4_a : {Ln.U32.div4(Cd.Low8(a)) == St.At(a) : U32} = div4.low8(a, hf8)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 1), Some{buf}, hat) :
    {Maybe.bind(&2, Mm.Buffer, Re.Bs(), _, b => Sv.Spirv.read(b, Cd.Low8(a), U32.from_nat(len))) == Some{out} : Maybe<&2, Re.Bs()>}
  %Equal.sym(Bool, Sv.Spirv.has(buf, Cd.Low8(a), U32.from_nat(len)), True{}, hhas) :
    {Bool.pick(Maybe<&2, Re.Bs()>, _, Some{List.take(&2, Word(8n), Sv.Spirv.bytes(U32.to_nat(Ln.U32.div4(U32.add(U32.from_nat(len), 3))), Ln.U32.div4(Cd.Low8(a)), buf), U32.to_nat(U32.from_nat(len)))}, None{}) == Some{out} : Maybe<&2, Re.Bs()>}
  Equal.cong(Re.Bs(), Maybe<&2, Re.Bs()>, r => Some{r},
    List.take(&2, Word(8n), Sv.Spirv.bytes(U32.to_nat(Ln.U32.div4(U32.add(U32.from_nat(len), 3))), Ln.U32.div4(Cd.Low8(a)), buf), U32.to_nat(U32.from_nat(len))), out,
    (%Equal.sym(Nat, U32.to_nat(Ln.U32.div4(U32.add(U32.from_nat(len), 3))), Q.halved(2n, Nat.add(len, 3n)), ediv4_n) :
      {List.take(&2, Word(8n), Sv.Spirv.bytes(_, Ln.U32.div4(Cd.Low8(a)), buf), U32.to_nat(U32.from_nat(len))) == out : Re.Bs()};
     %Equal.sym(U32, Ln.U32.div4(Cd.Low8(a)), St.At(a), ediv4_a) :
      {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(len, 3n)), _, buf), U32.to_nat(U32.from_nat(len))) == out : Re.Bs()};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(len)), len, elen_to) :
      {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(len, 3n)), St.At(a), buf), _) == out : Re.Bs()};
     take.bytes.eq(len, a, ws, pg, out, n, m, buf, hat, hw, hmb)))

# LAW: St.Words + St.Counts + Nt.Mem.read(ws, pg, Wd.slot{a, len}) == Some{out} imply Sv.Spirv.said(m, Low8(a), len) == Some{out}
def output.said(+ws: List<&2, Nt.Wd>, +pg: Nat, +a: Nat, +len: Nat, +out: Re.Bs(), +n: Re.Nums, +m: Mm.Buffers,
  hw: St.Words(ws, n, m, 1, 0n), hcnt: St.Counts(m, 1, 16n, pg),
  +hhb: {Nt.Mem.has_bytes(a, len, pg) == True{} : Bool},
  hmb: {Nt.Mem.bytes(len, 0n, a, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>}) ->
  {Sv.Spirv.said(m, Cd.Low8(a), U32.from_nat(len)) == Some{out} : Maybe<&2, Re.Bs()>}:
  (+q, (+hle_pq, (+hq_lt, (+hsz, _)))) = hcnt
  output.said.in(ws, pg, a, len, out, n, m, q, hle_pq, hq_lt, hw, hhb, hmb,
    buf1.of.size(Mm.Buffers.at(m, 1), U32.mul(U32.from_nat(q), 16384), hsz), has_bytes.q(a, len, pg, q, hle_pq, hhb))

# Status-1 empty input (x = Nil{}): Spirv.put(m5, 0, 0, Nil{}) == Some{with_control(m5, 4, 0)}
# -------------------------------------------------------------------------------------------

def with_control.at1.of(mb0: Maybe<&2, Mm.Buffer>, +m5: Mm.Buffers, +i: U32, +v: U32) ->
  {Mm.Buffers.at(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b0 => Mm.Buffers.with(m5, 0, Sv.Spirv.with_word(b0, i, v)), mb0), m5), 1) == Mm.Buffers.at(m5, 1) : Maybe<&2, Mm.Buffer>}:
  match mb0:
    case None{}:
      {==}
    case Some{+b0}:
      W.with.other(m5, 0, Sv.Spirv.with_word(b0, i, v), 1, {==})

def input.empty.put(+m5: Mm.Buffers, +b1: Mm.Buffer,
  +hat1: {Mm.Buffers.at(m5, 1) == Some{b1} : Maybe<&2, Mm.Buffer>},
  +g5: Lo.Big(m5)) ->
  {Sv.Spirv.put(m5, 0, 0, Nil{}) == Some{Sv.Spirv.with_control(m5, 4, 0)} : Maybe<&2, Mm.Buffers>}:
  +cs = Sv.Spirv.with_control(m5, 4, 0)
  +hat1_cs : {Mm.Buffers.at(cs, 1) == Some{b1} : Maybe<&2, Mm.Buffer>} =
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 1), Mm.Buffers.at(m5, 1), Some{b1},
      with_control.at1.of(Mm.Buffers.at(m5, 0), m5, 4, 0), hat1)
  +hhas0 : {Sv.Spirv.has(b1, 0, 0) == True{} : Bool} =
    (%Equal.sym(Bool, U32.is_lt(Mm.Buffer.size(b1), 0), False{}, u32.not.lt.zero(Mm.Buffer.size(b1))) :
      {Bool.and(Bool.and(True{}, Bool.not(_)), Bool.not(U32.is_lt(U32.mul(U32.sub(Mm.Buffer.size(b1), 0), 4), 0))) == True{} : Bool};
     %Equal.sym(Bool, U32.is_lt(U32.mul(U32.sub(Mm.Buffer.size(b1), 0), 4), 0), False{}, u32.not.lt.zero(U32.mul(U32.sub(Mm.Buffer.size(b1), 0), 4))) :
      {Bool.and(True{}, Bool.not(_)) == True{} : Bool}; {==})
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, 1), Some{b1}, hat1_cs) :
    {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, 0, 0), Some{Mm.Buffers.with(cs, 1, b)}, None{})) == Some{cs} : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Bool, Sv.Spirv.has(b1, 0, 0), True{}, hhas0) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(cs, 1, b1)}, None{}) == Some{cs} : Maybe<&2, Mm.Buffers>}
  Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, r => Some{r}, Mm.Buffers.with(cs, 1, b1), cs, buffers.with.same(cs, 1, b1, hat1_cs))

# Waking while preserving BOTH control word 4 (ans) and word 5 (0)
# ----------------------------------------------------------------

def Woke45(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}))))))>>>>>>

def idle45.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +m_r = Md.Ready(m5, t)
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, m_r, l, lr)
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4c5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 4, ans, l, {==}, r4c)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (lall, (Sp.calm.ready(m5, t, two, g5, one5, r4_5),
      (Ov.after(m5, t, 4, ans, g5, {==}, {==}, r4c5),
       (Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5),
        (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
          Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t)))))))))))))

def idle45.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+m5, (e, (k, l))) = h
  idle45.of(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, n, g, nz, one, r4c, r5, r4, m5, e, k, l)

def idle45.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  idle45.in(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, n, g, nz, one, r4c, r5, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake45.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r4c, (r5, (l, h))))))))))))
    case False{}:
      idle45.at(c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4c, r5, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake45(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake45.of(up, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, st, one, r4c, r5, r4, nz, l, h5)

# Turn outcomes and abstract runtime call results
# -----------------------------------------------

def TurnOom.at(+bound: Nat, -c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.out_of_memory{}} : Md.Cfg})>

def TurnTrap.at(+bound: Nat, -c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>

def TurnYield.at(+bound: Nat, -c: Md.Cfg, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.yield{List.reverse(&2, Re.Bs(), qs)}} : Md.Cfg})>

def TurnHalt.at(+bound: Nat, -c: Md.Cfg, -qs: Md.Bytes(), -out: Re.Bs(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, bound), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}} : Md.Cfg})>

def TurnAsk.at(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +bank: Bool, +s_out: Nt.State, +q: Re.Bs(),
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(m, m2),
          K.P2(Ov.Reads(m2, 0, 5, 0),
            K.P2(Sp.Inv(n, top, two, s_out, Nil{}, Nil{}, Bool.not(bank), m2),
              Aw.At(Md.Steps(k, c, most), m2, U32.add(at_turn, 1),
                U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, two, acc, gs, xs, Con{q, qs}))))))>>

# Abstract return from a runtime call (sp = 1 -> sp = 0 at pc_ret)
def CallRet.at(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank: Bool, +pc_ret: U32, +vs_caller: List<&2, Nt.Wd>,
  +s_out: Nt.State, +w_out: Nt.Wd, -c: Md.Cfg, +m: Mm.Buffers, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, acc2 =>
    Sigma<&2, &2, List<&2, Maybe<&2, Nat>>, gs2 =>
      K.P2(L.Le(k, bound),
        K.P2(Bl.Same3(m, m2),
          K.P2(Ov.Reads(m2, 0, 5, 0),
            K.P2(Sp.Inv(n, top, two, s_out, Nt.Wds.snoc(vs_caller, w_out), Nil{}, bank, m2),
              Aw.At(Md.Steps(k, c, most), m2, pc_ret,
                U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc2, gs2, xs, qs)))))>>>>

def oom.pre(+b1: Nat, +b2: Nat, +c: Md.Cfg, +k: Nat, +most: U32, hk: L.Le(k, b1), h: TurnOom.at(b2, Md.Steps(k, c, most), most)) -> TurnOom.at(Nat.add(b1, b2), c, most):
  (+k2, (hk2, e2)) = h
  (Nat.add(k, k2), (le.add(k, b1, k2, b2, hk, hk2), Equal.trans(Md.Cfg, Md.Steps(Nat.add(k, k2), c, most), Md.Steps(k2, Md.Steps(k, c, most), most), Md.Cfg.end{Oc.Outcome.out_of_memory{}}, Hs.steps.add(k, k2, c, most), e2)))

def trap.pre(+b1: Nat, +b2: Nat, +c: Md.Cfg, +k: Nat, +most: U32, hk: L.Le(k, b1), h: TurnTrap.at(b2, Md.Steps(k, c, most), most)) -> TurnTrap.at(Nat.add(b1, b2), c, most):
  (+k2, (hk2, e2)) = h
  (Nat.add(k, k2), (le.add(k, b1, k2, b2, hk, hk2), Equal.trans(Md.Cfg, Md.Steps(Nat.add(k, k2), c, most), Md.Steps(k2, Md.Steps(k, c, most), most), Md.Cfg.end{Oc.Outcome.no_result{}}, Hs.steps.add(k, k2, c, most), e2)))

def halt.pre(+b1: Nat, +b2: Nat, +c: Md.Cfg, +k: Nat, +qs: Md.Bytes(), +out: Re.Bs(), +most: U32, hk: L.Le(k, b1), h: TurnHalt.at(b2, Md.Steps(k, c, most), qs, out, most)) -> TurnHalt.at(Nat.add(b1, b2), c, qs, out, most):
  (+k2, (hk2, e2)) = h
  (Nat.add(k, k2), (le.add(k, b1, k2, b2, hk, hk2), Equal.trans(Md.Cfg, Md.Steps(Nat.add(k, k2), c, most), Md.Steps(k2, Md.Steps(k, c, most), most), Md.Cfg.end{Oc.Outcome.halt{List.reverse(&2, Re.Bs(), qs), out}}, Hs.steps.add(k, k2, c, most), e2)))

def ask.pre(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32, +bank: Bool, +s_out: Nt.State, +q: Re.Bs(),
  +c: Md.Cfg, +k: Nat, +m0: Mm.Buffers, +m1: Mm.Buffers, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, b1), +s3: Bl.Same3(m0, m1), +sm: SameMem(m0, m1), h: TurnAsk.at(b2, n, top, two, at_turn, bank, s_out, q, Md.Steps(k, c, most), m1, acc, gs, xs, qs, most)) ->
  TurnAsk.at(Nat.add(b1, b2), n, top, two, at_turn, bank, s_out, q, c, m0, acc, gs, xs, qs, most):
  (+k2, (+m2, (hk2, (s3_2, (sm2, (r5_2, (hinv2, hat2))))))) = h
  (Nat.add(k, k2), (m2,
    (le.add(k, b1, k2, b2, hk, hk2),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s3_2, s3),
      (same_mem.trans(m0, m1, m2, sm, sm2),
       (r5_2, (hinv2,
         %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k, k2), c, most), Md.Steps(k2, Md.Steps(k, c, most), most), Hs.steps.add(k, k2, c, most)) :
           Aw.At(_, m2, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, two, acc, gs, xs, Con{q, qs});
         hat2)))))))

# Frame algebra at sp = 0 and sp = 1
# ----------------------------------

def fp0.nz(+m: Mm.Buffers, +top: Nat, +bank: Bool, +hr: Fr.Room(m, top)) -> Ov.Yes(U32.is_ne(U32.from_nat(Fr.Fp(0n, top, bank)), 0)):
  +f = Fr.Fp(0n, top, bank)
  +hle : Li.Le(f, Fr.Frame.end(top)) =
    Li.le([f, top, Nat.mul(1n, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
      [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
      Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}},
      (Fr.fp.end(0n, top, bank), (Fr.mul.le.l(1n, 16n, Nat.double(top), {==}), Unit{})), {==})
  +f31 = N.fits.le(31n, f, Fr.Frame.end(top), hle, Fr.room.fits.end(m, top, hr))
  +ff = Nu.small(31n, f, {==}, f31)
  +he = Nu.eq(f, 0n, ff, {==})
  +hge = Fr.fp.ge64(0n, top, bank)
  +hne = K.lt.ne(0n, f, K.le.lt(0n, f, Li.le([f], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  +hne2 = Equal.trans(Bool, Nat.is_eq(f, 0n), Nat.is_eq(0n, f), False{}, Q.neq.sym(f, 0n), hne)
  %Equal.sym(U32, U32.from_nat(f), Gr.U(f), N.u32.from(f)) : {Bool.not(U32.is_eq(_, 0)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(f), 0), False{}, Equal.trans(Bool, U32.is_eq(Gr.U(f), 0), Nat.is_eq(f, 0n), False{}, he, hne2)) : {Bool.not(_) == True{} : Bool}
  {==}

def with.room.can(-R: Type, +m: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32,
  h: W.Can.two(m, 0, St.At(k), lo, hi),
  go: @+m2: Mm.Buffers -> @+hp: W.Put(m, 0, St.At(k), lo, hi, m2) -> R) -> R:
  (+m2, +hp) = h
  go(m2)(hp)

def with.local.arg(-R: Type, +n: Re.Nums, +m: Mm.Buffers, +w: Nt.Wd, +i: Nat, +e: U32, +pc: U32, +fp: U32,
  h: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), O.Arg(O.Mode.local{}, U32.from_nat(i), e, pc, fp, m, lo, hi))>>,
  go: @+lo: U32 -> @+hi: U32 -> @+hr: Re.Is(n, w, lo, hi) -> O.Arg(O.Mode.local{}, U32.from_nat(i), e, pc, fp, m, lo, hi) -> R) -> R:
  (+lo, (+hi, (+hr, ha))) = h
  go(lo)(hi)(hr)(ha)

def with.buf1(-R: Type, +mb: Maybe<&2, Mm.Buffer>, +sz: U32,
  h: Sigma<&2, &2, Mm.Buffer, b => K.P2({mb == Some{b} : Maybe<&2, Mm.Buffer>}, {Mm.Buffer.size(b) == sz : U32})>,
  go: @+b: Mm.Buffer -> @+hat: {mb == Some{b} : Maybe<&2, Mm.Buffer>} -> @+hsz: {Mm.Buffer.size(b) == sz : U32} -> R) -> R:
  (+b, (+hat, +hsz)) = h
  go(b)(hat)(hsz)

def with.read.in(-R: Type, +m: Mm.Buffers, +b: U32, +j: U32,
  h: Sigma<&2, &2, U32, w => F.At(m, b, j, w)>,
  go: @+w: U32 -> @+hr: F.At(m, b, j, w) -> R) -> R:
  (+w, +hr) = h
  go(w)(hr)

def with.inv.push(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc: U32, +m3: Mm.Buffers,
  h: K.P2(Aw.Calm(m3, two), K.P2(Fr.Room(m3, top), K.P2(St.Is(n, s, m3), Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m3)))),
  go: Aw.Calm(m3, two) -> @+hroom3: Fr.Room(m3, top) -> St.Is(n, s, m3) -> Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m3) -> R) -> R:
  (hcalm3, (+hroom3, (his3, hcalls3))) = h
  go(hcalm3)(hroom3)(his3)(hcalls3)

def inv.calm(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  h: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Aw.Calm(m, two):
  (hcalm, _) = h
  hcalm

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  h: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hroom, _)) = h
  hroom

def inv.loc(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  h: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)):
  (_, (_, (_, (hloc, _)))) = h
  hloc

def inv.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  h: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, cs, bank, m)) -> St.Words(ws, n, m, 1, 0n):
  (_, (_, ((_, (hmem, _)), _))) = h
  hmem

def inv.drop.loc(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  h: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Sp.Inv(n, top, two, s, Nil{}, cs, Bool.not(bank), m):
  (hcalm, (hroom, (his, (_, hcalls)))) = h
  (hcalm, (hroom, (his, (Unit{}, hcalls))))

def re.is.lo(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Whole(n, w, lo, hi)) -> {lo == Re.Lo(n, Cd.Wd.ref(w)) : U32}:
  (_, (el, _)) = h
  el

def re.is.hi(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, h: Re.Whole(n, w, lo, hi)) -> {hi == Re.Hi(n, Cd.Wd.ref(w)) : U32}:
  (_, (_, eh)) = h
  eh

def with.wake45(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most),
  go: @+k1: Nat -> @+m2: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+left: U32 -> @+b: Nat -> @+ts: List<&2, Nat> ->
    L.Le(k1, 1n) -> @+lw: Lo.Lows(ws, m, m2) -> Aw.Calm(m2, two) -> Ov.Reads(m2, 0, 4, ans) -> @+r5_2: Ov.Reads(m2, 0, 5, 0) ->
    Aw.Up(Md.Steps(k1, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}) -> R) -> R:
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (hcalm2, (r4c2, (+r5_2, hup))))))))))) = h
  go(k1)(m2)(ws)(left)(b)(ts)(hk1)(lw)(hcalm2)(r4c2)(r5_2)(hup)

def with.wake5(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Hs.Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most),
  go: @+k1: Nat -> @+m2: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+left: U32 -> @+b: Nat -> @+ts: List<&2, Nat> ->
    L.Le(k1, 1n) -> @+lw: Lo.Lows(ws, m, m2) -> Aw.Calm(m2, two) -> Ov.Reads(m2, 0, 5, 0) ->
    Aw.Up(Md.Steps(k1, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}) -> R) -> R:
  (+k1, (+m2, (+ws, (+left, (+b, (+ts, (hk1, (+lw, (hcalm2, (r5_2, hup)))))))))) = h
  go(k1)(m2)(ws)(left)(b)(ts)(hk1)(lw)(hcalm2)(r5_2)(hup)

def with.host.serve(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +y1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most),
  go: @+k: Nat -> @+m5: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> @+ts: List<&2, Nat> -> L.Le(k, 3n) ->
    {Md.Steps(k, c, most) == Md.Serve(st, m5, x1, y1, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg} ->
    @+l1: Lo.Lows(ws1, m, m5) -> @+g5: Lo.Big(m5) -> Ov.Reads(m5, 0, 1, 0) -> Ov.Reads(m5, 0, 5, 0) ->
    Ov.Reads(m5, 3, 4, two) -> Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc) -> R) -> R:
  (+k, (+m5, (+ws1, (+ts, (hk, (ec, (+l1, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = h
  go(k)(m5)(ws1)(ts)(hk)(ec)(l1)(g5)(one5)(r5_5)(r4_5)(hkept)

def with.next.at(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  h: Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs))))>>,
  go: @+m2: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+l: Lo.Lows(ws, m, m2) -> Aw.Calm(m2, two) -> Ov.Reads(m2, 0, 5, 0) ->
    Aw.At(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs) -> R) -> R:
  (+m2, (+ws, (+l, (hcalm, (r5, hat))))) = h
  go(m2)(ws)(l)(hcalm)(r5)(hat)

def with.serve.ask(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +q: Re.Bs(), +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs})))))>>>,
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> L.Le(k1, 3n) -> @+lw1: Lo.Lows(ws1, m, m1) -> @+hcalm1: Aw.Calm(m1, two) -> Ov.Reads(m1, 0, 5, 0) ->
    Aw.At(Md.Steps(k1, c, most), m1, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs}) -> R) -> R:
  (+k1, (+m1, (+ws1, (hk1, (+lw1, (+hcalm1, (r5_1, hat1))))))) = h
  go(k1)(m1)(ws1)(hk1)(lw1)(hcalm1)(r5_1)(hat1)

def with.input.empty(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, 0), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs))))))>>>,
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> L.Le(k1, 3n) -> @+lw1: Lo.Lows(ws1, m, m1) -> Aw.Calm(m1, two) -> Ov.Reads(m1, 0, 4, 0) -> Ov.Reads(m1, 0, 5, 0) ->
    Aw.At(Md.Steps(k1, c, most), m1, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs) -> R) -> R:
  (+k1, (+m1, (+ws1, (hk1, (+lw1, (hcalm1, (r4c1, (r5_1, hat1)))))))) = h
  go(k1)(m1)(ws1)(hk1)(lw1)(hcalm1)(r4c1)(r5_1)(hat1)

def with.input.short(-R: Type, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +x: Re.Bs(), +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs))))))>>>,
  go: @+k1: Nat -> @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> L.Le(k1, 3n) -> @+lw1: Lo.Lows(ws1, m, m1) -> Aw.Calm(m1, two) ->
    Ov.Reads(m1, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))) -> Ov.Reads(m1, 0, 5, 0) ->
    Aw.At(Md.Steps(k1, c, most), m1, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs) -> R) -> R:
  (+k1, (+m1, (+ws1, (hk1, (+lw1, (hcalm1, (r4c1, (r5_1, hat1)))))))) = h
  go(k1)(m1)(ws1)(hk1)(lw1)(hcalm1)(r4c1)(r5_1)(hat1)

def with.call.ret(-R: Type, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +bank: Bool, +pc_ret: U32, +vs_caller: List<&2, Nt.Wd>,
  +s_out: Nt.State, +w_out: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: CallRet.at(bound, n, top, two, bank, pc_ret, vs_caller, s_out, w_out, c, m, xs, qs, most),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+acc2: U32 -> @+gs2: List<&2, Maybe<&2, Nat>> ->
    L.Le(k, bound) -> @+s3: Bl.Same3(m, m2) -> Ov.Reads(m2, 0, 5, 0) ->
    @+hinv: Sp.Inv(n, top, two, s_out, Nt.Wds.snoc(vs_caller, w_out), Nil{}, bank, m2) ->
    Aw.At(Md.Steps(k, c, most), m2, pc_ret, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc2, gs2, xs, qs) -> R) -> R:
  (+k, (+m2, (+acc2, (+gs2, (hk, (+s3, (r5, (+hinv, hat)))))))) = h
  go(k)(m2)(acc2)(gs2)(hk)(s3)(r5)(hinv)(hat)

def with.lows(-R: Type, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2),
  go: @+l0: Lo.Lows(ws, m, m2) -> R) -> R:
  go(l)

def two.eq.dbl(+top: Nat, +htop: {N.fits(24n, top) == True{} : Bool}) ->
  {U32.mul(2, U32.from_nat(top)) == U32.from_nat(Nat.double(top)) : U32}:
  %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)) : {U32.mul(2, U32.from_nat(top)) == U32.from_nat(_) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(top, top)), Gr.U(Nat.add(top, top)), N.u32.from(Nat.add(top, top))) : {U32.mul(2, U32.from_nat(top)) == _ : U32}
  Equal.trans(U32, U32.mul(U32.from_nat(2n), U32.from_nat(top)), Gr.U(Nat.mul(2n, top)), Gr.U(Nat.add(top, top)),
    Wr.u32.mul.nat(2n, top, {==}),
    Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(top, Nat.add(top, 0n)), Nat.add(top, top),
      Equal.cong(Nat, Nat, y => Nat.add(top, y), Nat.add(top, 0n), top, K.add.zero(top))))

def call1.fp.eq(+top: Nat, +htop: {N.fits(24n, top) == True{} : Bool}) ->
  {U32.add(64, U32.mul(1, U32.mul(2, U32.from_nat(top)))) == U32.from_nat(Fr.Fp(1n, top, False{})) : U32}:
  +etwo = two.eq.dbl(top, htop)
  +emul1 : {U32.mul(1, U32.from_nat(Nat.double(top))) == Gr.U(Nat.double(top)) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(1n), U32.from_nat(Nat.double(top))), Gr.U(Nat.mul(1n, Nat.double(top))), Gr.U(Nat.double(top)),
      Wr.u32.mul.nat(1n, Nat.double(top), {==}), Equal.cong(Nat, U32, x => Gr.U(x), Nat.add(Nat.double(top), 0n), Nat.double(top), K.add.zero(Nat.double(top))))
  %Equal.sym(U32, U32.mul(2, U32.from_nat(top)), U32.from_nat(Nat.double(top)), etwo) :
    {U32.add(64, U32.mul(1, _)) == U32.from_nat(Nat.add(64n, Nat.add(Nat.double(top), 0n))) : U32}
  %Equal.sym(U32, U32.mul(1, U32.from_nat(Nat.double(top))), Gr.U(Nat.double(top)), emul1) :
    {U32.add(64, _) == U32.from_nat(Nat.add(64n, Nat.add(Nat.double(top), 0n))) : U32}
  %Equal.sym(Nat, Nat.add(Nat.double(top), 0n), Nat.double(top), K.add.zero(Nat.double(top))) :
    {U32.add(64, Gr.U(Nat.double(top))) == U32.from_nat(Nat.add(64n, _)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(64n, Nat.double(top))), Gr.U(Nat.add(64n, Nat.double(top))), N.u32.from(Nat.add(64n, Nat.double(top)))) :
    {U32.add(64, Gr.U(Nat.double(top))) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(64n, Nat.double(top))), U32.add(Gr.U(64n), Gr.U(Nat.double(top))), Gr.nat(64n, Nat.double(top)))

def call1.alt.eq(+top: Nat, +htop: {N.fits(24n, top) == True{} : Bool}) ->
  {U32.add(U32.from_nat(Fr.Fp(1n, top, False{})), O.Right(U32.mul(2, U32.from_nat(top)), 1n)) == U32.from_nat(Fr.Alt(1n, top, False{})) : U32}:
  +etwo = two.eq.dbl(top, htop)
  +f31t = N.fits.more(24n, 7n, top, htop)
  +er : {O.Right(U32.mul(2, U32.from_nat(top)), 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, U32.mul(2, U32.from_nat(top)), U32.from_nat(Nat.double(top)), etwo) : {O.Right(_, 1n) == Gr.U(top) : U32};
     %Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32};
     Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top),
       Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, f31t)),
       Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, Rf.half.double(top))))
  %Equal.sym(U32, O.Right(U32.mul(2, U32.from_nat(top)), 1n), Gr.U(top), er) :
    {U32.add(U32.from_nat(Fr.Fp(1n, top, False{})), _) == U32.from_nat(Nat.add(Fr.Fp(1n, top, False{}), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Fr.Fp(1n, top, False{})), Gr.U(Fr.Fp(1n, top, False{})), N.u32.from(Fr.Fp(1n, top, False{}))) :
    {U32.add(_, Gr.U(top)) == U32.from_nat(Nat.add(Fr.Fp(1n, top, False{}), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Fr.Fp(1n, top, False{}), top)), Gr.U(Nat.add(Fr.Fp(1n, top, False{}), top)), N.u32.from(Nat.add(Fr.Fp(1n, top, False{}), top))) :
    {U32.add(Gr.U(Fr.Fp(1n, top, False{})), Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(Fr.Fp(1n, top, False{}), top)), U32.add(Gr.U(Fr.Fp(1n, top, False{})), Gr.U(top)), Gr.nat(Fr.Fp(1n, top, False{}), top))

def fp.swap(bank: Bool, +top: Nat) ->
  K.P2({Fr.Alt(0n, top, bank) == Fr.Fp(0n, top, Bool.not(bank)) : Nat}, {Fr.Fp(0n, top, bank) == Fr.Alt(0n, top, Bool.not(bank)) : Nat}):
  match bank:
    case False{}:
      ({==}, {==})
    case True{}:
      ({==}, {==})

# Preserving Sp.Inv when writing to a scratch local d >= len(vs) (for locals 3, 4)
# --------------------------------------------------------------------------------

def inv.put.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +bank: Bool,
  +d: Nat, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +p: W.Put(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), d)), rl, rh, m2),
  hi: Sp.Inv(n, top, two, s, vs, Nil{}, bank, m)) ->
  K.P2(Sp.Inv(n, top, two, s, vs, Nil{}, bank, m2), W.Holds(m2, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), d)), rl, rh)):
  (hcalm, (+hroom, (his, (hloc, _)))) = hi
  +fp = Fr.Fp(0n, top, bank)
  +k = Nat.add(fp, d)
  +hk = Fr.room.fits(m, top, k, hroom, Fr.local.lt.end(0n, top, bank, d, {==}, hd_top))
  +hge64 = Li.le([fp, d], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), d, fp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (hvs_d, Unit{}), {==})
  ((St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, hcalm),
    (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hroom),
     (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
      (St.words.put.above(vs, m, 0, k, rl, rh, m2, n, fp, p, hk, hvs_k, hloc), Unit{})))),
   W.puts.there(m, 0, St.At(k), rl, rh, m2, St.at.ne.next(k, hk), p))

def r5.put.ctl(+m: Mm.Buffers, +k: Nat, +rl: U32, +rh: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), rl, rh, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge6: Li.Le(6n, k),
  r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  +hne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hge6, Unit{}), {==})))
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.puts.other(m, 0, St.At(k), rl, rh, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, hne2)), r5)

# Block manipulation helpers (free-variable wrappers to prevent Bl.Block unfolding)
# ---------------------------------------------------------------------------------

def block.norm.pc(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc1: U32, +pc2: U32, +kc: U32,
  e: {pc1 == pc2 : U32}, h: Bl.Block(xs, n, m, pc1, kc)) -> Bl.Block(xs, n, m, pc2, kc):
  %e : Bl.Block(xs, n, m, _, kc)
  h

def block.norm.kc(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc1: U32, +kc2: U32,
  e: {kc1 == kc2 : U32}, h: Bl.Block(xs, n, m, pc, kc1)) -> Bl.Block(xs, n, m, pc, kc2):
  %e : Bl.Block(xs, n, m, pc, _)
  h

def block.cast.xs(+xs1: List<&2, Cd.Instr>, +xs2: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  e: {xs1 == xs2 : List<&2, Cd.Instr>}, h: Bl.Block(xs1, n, m, pc, kc)) -> Bl.Block(xs2, n, m, pc, kc):
  %e : Bl.Block(_, n, m, pc, kc)
  h

def block.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +c: U32,
  ec: {Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == c : U32},
  h: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, kc)) ->
  Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, c)):
  (_, (_, h1)) = h
  %ec : Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, _))
  h1

def with.split1(-R: Type, +o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +c: U32,
  ec: {Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == c : U32},
  h: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, rest}, n, m, pc, kc),
  go: Bl.Block([Cd.Instr{o, x, y, e, d}], n, m, pc, kc) -> Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, c)) -> R) -> R:
  (hc, (hk, h1)) = h
  go((hc, (hk, Unit{})))(%ec : Bl.Block(rest, n, m, U32.add(pc, 4), U32.add(kc, _)); h1)

# Turn.out instruction step lemmas
# --------------------------------

def code4.nums(n: Re.Nums, +a: U32, +b: U32, +c: U32, +d: U32, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words([Cd.Word32.k{a}, Cd.Word32.k{b}, Cd.Word32.k{c}, Cd.Word32.k{d}], n, Nil{}), m, pc)) ->
  De.Code([a, b, c, d], m, pc):
  match n hc:
    case Re.Nums{_, _} hc0:
      hc0

def code4.fn.nums(n: Re.Nums, +a: U32, +f: Nt.Fn, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words([Cd.Word32.k{a}, Cd.Word32.k{0}, Cd.Word32.k{0}, Cd.Word32.fn{f}], n, Nil{}), m, pc)) ->
  De.Code([a, 0, 0, Re.Number(n, Cd.Word32.fn{f})], m, pc):
  match n hc:
    case Re.Nums{_, _} hc0:
      hc0

def test.op.num(neg: Bool) -> {Ma.Op.number(Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{})) == Mt.Test(0, neg) : U32}:
  match neg:
    case True{}:
      {==}
    case False{}:
      {==}

def wd.is.raw(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.raw{_}:
      True{}
    case _:
      False{}

# Stop(5) -> TurnOom and Stop(6) -> TurnTrap
def stop.ins(+st: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{st}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 70, 0, st, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0, De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0), 0):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)
  +hc2 = code4.nums(n, w0, 0, 0, st, m, pc, hc)
  +hxy = Bl.any.arg(w0, 0, 0, st, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %num.k(n, st) : S.Ins(m, pc, fp, 70, 0, _, w0, 0, w0, 0)
  De.instr(m, pc, fp, Ma.Op.host{}, Cd.Ref.mode(Cd.Ref.any{}, at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.k{st}, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

def turn.stop5(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +rest: List<&2, Cd.Instr>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> TurnOom.at(3n, c, most):
  +w0 = De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)
  Hs.serve.oom(c, m, pc, fp, alt, sp, two, acc, w0, w0, gs, xs, qs, most,
    Hs.host.serve(c, m, pc, fp, alt, sp, two, acc, 5, w0, 0, w0, 0, gs, xs, qs, most, hcalm, r5, nz, hat,
      +m1 => +ws0 => l0 => stop.ins(5, rest, n, m1, pc, kc, fp, Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}, rest}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl))))

def turn.stop6(+c: Md.Cfg, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +rest: List<&2, Cd.Instr>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> TurnTrap.at(3n, c, most):
  +w0 = De.Pack(Ma.Op.number(Ma.Op.host{}), 1, 1, 0)
  Hs.serve.none(c, m, pc, fp, alt, sp, two, acc, w0, w0, gs, xs, qs, most,
    Hs.host.serve(c, m, pc, fp, alt, sp, two, acc, 6, w0, 0, w0, 0, gs, xs, qs, most, hcalm, r5, nz, hat,
      +m1 => +ws0 => l0 => stop.ins(6, rest, n, m1, pc, kc, fp, Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl))))

def holds.local.arg(+k: Nat, +fp: Nat, +e: U32, +pc: U32, +m: Mm.Buffers, +l: U32, +h: U32,
  hh: W.Holds(m, 0, St.At(Nat.add(fp, k)), l, h)) ->
  O.Arg(O.Mode.local{}, U32.from_nat(k), e, pc, U32.from_nat(fp), m, l, h):
  %St.at.place(k, fp) : O.Two(m, 0, _, l, h)
  %K.add.comm(fp, k) : W.Holds(m, 0, St.At(_), l, h)
  hh

def code22.const.ins(+op: Ma.Op, +d: U32, +x0: U32, +x1: U32, +y0: U32, +y1: U32,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Const(x0, x1), U32.sub(kc, pc)), Cd.Ref.mode(Cd.Const(y0, y1), U32.add(U32.sub(kc, pc), 2)), Ma.Op.number(op), 0, Cd.Word32.k{d}, Nil{}), n, Nil{}), m, pc),
  hk: De.Code([x0, x1, y0, y1], m, kc)) ->
  S.Ins(m, pc, fp, Ma.Op.number(op), 0, d, x0, x1, y0, y1):
  (h0, (h1, (h2, (h3, _)))) = hk
  +at = U32.sub(kc, pc)
  +a2 = U32.add(at, 2)
  +ex = Bl.u32.sub.cancel(pc, kc)
  +ey = Bl.u32.sub.cancel.off(pc, kc, 2)
  +e2 : {U32.add(U32.add(kc, 1), 1) == U32.add(kc, 2) : U32} =
    Gr.eq([], [kc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, {==})
  +e3 : {U32.add(U32.add(U32.add(kc, 1), 1), 1) == U32.add(U32.add(kc, 2), 1) : U32} =
    Gr.eq([], [kc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.k{1}}, {==})
  hx : O.Arg(O.Mode.const{}, at, 0, pc, fp, m, x0, x1) =
    ((%Equal.sym(U32, U32.add(pc, at), kc, ex) : F.At(m, 3, _, x0); h0),
     (%Equal.sym(U32, U32.add(pc, at), kc, ex) : F.At(m, 3, U32.add(_, 1), x1); h1))
  hy : O.Arg(O.Mode.const{}, a2, 0, pc, fp, m, y0, y1) =
    ((%Equal.sym(U32, U32.add(pc, a2), U32.add(kc, 2), ey) : F.At(m, 3, _, y0);
      %e2 : F.At(m, 3, _, y0); h2),
     (%Equal.sym(U32, U32.add(pc, a2), U32.add(kc, 2), ey) : F.At(m, 3, U32.add(_, 1), y1);
      %e3 : F.At(m, 3, _, y1); h3))
  %num.k(n, d) : S.Ins(m, pc, fp, Ma.Op.number(op), 0, _, x0, x1, y0, y1)
  De.instr(m, pc, fp, op, Cd.Ref.mode(Cd.Const(x0, x1), at), Cd.Ref.mode(Cd.Const(y0, y1), a2), 0, Cd.Word32.k{d}, Nil{}, n, O.Mode.const{}, O.Mode.const{}, x0, x1, y0, y1, {==}, {==}, {==}, hc, hx, hy)

# Instr 0: Host.put(1, Zero, Zero) -> serve
def host.zero.ins(+rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 70, 0, 1, 0, 0, 0, 0):
  (hc, (hk, _)) = hb
  code22.const.ins(Ma.Op.host{}, 1, 0, 0, 0, 0, n, m, pc, kc, fp, hc, code4.nums(n, 0, 0, 0, 0, m, kc, hk))

# Instr 0 empty input (x = Nil{}) -> resumes at pc+4 with word 4 == 0 and ins = rest
def turn.input.empty.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), w4: Hr.Wrote(m5, 4, 0, m6),
  hnext: Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, 0), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs)))))>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
    K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, 0), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs))))))>>>:
  (+m2, (+ws2, (l2, (hcalm2, (r4c2, (r5_2, hat2)))))) = hnext
  +l56 : Lo.Lows([Lo.Low{4, 0}], m5, m6) = (m6, ({==}, (w4, {==})))
  (k, (m2, (List.append(&2, Lo.Low, ws, List.append(&2, Lo.Low, [Lo.Low{4, 0}], ws2)),
    (hk, (Lo.join(ws, List.append(&2, Lo.Low, [Lo.Low{4, 0}], ws2), m, m5, m2, l, Lo.join([Lo.Low{4, 0}], ws2, m5, m6, m2, l56, l2)),
     (hcalm2, (r4c2, (r5_2, hat2))))))))

def turn.input.empty(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +q: Nat, +hsz1: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 1, 0, 0, gs, Con{Nil{}, rest}, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, 0), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs))))))>>>:
  (+k, (+m5, (+ws, (+ts, (hk, (ec, (+l, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +m6 = Sv.Spirv.with_control(m5, 4, 0)
  +w4 = Lo.wrote(m5, 4, 0, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, 0, m6, 0, w4))
  +one6 = Ov.stays(m5, 4, 0, m6, 1, 0, w4, {==}, one5)
  +r4c6 = W.there(m5, 0, 4, 0, m6, w4)
  +r5_6 = Ov.stays(m5, 4, 0, m6, 5, 0, w4, {==}, r5_5)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, 0, m6, 3, 4, w4, {==}), r4_5)
  +hkept6 = Hs.kept.stay4(m5, 0, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept)
  +hsz1_5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws, m, m5, 1, l), hsz1)
  with.buf1(
    Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
      K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, 0), K.P2(Ov.Reads(m2, 0, 5, 0),
        Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, rest, qs))))))>>>,
    Mm.Buffers.at(m5, 1), U32.mul(U32.from_nat(q), 16384),
    buf1.of.size(Mm.Buffers.at(m5, 1), U32.mul(U32.from_nat(q), 16384), hsz1_5),
    +b1 => +hat1 => _ =>
      +eput = input.empty.put(m5, b1, hat1, g5)
      +ec2 : {Md.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, gs, rest, qs}) : Md.Cfg} =
        Equal.trans(Md.Cfg, Md.Steps(k, c, most), Md.Next.if(Sv.Spirv.put(m5, 0, 0, Nil{}), Md.Rest{ts, gs, rest, qs}), Md.Next(m6, Md.Rest{ts, gs, rest, qs}), ec,
          Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, gs, rest, qs}), Sv.Spirv.put(m5, 0, 0, Nil{}), Some{m6}, eput))
      turn.input.empty.fin(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, gs, rest, qs, most, hk, l, w4,
        Hs.next.at4(Md.Steps(k, c, most), m6, ts, gs, rest, qs, U32.add(pc, 4), fp, alt, sp, two, acc, 0, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6)))

# Instr 1: Give(move, Reg.answer(), any, 0n) -> appends Wd.num{k} to vs = Nil{}
def move.ans.ins(+rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +ans: U32,
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 6, 0, 0, ans, 0, De.Pack(Ma.Op.number(Ma.Op.move{}), 3, 1, 0), 2):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.move{}), 3, 1, 0)
  +hc2 = code4.nums(n, w0, 2, 0, 0, m, pc, hc)
  +hx : O.Arg(O.Mode.reg{}, 2, 0, pc, fp, m, ans, 0) = (r4c, r5)
  +hy = Bl.any.arg(w0, 2, 0, 0, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %num.k(n, 0) : S.Ins(m, pc, fp, 6, 0, _, ans, 0, w0, 2)
  De.instr(m, pc, fp, Ma.Op.move{}, Cd.Ref.mode(Lk.Reg.answer(), at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.k{0}, Nil{}, n,
    O.Mode.reg{}, O.Mode.const{}, ans, 0, w0, 2, {==}, {==}, {==}, hc, hx, hy)

def turn.move.ans.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +bank: Bool,
  +len: Nat, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hlen_fit: {N.fits(32n, len) == True{} : Bool},
  r4c: Ov.Reads(m, 0, 4, U32.from_nat(len)), r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m3: Mm.Buffers -> L.Le(k, 2n) -> @+s3: Bl.Same3(m, m3) -> @+sm: SameMem(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    @+hinv3: Sp.Inv(n, top, two, s, [Nt.Wd.num{len}], Nil{}, bank, m3) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  with.wake45(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, U32.from_nat(len), gs, xs, qs, most,
    wake45(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, U32.from_nat(len), gs, xs, qs, most, hcalm, r4c, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r4c2 => +r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +hinv2 = Sp.inv.low(n, top, two, s, Nil{}, Nil{}, bank, ws, m, m2, lw, hgs, K.le.of_zero(top), {==}, hcalm2, hinv)
      +hroom2 = inv.room(n, top, two, s, Nil{}, Nil{}, bank, m2, hinv2)
      +h1_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (htop5, Unit{}), {==})
      +hlt_end : Li.Le(1n+fp, Fr.Frame.end(top)) = (%K.add.zero(fp) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(0n, top, bank, 0n, {==}, h1_top))
      with.room.can(R, m2, fp, U32.from_nat(len), 0, Fr.room.can(m2, top, fp, U32.from_nat(len), 0, hroom2, hlt_end),
        +m3 => +hp =>
          +w0 = De.Pack(Ma.Op.number(Ma.Op.move{}), 3, 1, 0)
          +hins = move.ans.ins(rest, n, m2, pc, kc, U32.from_nat(fp), U32.from_nat(len), r4c2, r5_2,
            Bl.block.same3(Con{Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
          +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), 0), U32.from_nat(len), 0) == Some{m3} : Maybe<&2, Mm.Buffers>} =
            (%Equal.sym(U32, S.Place(U32.from_nat(fp), 0), St.At(fp), (%K.add.zero(fp) : {S.Place(U32.from_nat(fp), 0) == St.At(_) : U32}; Equal.sym(U32, St.At(Nat.add(fp, 0n)), S.Place(U32.from_nat(fp), 0), St.at.place(fp, 0n)))) :
              {T.Puts(m2, 0, _, U32.from_nat(len), 0) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
          hturn = D.one(6, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, 0, U32.from_nat(len), 0, w0, 2, m2,
            False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, U32.from_nat(len), 0, U32.from_nat(fp), m2, m3,
            hins, V.move(U32.from_nat(len), 0, w0, 2, m2)(two)(pc)(U32.from_nat(fp))(U32.from_nat(alt))(0)(acc)(0)(0), ({==}, {==}), hp_pl)
          +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
            U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m3, b, ts, gs, xs, qs, most, hup, hturn)
          +hre : Re.Is(n, Nt.Wd.num{len}, U32.from_nat(len), 0) =
            (((%Equal.sym(Bool, Nt.Nat.fits(len), N.fits(32n, len), Rf.fits.u32.nat(len)) : {Nt.Op.fit(_, Nt.Wd.num{len}) == Some{Nt.Wd.num{len}} : Maybe<&2, Nt.Wd>};
               %Equal.sym(Bool, N.fits(32n, len), True{}, hlen_fit) : {Nt.Op.fit(_, Nt.Wd.num{len}) == Some{Nt.Wd.num{len}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
             (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(len)}), U32.from_nat(len), num.k(n, U32.from_nat(len))),
              Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, num.k(n, 0))))
          +hinv3 = Sp.inv.put.snoc(n, top, two, s, Nil{}, Nil{}, bank, Nt.Wd.num{len}, U32.from_nat(len), 0, m2, m3, hgs, h1_top, {==}, hp, hre, hinv2)
          +r5_3 = r5.put.ctl(m2, fp, U32.from_nat(len), 0, m3, hp, Fr.room.fits(m2, top, fp, hroom2, hlt_end),
            Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==}), r5_2)
          +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3),
            Bl.same3.put(m2, 0, St.At(fp), U32.from_nat(len), 0, m3, hp, {==}), s3_1)
          +sm_all = same_mem.trans(m, m2, m3, same_mem.low(ws, m, m2, lw), same_mem.put(m2, St.At(fp), U32.from_nat(len), 0, m3, hp))
          go(1n+k1)(m3)(hk1)(s3_all)(sm_all)(r5_3)(hinv3)(
            %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
              Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs); hat3)))

# General Test(Op.eq{} / Op.no{Op.eq{}}, Local(i), Const(yl, yh), d) step
# -----------------------------------------------------------------------

def test.eq.ins(+neg: Bool, +i: Nat, +yl: U32, +yh: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +xl: U32, +xh: U32,
  hx: O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, fp, m, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{}), Cd.Local(i), Cd.Const(yl, yh), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, Mt.Test(0, neg), 0, d, xl, xh, yl, yh):
  (hc, (hk, _)) = hb
  +op = Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{})
  +eop = test.op.num(neg)
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Local(i), at)
  +my = Cd.Ref.mode(Cd.Const(yl, yh), U32.add(at, 0))
  +hy = Bl.const.arg(Cd.Word32.k{yl}, Cd.Word32.k{yh}, Nil{}, n, m, U32.add(at, 0), 0, pc, fp, kc,
    (%Equal.sym(U32, U32.add(at, 0), at, Bl.u32.add.zero(at)) : {U32.add(pc, _) == kc : U32}; Bl.u32.sub.cancel(pc, kc)), hk)
  %eop : S.Ins(m, pc, fp, _, 0, d, xl, xh, yl, yh)
  %num.k(n, d) : S.Ins(m, pc, fp, Ma.Op.number(op), 0, _, xl, xh, yl, yh)
  De.instr(m, pc, fp, op, mx, my, 0, Cd.Word32.k{d}, Nil{}, n, O.Mode.local{}, O.Mode.const{}, xl, xh, yl, yh, {==}, {==}, {==}, hc, hx,
    (%num.k(n, yl) : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, _, yh);
     %num.k(n, yh) : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, Re.Number(n, Cd.Word32.k{yl}), _); hy))

def turn.test.eq.cps(-R: Type, +neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +yl: U32, +yh: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +eg: {List.get(&2, Nt.Wd, vs, i) == Some{w} : Maybe<&2, Nt.Wd>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, vs, Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{}), Cd.Local(i), Cd.Const(yl, yh), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+xl: U32 -> @+xh: U32 -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> @+lw: Lo.Lows(ws, m, m2) -> @+hrw: Re.Is(n, w, xl, xh) -> @+s3: Bl.Same3(m, m2) -> Ov.Reads(m2, 0, 5, 0) ->
    @+hinv2: Sp.Inv(n, top, two, s, vs, Nil{}, bank, m2) ->
    Aw.At(Md.Steps(k, c, most), m2, Mt.Next(neg, U32.is_eq(xl, yl) && U32.is_eq(xh, yh), pc, d),
      U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  with.wake5(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most, hcalm, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws, m, m2, lw, hgs, hvs, {==}, hcalm2, hinv)
      +hloc2 = inv.loc(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      with.local.arg(R, n, m2, w, i, 0, pc, U32.from_nat(fp), Bl.local.arg(vs, i, n, m2, fp, w, 0, pc, hloc2, eg),
        +xl => +xh => +hrw => hx =>
          +hins = test.eq.ins(neg, i, yl, yh, d, rest, n, m2, pc, kc, U32.from_nat(fp), xl, xh, hx,
            Bl.block.same3(Con{Cd.Instr{Bool.pick(Ma.Op, neg, Ma.Op.no{Ma.Op.eq{}}, Ma.Op.eq{}), Cd.Local(i), Cd.Const(yl, yh), 0, Cd.Word32.k{d}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
          hturn = Mt.turn(0, neg, U32.is_eq(xl, yl) && U32.is_eq(xh, yh), xl, xh, yl, yh, m2, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, d, hins,
            Mt.eq(xl, xh, yl, yh, m2, neg, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, d), ({==}, ({==}, ({==}, {==}))))
          +hat2 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
            Mt.Next(neg, U32.is_eq(xl, yl) && U32.is_eq(xh, yh), pc, d), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2, b, ts, gs, xs, qs, most, hup, hturn)
          go(1n+k1)(m2)(xl)(xh)(ws)(hk1)(lw)(hrw)(s3_1)(r5_2)(hinv2)(
            %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
              Aw.At(_, m2, Mt.Next(neg, U32.is_eq(xl, yl) && U32.is_eq(xh, yh), pc, d), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs); hat2)))

# Instr 2 & Instr 8: call_one(loc i, Runtime.ref(u), e, d) and Instr 7: call_arg(loc 1, d=0)
# -----------------------------------------------------------------------------------------

def u32.or.zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.or(32n, w, Word.zero(32n)), w, Wd.or.zero(32n, w))

def call.one.ins(+i: Nat, +f_u: Nat, +e: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +xl: U32, +xh: U32, +at_f: U32,
  +he: {N.fits(20n, U32.to_nat(U32.or(e, 0))) == True{} : Bool},
  +hpl: Re.Place.at(n, Nt.Fn.rt{f_u}, at_f),
  hx: O.Arg(O.Mode.local{}, U32.from_nat(i), e, pc, fp, m, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, Cd.Local(i), Lk.Runtime.ref(f_u), e, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 68, e, d, xl, xh, at_f, 0):
  (hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Local(i), at)
  +my = Cd.Ref.mode(Lk.Runtime.ref(f_u), U32.add(at, 0))
  +hy = Bl.const.arg(Cd.Word32.fn{Nt.Fn.rt{f_u}}, Cd.Word32.k{0}, Nil{}, n, m, U32.add(at, 0), e, pc, fp, kc,
    (%Equal.sym(U32, U32.add(at, 0), at, Bl.u32.add.zero(at)) : {U32.add(pc, _) == kc : U32}; Bl.u32.sub.cancel(pc, kc)), hk)
  %num.k(n, d) : S.Ins(m, pc, fp, 68, e, _, xl, xh, at_f, 0)
  %u32.or.zero(e) : S.Ins(m, pc, fp, 68, _, Re.Number(n, Cd.Word32.k{d}), xl, xh, at_f, 0)
  De.instr(m, pc, fp, Ma.Op.call_one{}, mx, my, e, Cd.Word32.k{d}, Nil{}, n, O.Mode.local{}, O.Mode.const{}, xl, xh, at_f, 0, {==}, {==}, he, hc, hx,
    (%fn.number.eq(n, Nt.Fn.rt{f_u}, at_f, hpl) : O.Arg(O.Mode.const{}, U32.add(at, 0), e, pc, fp, m, _, 0);
     %num.k(n, 0) : O.Arg(O.Mode.const{}, U32.add(at, 0), e, pc, fp, m, Re.Number(n, Cd.Word32.fn{Nt.Fn.rt{f_u}}), _); hy))

def turn.call.one.cps(-R: Type, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +args_pre: List<&2, Nt.Wd>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +f_u: Nat, +at_f: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool},
  +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hpre: Li.Le(1n+List.length(&2, Nt.Wd, args_pre), top),
  +he: {N.fits(20n, U32.to_nat(U32.or(U32.from_nat(List.length(&2, Nt.Wd, args_pre)), 0))) == True{} : Bool},
  +hpl: Re.Place.at(n, Nt.Fn.rt{f_u}, at_f),
  +eg: {List.get(&2, Nt.Wd, vs, i) == Some{w} : Maybe<&2, Nt.Wd>},
  r5: Ov.Reads(m, 0, 5, 0),
  hpre_w: St.Words(args_pre, n, m, 0, Fr.Fp(1n, top, False{})),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s, vs, Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.call_one{}, Cd.Local(i), Lk.Runtime.ref(f_u), U32.from_nat(List.length(&2, Nt.Wd, args_pre)), Cd.Word32.k{d}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, xs, qs),
  go: @+k: Nat -> @+m4: Mm.Buffers -> L.Le(k, 2n) -> @+s3: Bl.Same3(m, m4) -> @+sm: SameMem(m, m4) -> Ov.Reads(m4, 0, 5, 0) ->
    @+hinv4: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s, Nt.Wds.snoc(args_pre, w), [Fr.Saved{pc, bank, vs}], False{}, m4) ->
    Aw.At(Md.Steps(k, c, most), m4, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +two = U32.mul(2, U32.from_nat(top))
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +fp1 = Fr.Fp(1n, top, False{})
  +alt1 = Fr.Alt(1n, top, False{})
  +e_nat = List.length(&2, Nt.Wd, args_pre)
  with.wake5(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most, hcalm, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws, m, m2, lw, hgs, hvs, {==}, hcalm2, hinv)
      +hroom2 = inv.room(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      +hloc2 = inv.loc(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      +hpre_end : Li.Le(Nat.add(e_nat, fp1), Fr.Frame.end(top)) =
        Li.le([e_nat, top, fp1, Nat.mul(2n, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
          [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
          Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}},
          (hpre, (Fr.fp.end(1n, top, False{}), (Fr.mul.le.l(2n, 16n, Nat.double(top), {==}), Unit{}))), {==})
      +hpre_fit = N.fits.le(31n, Nat.add(e_nat, fp1), Fr.Frame.end(top), hpre_end, Fr.room.fits.end(m2, top, hroom2))
      +h6_fp1 = Li.le([fp1], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(1n, top, False{}), Unit{}), {==})
      +hpre2 = St.words.low.ctl(args_pre, ws, n, m, m2, fp1, lw, h6_fp1, hpre_fit, hpre_w)
      with.local.arg(R, n, m2, w, i, U32.from_nat(e_nat), pc, U32.from_nat(fp), Bl.local.arg(vs, i, n, m2, fp, w, U32.from_nat(e_nat), pc, hloc2, eg),
        +xl => +xh => +hrw => hx =>
          +hins = call.one.ins(i, f_u, U32.from_nat(e_nat), d, rest, n, m2, pc, kc, U32.from_nat(fp), xl, xh, at_f, he, hpl, hx,
            Bl.block.same3(Con{Cd.Instr{Ma.Op.call_one{}, Cd.Local(i), Lk.Runtime.ref(f_u), U32.from_nat(e_nat), Cd.Word32.k{d}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
          +h32_end : Li.Le(33n, Fr.Frame.end(top)) = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{33n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
          with.room.can(R, m2, 32n, pc, U32.from_nat(fp), Fr.room.can(m2, top, 32n, pc, U32.from_nat(fp), hroom2, h32_end),
            +m3 => +hp_save =>
              with.inv.push(R, n, top, two, s, vs, Nil{}, bank, pc, m3,
                Wr.inv.call.push(n, top, two, s, vs, Nil{}, bank, pc, m2, m3, hp_save, {==}, hgs, hvs, hinv2),
                hcalm3 => +hroom3 => his3 => hcalls3 =>
                  +hpre3 = Rf.words.put.below(args_pre, m2, 0, 32n, pc, U32.from_nat(fp), m3, n, fp1, hp_save, {==}, hpre_fit,
                    Li.le([fp1], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{33n}, Li.E.v{0n}, (Fr.fp.ge64(1n, top, False{}), Unit{}), {==}), hpre2)
                  +hinv3 : Sp.Inv(n, top, two, s, args_pre, [Fr.Saved{pc, bank, vs}], False{}, m3) = (hcalm3, (hroom3, (his3, (hpre3, hcalls3))))
                  +r5_3 = r5.put.ctl(m2, 32n, pc, U32.from_nat(fp), m3, hp_save, {==}, {==}, r5_2)
                  +k_arg = Nat.add(e_nat, fp1)
                  +hlt_arg : Li.Le(1n+k_arg, Fr.Frame.end(top)) = (%K.add.comm(fp1, e_nat) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(1n, top, False{}, e_nat, {==}, hpre))
                  with.room.can(R, m3, k_arg, xl, xh, Fr.room.can(m3, top, k_arg, xl, xh, hroom3, hlt_arg),
                    +m4 => +hp_arg =>
                      +hinv4 = Sp.inv.put.snoc(n, top, two, s, args_pre, [Fr.Saved{pc, bank, vs}], False{}, w, xl, xh, m3, m4, hgs, hpre, {==}, hp_arg, hrw, hinv3)
                      +r5_4 = r5.put.ctl(m3, k_arg, xl, xh, m4, hp_arg, Fr.room.fits(m3, top, k_arg, hroom3, hlt_arg),
                        Li.le([e_nat, fp1], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(1n, top, False{}), Unit{}), {==}), r5_3)
                      +efp1 = call1.fp.eq(top, htop)
                      +ealt1 : {U32.add(U32.add(64, U32.mul(1, two)), O.Right(two, 1n)) == U32.from_nat(alt1) : U32} =
                        (%Equal.sym(U32, U32.add(64, U32.mul(1, two)), U32.from_nat(fp1), efp1) : {U32.add(_, O.Right(two, 1n)) == U32.from_nat(alt1) : U32}; call1.alt.eq(top, htop))
                      +hp_arg_pl : {T.Puts(m3, 0, S.Place(U32.add(64, U32.mul(1, two)), U32.from_nat(e_nat)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>} =
                        (%Equal.sym(U32, U32.add(64, U32.mul(1, two)), U32.from_nat(fp1), efp1) : {T.Puts(m3, 0, S.Place(_, U32.from_nat(e_nat)), xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>};
                         %Equal.sym(U32, S.Place(U32.from_nat(fp1), U32.from_nat(e_nat)), St.At(k_arg), Sp.place.comm(fp1, e_nat)) : {T.Puts(m3, 0, _, xl, xh) == Some{m4} : Maybe<&2, Mm.Buffers>}; hp_arg)
                      hturn = D.one(68, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, U32.from_nat(e_nat), d, xl, xh, at_f, 0, m2,
                        False{}, U32.add(at_f, 1), U32.add(64, U32.mul(1, two)), U32.add(U32.add(64, U32.mul(1, two)), O.Right(two, 1n)), 1, acc,
                        U32.from_nat(e_nat), xl, xh, U32.add(64, U32.mul(1, two)), m3, m4, hins,
                        Ch.call_one(two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, U32.from_nat(e_nat), d, xl, xh, at_f, 0, m2, m3, hp_save), ({==}, {==}), hp_arg_pl)
                      +hat4 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
                        U32.add(at_f, 1), U32.add(64, U32.mul(1, two)), U32.add(U32.add(64, U32.mul(1, two)), O.Right(two, 1n)), 1, acc, m4, b, ts, gs, xs, qs, most, hup, hturn)
                      +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3),
                        Bl.same3.put(m3, 0, St.At(k_arg), xl, xh, m4, hp_arg, {==}),
                        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3),
                          Bl.same3.put(m2, 0, St.At(32n), pc, U32.from_nat(fp), m3, hp_save, {==}), s3_1))
                      +sm_all = same_mem.trans(m, m3, m4,
                        same_mem.trans(m, m2, m3, same_mem.low(ws, m, m2, lw), same_mem.put(m2, St.At(32n), pc, U32.from_nat(fp), m3, hp_save)),
                        same_mem.put(m3, St.At(k_arg), xl, xh, m4, hp_arg))
                      go(1n+k1)(m4)(hk1)(s3_all)(sm_all)(r5_4)(hinv4)(
                        %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
                          Aw.At(_, m4, U32.add(at_f, 1), U32.from_nat(fp1), U32.from_nat(alt1), 1, two, acc, gs, xs, qs);
                        %efp1 : Aw.At(Md.Step(Md.Steps(k1, c, most), most), m4, U32.add(at_f, 1), _, U32.from_nat(alt1), 1, two, acc, gs, xs, qs);
                        %ealt1 : Aw.At(Md.Step(Md.Steps(k1, c, most), most), m4, U32.add(at_f, 1), U32.add(64, U32.mul(1, two)), _, 1, two, acc, gs, xs, qs); hat4))))))

def call.arg.ins(+i: Nat, +d: U32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +xl: U32, +xh: U32,
  hx: O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, fp, m, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, Cd.Local(i), Cd.Ref.any{}, 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 53, 0, d, xl, xh, De.Pack(Ma.Op.number(Ma.Op.call_arg{}), 0, 1, 0), U32.from_nat(i)):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.call_arg{}), 0, 1, 0)
  +hc2 = code4.nums(n, w0, U32.from_nat(i), 0, d, m, pc, hc)
  +hy = Bl.any.arg(w0, U32.from_nat(i), 0, d, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %num.k(n, d) : S.Ins(m, pc, fp, 53, 0, _, xl, xh, w0, U32.from_nat(i))
  De.instr(m, pc, fp, Ma.Op.call_arg{}, Cd.Ref.mode(Cd.Local(i), at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.k{d}, Nil{}, n,
    O.Mode.local{}, O.Mode.const{}, xl, xh, w0, U32.from_nat(i), {==}, {==}, {==}, hc, hx, hy)

def turn.call.arg0.cps(-R: Type, +n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool},
  +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +eg: {List.get(&2, Nt.Wd, vs, i) == Some{w} : Maybe<&2, Nt.Wd>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s, vs, Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.call_arg{}, Cd.Local(i), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, xs, qs),
  go: @+k: Nat -> @+m3: Mm.Buffers -> L.Le(k, 2n) -> @+s3: Bl.Same3(m, m3) -> @+sm: SameMem(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    St.Words([w], n, m3, 0, Fr.Fp(1n, top, False{})) ->
    @+hinv3: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s, vs, Nil{}, bank, m3) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +two = U32.mul(2, U32.from_nat(top))
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +fp1 = Fr.Fp(1n, top, False{})
  with.wake5(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most, hcalm, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws, m, m2, lw, hgs, hvs, {==}, hcalm2, hinv)
      +hroom2 = inv.room(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      +hloc2 = inv.loc(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      with.local.arg(R, n, m2, w, i, 0, pc, U32.from_nat(fp), Bl.local.arg(vs, i, n, m2, fp, w, 0, pc, hloc2, eg),
        +xl => +xh => +hrw => hx =>
          +w0 = De.Pack(Ma.Op.number(Ma.Op.call_arg{}), 0, 1, 0)
          +hins = call.arg.ins(i, 0, rest, n, m2, pc, kc, U32.from_nat(fp), xl, xh, hx,
            Bl.block.same3(Con{Cd.Instr{Ma.Op.call_arg{}, Cd.Local(i), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
          +h1_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (htop5, Unit{}), {==})
          +hlt_end = Fr.local.lt.end(1n, top, False{}, 0n, {==}, h1_top)
          with.room.can(R, m2, Nat.add(fp1, 0n), xl, xh, Fr.room.can(m2, top, Nat.add(fp1, 0n), xl, xh, hroom2, hlt_end),
            +m3 => +hp =>
              +hinv3 = Wr.inv.put.next(n, top, two, s, vs, Nil{}, bank, m2, m3, 0n, xl, xh, hp, {==}, hgs, hvs, h1_top, hinv2)
              +hfit_k = Fr.room.fits(m2, top, Nat.add(fp1, 0n), hroom2, hlt_end)
              +r5_3 = r5.put.ctl(m2, Nat.add(fp1, 0n), xl, xh, m3, hp, hfit_k,
                Li.le([fp1], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, (Fr.fp.ge64(1n, top, False{}), Unit{}), {==}), r5_2)
              +harg_w : St.Words([w], n, m3, 0, fp1) =
                ((xl, (xh, (hrw, (%K.add.zero(fp1) : W.Holds(m3, 0, St.At(_), xl, xh); W.puts.there(m2, 0, St.At(Nat.add(fp1, 0n)), xl, xh, m3, St.at.ne.next(Nat.add(fp1, 0n), hfit_k), hp))))), Unit{})
              +efp1 = call1.fp.eq(top, htop)
              +hp_pl : {T.Puts(m2, 0, S.Place(U32.add(64, U32.mul(1, two)), 0), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
                (%Equal.sym(U32, U32.add(64, U32.mul(1, two)), U32.from_nat(fp1), efp1) : {T.Puts(m2, 0, S.Place(_, 0), xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>};
                 %Equal.sym(U32, S.Place(U32.from_nat(fp1), 0), St.At(Nat.add(fp1, 0n)), Equal.sym(U32, St.At(Nat.add(fp1, 0n)), S.Place(U32.from_nat(fp1), 0), St.at.place(fp1, 0n))) :
                  {T.Puts(m2, 0, _, xl, xh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
              hturn = D.one(53, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, 0, xl, xh, w0, U32.from_nat(i), m2,
                False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, xl, xh, U32.add(64, U32.mul(1, two)), m2, m3,
                hins, Ch.call_arg(two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, 0, xl, xh, w0, U32.from_nat(i), m2), ({==}, {==}), hp_pl)
              +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
                U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m3, b, ts, gs, xs, qs, most, hup, hturn)
              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3),
                Bl.same3.put(m2, 0, St.At(Nat.add(fp1, 0n)), xl, xh, m3, hp, {==}), s3_1)
              +sm_all = same_mem.trans(m, m2, m3, same_mem.low(ws, m, m2, lw), same_mem.put(m2, St.At(Nat.add(fp1, 0n)), xl, xh, m3, hp))
              go(1n+k1)(m3)(hk1)(s3_all)(sm_all)(r5_3)(harg_w)(hinv3)(
                %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
                  Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs); hat3))))

# Instr 5: Give(at, loc 0, Const(7, 0), 4n) -> scratch local 4 = (8 * Byte.words(len), rh)
# ----------------------------------------------------------------------------------------

def at7.ins(+rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +xl: U32, +xh: U32,
  hx: O.Arg(O.Mode.local{}, 0, 0, pc, fp, m, xl, xh),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 30, 0, 4, xl, xh, 7, 0):
  (hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Local(0n), at)
  +my = Cd.Ref.mode(Cd.Const(7, 0), U32.add(at, 0))
  +hy = Bl.const.arg(Cd.Word32.k{7}, Cd.Word32.k{0}, Nil{}, n, m, U32.add(at, 0), 0, pc, fp, kc,
    (%Equal.sym(U32, U32.add(at, 0), at, Bl.u32.add.zero(at)) : {U32.add(pc, _) == kc : U32}; Bl.u32.sub.cancel(pc, kc)), hk)
  %num.k(n, 4) : S.Ins(m, pc, fp, 30, 0, _, xl, xh, 7, 0)
  De.instr(m, pc, fp, Ma.Op.at{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, n, O.Mode.local{}, O.Mode.const{}, xl, xh, 7, 0, {==}, {==}, {==}, hc, hx,
    (%num.k(n, 7) : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, _, 0);
     %num.k(n, 0) : O.Arg(O.Mode.const{}, U32.add(at, 0), 0, pc, fp, m, Re.Number(n, Cd.Word32.k{7}), _); hy))

def turn.give.at7.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +a: Nat, +len: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, [Nt.Wd.num{len}, Nt.Wd.adr{a}], Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m3: Mm.Buffers -> @+rh: U32 -> L.Le(k, 2n) -> @+s3: Bl.Same3(m, m3) -> @+sm: SameMem(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    @+hinv3: Sp.Inv(n, top, two, s, [Nt.Wd.num{len}, Nt.Wd.adr{a}], Nil{}, bank, m3) ->
    W.Holds(m3, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 4n)), U32.from_nat(Q.times2(3n, Nt.Byte.words(len))), rh) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +vs : List<&2, Nt.Wd> = [Nt.Wd.num{len}, Nt.Wd.adr{a}]
  with.wake5(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most, hcalm, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +h2_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
      +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws, m, m2, lw, hgs, h2_top, {==}, hcalm2, hinv)
      +hroom2 = inv.room(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      +hloc2 = inv.loc(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      with.local.arg(R, n, m2, Nt.Wd.num{len}, 0n, 0, pc, U32.from_nat(fp), Bl.local.arg(vs, 0n, n, m2, fp, Nt.Wd.num{len}, 0, pc, hloc2, {==}),
        +xl => +xh => +hre_x => hx =>
          +exl = re.is.lo(n, Nt.Wd.num{len}, xl, xh, hre_x)
          +exh = re.is.hi(n, Nt.Wd.num{len}, xl, xh, hre_x)
          +exl1 : {xl == U32.from_nat(len) : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.from_nat(len)}), U32.from_nat(len), exl, num.k(n, U32.from_nat(len)))
          +exh1 : {xh == 0 : U32} = Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{0}), 0, exh, num.k(n, 0))
          +hx1 : O.Arg(O.Mode.local{}, 0, 0, pc, U32.from_nat(fp), m2, U32.from_nat(len), 0) =
            (%exl1 : O.Arg(O.Mode.local{}, 0, 0, pc, U32.from_nat(fp), m2, _, 0); %exh1 : O.Arg(O.Mode.local{}, 0, 0, pc, U32.from_nat(fp), m2, xl, _); hx)
          +hins = at7.ins(rest, n, m2, pc, kc, U32.from_nat(fp), U32.from_nat(len), 0, hx1,
            Bl.block.same3(Con{Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
          +rl_raw = U32.and(U32.add(U32.from_nat(len), 7), 4294967288)
          +rh = U32.add(0, Me.Bit(U32.is_lt(U32.add(U32.from_nat(len), 7), U32.from_nat(len))))
          +hlt_end = Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5)
          with.room.can(R, m2, Nat.add(fp, 4n), rl_raw, rh, Fr.room.can(m2, top, Nat.add(fp, 4n), rl_raw, rh, hroom2, hlt_end),
            +m3 => +hp =>
              +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), 4), rl_raw, rh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
                (%Equal.sym(U32, S.Place(U32.from_nat(fp), 4), St.At(Nat.add(fp, 4n)), Equal.sym(U32, St.At(Nat.add(fp, 4n)), S.Place(U32.from_nat(fp), 4), St.at.place(fp, 4n))) :
                  {T.Puts(m2, 0, _, rl_raw, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
              hturn = D.one(30, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, 4, U32.from_nat(len), 0, 7, 0, m2,
                False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, 4, rl_raw, rh, U32.from_nat(fp), m2, m3,
                hins, Rs.at(U32.from_nat(len), 0, 7, 0, m2)(two)(pc)(U32.from_nat(fp))(U32.from_nat(alt))(0)(acc)(0)(4), ({==}, {==}), hp_pl)
              +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
                U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m3, b, ts, gs, xs, qs, most, hup, hturn)
              +hscr = inv.put.scratch(n, top, two, s, vs, bank, 4n, rl_raw, rh, m2, m3, hgs, {==}, htop5, hp, hinv2)
              +hinv3 = K.p2.fst(Sp.Inv(n, top, two, s, vs, Nil{}, bank, m3), W.Holds(m3, 0, St.At(Nat.add(fp, 4n)), rl_raw, rh), hscr)
              +hholds3 = K.p2.snd(Sp.Inv(n, top, two, s, vs, Nil{}, bank, m3), W.Holds(m3, 0, St.At(Nat.add(fp, 4n)), rl_raw, rh), hscr)
              +r5_3 = r5.put.ctl(m2, Nat.add(fp, 4n), rl_raw, rh, m3, hp, Fr.room.fits(m2, top, Nat.add(fp, 4n), hroom2, hlt_end),
                Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==}), r5_2)
              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3),
                Bl.same3.put(m2, 0, St.At(Nat.add(fp, 4n)), rl_raw, rh, m3, hp, {==}), s3_1)
              +sm_all = same_mem.trans(m, m2, m3, same_mem.low(ws, m, m2, lw), same_mem.put(m2, St.At(Nat.add(fp, 4n)), rl_raw, rh, m3, hp))
              go(1n+k1)(m3)(rh)(hk1)(s3_all)(sm_all)(r5_3)(hinv3)(
                %at7.eq(len) : W.Holds(m3, 0, St.At(Nat.add(fp, 4n)), _, rh); hholds3
              )(
                %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
                  Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs); hat3))))

# Instr 6: Host.put(1, loc 1, loc 4) -> copies x into buffer 1 at a = 2 + a0
# --------------------------------------------------------------------------

def host.locs.ins(+st: U32, +i: Nat, +j: Nat, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hx: O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, fp, m, xl, xh),
  hy: O.Arg(O.Mode.local{}, U32.from_nat(j), 0, pc, fp, m, yl, yh),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Local(i), Cd.Local(j), 0, Cd.Word32.k{st}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 70, 0, st, xl, xh, yl, yh):
  (hc, _) = hb
  +at = U32.sub(kc, pc)
  %num.k(n, st) : S.Ins(m, pc, fp, 70, 0, _, xl, xh, yl, yh)
  De.instr(m, pc, fp, Ma.Op.host{}, Cd.Ref.mode(Cd.Local(i), at), Cd.Ref.mode(Cd.Local(j), U32.add(at, 0)), 0, Cd.Word32.k{st}, Nil{}, n,
    O.Mode.local{}, O.Mode.local{}, xl, xh, yl, yh, {==}, {==}, {==}, hc, hx, hy)

def fits.halved(k: Nat, +a: Nat, h: {N.fits(k, a) == True{} : Bool}) -> {Q.halved(k, a) == 0n : Nat}:
  match k h:
    case 0n h0:
      Equal.sym(Nat, 0n, a, K.eq.nat(0n, a, h0))
    case 1n++p h0:
      fits.halved(p, Q.half(a), Q.fits.half(a, p, h0))

def adr.hi.zero(+a: Nat, +hf8: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}) ->
  {U32.shrn(U32.from_nat(a), 29n) == 0 : U32}:
  +h1 = Q.fits.unbit(False{}, Nat.double(Nat.double(a)), 31n, hf8)
  +h2 = Q.fits.unbit(False{}, Nat.double(a), 30n, h1)
  +f29 = Q.fits.unbit(False{}, a, 29n, h2)
  +h0 : {Q.halved(29n, a) == 0n : Nat} = fits.halved(29n, a, f29)
  +f32 = Nu.small(29n, a, {==}, f29)
  Equal.trans(U32, U32.shrn(U32.from_nat(a), 29n), O.Right(Gr.U(a), 29n), 0,
    (%Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.shrn(_, 29n) == O.Right(Gr.U(a), 29n) : U32}; u32.shrn.eq(29n, Gr.U(a))),
    Equal.trans(U32, O.Right(Gr.U(a), 29n), Gr.U(Q.halved(29n, a)), 0, Nu.right(29n, a, f32),
      Equal.cong(Nat, U32, z => Gr.U(z), Q.halved(29n, a), 0n, h0)))

def lows.at.other.step(+m: Mm.Buffers, +m1: Mm.Buffers, +i: U32, +x: U32, +c: U32,
  +hne: {U32.is_eq(c, 0) == False{} : Bool},
  mb: Maybe<&2, Mm.Buffer>,
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, mb, d => Bool.pick(Maybe<&2, Mm.Buffers>, Me.Has(d, i), Some{W.Written(m, 0, i, x, d)}, None{})) == Some{m1} : Maybe<&2, Mm.Buffers>}) ->
  {Mm.Buffers.at(m1, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match mb w:
    case None{} w0:
      K.none.some(Mm.Buffers, {Mm.Buffers.at(m1, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}, m1, w0)
    case Some{+d} w0:
      +em1 = K.p2.snd({Me.Has(d, i) == True{} : Bool}, {W.Written(m, 0, i, x, d) == m1 : Mm.Buffers}, W.made(Me.Has(d, i), W.Written(m, 0, i, x, d), m1, w0))
      %em1 : {Mm.Buffers.at(_, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}
      W.with.other(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, hne)

def lows.at.other(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +c: U32,
  +hne: {U32.is_eq(c, 0) == False{} : Bool}, l: Lo.Lows(vs, m, m2)) ->
  {Mm.Buffers.at(m2, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  match vs l:
    case Nil{} e:
      %e : {Mm.Buffers.at(_, c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, c), Mm.Buffers.at(m1, c), Mm.Buffers.at(m, c),
        lows.at.other(rest, m1, m2, c, hne, more),
        lows.at.other.step(m, m1, i, x, c, hne, Mm.Buffers.at(m, 0), w))

def read.same.buf(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +j: U32,
  eq: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>}) ->
  {Me.Read(m2, b, j) == Me.Read(m, b, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.bind(&2, Mm.Buffer, U32, mb, c => Me.Read.of(c, j)),
    Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), eq)

def words.same.buf(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat,
  +eq: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>},
  h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, Tuple{r0, r1}}}}, more}:
      ((lo, (hi, (hr,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, St.At(i)), Me.Read(m, b, St.At(i)), Some{lo}, read.same.buf(m, m2, b, St.At(i), eq), r0),
         Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(St.At(i), 1)), Me.Read(m, b, U32.add(St.At(i), 1)), Some{hi}, read.same.buf(m, m2, b, U32.add(St.At(i), 1), eq), r1))))),
       words.same.buf(rest, n, m, m2, b, 1n+i, eq, more))

def holds.same.buf(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32,
  +eq: {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Maybe<&2, Mm.Buffer>},
  h: W.Holds(m, b, j, lo, hi)) -> W.Holds(m2, b, j, lo, hi):
  (r0, r1) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, read.same.buf(m, m2, b, j, eq), r0),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(j, 1)), Me.Read(m, b, U32.add(j, 1)), Some{hi}, read.same.buf(m, m2, b, U32.add(j, 1), eq), r1))

def counts.same.bufs(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +eq0: {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(m, 0) : Maybe<&2, Mm.Buffer>},
  +eqsz: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>},
  h: St.Counts(m, b, i, pg)) -> St.Counts(m2, b, i, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, eqsz, sz),
    (holds.same.buf(m, m2, 0, St.At(i), U32.from_nat(pg), 0, eq0, hp),
     holds.same.buf(m, m2, 0, St.At(1n+i), U32.from_nat(q), 0, eq0, hq))))))

def buf.size.with_word(b: Mm.Buffer, +j: U32, +w: Word(32n)) ->
  {Mm.Buffer.size(Mm.Buffer.with_word(b, j, w)) == Mm.Buffer.size(b) : U32}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def size.spirv.write(x: Re.Bs(), +at: U32, +b: Mm.Buffer) ->
  {Mm.Buffer.size(Sv.Spirv.write(x, at, b)) == Mm.Buffer.size(b) : U32}:
  match x:
    case Nil{}:
      {==}
    case Con{b0, Nil{}}:
      buf.size.with_word(b, at, Sd.Word.pad(8n, 24n, b0))
    case Con{b0, Con{b1, Nil{}}}:
      buf.size.with_word(b, at, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b0, b1)))
    case Con{b0, Con{b1, Con{b2, Nil{}}}}:
      buf.size.with_word(b, at, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b0, Sd.Word.cat(8n, 8n, b1, b2))))
    case Con{b0, Con{b1, Con{b2, Con{b3, Nil{}}}}}:
      buf.size.with_word(b, at, Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3))))
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Nil{}}}}}}:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))
      +hi = Sd.Word.pad(8n, 24n, b4)
      Equal.trans(U32, Mm.Buffer.size(Mm.Buffer.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi)),
        Mm.Buffer.size(Mm.Buffer.with_word(b, at, lo)), Mm.Buffer.size(b),
        buf.size.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi), buf.size.with_word(b, at, lo))
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Nil{}}}}}}}:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))
      +hi = Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, b4, b5))
      Equal.trans(U32, Mm.Buffer.size(Mm.Buffer.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi)),
        Mm.Buffer.size(Mm.Buffer.with_word(b, at, lo)), Mm.Buffer.size(b),
        buf.size.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi), buf.size.with_word(b, at, lo))
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Nil{}}}}}}}}:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))
      +hi = Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, b4, Sd.Word.cat(8n, 8n, b5, b6)))
      Equal.trans(U32, Mm.Buffer.size(Mm.Buffer.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi)),
        Mm.Buffer.size(Mm.Buffer.with_word(b, at, lo)), Mm.Buffer.size(b),
        buf.size.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi), buf.size.with_word(b, at, lo))
    case Con{b0, Con{b1, Con{b2, Con{b3, Con{b4, Con{b5, Con{b6, Con{b7, rest}}}}}}}}:
      +lo = Sd.Word.cat(8n, 24n, b0, Sd.Word.cat(8n, 16n, b1, Sd.Word.cat(8n, 8n, b2, b3)))
      +hi = Sd.Word.cat(8n, 24n, b4, Sd.Word.cat(8n, 16n, b5, Sd.Word.cat(8n, 8n, b6, b7)))
      +b1 = Mm.Buffer.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi)
      Equal.trans(U32, Mm.Buffer.size(Sv.Spirv.write(rest, U32.inc(U32.inc(at)), b1)), Mm.Buffer.size(b1), Mm.Buffer.size(b),
        size.spirv.write(rest, U32.inc(U32.inc(at)), b1),
        Equal.trans(U32, Mm.Buffer.size(b1), Mm.Buffer.size(Mm.Buffer.with_word(b, at, lo)), Mm.Buffer.size(b),
          buf.size.with_word(Mm.Buffer.with_word(b, at, lo), U32.inc(at), hi), buf.size.with_word(b, at, lo)))

def mem.get.put.gt1(xs: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +a0: Nat) ->
  {Nt.Mem.get(Nt.Mem.put(xs, ws, 2n+a0), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match xs:
    case Nil{}:
      {==}
    case Con{+w, rest}:
      Equal.trans(Nt.Wd,
        Nt.Mem.get(Nt.Mem.put(rest, Nt.Wds.set(ws, 2n+a0, w), 1n+(2n+a0)), Nt.Flat.at()),
        Nt.Mem.get(Nt.Wds.set(ws, 2n+a0, w), Nt.Flat.at()),
        Nt.Mem.get(ws, Nt.Flat.at()),
        mem.get.put.gt1(rest, Nt.Wds.set(ws, 2n+a0, w), 1n+a0),
        Wr.mem.get.set.gt1(ws, a0, w))

def kept.same.buf(+m6: Mm.Buffers, +m_wr: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32,
  +hbuf0_eq: {Mm.Buffers.at(m_wr, 0) == Mm.Buffers.at(m6, 0) : Maybe<&2, Mm.Buffer>},
  h: Ov.Kept(m6, pc, fp, alt, sp, acc)) -> Ov.Kept(m_wr, pc, fp, alt, sp, acc):
  (k6, (k7, (k8, (k9, k10)))) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 6), Me.Read(m6, 0, 6), Some{pc}, read.same.buf(m6, m_wr, 0, 6, hbuf0_eq), k6),
   (Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 7), Me.Read(m6, 0, 7), Some{fp}, read.same.buf(m6, m_wr, 0, 7, hbuf0_eq), k7),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 8), Me.Read(m6, 0, 8), Some{alt}, read.same.buf(m6, m_wr, 0, 8, hbuf0_eq), k8),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 9), Me.Read(m6, 0, 9), Some{sp}, read.same.buf(m6, m_wr, 0, 9, hbuf0_eq), k9),
      Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 10), Me.Read(m6, 0, 10), Some{acc}, read.same.buf(m6, m_wr, 0, 10, hbuf0_eq), k10)))))

def turn.host.copy(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +a0: Nat, +x: Re.Bs(), +rh: U32, +bank: Bool, +rest_i: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hhb: {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg) == True{} : Bool},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m),
  h4: W.Holds(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 4n)), U32.from_nat(Q.times2(3n, Nt.Byte.words(List.length(&2, Word(8n), x)))), rh),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}, rest_i}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, Con{x, rest}, qs)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 3n), K.P2(Bl.Same3(m, m_fin), K.P2(SameMem(m, m_fin), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m_fin),
        Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs))))))>>:
  (hcalm, (+hroom, ((hgs_w, (hmem, ((+q, (+hle_pq, (+hq_lt, (+hsz1, (hcp, hcq))))), harr))), (hloc, _)))) = hinv
  +len = List.length(&2, Word(8n), x)
  +a : Nat = 2n+a0
  +vs : List<&2, Nt.Wd> = [Nt.Wd.num{len}, Nt.Wd.adr{a}]
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +n8 = U32.from_nat(Q.times2(3n, Nt.Byte.words(len)))
  +h2_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +hf8 = Rf.fits8.fits(a, K.and.l(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(len), a), Nat.mul(pg, Nt.Page.words())), hhb))
  +h6_fp = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  +hfit_vs = N.fits.le(31n, Nat.add(2n, fp), Fr.Frame.end(top),
    Li.le([top, fp, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}}],
      Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}, (htop5, (K.le.trans(Nat.add(fp, top), Nat.add(64n, Nat.mul(1n, Nat.double(top))), Fr.Frame.end(top), Fr.fp.end(0n, top, bank),
        Li.le([Nat.mul(1n, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (Fr.mul.le.l(1n, 16n, Nat.double(top), {==}), Unit{}), {==})), Unit{})), {==}),
    Fr.room.fits.end(m, top, hroom))
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs_r), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs_r)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  hsrv = Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 1, Cd.Low8(a), 0, n8, rh, gs, Con{x, rest}, qs, most,
    hcalm, r5, fp0.nz(m, top, bank, hroom), hat,
    +m1 => +ws0 => l0 =>
      with.lows(S.Ins(m1, pc, U32.from_nat(fp), 70, 0, 1, Cd.Low8(a), 0, n8, rh), ws0, m, m1, l0, +l =>
        +s3_0 = Bl.same3.low(ws0, m, m1, l)
        +hloc1 = St.words.low.ctl(vs, ws0, n, m, m1, fp, l, h6_fp, hfit_vs, hloc)
        with.local.arg(S.Ins(m1, pc, U32.from_nat(fp), 70, 0, 1, Cd.Low8(a), 0, n8, rh), n, m1, Nt.Wd.adr{a}, 1n, 0, pc, U32.from_nat(fp),
          Bl.local.arg(vs, 1n, n, m1, fp, Nt.Wd.adr{a}, 0, pc, hloc1, {==}),
          +xl => +xh => +hre_x => hx =>
            +exl = re.is.lo(n, Nt.Wd.adr{a}, xl, xh, hre_x)
            +exh = re.is.hi(n, Nt.Wd.adr{a}, xl, xh, hre_x)
            +exl1 : {xl == Cd.Low8(a) : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), exl, num.k(n, Cd.Low8(a)))
            +exh1 : {xh == 0 : U32} = Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(a), 29n)}), 0, exh,
              Equal.trans(U32, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(a), 29n)}), U32.shrn(U32.from_nat(a), 29n), 0, num.k(n, U32.shrn(U32.from_nat(a), 29n)), adr.hi.zero(a, hf8)))
            +hx1 : O.Arg(O.Mode.local{}, 1, 0, pc, U32.from_nat(fp), m1, Cd.Low8(a), 0) =
              (%exl1 : O.Arg(O.Mode.local{}, 1, 0, pc, U32.from_nat(fp), m1, _, 0); %exh1 : O.Arg(O.Mode.local{}, 1, 0, pc, U32.from_nat(fp), m1, xl, _); hx)
            +hfit4 = Fr.room.fits(m, top, Nat.add(fp, 4n), hroom, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
            +hge6_4 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
            +h4_1 = St.holds.low(ws0, m, m1, 0, St.At(Nat.add(fp, 4n)), n8, rh, l, St.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), St.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), h4)
            +hy1 = holds.local.arg(4n, fp, 0, pc, m1, n8, rh, h4_1)
            host.locs.ins(1, 1n, 4n, rest_i, n, m1, pc, kc, U32.from_nat(fp), Cd.Low8(a), 0, n8, rh, hx1, hy1, Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}, rest_i}, n, m, m1, pc, kc, s3_0, hbl)))))
  with.host.serve(
    Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m_fin =>
      K.P2(L.Le(k0, 3n), K.P2(Bl.Same3(m, m_fin), K.P2(SameMem(m, m_fin), K.P2(Ov.Reads(m_fin, 0, 5, 0),
        K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m_fin),
          Aw.At(Md.Steps(k0, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs))))))>>,
    c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 1, Cd.Low8(a), n8, gs, Con{x, rest}, qs, most, hsrv,
    +k => +m5 => +ws1 => +ts => hk => ec => +l1 => +g5 => one5 => r5_5 => r4_5 => hkept =>
      +len_u = U32.from_nat(len)
      +m6 = Sv.Spirv.with_control(m5, 4, len_u)
      +w4 = Lo.wrote(m5, 4, len_u, g5, {==})
      +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, len_u, m6, 0, w4))
      +one6 = Ov.stays(m5, 4, len_u, m6, 1, 0, w4, {==}, one5)
      +r5_6 = Ov.stays(m5, 4, len_u, m6, 5, 0, w4, {==}, r5_5)
      +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, len_u, m6, 3, 4, w4, {==}), r4_5)
      +hkept6 = Hs.kept.stay4(m5, len_u, m6, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, w4, hkept)
      +l06 = Lo.join(ws1, [Lo.Low{4, len_u}], m, m5, m6, l1, (m6, ({==}, (w4, {==}))))
      +ws06 = List.append(&2, Lo.Low, ws1, [Lo.Low{4, len_u}])
      +s3_06 = Bl.same3.low(ws06, m, m6, l06)
      +hsz1_6 = Equal.trans(Maybe<&2, U32>, W.Size(m6, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws06, m, m6, 1, l06), hsz1)
      with.buf1(
        Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m_fin =>
          K.P2(L.Le(k0, 3n), K.P2(Bl.Same3(m, m_fin), K.P2(SameMem(m, m_fin), K.P2(Ov.Reads(m_fin, 0, 5, 0),
            K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m_fin),
              Aw.At(Md.Steps(k0, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs))))))>>,
        Mm.Buffers.at(m6, 1), U32.mul(U32.from_nat(q), 16384),
        buf1.of.size(Mm.Buffers.at(m6, 1), U32.mul(U32.from_nat(q), 16384), hsz1_6),
        +b1 => +hat1_6 => +hsz_b1 =>
          +hle_q = K.p2.snd({N.fits(32n, Q.times2(3n, a)) == True{} : Bool}, Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, q)), has_bytes.q(a, len, pg, q, hle_pq, hhb))
          +hbw_le_q : Li.Le(Nt.Byte.words(len), Q.times2(13n, q)) =
            Li.le([Nt.Byte.words(len), a, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hle_q, Unit{}), {==})
          +h8bw_le_8q : Li.Le(Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, Q.times2(13n, q))) =
            (%Fr.mul.times2(3n, Nt.Byte.words(len)) : Li.Le(_, Q.times2(3n, Q.times2(13n, q)));
             %Fr.mul.times2(3n, Q.times2(13n, q)) : Li.Le(Nat.mul(Nt.Byte.words(len), 8n), _);
             Fr.mul.le.l(Nt.Byte.words(len), Q.times2(13n, q), 8n, hbw_le_q))
          +f32_8bw = N.fits.le(32n, Q.times2(3n, Nt.Byte.words(len)), Nat.add(7n, Q.times2(3n, Q.times2(13n, q))),
            Li.le([Q.times2(3n, Nt.Byte.words(len)), Q.times2(3n, Q.times2(13n, q))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
              Li.E.v{0n}, Li.E.a{Li.E.k{7n}, Li.E.v{1n}}, (h8bw_le_8q, Unit{}), {==}), q.times8.fits(q, hq_lt))
          +f32_len = N.fits.le(32n, len, Q.times2(3n, Nt.Byte.words(len)), len.le.byte_words8(len), f32_8bw)
          +hle_len_n8 : {U32.is_le(len_u, n8) == True{} : Bool} =
            (%Equal.sym(U32, len_u, Gr.U(len), N.u32.from(len)) : {U32.is_le(_, n8) == True{} : Bool};
             %Equal.sym(U32, n8, Gr.U(Q.times2(3n, Nt.Byte.words(len))), N.u32.from(Q.times2(3n, Nt.Byte.words(len)))) : {U32.is_le(Gr.U(len), _) == True{} : Bool};
             Equal.trans(Bool, U32.is_le(Gr.U(len), Gr.U(Q.times2(3n, Nt.Byte.words(len)))), Nat.is_le(len, Q.times2(3n, Nt.Byte.words(len))), True{},
               Equal.cong(Cmp, Bool, cm => Cmp.is_le(cm), U32.cmp(Gr.U(len), Gr.U(Q.times2(3n, Nt.Byte.words(len)))), Nat.cmp(len, Q.times2(3n, Nt.Byte.words(len))),
                 Nu.cmp(len, Q.times2(3n, Nt.Byte.words(len)), f32_len, f32_8bw)), len.le.byte_words8(len)))
          +hnot_short : {U32.is_lt(n8, len_u) == False{} : Bool} = Q.le.not(len_u, n8, hle_len_n8)
          +hhas : {Sv.Spirv.has(b1, Cd.Low8(a), U32.and(U32.add(len_u, 3), 4294967292)) == True{} : Bool} =
            (%Equal.sym(U32, U32.and(U32.add(len_u, 3), 4294967292), Gr.U(Q.times2(2n, Q.halved(2n, Nat.add(len, 3n)))), mask4.eq(len)) :
              {Sv.Spirv.has(b1, Cd.Low8(a), _) == True{} : Bool};
             spirv.has.ok(b1, a, len, pg, q, Q.times2(2n, Q.halved(2n, Nat.add(len, 3n))), hsz_b1, hle_pq, hq_lt, hhb, mask4.le.byte_words8(len)))
          +b_wr = Sv.Spirv.write(x, St.At(a), b1)
          +m_wr = Mm.Buffers.with(m6, 1, b_wr)
          +eput : {Sv.Spirv.put(m5, Cd.Low8(a), n8, x) == Some{m_wr} : Maybe<&2, Mm.Buffers>} =
            (%Equal.sym(Bool, U32.is_lt(n8, len_u), False{}, hnot_short) :
              {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{m6}, Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(m6, 1), +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, Cd.Low8(a), U32.and(U32.add(len_u, 3), 4294967292)), Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, Ln.U32.div4(Cd.Low8(a)), b))}, None{}))) == Some{m_wr} : Maybe<&2, Mm.Buffers>};
             %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m6, 1), Some{b1}, hat1_6) :
              {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, Cd.Low8(a), U32.and(U32.add(len_u, 3), 4294967292)), Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, Ln.U32.div4(Cd.Low8(a)), b))}, None{})) == Some{m_wr} : Maybe<&2, Mm.Buffers>};
             %Equal.sym(Bool, Sv.Spirv.has(b1, Cd.Low8(a), U32.and(U32.add(len_u, 3), 4294967292)), True{}, hhas) :
              {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, Ln.U32.div4(Cd.Low8(a)), b1))}, None{}) == Some{m_wr} : Maybe<&2, Mm.Buffers>};
             Equal.cong(U32, Maybe<&2, Mm.Buffers>, j => Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, j, b1))}, Ln.U32.div4(Cd.Low8(a)), St.At(a), div4.low8(a, hf8)))
          +hfits_len : {Sv.Spirv.input.fits(len) == True{} : Bool} =
            Equal.trans(Bool, Sv.Spirv.input.fits(len), N.fits(32n, len), True{}, Rf.fits.u32.nat(len), f32_len)
          +ec2 : {Md.Steps(k, c, most) == Md.Next(m_wr, Md.Rest{ts, gs, rest, qs}) : Md.Cfg} =
            Equal.trans(Md.Cfg, Md.Steps(k, c, most),
              Md.Input.if(Sv.Spirv.input.fits(len), m5, Cd.Low8(a), n8, x, rest, ts, gs, qs),
              Md.Next(m_wr, Md.Rest{ts, gs, rest, qs}), ec,
              (%Equal.sym(Bool, Sv.Spirv.input.fits(len), True{}, hfits_len) :
                {Md.Input.if(_, m5, Cd.Low8(a), n8, x, rest, ts, gs, qs) == Md.Next(m_wr, Md.Rest{ts, gs, rest, qs}) : Md.Cfg};
               %Equal.sym(Bool, U32.is_lt(n8, len_u), False{}, hnot_short) :
                {Md.Next.if(Sv.Spirv.put(m5, Cd.Low8(a), n8, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), _, Con{x, rest}, rest), qs}) == Md.Next(m_wr, Md.Rest{ts, gs, rest, qs}) : Md.Cfg};
               Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, gs, rest, qs}), Sv.Spirv.put(m5, Cd.Low8(a), n8, x), Some{m_wr}, eput)))
          +hbuf0_eq : {Mm.Buffers.at(m_wr, 0) == Mm.Buffers.at(m6, 0) : Maybe<&2, Mm.Buffer>} = W.with.other(m6, 1, b_wr, 0, {==})
          +hbuf2_eq : {Mm.Buffers.at(m_wr, 2) == Mm.Buffers.at(m6, 2) : Maybe<&2, Mm.Buffer>} = W.with.other(m6, 1, b_wr, 2, {==})
          +hbuf3_eq : Bl.Same3(m6, m_wr) = W.with.other(m6, 1, b_wr, 3, {==})
          +hsz0_wr : {W.Size(m_wr, 0) == W.Size(m6, 0) : Maybe<&2, U32>} =
            Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m_wr, 0), Mm.Buffers.at(m6, 0), hbuf0_eq)
          +hsz2_wr : {W.Size(m_wr, 2) == W.Size(m6, 2) : Maybe<&2, U32>} =
            Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb), Mm.Buffers.at(m_wr, 2), Mm.Buffers.at(m6, 2), hbuf2_eq)
          +g_wr : Lo.Big(m_wr) = Lo.big.move(m6, m_wr, g6, hsz0_wr)
          +one_wr = Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 1), Me.Read(m6, 0, 1), Some{0}, read.same.buf(m6, m_wr, 0, 1, hbuf0_eq), one6)
          +r5_wr = Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 0, 5), Me.Read(m6, 0, 5), Some{0}, read.same.buf(m6, m_wr, 0, 5, hbuf0_eq), r5_6)
          +r4_wr = Equal.trans(Maybe<&2, U32>, Me.Read(m_wr, 3, 4), Me.Read(m6, 3, 4), Some{two}, Bl.same3.read(m6, m_wr, 4, hbuf3_eq), r4_6)
          +hkept_wr = kept.same.buf(m6, m_wr, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, hbuf0_eq, hkept6)
          +hroom6 = Fr.room.low(ws06, m, m6, top, l06, hroom)
          with.next.at(
            Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m_fin =>
              K.P2(L.Le(k0, 3n), K.P2(Bl.Same3(m, m_fin), K.P2(SameMem(m, m_fin), K.P2(Ov.Reads(m_fin, 0, 5, 0),
                K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m_fin),
                  Aw.At(Md.Steps(k0, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs))))))>>,
            Md.Steps(k, c, most), m_wr, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs,
            Hs.next.at(Md.Steps(k, c, most), m_wr, ts, gs, rest, qs, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, ec2, g_wr, fp0.nz(m6, top, bank, hroom6), one_wr, r5_wr, r4_wr, hkept_wr),
            +m_fin => +ws_r => +l_r => hcalm_f => r5_f => hat_f =>
              +m_r6 = Md.Ready(m6, 0n)
              +lr6 = Ov.ready(m6, 0n, g6)
              +hinv_r6 = Sp.inv.low(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, List.append(&2, Lo.Low, ws06, Ov.Given(0n)), m, m_r6,
                Lo.join(ws06, Ov.Given(0n), m, m6, m_r6, l06, lr6), hgs, h2_top, {==}, Sp.calm.ready(m6, 0n, two, g6, one6, r4_6), hinv)
              +hat1_r6 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_r6, 1), Mm.Buffers.at(m6, 1), Some{b1}, lows.at.other(Ov.Given(0n), m6, m_r6, 1, {==}, lr6), hat1_6)
              +hle_pg : Li.Le(Nat.add(Nt.Byte.words(len), a), Q.times2(13n, pg)) =
                (%page.mul.eq(pg) : Li.Le(Nat.add(Nt.Byte.words(len), a), _);
                 K.and.r(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(len), a), Nat.mul(pg, Nt.Page.words())), hhb))
              +m_r6_wr = Mm.Buffers.with(m_r6, 1, b_wr)
              +hinv_wr_r = K.p2.snd(Ov.Reads(m_r6_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, a), gs_r, pg, cap, ok}, vs, Nil{}, bank, m_r6_wr),
                K.p2.snd(Bl.Same3(m_r6, m_r6_wr), K.P2(Ov.Reads(m_r6_wr, 0, 5, 0), Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, a), gs_r, pg, cap, ok}, vs, Nil{}, bank, m_r6_wr)),
                  spirv.write.inv(x, n, top, two, ws, gs_r, pg, cap, ok, vs, Nil{}, bank, m_r6, b1, a0, hat1_r6, hle_pg, Ov.after(m6, 0n, 5, 0, g6, {==}, {==}, r5_6), hinv_r6)))
              +hmem_wr_r = inv.mem(n, top, two, Nt.Mem.put(Nt.Bytes.words(x), ws, a), gs_r, pg, cap, ok, vs, Nil{}, bank, m_r6_wr, hinv_wr_r)
              +hb1_mfin : {Mm.Buffers.at(m_fin, 1) == Mm.Buffers.at(m_r6_wr, 1) : Maybe<&2, Mm.Buffer>} =
                Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 1), Mm.Buffers.at(m_wr, 1), Mm.Buffers.at(m_r6_wr, 1),
                  lows.at.other(ws_r, m_wr, m_fin, 1, {==}, l_r),
                  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_wr, 1), Some{b_wr}, Mm.Buffers.at(m_r6_wr, 1),
                    W.with.same(m6, 1, b_wr), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_r6_wr, 1), Some{b_wr}, W.with.same(m_r6, 1, b_wr))))
              +hsz1_wr_eq : {W.Size(m_wr, 1) == W.Size(m6, 1) : Maybe<&2, U32>} =
                Equal.trans(Maybe<&2, U32>, W.Size(m_wr, 1), Some{Mm.Buffer.size(b_wr)}, W.Size(m6, 1),
                  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb),
                    Mm.Buffers.at(m_wr, 1), Some{b_wr}, W.with.same(m6, 1, b_wr)),
                  Equal.trans(Maybe<&2, U32>, Some{Mm.Buffer.size(b_wr)}, Some{Mm.Buffer.size(b1)}, W.Size(m6, 1),
                    Equal.cong(U32, Maybe<&2, U32>, u => Some{u}, Mm.Buffer.size(b_wr), Mm.Buffer.size(b1), size.spirv.write(x, St.At(a), b1)),
                    Equal.sym(Maybe<&2, U32>, W.Size(m6, 1), Some{Mm.Buffer.size(b1)},
                      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, b => Mm.Buffer.size(b), mb),
                        Mm.Buffers.at(m6, 1), Some{b1}, hat1_6))))
              +hgs_6 = St.words.low.ctl(gs_r, ws06, n, m, m6, 8n, l06, {==}, hgs_f, hgs_w)
              +hgs_wr = words.same.buf(gs_r, n, m6, m_wr, 0, 8n, hbuf0_eq, hgs_6)
              +hgs_f2 = St.words.low.ctl(gs_r, ws_r, n, m_wr, m_fin, 8n, l_r, {==}, hgs_f, hgs_wr)
              +hloc_6 = St.words.low.ctl(vs, ws06, n, m, m6, fp, l06, h6_fp, hfit_vs, hloc)
              +hloc_wr = words.same.buf(vs, n, m6, m_wr, 0, fp, hbuf0_eq, hloc_6)
              +hloc_f2 = St.words.low.ctl(vs, ws_r, n, m_wr, m_fin, fp, l_r, h6_fp, hfit_vs, hloc_wr)
              +hcnt1_6 = St.counts.low(ws06, m, m6, 1, 16n, pg, l06, {==}, {==}, (q, (hle_pq, (hq_lt, (hsz1, (hcp, hcq))))))
              +hcnt1_wr = counts.same.bufs(m6, m_wr, 1, 16n, pg, hbuf0_eq, hsz1_wr_eq, hcnt1_6)
              +hcnt1_f2 = St.counts.low(ws_r, m_wr, m_fin, 1, 16n, pg, l_r, {==}, {==}, hcnt1_wr)
              +harr_6 = St.arrays.low(Nt.Mem.get(ws, Nt.Flat.at()), ws06, n, m, m6, l06, harr)
              +harr_wr : St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m_wr) =
                St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m6, m_wr, harr_6,
                  +fws => fa => words.same.buf(fws, n, m6, m_wr, 2, 0n, hbuf2_eq, fa),
                  +fpg => fc => counts.same.bufs(m6, m_wr, 2, 18n, fpg, hbuf0_eq, hsz2_wr, fc))
              +harr_f2 : St.Arrays(Nt.Mem.get(Nt.Mem.put(Nt.Bytes.words(x), ws, a), Nt.Flat.at()), n, m_fin) =
                (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Mem.put(Nt.Bytes.words(x), ws, a), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()),
                   mem.get.put.gt1(Nt.Bytes.words(x), ws, a0)) : St.Arrays(_, n, m_fin);
                 St.arrays.low(Nt.Mem.get(ws, Nt.Flat.at()), ws_r, n, m_wr, m_fin, l_r, harr_wr))
              +hmem_f2 = words.same.buf(Nt.Mem.put(Nt.Bytes.words(x), ws, a), n, m_r6_wr, m_fin, 1, 0n, hb1_mfin, hmem_wr_r)
              +hroom_f2 = Fr.room.low(ws_r, m_wr, m_fin, top, l_r, Fr.room.move(m6, m_wr, top, hsz0_wr, hroom6))
              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m_wr, 3), Mm.Buffers.at(m, 3),
                Bl.same3.low(ws_r, m_wr, m_fin, l_r), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_wr, 3), Mm.Buffers.at(m6, 3), Mm.Buffers.at(m, 3), hbuf3_eq, s3_06))
              +sm_all = same_mem.trans(m, m_wr, m_fin,
                same_mem.trans(m, m6, m_wr, same_mem.low(ws06, m, m6, l06), (hbuf2_eq, hsz1_wr_eq)),
                same_mem.low(ws_r, m_wr, m_fin, l_r))
              (k, (m_fin, (hk, (s3_all, (sm_all, (r5_f, ((hcalm_f, (hroom_f2, ((hgs_f2, (hmem_f2, (hcnt1_f2, harr_f2))), (hloc_f2, Unit{})))), hat_f))))))))))

def with.host.copy(-R: Type, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +a0: Nat, +x: Re.Bs(), +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  h: Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin =>
    K.P2(L.Le(k, 3n), K.P2(Bl.Same3(m, m_fin), K.P2(SameMem(m, m_fin), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m_fin),
        Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs))))))>>,
  go: @+k6: Nat -> @+m6: Mm.Buffers -> L.Le(k6, 3n) -> @+s3: Bl.Same3(m, m6) -> @+sm: SameMem(m, m6) -> Ov.Reads(m6, 0, 5, 0) ->
    @+hinv6: Sp.Inv(n, top, two, Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws, 2n+a0), gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m6) ->
    Aw.At(Md.Steps(k6, c, most), m6, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, rest, qs) -> R) -> R:
  (+k6, (+m6, (hk6, (+s3_6, (+sm6, (r5_6, (+hinv6, hat6))))))) = h
  go(k6)(m6)(hk6)(s3_6)(sm6)(r5_6)(hinv6)(hat6)


# Instrs 9 & 10: Give(load, Zero, Zero, 3n) and Give(load, Const(4, 0), Zero, 4n)
# -------------------------------------------------------------------------------

def load.const.ins(+x_lo: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x_lo, 0), Cd.Zero(), 0, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 41, 0, d, x_lo, 0, 0, 0):
  (hc, (hk, _)) = hb
  code22.const.ins(Ma.Op.load{}, d, x_lo, 0, 0, 0, n, m, pc, kc, fp, hc, code4.nums(n, x_lo, 0, 0, 0, m, kc, hk))

def turn.load.scratch.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +bank: Bool,
  +x_lo: U32, +d: Nat, +rl: U32, +rh: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +g0: F.At(m, 1, U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), rl),
  +g1: F.At(m, 1, U32.add(U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), 1), rh),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, vs, Nil{}, bank, m),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x_lo, 0), Cd.Zero(), 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m2: Mm.Buffers -> @+m3: Mm.Buffers -> @+ws: List<&2, Lo.Low> ->
    L.Le(k, 2n) -> @+lw: Lo.Lows(ws, m, m2) -> @+hp: W.Put(m2, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), d)), rl, rh, m3) ->
    @+s3: Bl.Same3(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    @+hinv3: Sp.Inv(n, top, two, s, vs, Nil{}, bank, m3) ->
    W.Holds(m3, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), d)), rl, rh) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) -> R) -> R:
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  with.wake5(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs, most, hcalm, r5, fp0.nz(m, top, bank, hroom), hat),
    +k1 => +m2 => +ws => +left => +b => +ts => hk1 => +lw => hcalm2 => r5_2 => hup =>
      +s3_1 = Bl.same3.low(ws, m, m2, lw)
      +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws, m, m2, lw, hgs, hvs_top, {==}, hcalm2, hinv)
      +hroom2 = inv.room(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
      +hins = load.const.ins(x_lo, U32.from_nat(d), rest, n, m2, pc, kc, U32.from_nat(fp),
        Bl.block.same3(Con{Cd.Instr{Ma.Op.load{}, Cd.Const(x_lo, 0), Cd.Zero(), 0, Cd.Word32.k{U32.from_nat(d)}}, rest}, n, m, m2, pc, kc, s3_1, hbl))
      +g0_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(O.Right(x_lo, 2n), O.Left(0, 1n))), Me.Read(m, 1, U32.add(O.Right(x_lo, 2n), O.Left(0, 1n))), Some{rl},
        Lo.other(ws, m, m2, 1, U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), lw, {==}), g0)
      +g1_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), 1)), Me.Read(m, 1, U32.add(U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), 1)), Some{rh},
        Lo.other(ws, m, m2, 1, U32.add(U32.add(O.Right(x_lo, 2n), O.Left(0, 1n)), 1), lw, {==}), g1)
      +hlt_end = Fr.local.lt.end(0n, top, bank, d, {==}, hd_top)
      with.room.can(R, m2, Nat.add(fp, d), rl, rh, Fr.room.can(m2, top, Nat.add(fp, d), rl, rh, hroom2, hlt_end),
        +m3 => +hp =>
          +hp_pl : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
            (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(Nat.add(fp, d)), Equal.sym(U32, St.At(Nat.add(fp, d)), S.Place(U32.from_nat(fp), U32.from_nat(d)), St.at.place(fp, d))) :
              {T.Puts(m2, 0, _, rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
          hturn = D.one(41, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, U32.from_nat(d), x_lo, 0, 0, 0, m2,
            False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, U32.from_nat(d), rl, rh, U32.from_nat(fp), m2, m3,
            hins, Rs.load(x_lo, 0, 0, 0, m2, rl, rh, g0_2, g1_2)(two)(pc)(U32.from_nat(fp))(U32.from_nat(alt))(0)(acc)(0)(U32.from_nat(d)), ({==}, {==}), hp_pl)
          +hat3 = Aw.going(Md.Steps(k1, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
            U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m3, b, ts, gs, xs, qs, most, hup, hturn)
          +hscr = inv.put.scratch(n, top, two, s, vs, bank, d, rl, rh, m2, m3, hgs, hvs_d, hd_top, hp, hinv2)
          +hinv3 = K.p2.fst(Sp.Inv(n, top, two, s, vs, Nil{}, bank, m3), W.Holds(m3, 0, St.At(Nat.add(fp, d)), rl, rh), hscr)
          +hholds3 = K.p2.snd(Sp.Inv(n, top, two, s, vs, Nil{}, bank, m3), W.Holds(m3, 0, St.At(Nat.add(fp, d)), rl, rh), hscr)
          +hfit_k = Fr.room.fits(m2, top, Nat.add(fp, d), hroom2, hlt_end)
          +r5_3 = r5.put.ctl(m2, Nat.add(fp, d), rl, rh, m3, hp, hfit_k,
            Li.le([fp, d], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==}), r5_2)
          +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3),
            Bl.same3.put(m2, 0, St.At(Nat.add(fp, d)), rl, rh, m3, hp, {==}), s3_1)
          go(1n+k1)(m2)(m3)(ws)(hk1)(lw)(hp)(s3_all)(r5_3)(hinv3)(hholds3)(
            %Equal.sym(Md.Cfg, Md.Steps(1n+k1, c, most), Md.Step(Md.Steps(k1, c, most), most), Sp.steps.succ(k1, c, most)) :
              Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, qs); hat3)))

# From Li.Le(1n, pg) in Sp.Inv, buffer 1 words 0, 1, 2 are all readable
def inv.mem1.in012.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +bank: Bool, +m: Mm.Buffers, +hpg1: Li.Le(1n, pg),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, m),
  go: @+w0: U32 -> @+w1: U32 -> @+w2: U32 -> @+r0: F.At(m, 1, 0, w0) -> @+r1: F.At(m, 1, 1, w1) -> @+r2: F.At(m, 1, 2, w2) -> R) -> R:
  (_, (_, ((_, (_, ((+q, (+hle_pq, (+hq_lt, (+hsz, _)))), _))), _))) = hinv
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hq_lt))
  +hle1_q = K.le.trans(1n, pg, q, hpg1, hle_pq)
  +hle13 : Li.Le(2n, Q.times2(13n, q)) =
    K.le.trans(2n, Q.times2(13n, 1n), Q.times2(13n, q), {==},
      (%Fr.mul.times2(13n, 1n) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(1n, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(1n, q, Q.times2(13n, 1n), hle1_q)))
  +in01 = Rf.buf.in.slot(m, 1, q, 0n, hsz, fq, K.le.trans(1n, 2n, Q.times2(13n, q), {==}, hle13))
  +in23 = Rf.buf.in.slot(m, 1, q, 1n, hsz, fq, hle13)
  with.read.in(R, m, 1, 0, Rf.read.in(m, 1, 0, K.p2.fst(W.In(m, 1, 0), W.In(m, 1, 1), in01)), +w0 => +r0 =>
    with.read.in(R, m, 1, 1, Rf.read.in(m, 1, 1, K.p2.snd(W.In(m, 1, 0), W.In(m, 1, 1), in01)), +w1 => +r1 =>
      with.read.in(R, m, 1, 2, Rf.read.in(m, 1, 2, K.p2.fst(W.In(m, 1, 2), W.In(m, 1, 3), in23)), +w2 => +r2 =>
        go(w0)(w1)(w2)(r0)(r1)(r2))))

# Combined instrs 9 & 10: load 0 into loc 3, load 4 into loc 4
def turn.load.out.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hvs3: Li.Le(List.length(&2, Nt.Wd, vs), 3n), +hpg1: Li.Le(1n, pg),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, m),
  hbl9: Bl.Block([Cd.Instr{Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}}], n, m, pc, kc),
  hbl10: Bl.Block([Cd.Instr{Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}}], n, m, U32.add(pc, 4), U32.add(kc, 4)),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs),
  go: @+k: Nat -> @+m4: Mm.Buffers -> @+w0: U32 -> @+w1: U32 -> @+w2: U32 ->
    L.Le(k, 4n) -> F.At(m4, 1, 0, w0) -> F.At(m4, 1, 1, w1) ->
    @+s3: Bl.Same3(m, m4) -> @+sm: SameMem(m, m4) -> Ov.Reads(m4, 0, 5, 0) ->
    @+hinv4: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, m4) ->
    W.Holds(m4, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 3n)), w0, w1) ->
    W.Holds(m4, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 4n)), w1, w2) ->
    Aw.At(Md.Steps(k, c, most), m4, U32.add(U32.add(pc, 4), 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) -> R) -> R:
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +fp = Fr.Fp(0n, top, bank)
  +hvs_top = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}, Li.Two{Li.E.k{5n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs3, (htop5, Unit{})), {==})
  +h4_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{4n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +hvs_4 = Li.le([List.length(&2, Nt.Wd, vs)], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}], Li.E.v{0n}, Li.E.k{4n}, (hvs3, Unit{}), {==})
  inv.mem1.in012.cps(R, n, top, two, ws, gs_r, pg, cap, ok, vs, bank, m, hpg1, hinv,
    +w0 => +w1 => +w2 => +r0 => +r1 => +r2 =>
      turn.load.scratch.cps(R, n, top, two, s, vs, bank, 0, 3n, w0, w1, Nil{},
        c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs_top, hvs3, h4_top, r0, r1, r5, hinv, hbl9, hat,
        +k1 => +m1 => +m2 => +ws1 => hk1 => +lw1 => +hp1 => +s3_1 => r5_2 => +hinv2 => h3_2 => hat2 =>
          +r0_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, 0), Me.Read(m1, 1, 0), Some{w0},
            W.puts.other(m1, 0, St.At(Nat.add(fp, 3n)), w0, w1, m2, 1, 0, hp1, St.apart.buf(0, St.At(Nat.add(fp, 3n)), 1, 0, {==}), St.apart.buf(0, U32.add(St.At(Nat.add(fp, 3n)), 1), 1, 0, {==})),
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 1, 0), Me.Read(m, 1, 0), Some{w0}, Lo.other(ws1, m, m1, 1, 0, lw1, {==}), r0))
          +r1_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, 1), Me.Read(m1, 1, 1), Some{w1},
            W.puts.other(m1, 0, St.At(Nat.add(fp, 3n)), w0, w1, m2, 1, 1, hp1, St.apart.buf(0, St.At(Nat.add(fp, 3n)), 1, 1, {==}), St.apart.buf(0, U32.add(St.At(Nat.add(fp, 3n)), 1), 1, 1, {==})),
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 1, 1), Me.Read(m, 1, 1), Some{w1}, Lo.other(ws1, m, m1, 1, 1, lw1, {==}), r1))
          +r2_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, 2), Me.Read(m1, 1, 2), Some{w2},
            W.puts.other(m1, 0, St.At(Nat.add(fp, 3n)), w0, w1, m2, 1, 2, hp1, St.apart.buf(0, St.At(Nat.add(fp, 3n)), 1, 2, {==}), St.apart.buf(0, U32.add(St.At(Nat.add(fp, 3n)), 1), 1, 2, {==})),
            Equal.trans(Maybe<&2, U32>, Me.Read(m1, 1, 2), Me.Read(m, 1, 2), Some{w2}, Lo.other(ws1, m, m1, 1, 2, lw1, {==}), r2))
          turn.load.scratch.cps(R, n, top, two, s, vs, bank, 4, 4n, w1, w2, Nil{},
            Md.Steps(k1, c, most), m2, U32.add(pc, 4), U32.add(kc, 4), acc, gs, xs, qs, most, hgs, hvs_top, hvs_4, htop5, r1_2, r2_2, r5_2, hinv2,
            Bl.block.same3([Cd.Instr{Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}}], n, m, m2, U32.add(pc, 4), U32.add(kc, 4), s3_1, hbl10), hat2,
            +k2 => +m3 => +m4 => +ws2 => hk2 => +lw2 => +hp2 => +s3_2 => r5_4 => +hinv4 => h4_4 => hat4 =>
              +hroom2 = inv.room(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
              +hfit3 = Fr.room.fits(m2, top, Nat.add(fp, 3n), hroom2, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top))
              +hfit4 = Fr.room.fits(m2, top, Nat.add(fp, 4n), hroom2, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
              +hge6_3 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
              +h3_3 = St.holds.low(ws2, m2, m3, 0, St.At(Nat.add(fp, 3n)), w0, w1, lw2, St.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), St.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), h3_2)
              +hne34 = K.lt.ne(Nat.add(fp, 3n), Nat.add(fp, 4n), K.le.lt(Nat.add(fp, 3n), Nat.add(fp, 4n), Li.le([fp], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, Unit{}, {==})))
              +h3_4 = St.holds.put.other(m3, 0, St.At(Nat.add(fp, 4n)), w1, w2, m4, 0, St.At(Nat.add(fp, 3n)), w0, w1, hp2,
                St.apart.at.ll(0, Nat.add(fp, 4n), Nat.add(fp, 3n), hfit4, hfit3, hne34),
                St.apart.at.hl(0, Nat.add(fp, 4n), Nat.add(fp, 3n), hfit4, hfit3),
                St.apart.at.lh(0, Nat.add(fp, 4n), Nat.add(fp, 3n), hfit4, hfit3),
                St.apart.at.hh(0, Nat.add(fp, 4n), Nat.add(fp, 3n), hfit4, hfit3, hne34), h3_3)
              +r0_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 1, 0), Me.Read(m3, 1, 0), Some{w0},
                W.puts.other(m3, 0, St.At(Nat.add(fp, 4n)), w1, w2, m4, 1, 0, hp2, St.apart.buf(0, St.At(Nat.add(fp, 4n)), 1, 0, {==}), St.apart.buf(0, U32.add(St.At(Nat.add(fp, 4n)), 1), 1, 0, {==})),
                Equal.trans(Maybe<&2, U32>, Me.Read(m3, 1, 0), Me.Read(m2, 1, 0), Some{w0}, Lo.other(ws2, m2, m3, 1, 0, lw2, {==}), r0_2))
              +r1_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 1, 1), Me.Read(m3, 1, 1), Some{w1},
                W.puts.other(m3, 0, St.At(Nat.add(fp, 4n)), w1, w2, m4, 1, 1, hp2, St.apart.buf(0, St.At(Nat.add(fp, 4n)), 1, 1, {==}), St.apart.buf(0, U32.add(St.At(Nat.add(fp, 4n)), 1), 1, 1, {==})),
                Equal.trans(Maybe<&2, U32>, Me.Read(m3, 1, 1), Me.Read(m2, 1, 1), Some{w1}, Lo.other(ws2, m2, m3, 1, 1, lw2, {==}), r1_2))
              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
              +sm_all = same_mem.trans(m, m2, m4,
                same_mem.trans(m, m1, m2, same_mem.low(ws1, m, m1, lw1), same_mem.put(m1, St.At(Nat.add(fp, 3n)), w0, w1, m2, hp1)),
                same_mem.trans(m2, m3, m4, same_mem.low(ws2, m2, m3, lw2), same_mem.put(m3, St.At(Nat.add(fp, 4n)), w1, w2, m4, hp2)))
              go(Nat.add(k1, k2))(m4)(w0)(w1)(w2)(le.add(k1, 2n, k2, 2n, hk1, hk2))(r0_4)(r1_4)(s3_all)(sm_all)(r5_4)(hinv4)(h3_4)(h4_4)(
                %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
                  Aw.At(_, m4, U32.add(U32.add(pc, 4), 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs); hat4))))

# Extracting (w0 == Low8(out_a), w1 == U32.from_nat(out_len)) from Mem.get(ws, 0) == Wd.slot{out_a, out_len}
# -----------------------------------------------------------------------------------------------------------

def mem0.slot.reads(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +out_a: Nat, +out_len: Nat, +w0: U32, +w1: U32,
  hw: St.Words(ws, n, m, 1, 0n),
  r0: F.At(m, 1, 0, w0), r1: F.At(m, 1, 1, w1),
  eg: {Nt.Mem.get(ws, 0n) == Nt.Wd.slot{out_a, out_len} : Nt.Wd}) ->
  K.P2({w0 == Cd.Low8(out_a) : U32}, {w1 == U32.from_nat(out_len) : U32}):
  match ws hw eg:
    case Nil{} _ hbad:
      +eb : {True{} == False{} : Bool} =
        Equal.cong(Nt.Wd, Bool, w => wd.is.raw(w), Nt.Wd.raw{Nil{}}, Nt.Wd.slot{out_a, out_len}, hbad)
      K.ft(K.P2({w0 == Cd.Low8(out_a) : U32}, {w1 == U32.from_nat(out_len) : U32}), eb)
    case Con{+w, _} Tuple{Tuple{+sl, Tuple{+sh, Tuple{hre, Tuple{rs0, rs1}}}}, _} eqw:
      +hre_slot : Re.Is(n, Nt.Wd.slot{out_a, out_len}, sl, sh) = (%eqw : Re.Is(n, _, sl, sh); hre)
      +esl = re.is.lo(n, Nt.Wd.slot{out_a, out_len}, sl, sh, hre_slot)
      +esh = re.is.hi(n, Nt.Wd.slot{out_a, out_len}, sl, sh, hre_slot)
      +ew0 : {w0 == sl : U32} = K.some.inj(U32, w0, sl, Equal.trans(Maybe<&2, U32>, Some{w0}, Me.Read(m, 1, 0), Some{sl}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 1, 0), Some{w0}, r0), rs0))
      +ew1 : {w1 == sh : U32} = K.some.inj(U32, w1, sh, Equal.trans(Maybe<&2, U32>, Some{w1}, Me.Read(m, 1, 1), Some{sh}, Equal.sym(Maybe<&2, U32>, Me.Read(m, 1, 1), Some{w1}, r1), rs1))
      (Equal.trans(U32, w0, sl, Cd.Low8(out_a), ew0, Equal.trans(U32, sl, Re.Number(n, Cd.Word32.k{Cd.Low8(out_a)}), Cd.Low8(out_a), esl, num.k(n, Cd.Low8(out_a)))),
       Equal.trans(U32, w1, sh, U32.from_nat(out_len), ew1, Equal.trans(U32, sh, Re.Number(n, Cd.Word32.k{U32.from_nat(out_len)}), U32.from_nat(out_len), esh, num.k(n, U32.from_nat(out_len)))))

# Instr 16: Host.put(2, loc 3, loc 4) -> TurnHalt
# -----------------------------------------------

def turn.host.halt(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +bank: Bool, +out_a: Nat, +out_len: Nat, +h3: U32, +h4: U32, +out: Re.Bs(), +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top),
  +hhb: {Nt.Mem.has_bytes(out_a, out_len, pg) == True{} : Bool},
  +hmb: {Nt.Mem.bytes(out_len, 0n, out_a, ws, pg) == Some{out} : Maybe<&2, Re.Bs()>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, m),
  +hloc3: W.Holds(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 3n)), Cd.Low8(out_a), h3),
  +hloc4: W.Holds(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 4n)), U32.from_nat(out_len), h4),
  hbl: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}, rest}, n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnHalt.at(3n, c, qs, out, most):
  (hcalm, (+hroom, ((_, (hmem, (hcnt1, _))), _))) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +h4_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{4n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +hfit3 = Fr.room.fits(m, top, Nat.add(fp, 3n), hroom, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top))
  +hfit4 = Fr.room.fits(m, top, Nat.add(fp, 4n), hroom, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
  +hge6_3 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  +hge6_4 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  hsrv = Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 2, Cd.Low8(out_a), h3, U32.from_nat(out_len), h4, gs, xs, qs, most,
    hcalm, r5, fp0.nz(m, top, bank, hroom), hat,
    +m1 => +ws0 => l0 =>
      with.lows(S.Ins(m1, pc, U32.from_nat(fp), 70, 0, 2, Cd.Low8(out_a), h3, U32.from_nat(out_len), h4), ws0, m, m1, l0, +l =>
        +h3_1 = St.holds.low(ws0, m, m1, 0, St.At(Nat.add(fp, 3n)), Cd.Low8(out_a), h3, l, St.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), St.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3)
        +h4_1 = St.holds.low(ws0, m, m1, 0, St.At(Nat.add(fp, 4n)), U32.from_nat(out_len), h4, l, St.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), St.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4)
        +hx = holds.local.arg(3n, fp, 0, pc, m1, Cd.Low8(out_a), h3, h3_1)
        +hy = holds.local.arg(4n, fp, 0, pc, m1, U32.from_nat(out_len), h4, h4_1)
        host.locs.ins(2, 3n, 4n, rest, n, m1, pc, kc, U32.from_nat(fp), Cd.Low8(out_a), h3, U32.from_nat(out_len), h4, hx, hy,
          Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}, rest}, n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l), hbl))))
  Hs.serve.halt(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, Cd.Low8(out_a), U32.from_nat(out_len), out, gs, xs, qs, most, hsrv,
    +m5 => +ws5 => l5 =>
      with.lows({Sv.Spirv.said(m5, Cd.Low8(out_a), U32.from_nat(out_len)) == Some{out} : Maybe<&2, Re.Bs()>}, ws5, m, m5, l5, +l =>
        output.said(ws, pg, out_a, out_len, out, n, m5,
          words.same.buf(ws, n, m, m5, 1, 0n, lows.at.other(ws5, m, m5, 1, {==}, l), hmem),
          St.counts.low(ws5, m, m5, 1, 16n, pg, l, {==}, {==}, hcnt1), hhb, hmb)))

# Instrs 14 & 15: Host.put(3, loc 3, loc 4) + Jump(Fn.turn()) -> TurnAsk
# ----------------------------------------------------------------------

def jump.fn.ins(+f: Nt.Fn, +at_f: U32, +rest: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: U32,
  +hpl: Re.Place.at(n, f, at_f),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{f}}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, fp, 62, 0, at_f, De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0), 0, De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0), 0):
  (+hc, _) = hb
  +w0 = De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)
  +ef = fn.number.eq(n, f, at_f, hpl)
  +hc2 : De.Code([w0, 0, 0, at_f], m, pc) =
    (%ef : De.Code([w0, 0, 0, _], m, pc); code4.fn.nums(n, w0, f, m, pc, hc))
  +hxy = Bl.any.arg(w0, 0, 0, at_f, m, 0, pc, fp, hc2)
  +at = U32.sub(kc, pc)
  %ef : S.Ins(m, pc, fp, 62, 0, _, w0, 0, w0, 0)
  De.instr(m, pc, fp, Ma.Op.jump{}, Cd.Ref.mode(Cd.Ref.any{}, at), Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0)), 0, Cd.Word32.fn{f}, Nil{}, n,
    O.Mode.const{}, O.Mode.const{}, w0, 0, w0, 0, {==}, {==}, {==}, hc, hxy, hxy)

def turn.host.ask.jump(+n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +bank: Bool, +out_a: Nat, +out_len: Nat, +h3: U32, +h4: U32, +q_out: Re.Bs(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hvs_top: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hpl_turn: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hhb: {Nt.Mem.has_bytes(out_a, out_len, pg) == True{} : Bool},
  +hmb: {Nt.Mem.bytes(out_len, 0n, out_a, ws, pg) == Some{q_out} : Maybe<&2, Re.Bs()>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, vs, Nil{}, bank, m),
  +hloc3: W.Holds(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 3n)), Cd.Low8(out_a), h3),
  +hloc4: W.Holds(m, 0, St.At(Nat.add(Fr.Fp(0n, top, bank), 4n)), U32.from_nat(out_len), h4),
  hbl14: Bl.Block([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}}], n, m, pc, kc),
  hbl15: Bl.Block([Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}], n, m, U32.add(pc, 4), U32.add(kc, 0)),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnAsk.at(5n, n, top, two, at_turn, bank, Nt.State{ws, gs_r, pg, cap, ok}, q_out, c, m, acc, gs, xs, qs, most):
  (hcalm, (+hroom, ((_, (hmem, (hcnt1, _))), _))) = hinv
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +h4_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{4n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +hfit3 = Fr.room.fits(m, top, Nat.add(fp, 3n), hroom, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top))
  +hfit4 = Fr.room.fits(m, top, Nat.add(fp, 4n), hroom, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
  +hge6_3 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  +hge6_4 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
  +nz = fp0.nz(m, top, bank, hroom)
  hsrv = Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 3, Cd.Low8(out_a), h3, U32.from_nat(out_len), h4, gs, xs, qs, most,
    hcalm, r5, nz, hat,
    +m1 => +ws0 => l0 =>
      with.lows(S.Ins(m1, pc, U32.from_nat(fp), 70, 0, 3, Cd.Low8(out_a), h3, U32.from_nat(out_len), h4), ws0, m, m1, l0, +l =>
        +h3_1 = St.holds.low(ws0, m, m1, 0, St.At(Nat.add(fp, 3n)), Cd.Low8(out_a), h3, l, St.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), St.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3)
        +h4_1 = St.holds.low(ws0, m, m1, 0, St.At(Nat.add(fp, 4n)), U32.from_nat(out_len), h4, l, St.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), St.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4)
        +hx = holds.local.arg(3n, fp, 0, pc, m1, Cd.Low8(out_a), h3, h3_1)
        +hy = holds.local.arg(4n, fp, 0, pc, m1, U32.from_nat(out_len), h4, h4_1)
        host.locs.ins(3, 3n, 4n, Nil{}, n, m1, pc, kc, U32.from_nat(fp), Cd.Low8(out_a), h3, U32.from_nat(out_len), h4, hx, hy,
          Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}}], n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l), hbl14))))
  with.serve.ask(TurnAsk.at(5n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most),
    c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, q_out, gs, xs, qs, most,
    Hs.serve.ask(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, Cd.Low8(out_a), U32.from_nat(out_len), q_out, gs, xs, qs, most, nz, hsrv,
      +m5 => +ws5 => l5 =>
        with.lows({Sv.Spirv.said(m5, Cd.Low8(out_a), U32.from_nat(out_len)) == Some{q_out} : Maybe<&2, Re.Bs()>}, ws5, m, m5, l5, +l =>
          output.said(ws, pg, out_a, out_len, q_out, n, m5,
            words.same.buf(ws, n, m, m5, 1, 0n, lows.at.other(ws5, m, m5, 1, {==}, l), hmem),
            St.counts.low(ws5, m, m5, 1, 16n, pg, l, {==}, {==}, hcnt1), hhb, hmb))),
    +k1 => +m1 => +ws1 => hk1 => +lw1 => +hcalm1 => r5_1 => hat1 =>
      +s3_1 = Bl.same3.low(ws1, m, m1, lw1)
      +hinv1 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws1, m, m1, lw1, hgs, hvs_top, {==}, hcalm1, hinv)
      +hroom1 = inv.room(n, top, two, s, vs, Nil{}, bank, m1, hinv1)
      with.wake5(TurnAsk.at(5n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most),
        Md.Steps(k1, c, most), m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, Con{q_out, qs}, most,
        Hs.wake5(Md.Steps(k1, c, most), m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, xs, Con{q_out, qs}, most,
          hcalm1, r5_1, fp0.nz(m1, top, bank, hroom1), hat1),
        +k2 => +m2 => +ws2 => +left => +b => +ts => hk2 => +lw2 => hcalm2 => r5_2 => hup2 =>
          +s3_2 = Bl.same3.low(ws2, m1, m2, lw2)
          +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
          +sm_all = same_mem.trans(m, m1, m2, same_mem.low(ws1, m, m1, lw1), same_mem.low(ws2, m1, m2, lw2))
          +hinv2 = Sp.inv.low(n, top, two, s, vs, Nil{}, bank, ws2, m1, m2, lw2, hgs, hvs_top, {==}, hcalm2, hinv1)
          +hinv_nb = inv.drop.loc(n, top, two, s, vs, Nil{}, bank, m2, hinv2)
          +w0 = De.Pack(Ma.Op.number(Ma.Op.jump{}), 1, 1, 0)
          +hins = jump.fn.ins(Lk.Fn.turn(), at_turn, Nil{}, n, m2, U32.add(pc, 4), U32.add(kc, 0), U32.from_nat(fp), hpl_turn,
            Bl.block.same3([Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}], n, m, m2, U32.add(pc, 4), U32.add(kc, 0), s3_all, hbl15))
          hturn = D.none(62, two, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, at_turn, w0, 0, w0, 0, m2,
            False{}, U32.add(at_turn, 1), U32.from_nat(alt), U32.from_nat(fp), 0, acc, 0, w0, 0, U32.from_nat(alt), m2,
            hins, Ch.jump(two, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, 0, at_turn, w0, 0, w0, 0, m2), ({==}, {==}))
          +hat_j = Aw.going(Md.Steps(k2, Md.Steps(k1, c, most), most), left, two, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), 0, acc, m2,
            U32.add(at_turn, 1), U32.from_nat(alt), U32.from_nat(fp), 0, acc, m2, b, ts, gs, xs, Con{q_out, qs}, most, hup2, hturn)
          +hsw = fp.swap(bank, top)
          +efp = K.p2.fst({Fr.Alt(0n, top, bank) == Fr.Fp(0n, top, Bool.not(bank)) : Nat}, {Fr.Fp(0n, top, bank) == Fr.Alt(0n, top, Bool.not(bank)) : Nat}, hsw)
          +ealt = K.p2.snd({Fr.Alt(0n, top, bank) == Fr.Fp(0n, top, Bool.not(bank)) : Nat}, {Fr.Fp(0n, top, bank) == Fr.Alt(0n, top, Bool.not(bank)) : Nat}, hsw)
          +k_tot = Nat.add(k1, 1n+k2)
          +ec_tot : {Md.Steps(k_tot, c, most) == Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
            Equal.trans(Md.Cfg, Md.Steps(k_tot, c, most), Md.Steps(1n+k2, Md.Steps(k1, c, most), most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most),
              Hs.steps.add(k1, 1n+k2, c, most), Sp.steps.succ(k2, Md.Steps(k1, c, most), most))
          (k_tot, (m2, (le.add(k1, 3n, 1n+k2, 2n, hk1, hk2), (s3_all, (sm_all, (r5_2, (hinv_nb,
            %Equal.sym(Md.Cfg, Md.Steps(k_tot, c, most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most), ec_tot) :
              Aw.At(_, m2, U32.add(at_turn, 1), U32.from_nat(Fr.Fp(0n, top, Bool.not(bank))), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, two, acc, gs, xs, Con{q_out, qs});
            %efp : Aw.At(Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most), m2, U32.add(at_turn, 1), U32.from_nat(_), U32.from_nat(Fr.Alt(0n, top, Bool.not(bank))), 0, two, acc, gs, xs, Con{q_out, qs});
            %ealt : Aw.At(Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most), m2, U32.add(at_turn, 1), U32.from_nat(alt), U32.from_nat(_), 0, two, acc, gs, xs, Con{q_out, qs});
            hat_j)))))))))

# Status dispatch after Rt.run returns (instrs 9..18 of Turn.out)
# ---------------------------------------------------------------

def Turn.xs18() -> List<&2, Cd.Instr>:
  [Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{5}}]

def Turn.xs17() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, Turn.xs18()}

def Turn.xs16() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}, Turn.xs17()}

def Turn.xs15() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}, Turn.xs16()}

def Turn.xs14() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}}, Turn.xs15()}

def Turn.xs13() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}}, Turn.xs14()}

def Turn.xs12() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}, Turn.xs13()}

def Turn.xs11() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}}, Turn.xs12()}

def Turn.xs10() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}}, Turn.xs11()}

def Turn.tail() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}}, Turn.xs10()}

def Turn.xs8() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}}, Turn.tail()}

def Turn.xs7() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, Turn.xs8()}

def Turn.xs6() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}, Turn.xs7()}

def Turn.xs5() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}, Turn.xs6()}

def Turn.xs4() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}}, Turn.xs5()}

def Turn.xs3() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}}, Turn.xs4()}

def Turn.xs2() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}}, Turn.xs3()}

def Turn.xs1() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}, Turn.xs2()}

def Turn.xs0() -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}, Turn.xs1()}

def turn.out.eq() -> {Lk.Turn.out() == Cd.Out{19, 5n, Turn.xs0()} : Cd.Out}:
  {==}

def turn.out.xs.eq() -> {Out.xs(Lk.Turn.out()) == Turn.xs0() : List<&2, Cd.Instr>}:
  {==}

def turn.xs0.out.eq() -> {Turn.xs0() == Out.xs(Lk.Turn.out()) : List<&2, Cd.Instr>}:
  {==}

def turn.xs0.cnt.eq() -> {19 == U32.from_nat(List.length(&2, Cd.Instr, Turn.xs0())) : U32}:
  {==}

def turn.xs0.shln.eq() -> {U32.shln(U32.from_nat(List.length(&2, Cd.Instr, Turn.xs0())), 2n) == 76 : U32}:
  {==}

def turn.bl.s0to1(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc)) ->
  Bl.Block(Turn.xs1(), n, m, U32.add(pc, 4), U32.add(kc, 4)):
  block.tail(Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), h))

def turn.bl.s1to2(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs1(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs2(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs2(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s2to3(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs2(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs3(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}, Turn.xs3(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s0to2(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc)) ->
  Bl.Block(Turn.xs2(), n, m, U32.add(U32.add(pc, 4), 4), U32.add(U32.add(kc, 4), 0)):
  turn.bl.s1to2(n, m, U32.add(pc, 4), U32.add(kc, 4), turn.bl.s0to1(n, m, pc, kc, h))

def turn.bl.s0to3(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc)) ->
  Bl.Block(Turn.xs3(), n, m, U32.add(U32.add(U32.add(pc, 4), 4), 4), U32.add(U32.add(U32.add(kc, 4), 0), 2)):
  turn.bl.s2to3(n, m, U32.add(U32.add(pc, 4), 4), U32.add(U32.add(kc, 4), 0),
    turn.bl.s0to2(n, m, pc, kc, h))

def turn.bl.s3to4(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs3(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs4(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}, Turn.xs4(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s4to5(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs4(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs5(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}, Turn.xs5(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s5to6(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs5(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs6(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}, Turn.xs6(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s6to7(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs6(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs7(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}, Turn.xs7(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s7to8(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs7(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs8(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs8(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s8to9(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs8(), n, m, pc, kc)) ->
  Bl.Block(Turn.tail(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}, Turn.tail(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s3to8(+n: Re.Nums, +m: Mm.Buffers, +pc3: U32, +kc3: U32, h: Bl.Block(Turn.xs3(), n, m, pc3, kc3)) ->
  Bl.Block(Turn.xs8(), n, m, U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)):
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 2)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 2)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +kc7 = U32.add(kc6, 0)
  turn.bl.s7to8(n, m, pc7, kc7, turn.bl.s6to7(n, m, pc6, kc6,
    turn.bl.s5to6(n, m, pc5, kc5, turn.bl.s4to5(n, m, pc4, kc4, turn.bl.s3to4(n, m, pc3, kc3, h)))))

def turn.bl.s3to9(+n: Re.Nums, +m: Mm.Buffers, +pc3: U32, +kc3: U32, h: Bl.Block(Turn.xs3(), n, m, pc3, kc3)) ->
  Bl.Block(Turn.tail(), n, m, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2)):
  +pc8 = U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4)
  +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)
  turn.bl.s8to9(n, m, pc8, kc8, turn.bl.s3to8(n, m, pc3, kc3, h))

def u32.add111(+pc: U32) -> {U32.add(U32.add(U32.add(pc, 1), 1), 1) == U32.add(pc, 3) : U32}:
  Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

def modes.instr.d(mx: Cd.Mode, my: Cd.Mode, +op: U32, +e: U32, +d: U32, n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, op, e, Cd.Word32.k{d}, Nil{}), n, Nil{}), m, pc)) ->
  F.At(m, 3, U32.add(pc, 3), d):
  match mx my n hc:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _} Re.Nums{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{hd, _}}}}:
      %u32.add111(pc) : F.At(m, 3, _, d)
      hd

def block.head.d(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: U32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(Con{Cd.Instr{o, x, y, e, Cd.Word32.k{d}}, rest}, n, m, pc, kc)) ->
  F.At(m, 3, U32.add(pc, 3), d):
  (hc, _) = h
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  modes.instr.d(mx, my, Ma.Op.number(o), e, d, n, m, pc, hc)

def turn.alloc.d(+n: Re.Nums, +m: Mm.Buffers, +pc2: U32, +kc2: U32, h: Bl.Block(Turn.xs2(), n, m, pc2, kc2)) ->
  F.At(m, 3, U32.add(pc2, 3), 1):
  block.head.d(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, 1, Turn.xs3(), n, m, pc2, kc2, h)

def turn.run.d(+n: Re.Nums, +m: Mm.Buffers, +pc8: U32, +kc8: U32, h: Bl.Block(Turn.xs8(), n, m, pc8, kc8)) ->
  F.At(m, 3, U32.add(pc8, 3), 2):
  block.head.d(Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, 2, Turn.tail(), n, m, pc8, kc8, h)

def turn.bl.s9to10(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.tail(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs10(), n, m, U32.add(pc, 4), U32.add(kc, 4)):
  block.tail(Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Turn.xs10(), n, m, pc, kc, 4, {==}, h)

def turn.bl.s10to11(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs10(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs11(), n, m, U32.add(pc, 4), U32.add(kc, 4)):
  block.tail(Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Turn.xs11(), n, m, pc, kc, 4, {==}, h)

def turn.bl.s9to11(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.tail(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs11(), n, m, U32.add(U32.add(pc, 4), 4), U32.add(U32.add(kc, 4), 4)):
  turn.bl.s10to11(n, m, U32.add(pc, 4), U32.add(kc, 4), turn.bl.s9to10(n, m, pc, kc, h))

def turn.bl.s11to12(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs11(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs12(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Turn.xs12(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s12to13(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs12(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs13(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Turn.xs13(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s13to14(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs13(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs14(), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  block.tail(Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}, Turn.xs14(), n, m, pc, kc, 2, {==}, h)

def turn.bl.s14to15(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs14(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs15(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}, Turn.xs15(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s15to16(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs15(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs16(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}, Turn.xs16(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s16to17(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs16(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs17(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}, Turn.xs17(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s17to18(+n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, h: Bl.Block(Turn.xs17(), n, m, pc, kc)) ->
  Bl.Block(Turn.xs18(), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  block.tail(Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}, Turn.xs18(), n, m, pc, kc, 0, {==}, h)

def turn.bl.s12to16(+n: Re.Nums, +m: Mm.Buffers, +pc12: U32, +kc12: U32, h: Bl.Block(Turn.xs12(), n, m, pc12, kc12)) ->
  Bl.Block(Turn.xs16(), n, m, U32.add(U32.add(U32.add(U32.add(pc12, 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(kc12, 2), 2), 0), 0)):
  +pc13 = U32.add(pc12, 4)
  +kc13 = U32.add(kc12, 2)
  +pc14 = U32.add(pc13, 4)
  +kc14 = U32.add(kc13, 2)
  +pc15 = U32.add(pc14, 4)
  +kc15 = U32.add(kc14, 0)
  turn.bl.s15to16(n, m, pc15, kc15, turn.bl.s14to15(n, m, pc14, kc14, turn.bl.s13to14(n, m, pc13, kc13,
    turn.bl.s12to13(n, m, pc12, kc12, h))))

def turn.bl.s11to16(+n: Re.Nums, +m: Mm.Buffers, +pc11: U32, +kc11: U32, h: Bl.Block(Turn.xs11(), n, m, pc11, kc11)) ->
  Bl.Block(Turn.xs16(), n, m, U32.add(U32.add(U32.add(U32.add(U32.add(pc11, 4), 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(U32.add(kc11, 2), 2), 2), 0), 0)):
  turn.bl.s12to16(n, m, U32.add(pc11, 4), U32.add(kc11, 2), turn.bl.s11to12(n, m, pc11, kc11, h))

def turn.bl.s14to17(+n: Re.Nums, +m: Mm.Buffers, +pc14: U32, +kc14: U32, h: Bl.Block(Turn.xs14(), n, m, pc14, kc14)) ->
  Bl.Block(Turn.xs17(), n, m, U32.add(U32.add(U32.add(pc14, 4), 4), 4),
    U32.add(U32.add(U32.add(kc14, 0), 0), 0)):
  +pc15 = U32.add(pc14, 4)
  +kc15 = U32.add(kc14, 0)
  +pc16 = U32.add(pc15, 4)
  +kc16 = U32.add(kc15, 0)
  turn.bl.s16to17(n, m, pc16, kc16, turn.bl.s15to16(n, m, pc15, kc15, turn.bl.s14to15(n, m, pc14, kc14, h)))

def turn.bl.s13to17(+n: Re.Nums, +m: Mm.Buffers, +pc13: U32, +kc13: U32, h: Bl.Block(Turn.xs13(), n, m, pc13, kc13)) ->
  Bl.Block(Turn.xs17(), n, m, U32.add(U32.add(U32.add(U32.add(pc13, 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(kc13, 2), 0), 0), 0)):
  turn.bl.s14to17(n, m, U32.add(pc13, 4), U32.add(kc13, 2), turn.bl.s13to14(n, m, pc13, kc13, h))

def turn.bl.s12to18(+n: Re.Nums, +m: Mm.Buffers, +pc12: U32, +kc12: U32, h: Bl.Block(Turn.xs12(), n, m, pc12, kc12)) ->
  Bl.Block(Turn.xs18(), n, m, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc12, 4), 4), 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc12, 2), 2), 0), 0), 0), 0)):
  +pc13 = U32.add(pc12, 4)
  +kc13 = U32.add(kc12, 2)
  turn.bl.s17to18(n, m, U32.add(U32.add(U32.add(U32.add(pc13, 4), 4), 4), 4),
    U32.add(U32.add(U32.add(U32.add(kc13, 2), 0), 0), 0),
    turn.bl.s13to17(n, m, pc13, kc13, turn.bl.s12to13(n, m, pc12, kc12, h)))

def turn.bl.s4to18(+n: Re.Nums, +m: Mm.Buffers, +pc3: U32, +kc3: U32, h: Bl.Block(Turn.xs4(), n, m, U32.add(pc3, 4), U32.add(kc3, 2))) ->
  Bl.Block(Turn.xs18(), n, m, U32.add(pc3, 60),
    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), 4), 4), 2), 2), 2), 0), 0), 0), 0)):
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 2)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 2)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +kc7 = U32.add(kc6, 0)
  +pc8 = U32.add(pc7, 4)
  +kc8 = U32.add(kc7, 0)
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 2)
  +pc11 = U32.add(U32.add(pc9, 4), 4)
  +kc11 = U32.add(U32.add(kc9, 4), 4)
  +pc12 = U32.add(pc11, 4)
  +kc12 = U32.add(kc11, 2)
  +pc18 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc12, 4), 4), 4), 4), 4), 4)
  +kc18 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc12, 2), 2), 0), 0), 0), 0)
  +epc18 : {pc18 == U32.add(pc3, 60) : U32} =
    Gr.eq([], [pc3], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{60}}, {==})
  block.norm.pc(Turn.xs18(), n, m, pc18, U32.add(pc3, 60), kc18, epc18,
    turn.bl.s12to18(n, m, pc12, kc12, turn.bl.s11to12(n, m, pc11, kc11, turn.bl.s9to11(n, m, pc9, kc9,
      turn.bl.s8to9(n, m, pc8, kc8, turn.bl.s7to8(n, m, pc7, kc7, turn.bl.s6to7(n, m, pc6, kc6,
        turn.bl.s5to6(n, m, pc5, kc5, turn.bl.s4to5(n, m, pc4, kc4, h)))))))))

def turn.bl.s3to18(+n: Re.Nums, +m: Mm.Buffers, +pc3: U32, +kc3: U32, h: Bl.Block(Turn.xs3(), n, m, pc3, kc3)) ->
  Bl.Block(Turn.xs18(), n, m, U32.add(pc3, 60),
    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), 4), 4), 2), 2), 2), 0), 0), 0), 0)):
  turn.bl.s4to18(n, m, pc3, kc3, turn.bl.s3to4(n, m, pc3, kc3, h))

def num.re.lo(+n: Re.Nums, +k: Nat, +xl: U32, +xh: U32, h: Re.Is(n, Nt.Wd.num{k}, xl, xh)) -> {xl == U32.from_nat(k) : U32}:
  Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.from_nat(k)}), U32.from_nat(k), re.is.lo(n, Nt.Wd.num{k}, xl, xh, h), num.k(n, U32.from_nat(k)))

def num.re.hi(+n: Re.Nums, +k: Nat, +xl: U32, +xh: U32, h: Re.Is(n, Nt.Wd.num{k}, xl, xh)) -> {xh == 0 : U32}:
  Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{0}), 0, re.is.hi(n, Nt.Wd.num{k}, xl, xh, h), num.k(n, 0))

def mem0.slot.lo(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +out_a: Nat, +out_len: Nat, +w0: U32, +w1: U32,
  hw: St.Words(ws, n, m, 1, 0n), r0: F.At(m, 1, 0, w0), r1: F.At(m, 1, 1, w1),
  eg: {Nt.Mem.get(ws, 0n) == Nt.Wd.slot{out_a, out_len} : Nt.Wd}) -> {w0 == Cd.Low8(out_a) : U32}:
  K.p2.fst({w0 == Cd.Low8(out_a) : U32}, {w1 == U32.from_nat(out_len) : U32}, mem0.slot.reads(ws, n, m, out_a, out_len, w0, w1, hw, r0, r1, eg))

def mem0.slot.hi(+ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +out_a: Nat, +out_len: Nat, +w0: U32, +w1: U32,
  hw: St.Words(ws, n, m, 1, 0n), r0: F.At(m, 1, 0, w0), r1: F.At(m, 1, 1, w1),
  eg: {Nt.Mem.get(ws, 0n) == Nt.Wd.slot{out_a, out_len} : Nt.Wd}) -> {w1 == U32.from_nat(out_len) : U32}:
  K.p2.snd({w0 == Cd.Low8(out_a) : U32}, {w1 == U32.from_nat(out_len) : U32}, mem0.slot.reads(ws, n, m, out_a, out_len, w0, w1, hw, r0, r1, eg))

# LAW: after Rt.run returns status 0 with valid output bytes in mem[0], Turn.out halts with those bytes
def turn.after.run.halt(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +out: Re.Bs(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n), +hpg1: Li.Le(1n, pg),
  +hread: {Nt.Mem.read(ws, pg, Nt.Mem.get(ws, 0n)) == Some{out} : Maybe<&2, Re.Bs()>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, [w_len, w_adr, Nt.Wd.num{0n}], Nil{}, bank, m),
  hbl: Bl.Block(Turn.tail(), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnHalt.at(9n, c, qs, out, most):
  +pc10 = U32.add(pc, 4)
  +kc10 = U32.add(kc, 4)
  +pc11 = U32.add(pc10, 4)
  +kc11 = U32.add(kc10, 4)
  +pc12 = U32.add(pc11, 4)
  +kc12 = U32.add(kc11, 2)
  +pc16 = U32.add(U32.add(U32.add(U32.add(pc12, 4), 4), 4), 4)
  +kc16 = U32.add(U32.add(U32.add(U32.add(kc12, 2), 2), 0), 0)
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{0n}]
  +fp = Fr.Fp(0n, top, bank)
  +h3_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +h4_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{4n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  with.split1(TurnHalt.at(9n, c, qs, out, most), Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Turn.xs10(), n, m, pc, kc, 4, {==}, hbl, hbl9 => h10 =>
    with.split1(TurnHalt.at(9n, c, qs, out, most), Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Turn.xs11(), n, m, pc10, kc10, 4, {==}, h10, hbl10 => h11 =>
      with.split1(TurnHalt.at(9n, c, qs, out, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Turn.xs12(), n, m, pc11, kc11, 2, {==}, h11, hbl11 => h12 =>
        with.split1(TurnHalt.at(9n, c, qs, out, most), Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}, Turn.xs17(), n, m, pc16, kc16, 0, {==},
          turn.bl.s12to16(n, m, pc12, kc12, h12), hbl16 => _ =>
          turn.load.out.cps(TurnHalt.at(9n, c, qs, out, most), n, top, two, ws, gs_r, pg, cap, ok, vs, bank,
            c, m, pc, kc, acc, gs, xs, qs, most, htop5, hgs, {==}, hpg1, r5, hinv, hbl9, hbl10, hat,
            +k1 => +m1 => +w0 => +w1 => +w2 => hk1 => r0_1 => r1_1 => +s3_1 => _ => r5_1 => +hinv1 => hloc3_1 => hloc4_1 => hat1 =>
              turn.test.eq.cps(TurnHalt.at(9n, c, qs, out, most), True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{0n}, 0, 0, 20, Nil{},
                Md.Steps(k1, c, most), m1, pc11, kc11, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_1, hinv1,
                Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}}], n, m, m1, pc11, kc11, s3_1, hbl11), hat1,
                +k2 => +m2 => +xl => +xh => +ws2 => hk2 => +lw2 => +hrw => +s3_2 => r5_2 => +hinv2 => hat2 =>
                  +exl = num.re.lo(n, 0n, xl, xh, hrw)
                  +exh = num.re.hi(n, 0n, xl, xh, hrw)
                  +hat2_j : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                    (%exl : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                     %exh : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(xl, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                     hat2)
                  +hroom1 = inv.room(n, top, two, s, vs, Nil{}, bank, m1, hinv1)
                  +hfit3 = Fr.room.fits(m1, top, Nat.add(fp, 3n), hroom1, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top))
                  +hfit4 = Fr.room.fits(m1, top, Nat.add(fp, 4n), hroom1, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
                  +hge6_3 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
                  +hge6_4 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
                  +hloc3_2 = St.holds.low(ws2, m1, m2, 0, St.At(Nat.add(fp, 3n)), w0, w1, lw2, St.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), St.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3_1)
                  +hloc4_2 = St.holds.low(ws2, m1, m2, 0, St.At(Nat.add(fp, 4n)), w1, w2, lw2, St.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), St.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4_1)
                  +r0_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, 0), Me.Read(m1, 1, 0), Some{w0}, Lo.other(ws2, m1, m2, 1, 0, lw2, {==}), r0_1)
                  +r1_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, 1), Me.Read(m1, 1, 1), Some{w1}, Lo.other(ws2, m1, m2, 1, 1, lw2, {==}), r1_1)
                  +hmem2 = inv.mem(n, top, two, ws, gs_r, pg, cap, ok, vs, Nil{}, bank, m2, hinv2)
                  +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
                  +epc16 : {pc16 == U32.add(pc11, 20) : U32} =
                    Gr.eq([], [pc11], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{20}}, {==})
                  mem.read.split(TurnHalt.at(9n, c, qs, out, most), ws, pg, Nt.Mem.get(ws, 0n), out, hread,
                    +out_a => +out_len => +eg0 => hhb => hmb =>
                      +ew0 = mem0.slot.lo(ws, n, m2, out_a, out_len, w0, w1, hmem2, r0_2, r1_2, eg0)
                      +ew1 = mem0.slot.hi(ws, n, m2, out_a, out_len, w0, w1, hmem2, r0_2, r1_2, eg0)
                      halt.pre(4n, 5n, c, k1, qs, out, most, hk1, halt.pre(2n, 3n, Md.Steps(k1, c, most), k2, qs, out, most, hk2,
                        turn.host.halt(n, top, two, ws, gs_r, pg, cap, ok, vs, bank, out_a, out_len, w1, w2, out, Nil{},
                          Md.Steps(k2, Md.Steps(k1, c, most), most), m2, U32.add(pc11, 20), kc16, acc, gs, xs, qs, most,
                          htop5, hhb, hmb, r5_2, hinv2,
                          (%ew0 : W.Holds(m2, 0, St.At(Nat.add(fp, 3n)), _, w1); hloc3_2),
                          (%ew1 : W.Holds(m2, 0, St.At(Nat.add(fp, 4n)), _, w2); hloc4_2),
                          Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}], n, m, m2, U32.add(pc11, 20), kc16, s3_all,
                            block.norm.pc([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{2}}], n, m, pc16, U32.add(pc11, 20), kc16, epc16, hbl16)),
                          hat2_j))))))))))

# LAW: after Rt.run returns status 1, Turn.out ends with out_of_memory
def turn.after.run.oom(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n), +hpg1: Li.Le(1n, pg),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, [w_len, w_adr, Nt.Wd.num{1n}], Nil{}, bank, m),
  hbl: Bl.Block(Turn.tail(), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnOom.at(11n, c, most):
  +pc10 = U32.add(pc, 4)
  +kc10 = U32.add(kc, 4)
  +pc11 = U32.add(pc10, 4)
  +kc11 = U32.add(kc10, 4)
  +pc12 = U32.add(pc11, 4)
  +kc12 = U32.add(kc11, 2)
  +pc13 = U32.add(pc12, 4)
  +kc13 = U32.add(kc12, 2)
  +pc17 = U32.add(U32.add(U32.add(U32.add(pc13, 4), 4), 4), 4)
  +kc17 = U32.add(U32.add(U32.add(U32.add(kc13, 2), 0), 0), 0)
  +pc18 = U32.add(pc17, 4)
  +kc18 = U32.add(kc17, 0)
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{1n}]
  +fp = Fr.Fp(0n, top, bank)
  +h3_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  with.split1(TurnOom.at(11n, c, most), Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Turn.xs10(), n, m, pc, kc, 4, {==}, hbl, hbl9 => h10 =>
    with.split1(TurnOom.at(11n, c, most), Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Turn.xs11(), n, m, pc10, kc10, 4, {==}, h10, hbl10 => h11 =>
      with.split1(TurnOom.at(11n, c, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Turn.xs12(), n, m, pc11, kc11, 2, {==}, h11, hbl11 => h12 =>
        with.split1(TurnOom.at(11n, c, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Turn.xs13(), n, m, pc12, kc12, 2, {==}, h12, hbl12 => h13 =>
          turn.load.out.cps(TurnOom.at(11n, c, most), n, top, two, ws, gs_r, pg, cap, ok, vs, bank,
            c, m, pc, kc, acc, gs, xs, qs, most, htop5, hgs, {==}, hpg1, r5, hinv, hbl9, hbl10, hat,
            +k1 => +m1 => +w0 => +w1 => +w2 => hk1 => _ => _ => +s3_1 => _ => r5_1 => +hinv1 => _ => _ => hat1 =>
              turn.test.eq.cps(TurnOom.at(11n, c, most), True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{1n}, 0, 0, 20, Nil{},
                Md.Steps(k1, c, most), m1, pc11, kc11, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_1, hinv1,
                Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}}], n, m, m1, pc11, kc11, s3_1, hbl11), hat1,
                +k2 => +m2 => +xl1 => +xh1 => _ => hk2 => _ => +hrw1 => +s3_2 => r5_2 => +hinv2 => hat2 =>
                  +exl1 = num.re.lo(n, 1n, xl1, xh1, hrw1)
                  +exh1 = num.re.hi(n, 1n, xl1, xh1, hrw1)
                  +hat2_n : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                    (%exl1 : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                     %exh1 : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(xl1, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                     hat2)
                  +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
                  turn.test.eq.cps(TurnOom.at(11n, c, most), True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{1n}, 1, 0, 24, Nil{},
                    Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, kc12, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_2, hinv2,
                    Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}], n, m, m2, pc12, kc12, s3_12, hbl12), hat2_n,
                    +k3 => +m3 => +xl2 => +xh2 => _ => hk3 => _ => +hrw2 => +s3_3 => r5_3 => +hinv3 => hat3 =>
                      +exl2 = num.re.lo(n, 1n, xl2, xh2, hrw2)
                      +exh2 = num.re.hi(n, 1n, xl2, xh2, hrw2)
                      +hat3_j : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, U32.add(pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                        (%exl2 : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, Mt.Next(True{}, U32.is_eq(_, 1) && U32.is_eq(0, 0), pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                         %exh2 : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, Mt.Next(True{}, U32.is_eq(xl2, 1) && U32.is_eq(_, 0), pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                         hat3)
                      +hcalm3 = inv.calm(n, top, two, s, vs, Nil{}, bank, m3, hinv3)
                      +hroom3 = inv.room(n, top, two, s, vs, Nil{}, bank, m3, hinv3)
                      +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
                      +epc18 : {pc18 == U32.add(pc12, 24) : U32} =
                        Gr.eq([], [pc12], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{24}}, {==})
                      oom.pre(4n, 7n, c, k1, most, hk1, oom.pre(2n, 5n, Md.Steps(k1, c, most), k2, most, hk2, oom.pre(2n, 3n, Md.Steps(k2, Md.Steps(k1, c, most), most), k3, most, hk3,
                        turn.stop5(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), n, m3, U32.add(pc12, 24), kc18,
                          U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, Nil{}, gs, xs, qs, most,
                          hcalm3, r5_3, fp0.nz(m3, top, bank, hroom3),
                          Bl.block.same3(Turn.xs18(), n, m, m3, U32.add(pc12, 24), kc18, s3_all,
                            block.norm.pc(Turn.xs18(), n, m, pc18, U32.add(pc12, 24), kc18, epc18,
                              turn.bl.s17to18(n, m, pc17, kc17, turn.bl.s13to17(n, m, pc13, kc13, h13)))),
                          hat3_j)))))))))))

# LAW: after Rt.run returns status 3 with valid request bytes in mem[0], Turn.out sends status 3 and jumps to Fn.turn()
def turn.after.run.ask(+n: Re.Nums, +top: Nat, +two: U32, +at_turn: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +bank: Bool, +q_out: Re.Bs(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n), +hpg1: Li.Le(1n, pg),
  +hpl_turn: Re.Place.at(n, Lk.Fn.turn(), at_turn),
  +hread: {Nt.Mem.read(ws, pg, Nt.Mem.get(ws, 0n)) == Some{q_out} : Maybe<&2, Re.Bs()>},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, [w_len, w_adr, Nt.Wd.num{3n}], Nil{}, bank, m),
  hbl: Bl.Block(Turn.tail(), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnAsk.at(15n, n, top, two, at_turn, bank, Nt.State{ws, gs_r, pg, cap, ok}, q_out, c, m, acc, gs, xs, qs, most):
  +pc10 = U32.add(pc, 4)
  +kc10 = U32.add(kc, 4)
  +pc11 = U32.add(pc10, 4)
  +kc11 = U32.add(kc10, 4)
  +pc12 = U32.add(pc11, 4)
  +kc12 = U32.add(kc11, 2)
  +pc13 = U32.add(pc12, 4)
  +kc13 = U32.add(kc12, 2)
  +pc14 = U32.add(pc13, 4)
  +kc14 = U32.add(kc13, 2)
  +pc15 = U32.add(pc14, 4)
  +kc15 = U32.add(kc14, 0)
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +vs : List<&2, Nt.Wd> = [w_len, w_adr, Nt.Wd.num{3n}]
  +fp = Fr.Fp(0n, top, bank)
  +h3_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +h4_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{4n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Turn.xs10(), n, m, pc, kc, 4, {==}, hbl, hbl9 => h10 =>
    with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Turn.xs11(), n, m, pc10, kc10, 4, {==}, h10, hbl10 => h11 =>
      with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Turn.xs12(), n, m, pc11, kc11, 2, {==}, h11, hbl11 => h12 =>
        with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Turn.xs13(), n, m, pc12, kc12, 2, {==}, h12, hbl12 => h13 =>
          with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}, Turn.xs14(), n, m, pc13, kc13, 2, {==}, h13, hbl13 => h14 =>
            with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}, Turn.xs15(), n, m, pc14, kc14, 0, {==}, h14, hbl14 => h15 =>
              with.split1(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}, Turn.xs16(), n, m, pc15, kc15, 0, {==}, h15, hbl15 => _ =>
                turn.load.out.cps(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), n, top, two, ws, gs_r, pg, cap, ok, vs, bank,
                  c, m, pc, kc, acc, gs, xs, qs, most, htop5, hgs, {==}, hpg1, r5, hinv, hbl9, hbl10, hat,
                  +k1 => +m1 => +w0 => +w1 => +w2 => hk1 => r0_1 => r1_1 => +s3_1 => +sm1 => r5_1 => +hinv1 => hloc3_1 => hloc4_1 => hat1 =>
                    turn.test.eq.cps(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{3n}, 0, 0, 20, Nil{},
                      Md.Steps(k1, c, most), m1, pc11, kc11, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_1, hinv1,
                      Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}}], n, m, m1, pc11, kc11, s3_1, hbl11), hat1,
                      +k2 => +m2 => +xl1 => +xh1 => +ws2 => hk2 => +lw2 => +hrw1 => +s3_2 => r5_2 => +hinv2 => hat2 =>
                        +exl1 = num.re.lo(n, 3n, xl1, xh1, hrw1)
                        +exh1 = num.re.hi(n, 3n, xl1, xh1, hrw1)
                        +hat2_n : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                          (%exl1 : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                           %exh1 : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, U32.is_eq(xl1, 0) && U32.is_eq(_, 0), pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                           hat2)
                        +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
                        turn.test.eq.cps(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), True{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{3n}, 1, 0, 24, Nil{},
                          Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, kc12, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_2, hinv2,
                          Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}], n, m, m2, pc12, kc12, s3_12, hbl12), hat2_n,
                          +k3 => +m3 => +xl2 => +xh2 => +ws3 => hk3 => +lw3 => +hrw2 => +s3_3 => r5_3 => +hinv3 => hat3 =>
                            +exl2 = num.re.lo(n, 3n, xl2, xh2, hrw2)
                            +exh2 = num.re.hi(n, 3n, xl2, xh2, hrw2)
                            +hat3_n : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc13, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                              (%exl2 : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, Mt.Next(True{}, U32.is_eq(_, 1) && U32.is_eq(0, 0), pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                               %exh2 : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, Mt.Next(True{}, U32.is_eq(xl2, 1) && U32.is_eq(_, 0), pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                               hat3)
                            +s3_13 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
                            turn.test.eq.cps(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), False{}, n, top, two, s, vs, bank, 2n, Nt.Wd.num{3n}, 3, 0, 16, Nil{},
                              Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc13, kc13, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_3, hinv3,
                              Bl.block.same3([Cd.Instr{Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}}], n, m, m3, pc13, kc13, s3_13, hbl13), hat3_n,
                              +k4 => +m4 => +xl3 => +xh3 => +ws4 => hk4 => +lw4 => +hrw3 => +s3_4 => r5_4 => +hinv4 => hat4 =>
                                +exl3 = num.re.lo(n, 3n, xl3, xh3, hrw3)
                                +exh3 = num.re.hi(n, 3n, xl3, xh3, hrw3)
                                +hat4_n : Aw.At(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, pc14, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                                  (%exl3 : Aw.At(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, Mt.Next(False{}, U32.is_eq(_, 3) && U32.is_eq(0, 0), pc13, 16), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                                   %exh3 : Aw.At(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, Mt.Next(False{}, U32.is_eq(xl3, 3) && U32.is_eq(_, 0), pc13, 16), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
                                   hat4)
                                +lw14 = Lo.join(ws2, List.append(&2, Lo.Low, ws3, ws4), m1, m2, m4, lw2, Lo.join(ws3, ws4, m2, m3, m4, lw3, lw4))
                                +ws14 = List.append(&2, Lo.Low, ws2, List.append(&2, Lo.Low, ws3, ws4))
                                +hroom1 = inv.room(n, top, two, s, vs, Nil{}, bank, m1, hinv1)
                                +hfit3 = Fr.room.fits(m1, top, Nat.add(fp, 3n), hroom1, Fr.local.lt.end(0n, top, bank, 3n, {==}, h4_top))
                                +hfit4 = Fr.room.fits(m1, top, Nat.add(fp, 4n), hroom1, Fr.local.lt.end(0n, top, bank, 4n, {==}, htop5))
                                +hge6_3 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
                                +hge6_4 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{4n}}, (Fr.fp.ge64(0n, top, bank), Unit{}), {==})
                                +hloc3_4 = St.holds.low(ws14, m1, m4, 0, St.At(Nat.add(fp, 3n)), w0, w1, lw14, St.at.far.lo(Nat.add(fp, 3n), hfit3, hge6_3), St.at.far.hi(Nat.add(fp, 3n), hfit3, hge6_3), hloc3_1)
                                +hloc4_4 = St.holds.low(ws14, m1, m4, 0, St.At(Nat.add(fp, 4n)), w1, w2, lw14, St.at.far.lo(Nat.add(fp, 4n), hfit4, hge6_4), St.at.far.hi(Nat.add(fp, 4n), hfit4, hge6_4), hloc4_1)
                                +r0_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 1, 0), Me.Read(m1, 1, 0), Some{w0}, Lo.other(ws14, m1, m4, 1, 0, lw14, {==}), r0_1)
                                +r1_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 1, 1), Me.Read(m1, 1, 1), Some{w1}, Lo.other(ws14, m1, m4, 1, 1, lw14, {==}), r1_1)
                                +hmem4 = inv.mem(n, top, two, ws, gs_r, pg, cap, ok, vs, Nil{}, bank, m4, hinv4)
                                +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_4, s3_13)
                                mem.read.split(TurnAsk.at(15n, n, top, two, at_turn, bank, s, q_out, c, m, acc, gs, xs, qs, most), ws, pg, Nt.Mem.get(ws, 0n), q_out, hread,
                                  +out_a => +out_len => +eg0 => hhb => hmb =>
                                    +ew0 = mem0.slot.lo(ws, n, m4, out_a, out_len, w0, w1, hmem4, r0_4, r1_4, eg0)
                                    +ew1 = mem0.slot.hi(ws, n, m4, out_a, out_len, w0, w1, hmem4, r0_4, r1_4, eg0)
                                    ask.pre(4n, 11n, n, top, two, at_turn, bank, s, q_out, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, sm1,
                                      ask.pre(2n, 9n, n, top, two, at_turn, bank, s, q_out, Md.Steps(k1, c, most), k2, m1, m2, acc, gs, xs, qs, most, hk2, s3_2, same_mem.low(ws2, m1, m2, lw2),
                                        ask.pre(2n, 7n, n, top, two, at_turn, bank, s, q_out, Md.Steps(k2, Md.Steps(k1, c, most), most), k3, m2, m3, acc, gs, xs, qs, most, hk3, s3_3, same_mem.low(ws3, m2, m3, lw3),
                                          ask.pre(2n, 5n, n, top, two, at_turn, bank, s, q_out, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), k4, m3, m4, acc, gs, xs, qs, most, hk4, s3_4, same_mem.low(ws4, m3, m4, lw4),
                                            turn.host.ask.jump(n, top, two, at_turn, ws, gs_r, pg, cap, ok, vs, bank, out_a, out_len, w1, w2, q_out,
                                              Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, pc14, kc14, acc, gs, xs, qs, most,
                                              htop5, hgs, h3_top, hpl_turn, hhb, hmb, r5_4, hinv4,
                                              (%ew0 : W.Holds(m4, 0, St.At(Nat.add(fp, 3n)), _, w1); hloc3_4),
                                              (%ew1 : W.Holds(m4, 0, St.At(Nat.add(fp, 4n)), _, w2); hloc4_4),
                                              Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(3n), Cd.Local(4n), 0, Cd.Word32.k{3}}], n, m, m4, pc14, kc14, s3_all, hbl14),
                                              Bl.block.same3([Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.fn{Lk.Fn.turn()}}], n, m, m4, pc15, kc15, s3_all, hbl15),
                                              hat4_n)))))))))))))))))

# LAW: after Rt.run returns any status word whose (lo, hi) != (0,0), (1,0), (3,0), Turn.out ends with no_result (Stop 6)
def turn.after.run.none(+n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +w_len: Nt.Wd, +w_adr: Nt.Wd, +w_st: Nt.Wd, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n), +hpg1: Li.Le(1n, pg),
  hne0: @+xl: U32 -> @+xh: U32 -> Re.Is(n, w_st, xl, xh) -> {U32.is_eq(xl, 0) && U32.is_eq(xh, 0) == False{} : Bool},
  hne1: @+xl: U32 -> @+xh: U32 -> Re.Is(n, w_st, xl, xh) -> {U32.is_eq(xl, 1) && U32.is_eq(xh, 0) == False{} : Bool},
  hne3: @+xl: U32 -> @+xh: U32 -> Re.Is(n, w_st, xl, xh) -> {U32.is_eq(xl, 3) && U32.is_eq(xh, 0) == False{} : Bool},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, [w_len, w_adr, w_st], Nil{}, bank, m),
  hbl: Bl.Block(Turn.tail(), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnTrap.at(13n, c, most):
  +pc10 = U32.add(pc, 4)
  +kc10 = U32.add(kc, 4)
  +pc11 = U32.add(pc10, 4)
  +kc11 = U32.add(kc10, 4)
  +pc12 = U32.add(pc11, 4)
  +kc12 = U32.add(kc11, 2)
  +pc13 = U32.add(pc12, 4)
  +kc13 = U32.add(kc12, 2)
  +pc14 = U32.add(pc13, 4)
  +kc14 = U32.add(kc13, 2)
  +pc17 = U32.add(U32.add(U32.add(pc14, 4), 4), 4)
  +kc17 = U32.add(U32.add(U32.add(kc14, 0), 0), 0)
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +vs : List<&2, Nt.Wd> = [w_len, w_adr, w_st]
  +fp = Fr.Fp(0n, top, bank)
  +h3_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  with.split1(TurnTrap.at(13n, c, most), Ma.Op.load{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{3}, Turn.xs10(), n, m, pc, kc, 4, {==}, hbl, hbl9 => h10 =>
    with.split1(TurnTrap.at(13n, c, most), Ma.Op.load{}, Cd.Const(4, 0), Cd.Zero(), 0, Cd.Word32.k{4}, Turn.xs11(), n, m, pc10, kc10, 4, {==}, h10, hbl10 => h11 =>
      with.split1(TurnTrap.at(13n, c, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}, Turn.xs12(), n, m, pc11, kc11, 2, {==}, h11, hbl11 => h12 =>
        with.split1(TurnTrap.at(13n, c, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}, Turn.xs13(), n, m, pc12, kc12, 2, {==}, h12, hbl12 => h13 =>
          with.split1(TurnTrap.at(13n, c, most), Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}, Turn.xs14(), n, m, pc13, kc13, 2, {==}, h13, hbl13 => h14 =>
            with.split1(TurnTrap.at(13n, c, most), Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}, Turn.xs18(), n, m, pc17, kc17, 0, {==},
              turn.bl.s14to17(n, m, pc14, kc14, h14), hbl17 => _ =>
              turn.load.out.cps(TurnTrap.at(13n, c, most), n, top, two, ws, gs_r, pg, cap, ok, vs, bank,
                c, m, pc, kc, acc, gs, xs, qs, most, htop5, hgs, {==}, hpg1, r5, hinv, hbl9, hbl10, hat,
                +k1 => +m1 => _ => _ => _ => hk1 => _ => _ => +s3_1 => _ => r5_1 => +hinv1 => _ => _ => hat1 =>
                  turn.test.eq.cps(TurnTrap.at(13n, c, most), True{}, n, top, two, s, vs, bank, 2n, w_st, 0, 0, 20, Nil{},
                    Md.Steps(k1, c, most), m1, pc11, kc11, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_1, hinv1,
                    Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(0, 0), 0, Cd.Word32.k{20}}], n, m, m1, pc11, kc11, s3_1, hbl11), hat1,
                    +k2 => +m2 => +xl1 => +xh1 => _ => hk2 => _ => +hrw1 => +s3_2 => r5_2 => +hinv2 => hat2 =>
                      +hat2_n : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                        (%hne0(xl1)(xh1)(hrw1) : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, Mt.Next(True{}, _, pc11, 20), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs); hat2)
                      +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
                      turn.test.eq.cps(TurnTrap.at(13n, c, most), True{}, n, top, two, s, vs, bank, 2n, w_st, 1, 0, 24, Nil{},
                        Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc12, kc12, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_2, hinv2,
                        Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(2n), Cd.Const(1, 0), 0, Cd.Word32.k{24}}], n, m, m2, pc12, kc12, s3_12, hbl12), hat2_n,
                        +k3 => +m3 => +xl2 => +xh2 => _ => hk3 => _ => +hrw2 => +s3_3 => r5_3 => +hinv3 => hat3 =>
                          +hat3_n : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc13, U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                            (%hne1(xl2)(xh2)(hrw2) : Aw.At(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, Mt.Next(True{}, _, pc12, 24), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs); hat3)
                          +s3_13 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
                          turn.test.eq.cps(TurnTrap.at(13n, c, most), False{}, n, top, two, s, vs, bank, 2n, w_st, 3, 0, 16, Nil{},
                            Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), m3, pc13, kc13, acc, gs, xs, qs, most, hgs, h3_top, {==}, r5_3, hinv3,
                            Bl.block.same3([Cd.Instr{Ma.Op.eq{}, Cd.Local(2n), Cd.Const(3, 0), 0, Cd.Word32.k{16}}], n, m, m3, pc13, kc13, s3_13, hbl13), hat3_n,
                            +k4 => +m4 => +xl3 => +xh3 => _ => hk4 => _ => +hrw3 => +s3_4 => r5_4 => +hinv4 => hat4 =>
                              +hat4_j : Aw.At(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, U32.add(pc13, 16), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
                                (%hne3(xl3)(xh3)(hrw3) : Aw.At(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), m4, Mt.Next(False{}, _, pc13, 16), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs); hat4)
                              +hcalm4 = inv.calm(n, top, two, s, vs, Nil{}, bank, m4, hinv4)
                              +hroom4 = inv.room(n, top, two, s, vs, Nil{}, bank, m4, hinv4)
                              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_4, s3_13)
                              +epc17 : {pc17 == U32.add(pc13, 16) : U32} =
                                Gr.eq([], [pc13], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{16}}, {==})
                              trap.pre(4n, 9n, c, k1, most, hk1, trap.pre(2n, 7n, Md.Steps(k1, c, most), k2, most, hk2, trap.pre(2n, 5n, Md.Steps(k2, Md.Steps(k1, c, most), most), k3, most, hk3,
                                trap.pre(2n, 3n, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), k4, most, hk4,
                                  turn.stop6(Md.Steps(k4, Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), most), n, m4, U32.add(pc13, 16), kc17,
                                    U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, Nil{}, gs, xs, qs, most,
                                    hcalm4, r5_4, fp0.nz(m4, top, bank, hroom4),
                                    Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}], n, m, m4, U32.add(pc13, 16), kc17, s3_all,
                                      block.norm.pc([Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}], n, m, pc17, U32.add(pc13, 16), kc17, epc17, hbl17)),
                                    hat4_j)))))))))))))))

# Extracting Bl.Block for Turn.out() from linked code at at_turn + 1
# ------------------------------------------------------------------

def out.block.cast(+o: Cd.Out, +xs_out: List<&2, Cd.Instr>, +xs: List<&2, Cd.Instr>,
  +cnt: U32, +top: Nat, +f: Nt.Fn, +arity: Nat, +off: U32,
  +n: Re.Nums, +m: Mm.Buffers, +at_f: U32,
  eo: {o == Cd.Out{cnt, top, xs} : Cd.Out},
  eq_xs: {xs == xs_out : List<&2, Cd.Instr>},
  ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, xs)) : U32},
  eoff: {U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n) == off : U32},
  hc: De.Code(De.Link.words(La.Body.ws(Cd.Out.body(o, f, arity)), n, Nil{}), m, at_f)) ->
  Bl.Block(xs_out, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), off)):
  %eq_xs : Bl.Block(_, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), off))
  %eoff : Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), _))
  K.p2.snd(F.At(m, 3, at_f, U32.from_nat(arity)),
    Bl.Block(xs, n, m, U32.add(at_f, 1), U32.add(U32.add(at_f, 1), U32.shln(U32.from_nat(List.length(&2, Cd.Instr, xs)), 2n))),
    La.out.body.block(cnt, top, xs, f, arity, n, m, at_f, ecnt,
      (%eo : De.Code(De.Link.words(La.Body.ws(Cd.Out.body(_, f, arity)), n, Nil{}), m, at_f); hc)))

# LAW: De.Code of Cd.Out.body(Turn.out(), Fn.turn(), 0n) at at_turn yields Bl.Block(Out.xs(Turn.out()), ..., at_turn + 1, at_turn + 77)
def turn.out.block(+n: Re.Nums, +m: Mm.Buffers, +at_turn: U32,
  hc: De.Code(De.Link.words(La.Body.ws(Cd.Out.body(Lk.Turn.out(), Lk.Fn.turn(), 0n)), n, Nil{}), m, at_turn)) ->
  Bl.Block(Out.xs(Lk.Turn.out()), n, m, U32.add(at_turn, 1), U32.add(U32.add(at_turn, 1), 76)):
  out.block.cast(Lk.Turn.out(), Out.xs(Lk.Turn.out()), Turn.xs0(), 19, 5n, Lk.Fn.turn(), 0n, 76, n, m, at_turn,
    turn.out.eq(), turn.xs0.out.eq(), turn.xs0.cnt.eq(), turn.xs0.shln.eq(), hc)

# Full single-turn simulation of Turn.out()
# -----------------------------------------

# LAW: when ins == Nil{}, Turn.out() immediately yields with List.reverse(qs)
def turn.yield(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, Nil{}, qs)) ->
  TurnYield.at(3n, c, qs, most):
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  with.split1(TurnYield.at(3n, c, qs, most), Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => _ =>
    Hs.serve.input.yield(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 0, 0, gs, qs, most,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 1, 0, 0, 0, 0, gs, Nil{}, qs, most,
        hcalm, r5, fp0.nz(m, top, bank, hroom), hat,
        +m1 => +ws0 => l0 =>
          host.zero.ins(Nil{}, n, m1, pc, kc, U32.from_nat(fp),
            Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}], n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl0)))))

# LAW: when ins == Con{x, rest} with len(x) >= 2^32, Turn.out() immediately OOMs in <= 3 steps
def turn.input.oom(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +bank: Bool,
  +x: Re.Bs(), +rest: Md.Bytes(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hno: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == False{} : Bool},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, Con{x, rest}, qs)) ->
  TurnOom.at(3n, c, most):
  (hcalm, (+hroom, _)) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  with.split1(TurnOom.at(3n, c, most), Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => _ =>
    Hs.serve.input.oom(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 0, 0, gs, x, rest, qs, most, hno,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 1, 0, 0, 0, 0, gs, Con{x, rest}, qs, most,
        hcalm, r5, fp0.nz(m, top, bank, hroom), hat,
        +m1 => +ws0 => l0 =>
          host.zero.ins(Nil{}, n, m1, pc, kc, U32.from_nat(fp),
            Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}], n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl0)))))

# Helper: instr 0 for Con{x, rest} — handles both x = Nil{} (consumes input, word 4 = 0) and non-empty x (short query, keeps Con{x, rest}, word 4 = len)
def turn.instr0.go(-R: Type, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +bank: Bool, +q: Nat, x: Re.Bs(), +rest: Md.Bytes(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hsz1: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  nz: Ov.Yes(U32.is_ne(U32.from_nat(Fr.Fp(0n, top, bank)), 0)),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  hsrv: Hs.HostServed(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, 1, 0, 0, gs, Con{x, rest}, qs, most),
  go: @+k: Nat -> @+m1: Mm.Buffers -> L.Le(k, 3n) -> @+s3: Bl.Same3(m, m1) -> @+sm: SameMem(m, m1) ->
    Ov.Reads(m1, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))) -> Ov.Reads(m1, 0, 5, 0) ->
    @+hinv1: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m1) ->
    Aw.At(Md.Steps(k, c, most), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) -> R) -> R:
  match x hlen_fit hsrv go:
    case Nil{} _ hsrv0 g0:
      +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
      +fp = Fr.Fp(0n, top, bank)
      +alt = Fr.Alt(0n, top, bank)
      with.input.empty(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs, most,
        turn.input.empty(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs, most, q, hsz1, nz, hsrv0),
        +k1 => +m1 => +ws1 => hk1 => +lw1 => hcalm1 => r4c1 => r5_1 => hat1 =>
          g0(k1)(m1)(hk1)(Bl.same3.low(ws1, m, m1, lw1))(same_mem.low(ws1, m, m1, lw1))(r4c1)(r5_1)(Sp.inv.low(n, top, two, s, Nil{}, Nil{}, bank, ws1, m, m1, lw1, hgs, K.le.of_zero(top), {==}, hcalm1, hinv))(hat1))
    case Con{+b0, +xr} +hfit1 hsrv0 g0:
      +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
      +fp = Fr.Fp(0n, top, bank)
      +alt = Fr.Alt(0n, top, bank)
      +len1 : Nat = 1n+List.length(&2, Word(8n), xr)
      +hlt0 : {U32.is_lt(0, U32.from_nat(len1)) == True{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(len1), Gr.U(len1), N.u32.from(len1)) : {U32.is_lt(0, _) == True{} : Bool};
         Nu.lt.yes(0n, len1, {==}, hfit1, K.le.of_zero(List.length(&2, Word(8n), xr))))
      +hfits1 = Equal.trans(Bool, Sv.Spirv.input.fits(len1), N.fits(32n, len1), True{}, Rf.fits.u32.nat(len1), hfit1)
      with.input.short(R, c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, Con{b0, xr}, gs, rest, qs, most,
        Hs.serve.input.short(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 0, 0, gs, Con{b0, xr}, rest, qs, most, nz, hfits1, hlt0, hsrv0),
        +k1 => +m1 => +ws1 => hk1 => +lw1 => hcalm1 => r4c1 => r5_1 => hat1 =>
          g0(k1)(m1)(hk1)(Bl.same3.low(ws1, m, m1, lw1))(same_mem.low(ws1, m, m1, lw1))(r4c1)(r5_1)(Sp.inv.low(n, top, two, s, Nil{}, Nil{}, bank, ws1, m, m1, lw1, hgs, K.le.of_zero(top), {==}, hcalm1, hinv))(hat1))

def turn.instr0.hd.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl0: Bl.Block([Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}], n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, Con{x, rest}, qs),
  go: @+k: Nat -> @+m1: Mm.Buffers -> L.Le(k, 3n) -> @+s3: Bl.Same3(m, m1) -> @+sm: SameMem(m, m1) ->
    Ov.Reads(m1, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))) -> Ov.Reads(m1, 0, 5, 0) ->
    @+hinv1: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m1) ->
    Aw.At(Md.Steps(k, c, most), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) -> R) -> R:
  (hcalm, (+hroom, ((_, (_, ((+q, (_, (_, (+hsz1, _)))), _))), _))) = hinv
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +nz = fp0.nz(m, top, bank, hroom)
  turn.instr0.go(R, n, top, two, ws, gs_r, pg, cap, ok, bank, q, x, rest, c, m, pc, acc, gs, qs, most, hgs, hsz1, nz, hinv, hlen_fit,
    Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, 1, 0, 0, 0, 0, gs, Con{x, rest}, qs, most,
      hcalm, r5, nz, hat,
      +m1 => +ws0 => l0 =>
        host.zero.ins(Nil{}, n, m1, pc, kc, U32.from_nat(fp),
          Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}], n, m, m1, pc, kc, Bl.same3.low(ws0, m, m1, l0), hbl0))),
    go)

def turn.instr0.cps(-R: Type, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(),
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, Con{x, rest}, qs),
  go: @+k: Nat -> @+m1: Mm.Buffers -> L.Le(k, 3n) -> @+s3: Bl.Same3(m, m1) -> @+sm: SameMem(m, m1) ->
    Ov.Reads(m1, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))) -> Ov.Reads(m1, 0, 5, 0) ->
    @+hinv1: Sp.Inv(n, top, two, Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m1) ->
    Aw.At(Md.Steps(k, c, most), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) -> R) -> R:
  with.split1(R, Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => _ =>
    turn.instr0.hd.cps(R, n, top, two, ws, gs_r, pg, cap, ok, bank, x, rest, c, m, pc, kc, acc, gs, qs, most, hgs, hlen_fit, r5, hinv, hbl0, hat, go))

# Phase 1: instrs 0..2 -> calls Rt.alloc(len) at sp = 1
def turn.to.alloc.hd.cps(-R: Type, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(), +at_alloc: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_alloc: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl0: Bl.Block([Cd.Instr{Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}}], n, m, pc, kc),
  hbl1: Bl.Block([Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, U32.add(pc, 4), U32.add(kc, 4)),
  hbl2: Bl.Block([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}}], n, m, U32.add(U32.add(pc, 4), 4), U32.add(U32.add(kc, 4), 0)),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, Con{x, rest}, qs),
  go: @+k: Nat -> @+m3: Mm.Buffers -> L.Le(k, 7n) -> @+s3: Bl.Same3(m, m3) -> @+sm: SameMem(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    @+hinv3: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(pc, 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}], False{}, m3) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(at_alloc, 1),
      U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) -> R) -> R:
  +pc1 = U32.add(pc, 4)
  +kc1 = U32.add(kc, 4)
  +pc2 = U32.add(pc1, 4)
  +kc2 = U32.add(kc1, 0)
  +two = U32.mul(2, U32.from_nat(top))
  +s : Nt.State = Nt.State{ws, gs_r, pg, cap, ok}
  +len = List.length(&2, Word(8n), x)
  +ins1 = Bool.pick(Md.Bytes(), Nat.is_eq(len, 0n), rest, Con{x, rest})
  +h1_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  turn.instr0.hd.cps(R, n, top, two, ws, gs_r, pg, cap, ok, bank, x, rest, c, m, pc, kc, acc, gs, qs, most, hgs, hlen_fit, r5, hinv, hbl0, hat,
    +k1 => +m1 => hk1 => +s3_1 => +sm1 => r4c1 => r5_1 => +hinv1 => hat1 =>
      turn.move.ans.cps(R, n, top, two, s, bank, len, Nil{}, Md.Steps(k1, c, most), m1, pc1, kc1, acc, gs, ins1, qs, most,
        htop5, hgs, hlen_fit, r4c1, r5_1, hinv1,
        Bl.block.same3([Cd.Instr{Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, m1, pc1, kc1, s3_1, hbl1), hat1,
        +k2 => +m2 => hk2 => +s3_2 => +sm2 => r5_2 => +hinv2 => hat2 =>
          +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
          +sm_12 = same_mem.trans(m, m1, m2, sm1, sm2)
          turn.call.one.cps(R, n, top, s, [Nt.Wd.num{len}], Nil{}, bank, 0n, Nt.Wd.num{len}, Rt.Rt.alloc(), at_alloc, 1, Nil{},
            Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, gs, ins1, qs, most,
            htop, htop5, hgs, h1_top, h1_top, {==}, hpl_alloc, {==}, r5_2, Unit{}, hinv2,
            Bl.block.same3([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}}], n, m, m2, pc2, kc2, s3_12, hbl2), hat2,
            +k3 => +m3 => hk3 => +s3_3 => +sm3 => r5_3 => +hinv3 => hat3 =>
              +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_3, s3_12)
              +sm_all = same_mem.trans(m, m2, m3, sm_12, sm3)
              +k_tot = Nat.add(k1, Nat.add(k2, k3))
              +ec_tot : {Md.Steps(k_tot, c, most) == Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
                Equal.trans(Md.Cfg, Md.Steps(k_tot, c, most), Md.Steps(Nat.add(k2, k3), Md.Steps(k1, c, most), most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most),
                  Hs.steps.add(k1, Nat.add(k2, k3), c, most), Hs.steps.add(k2, k3, Md.Steps(k1, c, most), most))
              go(k_tot)(m3)(le.add(k1, 3n, Nat.add(k2, k3), 4n, hk1, le.add(k2, 2n, k3, 2n, hk2, hk3)))(s3_all)(sm_all)(r5_3)(hinv3)(
                %Equal.sym(Md.Cfg, Md.Steps(k_tot, c, most), Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most), ec_tot) :
                  Aw.At(_, m3, U32.add(at_alloc, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, two, acc, gs, ins1, qs); hat3))))

def turn.to.alloc.cps(-R: Type, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(), +at_alloc: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_alloc: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, Con{x, rest}, qs),
  go: @+k: Nat -> @+m3: Mm.Buffers -> L.Le(k, 7n) -> @+s3: Bl.Same3(m, m3) -> @+sm: SameMem(m, m3) -> Ov.Reads(m3, 0, 5, 0) ->
    @+hinv3: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(pc, 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}], False{}, m3) ->
    Aw.At(Md.Steps(k, c, most), m3, U32.add(at_alloc, 1),
      U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) -> R) -> R:
  +pc1 = U32.add(pc, 4)
  +kc1 = U32.add(kc, 4)
  +pc2 = U32.add(pc1, 4)
  +kc2 = U32.add(kc1, 0)
  with.split1(R, Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => h1 =>
    with.split1(R, Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs2(), n, m, pc1, kc1, 0, {==}, h1, hbl1 => h2 =>
      with.split1(R, Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}, Turn.xs3(), n, m, pc2, kc2, 2, {==}, h2, hbl2 => _ =>
        turn.to.alloc.hd.cps(R, n, top, ws, gs_r, pg, cap, ok, bank, x, rest, at_alloc, c, m, pc, kc, acc, gs, qs, most,
          htop, htop5, hgs, hlen_fit, hpl_alloc, r5, hinv, hbl0, hbl1, hbl2, hat, go))))

# LAW: from pc3 when Rt.alloc returned Wd.none{}, Turn.out ends with out_of_memory (Stop 5) in <= 5 steps
def turn.after.alloc.oom(+n: Re.Nums, +top: Nat, +two: U32,
  +s_alloc: Nt.State, +len: Nat, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs_a: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s_alloc)), 8n),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, two, s_alloc, [Nt.Wd.num{len}, Nt.Wd.none{}], Nil{}, bank, m),
  hbl3: Bl.Block(Turn.xs3(), n, m, pc3, kc3),
  hat: Aw.At(c, m, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs)) ->
  TurnOom.at(5n, c, most):
  +fp = Fr.Fp(0n, top, bank)
  +h2_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +kc18 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0), 2), 4), 4), 2), 2), 2), 0), 0), 0), 0)
  with.split1(TurnOom.at(5n, c, most), Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}, Turn.xs4(), n, m, pc3, kc3, 2, {==}, hbl3, hbl3_hd => hbl4 =>
    turn.test.eq.cps(TurnOom.at(5n, c, most), True{}, n, top, two, s_alloc, [Nt.Wd.num{len}, Nt.Wd.none{}], bank, 1n, Nt.Wd.none{}, 4294967295, 4294967295, 60, Nil{},
      c, m, pc3, kc3, acc, gs, xs, qs, most, hgs_a, h2_top, {==}, r5, hinv, hbl3_hd, hat,
      +k2 => +m2 => +xl => +xh => _ => hk2 => _ => +hrw => +s3_2 => r5_2 => +hinv2 => hat2 =>
        +exl = re.is.lo(n, Nt.Wd.none{}, xl, xh, hrw)
        +exh = re.is.hi(n, Nt.Wd.none{}, xl, xh, hrw)
        +exl1 : {xl == 4294967295 : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{4294967295}), 4294967295, exl, num.k(n, 4294967295))
        +exh1 : {xh == 4294967295 : U32} = Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{4294967295}), 4294967295, exh, num.k(n, 4294967295))
        +hat2_j : Aw.At(Md.Steps(k2, c, most), m2, U32.add(pc3, 60), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs) =
          (%exl1 : Aw.At(Md.Steps(k2, c, most), m2, Mt.Next(True{}, U32.is_eq(_, 4294967295) && U32.is_eq(4294967295, 4294967295), pc3, 60), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
           %exh1 : Aw.At(Md.Steps(k2, c, most), m2, Mt.Next(True{}, U32.is_eq(xl, 4294967295) && U32.is_eq(_, 4294967295), pc3, 60), U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, gs, xs, qs);
           hat2)
        +hcalm2 = inv.calm(n, top, two, s_alloc, [Nt.Wd.num{len}, Nt.Wd.none{}], Nil{}, bank, m2, hinv2)
        +hroom2 = inv.room(n, top, two, s_alloc, [Nt.Wd.num{len}, Nt.Wd.none{}], Nil{}, bank, m2, hinv2)
        oom.pre(2n, 3n, c, k2, most, hk2,
          turn.stop5(Md.Steps(k2, c, most), n, m2, U32.add(pc3, 60), kc18,
            U32.from_nat(fp), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, acc, Nil{}, gs, xs, qs, most,
            hcalm2, r5_2, fp0.nz(m2, top, bank, hroom2),
            Bl.block.same3(Turn.xs18(), n, m, m2, U32.add(pc3, 60), kc18, s3_2, turn.bl.s4to18(n, m, pc3, kc3, hbl4)), hat2_j))))

# LAW: when Rt.alloc returns Wd.none{}, Turn.out ends with out_of_memory (Stop 5)
def turn.step.oom(+b_alloc: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +s_alloc: Nt.State, +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(), +at_alloc: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hgs_a: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s_alloc)), 8n),
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_alloc: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, Con{x, rest}, qs),
  falloc: @+ca: Md.Cfg -> @+ma: Mm.Buffers -> Bl.Same3(m, ma) -> Ov.Reads(ma, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(pc, 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}], False{}, ma) ->
    Aw.At(ca, ma, U32.add(at_alloc, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) ->
    CallRet.at(b_alloc, n, top, U32.mul(2, U32.from_nat(top)), bank, U32.add(U32.add(U32.add(pc, 4), 4), 4), [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      s_alloc, Nt.Wd.none{}, ca, ma, Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs, most)) ->
  TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most):
  +pc1 = U32.add(pc, 4)
  +kc1 = U32.add(kc, 4)
  +pc2 = U32.add(pc1, 4)
  +kc2 = U32.add(kc1, 0)
  +pc3 = U32.add(pc2, 4)
  +kc3 = U32.add(kc2, 2)
  +two = U32.mul(2, U32.from_nat(top))
  +len = List.length(&2, Word(8n), x)
  +ins1 = Bool.pick(Md.Bytes(), Nat.is_eq(len, 0n), rest, Con{x, rest})
  with.split1(TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most), Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => h1 =>
    with.split1(TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most), Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs2(), n, m, pc1, kc1, 0, {==}, h1, hbl1 => h2 =>
      with.split1(TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most), Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}, Turn.xs3(), n, m, pc2, kc2, 2, {==}, h2, hbl2 => hbl3 =>
        turn.to.alloc.hd.cps(TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most), n, top, ws, gs_r, pg, cap, ok, bank, x, rest, at_alloc, c, m, pc, kc, acc, gs, qs, most,
          htop, htop5, hgs, hlen_fit, hpl_alloc, r5, hinv, hbl0, hbl1, hbl2, hat,
          +k1 => +m1 => hk1 => +s3_1 => _ => r5_1 => +hinv1 => hat1 =>
            with.call.ret(TurnOom.at(Nat.add(7n, Nat.add(b_alloc, 5n)), c, most), b_alloc, n, top, two, bank, pc3, [Nt.Wd.num{len}], s_alloc, Nt.Wd.none{}, Md.Steps(k1, c, most), m1, ins1, qs, most,
              falloc(Md.Steps(k1, c, most))(m1)(s3_1)(r5_1)(hinv1)(hat1),
              +ka => +ma => +acca => +gsa => hka => +s3_a => r5_a => +hinva => hata =>
                +s3_1a = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ma, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_a, s3_1)
                oom.pre(7n, Nat.add(b_alloc, 5n), c, k1, most, hk1,
                  oom.pre(b_alloc, 5n, Md.Steps(k1, c, most), ka, most, hka,
                    turn.after.alloc.oom(n, top, two, s_alloc, len, bank, Md.Steps(ka, Md.Steps(k1, c, most), most), ma, pc3, kc3, acca, gsa, ins1, qs, most,
                      htop5, hgs_a, r5_a, hinva, Bl.block.same3(Turn.xs3(), n, m, ma, pc3, kc3, s3_1a, hbl3), hata))))))))

# Helper: adr != None64 (since hi(adr) == 0 != 4294967295)
def adr.ne.none64(+n: Re.Nums, +a: Nat, +xl: U32, +xh: U32,
  +hf8: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool},
  h: Re.Is(n, Nt.Wd.adr{a}, xl, xh)) ->
  {U32.is_eq(xl, 4294967295) && U32.is_eq(xh, 4294967295) == False{} : Bool}:
  (_, (_, eh)) = h
  +eh0 : {xh == 0 : U32} =
    Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(a), 29n)}), 0, eh,
      Equal.trans(U32, Re.Number(n, Cd.Word32.k{U32.shrn(U32.from_nat(a), 29n)}), U32.shrn(U32.from_nat(a), 29n), 0,
        num.k(n, U32.shrn(U32.from_nat(a), 29n)), adr.hi.zero(a, hf8)))
  %Equal.sym(U32, xh, 0, eh0) : {U32.is_eq(xl, 4294967295) && U32.is_eq(_, 4294967295) == False{} : Bool}
  K.and.f(U32.is_eq(xl, 4294967295))

# Helper: empty vs non-empty branch of turn.to.run.cps
def turn.to.run.branch(-R: Type, +n: Re.Nums, +top: Nat,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +cap1: Nat, +ok1: List<&2, Bool>,
  +a0: Nat, +bank: Bool, x: Re.Bs(), +rest: Md.Bytes(),
  +c: Md.Cfg, +m: Mm.Buffers, +m4: Mm.Buffers, +k3: Nat, +k4: Nat,
  +pc4: U32, +pc5: U32, +pc6: U32, +pc7: U32, +kc5: U32, +kc6: U32, +acc: U32,
  +xl4: U32, +xh4: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop5: Li.Le(5n, top), +hgs1: Li.Le(List.length(&2, Nt.Wd, gs1), 8n),
  +epc5: {U32.add(pc4, 4) == pc5 : U32},
  +epc6: {U32.add(pc5, 4) == pc6 : U32},
  +epc7: {U32.add(pc6, 4) == pc7 : U32},
  hk3: L.Le(k3, 2n), hk4: L.Le(k4, 2n),
  +s3_34: Bl.Same3(m, m4), +sm34: SameMem(m, m4), r5_4: Ov.Reads(m4, 0, 5, 0),
  +exh4: {xh4 == 0 : U32},
  hbl5: Bl.Block([Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}], n, m, pc5, kc5),
  hbl6: Bl.Block([Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}], n, m, pc6, kc6),
  hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  hhb: {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool},
  hinv4: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws1, gs1, pg1, cap1, ok1}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m4),
  hat4: Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, Mt.Next(True{}, U32.is_eq(xl4, 0) && U32.is_eq(xh4, 0), pc4, 12),
    U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs),
  exl4: {xl4 == U32.from_nat(List.length(&2, Word(8n), x)) : U32},
  do_run: @+kr: Nat -> @+mr: Mm.Buffers -> L.Le(kr, 9n) -> @+s3: Bl.Same3(m, mr) -> @+sm: SameMem(m, mr) -> Ov.Reads(mr, 0, 5, 0) ->
    @+hinvr: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, cap1, ok1},
      [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, mr) ->
    Aw.At(Md.Steps(kr, c, most), mr, pc7, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, rest, qs) -> R) -> R:
  match x hlen_fit hhb hinv4 hat4 exl4 do_run:
    case Nil{} _ _ hinv4_0 hat4_0 exl4_0 dr0:
      +two = U32.mul(2, U32.from_nat(top))
      +fp = Fr.Fp(0n, top, bank)
      +alt = Fr.Alt(0n, top, bank)
      +epc7_12 : {U32.add(pc4, 12) == pc7 : U32} =
        (%epc7 : {U32.add(pc4, 12) == _ : U32};
         %epc6 : {U32.add(pc4, 12) == U32.add(_, 4) : U32};
         %epc5 : {U32.add(pc4, 12) == U32.add(U32.add(_, 4), 4) : U32};
         Gr.eq([], [pc4], Gr.G.a{Gr.G.v{0n}, Gr.G.k{12}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.k{4}}, Gr.G.k{4}}, {==}))
      +hat4_j : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, pc7, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs) =
        (%epc7_12 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, _, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs);
         %exl4_0 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, Mt.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(0, 0), pc4, 12), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs);
         %exh4 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, Mt.Next(True{}, U32.is_eq(xl4, 0) && U32.is_eq(_, 0), pc4, 12), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs);
         hat4_0)
      dr0(Nat.add(k3, k4))(m4)(K.le.trans(Nat.add(k3, k4), 4n, 9n, le.add(k3, 2n, k4, 2n, hk3, hk4), {==}))(s3_34)(sm34)(r5_4)(hinv4_0)(
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k3, k4), c, most), Md.Steps(k4, Md.Steps(k3, c, most), most), Hs.steps.add(k3, k4, c, most)) :
          Aw.At(_, m4, pc7, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs); hat4_j)
    case Con{+b0, +xr} +hfit1 +hhb1 hinv4_1 hat4_1 exl4_1 dr1:
      +two = U32.mul(2, U32.from_nat(top))
      +fp = Fr.Fp(0n, top, bank)
      +alt = Fr.Alt(0n, top, bank)
      +s1 : Nt.State = Nt.State{ws1, gs1, pg1, cap1, ok1}
      +a : Nat = 2n+a0
      +len1 : Nat = 1n+List.length(&2, Word(8n), xr)
      +hne0 : {U32.is_eq(U32.from_nat(len1), 0) == False{} : Bool} =
        (%Equal.sym(U32, U32.from_nat(len1), Gr.U(len1), N.u32.from(len1)) : {U32.is_eq(_, 0) == False{} : Bool};
         Equal.trans(Bool, U32.is_eq(Gr.U(len1), Gr.U(0n)), Nat.is_eq(len1, 0n), False{}, Nu.eq(len1, 0n, hfit1, {==}), {==}))
      +hat4_n : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, pc5, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs) =
        (%epc5 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, _, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs);
         %hne0 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, Mt.Next(True{}, _ && U32.is_eq(xh4, 0), pc4, 12), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs);
         %exl4_1 : Aw.At(Md.Steps(k4, Md.Steps(k3, c, most), most), m4, Mt.Next(True{}, U32.is_eq(_, 0) && U32.is_eq(xh4, 0), pc4, 12), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs);
         hat4_1)
      turn.give.at7.cps(R, n, top, two, s1, a, len1, bank, Nil{}, Md.Steps(k4, Md.Steps(k3, c, most), most), m4, pc5, kc5, acc, gs, Con{Con{b0, xr}, rest}, qs, most,
        htop5, hgs1, r5_4, hinv4_1,
        Bl.block.same3([Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}], n, m, m4, pc5, kc5, s3_34, hbl5), hat4_n,
        +k5 => +m5 => +rh5 => hk5 => +s3_5 => +sm5 => r5_5 => +hinv5 => hloc4_5 => hat5 =>
          +s3_35 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m5, 3), Mm.Buffers.at(m4, 3), Mm.Buffers.at(m, 3), s3_5, s3_34)
          +sm35 = same_mem.trans(m, m4, m5, sm34, sm5)
          +hat5_6 : Aw.At(Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), m5, pc6, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs) =
            (%epc6 : Aw.At(Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), m5, _, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, Con{Con{b0, xr}, rest}, qs); hat5)
          with.host.copy(R, n, top, two, ws1, gs1, pg1, cap1, ok1, a0, Con{b0, xr}, bank,
            Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), m5, pc6, acc, gs, rest, qs, most,
            turn.host.copy(n, top, two, ws1, gs1, pg1, cap1, ok1, a0, Con{b0, xr}, rh5, bank, Nil{},
              Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), m5, pc6, kc6, acc, gs, rest, qs, most,
              htop5, hgs1, hhb1, r5_5, hinv5, hloc4_5,
              Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}], n, m, m5, pc6, kc6, s3_35, hbl6), hat5_6),
            +k6 => +m6 => hk6 => +s3_6 => +sm6 => r5_6 => +hinv6 => hat6 =>
              +s3_36 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m6, 3), Mm.Buffers.at(m5, 3), Mm.Buffers.at(m, 3), s3_6, s3_35)
              +sm36 = same_mem.trans(m, m5, m6, sm35, sm6)
              +k36 = Nat.add(k3, Nat.add(k4, Nat.add(k5, k6)))
              +hk36 = le.add(k3, 2n, Nat.add(k4, Nat.add(k5, k6)), 7n, hk3, le.add(k4, 2n, Nat.add(k5, k6), 5n, hk4, le.add(k5, 2n, k6, 3n, hk5, hk6)))
              +ec36 : {Md.Steps(k36, c, most) == Md.Steps(k6, Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), most) : Md.Cfg} =
                Equal.trans(Md.Cfg, Md.Steps(k36, c, most), Md.Steps(Nat.add(k4, Nat.add(k5, k6)), Md.Steps(k3, c, most), most),
                  Md.Steps(k6, Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), most),
                  Hs.steps.add(k3, Nat.add(k4, Nat.add(k5, k6)), c, most),
                  Equal.trans(Md.Cfg, Md.Steps(Nat.add(k4, Nat.add(k5, k6)), Md.Steps(k3, c, most), most),
                    Md.Steps(Nat.add(k5, k6), Md.Steps(k4, Md.Steps(k3, c, most), most), most),
                    Md.Steps(k6, Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), most),
                    Hs.steps.add(k4, Nat.add(k5, k6), Md.Steps(k3, c, most), most),
                    Hs.steps.add(k5, k6, Md.Steps(k4, Md.Steps(k3, c, most), most), most)))
              dr1(k36)(m6)(hk36)(s3_36)(sm36)(r5_6)(hinv6)(
                %epc7 : Aw.At(Md.Steps(k36, c, most), m6, _, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs);
                %Equal.sym(Md.Cfg, Md.Steps(k36, c, most), Md.Steps(k6, Md.Steps(k5, Md.Steps(k4, Md.Steps(k3, c, most), most), most), most), ec36) :
                  Aw.At(_, m6, U32.add(pc6, 4), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, rest, qs); hat6)))

# Helper: instrs 7 & 8 (call_arg + call_one Rt.run) for turn.to.run.hd.cps
def turn.to.run.call(-R: Type, +n: Re.Nums, +top: Nat,
  +s2: Nt.State, +a: Nat, +len: Nat, +bank: Bool, +rest: Md.Bytes(), +at_run: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +mr: Mm.Buffers, +kr: Nat,
  +pc7: U32, +kc7: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs1: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s2)), 8n),
  +h2_top: Li.Le(2n, top),
  +hpl_run: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  hkr: L.Le(kr, 9n), +s3_r: Bl.Same3(m, mr), +sm_r: SameMem(m, mr), r5_r: Ov.Reads(mr, 0, 5, 0),
  +hinv_r: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s2, [Nt.Wd.num{len}, Nt.Wd.adr{a}], Nil{}, bank, mr),
  hbl7: Bl.Block([Cd.Instr{Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, pc7, kc7),
  hbl8: Bl.Block([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}}], n, m, U32.add(pc7, 4), U32.add(kc7, 0)),
  hat_r: Aw.At(Md.Steps(kr, c, most), mr, pc7, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, rest, qs),
  go: @+k: Nat -> @+mf: Mm.Buffers -> L.Le(k, 13n) -> @+s3: Bl.Same3(m, mf) -> @+sm: SameMem(m, mf) -> Ov.Reads(mf, 0, 5, 0) ->
    @+hinvf: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s2, [Nt.Wd.adr{a}, Nt.Wd.num{len}],
      [Fr.Saved{U32.add(pc7, 4), bank, [Nt.Wd.num{len}, Nt.Wd.adr{a}]}], False{}, mf) ->
    Aw.At(Md.Steps(k, c, most), mf, U32.add(at_run, 1),
      U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs, rest, qs) -> R) -> R:
  +pc8 = U32.add(pc7, 4)
  +kc8 = U32.add(kc7, 0)
  +two = U32.mul(2, U32.from_nat(top))
  +vs : List<&2, Nt.Wd> = [Nt.Wd.num{len}, Nt.Wd.adr{a}]
  turn.call.arg0.cps(R, n, top, s2, vs, bank, 1n, Nt.Wd.adr{a}, Nil{}, Md.Steps(kr, c, most), mr, pc7, kc7, acc, gs, rest, qs, most,
    htop, htop5, hgs1, h2_top, {==}, r5_r, hinv_r,
    Bl.block.same3([Cd.Instr{Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, mr, pc7, kc7, s3_r, hbl7), hat_r,
    +k7 => +m7 => hk7 => +s3_7 => +sm_7 => r5_7 => harg7 => +hinv7 => hat7 =>
      +s3_r7 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m7, 3), Mm.Buffers.at(mr, 3), Mm.Buffers.at(m, 3), s3_7, s3_r)
      +sm_r7 = same_mem.trans(m, mr, m7, sm_r, sm_7)
      turn.call.one.cps(R, n, top, s2, vs, [Nt.Wd.adr{a}], bank, 0n, Nt.Wd.num{len}, Rt.Rt.run(), at_run, 2, Nil{},
        Md.Steps(k7, Md.Steps(kr, c, most), most), m7, pc8, kc8, acc, gs, rest, qs, most,
        htop, htop5, hgs1, h2_top, h2_top, {==}, hpl_run, {==}, r5_7, harg7, hinv7,
        Bl.block.same3([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}}], n, m, m7, pc8, kc8, s3_r7, hbl8), hat7,
        +k8 => +m8 => hk8 => +s3_8 => +sm_8 => r5_8 => +hinv8 => hat8 =>
          +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m8, 3), Mm.Buffers.at(m7, 3), Mm.Buffers.at(m, 3), s3_8, s3_r7)
          +sm_all = same_mem.trans(m, m7, m8, sm_r7, sm_8)
          +ktot = Nat.add(kr, Nat.add(k7, k8))
          +ec_tot : {Md.Steps(ktot, c, most) == Md.Steps(k8, Md.Steps(k7, Md.Steps(kr, c, most), most), most) : Md.Cfg} =
            Equal.trans(Md.Cfg, Md.Steps(ktot, c, most), Md.Steps(Nat.add(k7, k8), Md.Steps(kr, c, most), most), Md.Steps(k8, Md.Steps(k7, Md.Steps(kr, c, most), most), most),
              Hs.steps.add(kr, Nat.add(k7, k8), c, most), Hs.steps.add(k7, k8, Md.Steps(kr, c, most), most))
          go(ktot)(m8)(le.add(kr, 9n, Nat.add(k7, k8), 4n, hkr, le.add(k7, 2n, k8, 2n, hk7, hk8)))(s3_all)(sm_all)(r5_8)(hinv8)(
            %Equal.sym(Md.Cfg, Md.Steps(ktot, c, most), Md.Steps(k8, Md.Steps(k7, Md.Steps(kr, c, most), most), most), ec_tot) :
              Aw.At(_, m8, U32.add(at_run, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, two, acc, gs, rest, qs); hat8)))

# Helper: instrs 3..8 after Rt.alloc returns Wd.adr{2+a0} -> copies input (if non-empty) and calls Rt.run(adr, len) at sp = 1
def turn.to.run.hd.cps(-R: Type, +n: Re.Nums, +top: Nat,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +cap1: Nat, +ok1: List<&2, Bool>,
  +a0: Nat, +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(), +at_run: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs1: Li.Le(List.length(&2, Nt.Wd, gs1), 8n),
  +hhb: {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool},
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_run: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws1, gs1, pg1, cap1, ok1}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m),
  hbl3: Bl.Block([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}}], n, m, pc3, kc3),
  hbl4: Bl.Block([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}}], n, m, U32.add(pc3, 4), U32.add(kc3, 2)),
  hbl5: Bl.Block([Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}], n, m, U32.add(U32.add(pc3, 4), 4), U32.add(U32.add(kc3, 2), 2)),
  hbl6: Bl.Block([Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}], n, m, U32.add(U32.add(U32.add(pc3, 4), 4), 4), U32.add(U32.add(U32.add(kc3, 2), 2), 2)),
  hbl7: Bl.Block([Cd.Instr{Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0)),
  hbl8: Bl.Block([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}}], n, m, U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 2), 2), 2), 0), 0)),
  hat: Aw.At(c, m, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs),
  go: @+k: Nat -> @+mf: Mm.Buffers -> L.Le(k, 13n) -> @+s3: Bl.Same3(m, mf) -> @+sm: SameMem(m, mf) -> Ov.Reads(mf, 0, 5, 0) ->
    @+hinvf: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, cap1, ok1},
      [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}]}], False{}, mf) ->
    Aw.At(Md.Steps(k, c, most), mf, U32.add(at_run, 1),
      U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs, rest, qs) -> R) -> R:
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 2)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 2)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +kc7 = U32.add(kc6, 0)
  +two = U32.mul(2, U32.from_nat(top))
  +a : Nat = 2n+a0
  +len = List.length(&2, Word(8n), x)
  +vs : List<&2, Nt.Wd> = [Nt.Wd.num{len}, Nt.Wd.adr{a}]
  +s1 : Nt.State = Nt.State{ws1, gs1, pg1, cap1, ok1}
  +s2 : Nt.State = Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, a), gs1, pg1, cap1, ok1}
  +ins1 = Bool.pick(Md.Bytes(), Nat.is_eq(len, 0n), rest, Con{x, rest})
  +fp = Fr.Fp(0n, top, bank)
  +alt = Fr.Alt(0n, top, bank)
  +h2_top = Li.le([top], [Li.Two{Li.E.k{5n}, Li.E.v{0n}}], Li.E.k{2n}, Li.E.v{0n}, (htop5, Unit{}), {==})
  +hf8 = Rf.fits8.fits(a, K.and.l(Nt.Nat.fits8(a), Nat.is_le(Nat.add(Nt.Byte.words(len), a), Nat.mul(pg1, Nt.Page.words())), hhb))
  turn.test.eq.cps(R, True{}, n, top, two, s1, vs, bank, 1n, Nt.Wd.adr{a}, 4294967295, 4294967295, 60, Nil{},
    c, m, pc3, kc3, acc, gs, ins1, qs, most, hgs1, h2_top, {==}, r5, hinv, hbl3, hat,
    +k3 => +m3 => +xl3 => +xh3 => +ws3 => hk3 => +lw3 => +hrw3 => +s3_3 => r5_3 => +hinv3 => hat3 =>
      +hat3_n : Aw.At(Md.Steps(k3, c, most), m3, pc4, U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, ins1, qs) =
        (%adr.ne.none64(n, a, xl3, xh3, hf8, hrw3) : Aw.At(Md.Steps(k3, c, most), m3, Mt.Next(True{}, _, pc3, 60), U32.from_nat(fp), U32.from_nat(alt), 0, two, acc, gs, ins1, qs); hat3)
      turn.test.eq.cps(R, True{}, n, top, two, s1, vs, bank, 0n, Nt.Wd.num{len}, 0, 0, 12, Nil{},
        Md.Steps(k3, c, most), m3, pc4, kc4, acc, gs, ins1, qs, most, hgs1, h2_top, {==}, r5_3, hinv3,
        Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}}], n, m, m3, pc4, kc4, s3_3, hbl4), hat3_n,
        +k4 => +m4 => +xl4 => +xh4 => +ws4 => hk4 => +lw4 => +hrw4 => +s3_4 => r5_4 => +hinv4 => hat4 =>
          +exl4 = num.re.lo(n, len, xl4, xh4, hrw4)
          +exh4 = num.re.hi(n, len, xl4, xh4, hrw4)
          +s3_34 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m4, 3), Mm.Buffers.at(m3, 3), Mm.Buffers.at(m, 3), s3_4, s3_3)
          +sm34 = same_mem.trans(m, m3, m4, same_mem.low(ws3, m, m3, lw3), same_mem.low(ws4, m3, m4, lw4))
          turn.to.run.branch(R, n, top, ws1, gs1, pg1, cap1, ok1, a0, bank, x, rest, c, m, m4, k3, k4, pc4, pc5, pc6, pc7, kc5, kc6, acc,
            xl4, xh4, gs, qs, most, htop5, hgs1, {==}, {==}, {==}, hk3, hk4, s3_34, sm34, r5_4, exh4, hbl5, hbl6, hlen_fit, hhb, hinv4, hat4, exl4,
            +kr => +mr => hkr => +s3_r => +sm_r => r5_r => +hinv_r => hat_r =>
              turn.to.run.call(R, n, top, s2, a, len, bank, rest, at_run, c, m, mr, kr, pc7, kc7, acc, gs, qs, most,
                htop, htop5, hgs1, h2_top, hpl_run, hkr, s3_r, sm_r, r5_r, hinv_r, hbl7, hbl8, hat_r, go))))

def turn.to.run.cps(-R: Type, +n: Re.Nums, +top: Nat,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +cap1: Nat, +ok1: List<&2, Bool>,
  +a0: Nat, +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(), +at_run: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs1: Li.Le(List.length(&2, Nt.Wd, gs1), 8n),
  +hhb: {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool},
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_run: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws1, gs1, pg1, cap1, ok1}, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], Nil{}, bank, m),
  hbl3: Bl.Block(Turn.xs3(), n, m, pc3, kc3),
  hat: Aw.At(c, m, pc3, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs,
    Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs),
  go: @+k: Nat -> @+mf: Mm.Buffers -> L.Le(k, 13n) -> @+s3: Bl.Same3(m, mf) -> @+sm: SameMem(m, mf) -> Ov.Reads(mf, 0, 5, 0) ->
    @+hinvf: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, cap1, ok1},
      [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}]}], False{}, mf) ->
    Aw.At(Md.Steps(k, c, most), mf, U32.add(at_run, 1),
      U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs, rest, qs) -> R) -> R:
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 2)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 2)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +kc7 = U32.add(kc6, 0)
  +pc8 = U32.add(pc7, 4)
  +kc8 = U32.add(kc7, 0)
  with.split1(R, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}, Turn.xs4(), n, m, pc3, kc3, 2, {==}, hbl3, hbl3_hd => h4 =>
    with.split1(R, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}, Turn.xs5(), n, m, pc4, kc4, 2, {==}, h4, hbl4_hd => h5 =>
      with.split1(R, Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}, Turn.xs6(), n, m, pc5, kc5, 2, {==}, h5, hbl5_hd => h6 =>
        with.split1(R, Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}, Turn.xs7(), n, m, pc6, kc6, 0, {==}, h6, hbl6_hd => h7 =>
          with.split1(R, Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs8(), n, m, pc7, kc7, 0, {==}, h7, hbl7_hd => h8 =>
            with.split1(R, Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}, Turn.tail(), n, m, pc8, kc8, 2, {==}, h8, hbl8_hd => _ =>
              turn.to.run.hd.cps(R, n, top, ws1, gs1, pg1, cap1, ok1, a0, bank, x, rest, at_run, c, m, pc3, kc3, acc, gs, qs, most,
                htop, htop5, hgs1, hhb, hlen_fit, hpl_run, r5, hinv, hbl3_hd, hbl4_hd, hbl5_hd, hbl6_hd, hbl7_hd, hbl8_hd, hat, go)))))))

# LAW: full single-turn execution of Turn.out() parameterized by abstract Rt.alloc, Rt.run, and post-run continuation
def turn.step(-R: Type, +b_alloc: Nat, +b_run: Nat, +n: Re.Nums, +top: Nat,
  +ws: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +ws1: List<&2, Nt.Wd>, +gs1: List<&2, Nt.Wd>, +pg1: Nat, +cap1: Nat, +ok1: List<&2, Bool>,
  +s_run: Nt.State, +a0: Nat, +w_st: Nt.Wd, +bank: Bool, +x: Re.Bs(), +rest: Md.Bytes(),
  +at_alloc: U32, +at_run: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  +htop: {N.fits(24n, top) == True{} : Bool}, +htop5: Li.Le(5n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs_r), 8n),
  +hgs1: Li.Le(List.length(&2, Nt.Wd, gs1), 8n),
  +hhb: {Nt.Mem.has_bytes(2n+a0, List.length(&2, Word(8n), x), pg1) == True{} : Bool},
  +hlen_fit: {N.fits(32n, List.length(&2, Word(8n), x)) == True{} : Bool},
  +hpl_alloc: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.alloc()}, at_alloc),
  +hpl_run: Re.Place.at(n, Nt.Fn.rt{Rt.Rt.run()}, at_run),
  r5: Ov.Reads(m, 0, 5, 0),
  +hinv: Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, Nil{}, Nil{}, bank, m),
  hbl: Bl.Block(Out.xs(Lk.Turn.out()), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc, gs, Con{x, rest}, qs),
  falloc: @+ca: Md.Cfg -> @+ma: Mm.Buffers -> Bl.Same3(m, ma) -> Ov.Reads(ma, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{ws, gs_r, pg, cap, ok}, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(pc, 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}]}], False{}, ma) ->
    Aw.At(ca, ma, U32.add(at_alloc, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), acc, gs,
      Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs) ->
    CallRet.at(b_alloc, n, top, U32.mul(2, U32.from_nat(top)), bank, U32.add(U32.add(U32.add(pc, 4), 4), 4), [Nt.Wd.num{List.length(&2, Word(8n), x)}],
      Nt.State{ws1, gs1, pg1, cap1, ok1}, Nt.Wd.adr{2n+a0}, ca, ma, Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs, most),
  frun: @+cr: Md.Cfg -> @+mr: Mm.Buffers -> @+accr: U32 -> @+gsr: List<&2, Maybe<&2, Nat>> ->
    Bl.Same3(m, mr) -> Ov.Reads(mr, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), Nt.State{Nt.Mem.put(Nt.Bytes.words(x), ws1, 2n+a0), gs1, pg1, cap1, ok1},
      [Nt.Wd.adr{2n+a0}, Nt.Wd.num{List.length(&2, Word(8n), x)}],
      [Fr.Saved{U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc, 4), 4), 4), 4), 4), 4), 4), 4), bank, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}]}], False{}, mr) ->
    Aw.At(cr, mr, U32.add(at_run, 1), U32.from_nat(Fr.Fp(1n, top, False{})), U32.from_nat(Fr.Alt(1n, top, False{})), 1, U32.mul(2, U32.from_nat(top)), accr, gsr, rest, qs) ->
    CallRet.at(b_run, n, top, U32.mul(2, U32.from_nat(top)), bank, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc, 4), 4), 4), 4), 4), 4), 4), 4), 4),
      [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], s_run, w_st, cr, mr, rest, qs, most),
  fpost: @+k_all: Nat -> @+m_end: Mm.Buffers -> @+acc_end: U32 -> @+gs_end: List<&2, Maybe<&2, Nat>> ->
    L.Le(k_all, Nat.add(7n, Nat.add(b_alloc, Nat.add(13n, b_run)))) ->
    Bl.Same3(m, m_end) -> Ov.Reads(m_end, 0, 5, 0) ->
    Sp.Inv(n, top, U32.mul(2, U32.from_nat(top)), s_run, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}, w_st], Nil{}, bank, m_end) ->
    Bl.Block(Turn.tail(), n, m_end, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc, 4), 4), 4), 4), 4), 4), 4), 4), 4),
      U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc, 4), 0), 2), 2), 2), 2), 0), 0), 2)) ->
    Aw.At(Md.Steps(k_all, c, most), m_end, U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(pc, 4), 4), 4), 4), 4), 4), 4), 4), 4),
      U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, U32.mul(2, U32.from_nat(top)), acc_end, gs_end, rest, qs) -> R) -> R:
  +two = U32.mul(2, U32.from_nat(top))
  +pc1 = U32.add(pc, 4)
  +kc1 = U32.add(kc, 4)
  +pc2 = U32.add(pc1, 4)
  +kc2 = U32.add(kc1, 0)
  +pc3 = U32.add(pc2, 4)
  +kc3 = U32.add(kc2, 2)
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 2)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 2)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +kc7 = U32.add(kc6, 0)
  +pc8 = U32.add(pc7, 4)
  +kc8 = U32.add(kc7, 0)
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 2)
  with.split1(R, Ma.Op.host{}, Cd.Zero(), Cd.Zero(), 0, Cd.Word32.k{1}, Turn.xs1(), n, m, pc, kc, 4, {==},
    block.cast.xs(Out.xs(Lk.Turn.out()), Turn.xs0(), n, m, pc, kc, turn.out.xs.eq(), hbl), hbl0 => h1 =>
    with.split1(R, Ma.Op.move{}, Lk.Reg.answer(), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs2(), n, m, pc1, kc1, 0, {==}, h1, hbl1 => h2 =>
      with.split1(R, Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.alloc()), 0, Cd.Word32.k{1}, Turn.xs3(), n, m, pc2, kc2, 2, {==}, h2, hbl2 => h3 =>
        with.split1(R, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}, Turn.xs4(), n, m, pc3, kc3, 2, {==}, h3, hbl3 => h4 =>
          with.split1(R, Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}, Turn.xs5(), n, m, pc4, kc4, 2, {==}, h4, hbl4 => h5 =>
            with.split1(R, Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}, Turn.xs6(), n, m, pc5, kc5, 2, {==}, h5, hbl5 => h6 =>
              with.split1(R, Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}, Turn.xs7(), n, m, pc6, kc6, 0, {==}, h6, hbl6 => h7 =>
                with.split1(R, Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}, Turn.xs8(), n, m, pc7, kc7, 0, {==}, h7, hbl7 => h8 =>
                  with.split1(R, Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}, Turn.tail(), n, m, pc8, kc8, 2, {==}, h8, hbl8 => hbl9 =>
                    turn.to.alloc.hd.cps(R, n, top, ws, gs_r, pg, cap, ok, bank, x, rest, at_alloc, c, m, pc, kc, acc, gs, qs, most,
                      htop, htop5, hgs, hlen_fit, hpl_alloc, r5, hinv, hbl0, hbl1, hbl2, hat,
                      +k1 => +m1 => hk1 => +s3_1 => _ => r5_1 => +hinv1 => hat1 =>
                        with.call.ret(R, b_alloc, n, top, two, bank, pc3, [Nt.Wd.num{List.length(&2, Word(8n), x)}],
                          Nt.State{ws1, gs1, pg1, cap1, ok1}, Nt.Wd.adr{2n+a0}, Md.Steps(k1, c, most), m1,
                          Bool.pick(Md.Bytes(), Nat.is_eq(List.length(&2, Word(8n), x), 0n), rest, Con{x, rest}), qs, most,
                          falloc(Md.Steps(k1, c, most))(m1)(s3_1)(r5_1)(hinv1)(hat1),
                          +ka => +ma => +acca => +gsa => hka => +s3_a => r5_a => +hinva => hata =>
                            +s3_1a = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ma, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_a, s3_1)
                            turn.to.run.hd.cps(R, n, top, ws1, gs1, pg1, cap1, ok1, a0, bank, x, rest, at_run,
                              Md.Steps(ka, Md.Steps(k1, c, most), most), ma, pc3, kc3, acca, gsa, qs, most,
                              htop, htop5, hgs1, hhb, hlen_fit, hpl_run, r5_a, hinva,
                              Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(1n), Cd.Const(4294967295, 4294967295), 0, Cd.Word32.k{60}}], n, m, ma, pc3, kc3, s3_1a, hbl3),
                              Bl.block.same3([Cd.Instr{Ma.Op.no{Ma.Op.eq{}}, Cd.Local(0n), Cd.Const(0, 0), 0, Cd.Word32.k{12}}], n, m, ma, pc4, kc4, s3_1a, hbl4),
                              Bl.block.same3([Cd.Instr{Ma.Op.at{}, Cd.Local(0n), Cd.Const(7, 0), 0, Cd.Word32.k{4}}], n, m, ma, pc5, kc5, s3_1a, hbl5),
                              Bl.block.same3([Cd.Instr{Ma.Op.host{}, Cd.Local(1n), Cd.Local(4n), 0, Cd.Word32.k{1}}], n, m, ma, pc6, kc6, s3_1a, hbl6),
                              Bl.block.same3([Cd.Instr{Ma.Op.call_arg{}, Cd.Local(1n), Cd.Ref.any{}, 0, Cd.Word32.k{0}}], n, m, ma, pc7, kc7, s3_1a, hbl7),
                              Bl.block.same3([Cd.Instr{Ma.Op.call_one{}, Cd.Local(0n), Lk.Runtime.ref(Rt.Rt.run()), 1, Cd.Word32.k{2}}], n, m, ma, pc8, kc8, s3_1a, hbl8),
                              hata,
                              +k2 => +m2 => hk2 => +s3_2 => _ => r5_2 => +hinv2 => hat2 =>
                                +s3_12 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(ma, 3), Mm.Buffers.at(m, 3), s3_2, s3_1a)
                                with.call.ret(R, b_run, n, top, two, bank, pc9, [Nt.Wd.num{List.length(&2, Word(8n), x)}, Nt.Wd.adr{2n+a0}], s_run, w_st,
                                  Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most), m2, rest, qs, most,
                                  frun(Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most))(m2)(acca)(gsa)(s3_12)(r5_2)(hinv2)(hat2),
                                  +kr => +mr => +accr => +gsr => hkr => +s3_r => r5_r => +hinvr => hatr =>
                                    +s3_all = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(mr, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_r, s3_12)
                                    +k_all = Nat.add(k1, Nat.add(ka, Nat.add(k2, kr)))
                                    +hk_all = le.add(k1, 7n, Nat.add(ka, Nat.add(k2, kr)), Nat.add(b_alloc, Nat.add(13n, b_run)), hk1,
                                      le.add(ka, b_alloc, Nat.add(k2, kr), Nat.add(13n, b_run), hka, le.add(k2, 13n, kr, b_run, hk2, hkr)))
                                    +ec_all : {Md.Steps(k_all, c, most) == Md.Steps(kr, Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most), most) : Md.Cfg} =
                                      Equal.trans(Md.Cfg, Md.Steps(k_all, c, most), Md.Steps(Nat.add(ka, Nat.add(k2, kr)), Md.Steps(k1, c, most), most),
                                        Md.Steps(kr, Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most), most),
                                        Hs.steps.add(k1, Nat.add(ka, Nat.add(k2, kr)), c, most),
                                        Equal.trans(Md.Cfg, Md.Steps(Nat.add(ka, Nat.add(k2, kr)), Md.Steps(k1, c, most), most),
                                          Md.Steps(Nat.add(k2, kr), Md.Steps(ka, Md.Steps(k1, c, most), most), most),
                                          Md.Steps(kr, Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most), most),
                                          Hs.steps.add(ka, Nat.add(k2, kr), Md.Steps(k1, c, most), most),
                                          Hs.steps.add(k2, kr, Md.Steps(ka, Md.Steps(k1, c, most), most), most)))
                                    fpost(k_all)(mr)(accr)(gsr)(hk_all)(s3_all)(r5_r)(hinvr)(Bl.block.same3(Turn.tail(), n, m, mr, pc9, kc9, s3_all, hbl9))(
                                      %Equal.sym(Md.Cfg, Md.Steps(k_all, c, most), Md.Steps(kr, Md.Steps(k2, Md.Steps(ka, Md.Steps(k1, c, most), most), most), most), ec_all) :
                                        Aw.At(_, mr, pc9, U32.from_nat(Fr.Fp(0n, top, bank)), U32.from_nat(Fr.Alt(0n, top, bank)), 0, two, accr, gsr, rest, qs); hatr))))))))))))))

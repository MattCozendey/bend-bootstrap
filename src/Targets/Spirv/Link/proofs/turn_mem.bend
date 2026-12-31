# A turn of Scan.bulk: single writes
# ==================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/tail.bend as T
import ./rel.bend as Re
import ./state.bend as St
import ./slide_spec.bend as Ss
import ./scan_spec.bend as Sp

def Bf() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Wr(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers) -> Data:
  {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}

# the buffer b is the same
def Same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(m2, b) == Mm.Buffers.at(m, b) : Bf()}

def same.id(+m: Mm.Buffers, +b: U32) -> Same(m, m, b):
  {==}

def same.then(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +b: U32, f: Same(m, m1, b), g: Same(m1, m2, b)) -> Same(m, m2, b):
  Equal.trans(Bf(), Mm.Buffers.at(m2, b), Mm.Buffers.at(m1, b), Mm.Buffers.at(m, b), g, f)

def same.read(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: U32, h: Same(m, m2, b)) -> {Me.Read(m2, b, i) == Me.Read(m, b, i) : Mu()}:
  Equal.cong(Bf(), Mu(), a => W.Read.at(a, i), Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), h)

def same.size(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, h: Same(m, m2, b)) -> {W.Size(m2, b) == W.Size(m, b) : Mu()}:
  Equal.cong(Bf(), Mu(), a => W.Size.of(a), Mm.Buffers.at(m2, b), Mm.Buffers.at(m, b), h)

def same.changed(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, b) == False{} : Bool}, h: W.Changed(m, b, i, x, m2)) -> Same(m, m2, c):
  (+d, h1) = h
  (_, h2) = h1
  (_, e) = h2
  %e : Same(m, _, c)
  W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), c, n)

# a write to another buffer
def same.write(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, b) == False{} : Bool}, w: Wr(m, b, i, x, m2)) -> Same(m, m2, c):
  same.changed(m, b, i, x, m2, c, n, W.changed(m, b, i, x, m2, w))

def same.first(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, b) == False{} : Bool}, f: W.First(m, b, i, l, h, m2)) -> Same(m, m2, c):
  (+m1, f1) = f
  (w, v) = f1
  same.then(m, m1, m2, c, same.write(m, b, i, l, m1, c, n, w), same.write(m1, b, U32.add(i, 1), h, m2, c, n, v))

def same.puts(+m: Mm.Buffers, +b: U32, +i: U32, +l: U32, +h: U32, +m2: Mm.Buffers, +c: U32, +n: {U32.is_eq(c, b) == False{} : Bool}, p: W.Put(m, b, i, l, h, m2)) -> Same(m, m2, c):
  same.first(m, b, i, l, h, m2, c, n, W.first(m, b, i, l, h, m2, p))

# A write to a word that is there succeeds
# ----------------------------------------

def has.if(z: Bool, +d: Mm.Buffer, +i: U32, +y: U32, +e: {Me.Has(d, i) == z : Bool}, h: {Bool.pick(Mu(), z, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{y} : Mu()}) -> {Me.Has(d, i) == True{} : Bool}:
  match z:
    case True{}:
      e
    case False{}:
      K.none.some(U32, {Me.Has(d, i) == True{} : Bool}, y, h)

def can.at(a: Bf(), +m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +y: U32, +e: {Mm.Buffers.at(m, b) == a : Bf()}, h: {Maybe.bind(&2, Mm.Buffer, U32, a, c => Me.Read.of(c, i)) == Some{y} : Mu()}) -> W.Can(m, b, i, x):
  match a:
    case None{}:
      K.none.some(U32, W.Can(m, b, i, x), y, h)
    case Some{+d}:
      W.can.of(m, b, i, x, (d, (e, has.if(Me.Has(d, i), d, i, y, {==}, h))))

def can(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +y: U32, h: {Me.Read(m, b, i) == Some{y} : Mu()}) -> W.Can(m, b, i, x):
  can.at(Mm.Buffers.at(m, b), m, b, i, x, y, {==}, h)

# The words of the cells
# ----------------------

def word.same(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +e: Same(m, m2, 1), h: St.Has(n, w, m, 1, i)) -> St.Has(n, w, m2, 1, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (r, h3) = h2
  (a, b) = h3
  (lo, (hi, (r, (Equal.trans(Mu(), Me.Read(m2, 1, St.At(i)), Me.Read(m, 1, St.At(i)), Some{lo}, same.read(m, m2, 1, St.At(i), e), a),
    Equal.trans(Mu(), Me.Read(m2, 1, U32.add(St.At(i), 1)), Me.Read(m, 1, U32.add(St.At(i), 1)), Some{hi}, same.read(m, m2, 1, U32.add(St.At(i), 1), e), b)))))

def words.same(ws: S.Ws(), +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +i: Nat, +e: Same(m, m2, 1), h: St.Words(ws, n, m, 1, i)) -> St.Words(ws, n, m2, 1, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      (word.same(n, w, m, m2, i, e, x), words.same(rest, n, m, m2, 1n+i, e, more))

def good.same(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, +m2: Mm.Buffers, +e: Same(m, m2, 1), h: Sp.Good(n, q, ws, m)) -> Sp.Good(n, q, ws, m2):
  (c, h1) = h
  (z, l) = h1
  (words.same(ws, n, m, m2, 0n, e, c), (Equal.trans(Mu(), W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, same.size(m, m2, 1, e), z), l))

# a write of a word that is there already changes no word: m2 is m with x at j, which m has
def back.if(z: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +x: U32, +o: U32, +q: {U32.is_eq(o, j) == z : Bool}, +w: Wr(m, 1, j, x, m2), +r: {Me.Read(m, 1, j) == Some{x} : Mu()}) -> {Me.Read(m, 1, o) == Me.Read(m2, 1, o) : Mu()}:
  match z:
    case True{}:
      %Equal.sym(U32, o, j, Q.eq.of(o, j, q)) : {Me.Read(m, 1, _) == Me.Read(m2, 1, _) : Mu()}
      Equal.trans(Mu(), Me.Read(m, 1, j), Some{x}, Me.Read(m2, 1, j), r, Equal.sym(Mu(), Me.Read(m2, 1, j), Some{x}, W.there(m, 1, j, x, m2, w)))
    case False{}:
      Equal.sym(Mu(), Me.Read(m2, 1, o), Me.Read(m, 1, o), W.other(m, 1, j, x, m2, 1, o, w, (%Equal.sym(Bool, U32.is_eq(o, j), False{}, q) : {Bool.or(Bool.not(U32.is_eq(1, 1)), Bool.not(_)) == True{} : Bool}; {==})))

def back(+m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +x: U32, +o: U32, +w: Wr(m, 1, j, x, m2), +r: {Me.Read(m, 1, j) == Some{x} : Mu()}) -> {Me.Read(m, 1, o) == Me.Read(m2, 1, o) : Mu()}:
  back.if(U32.is_eq(o, j), m, m2, j, x, o, {==}, w, r)

def word.back(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +x: U32, +i: Nat, +u: Wr(m, 1, j, x, m2), +r: {Me.Read(m, 1, j) == Some{x} : Mu()}, h: St.Has(n, w, m2, 1, i)) -> St.Has(n, w, m, 1, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (k, h3) = h2
  (a, b) = h3
  (lo, (hi, (k, (Equal.trans(Mu(), Me.Read(m, 1, St.At(i)), Me.Read(m2, 1, St.At(i)), Some{lo}, back(m, m2, j, x, St.At(i), u, r), a),
    Equal.trans(Mu(), Me.Read(m, 1, U32.add(St.At(i), 1)), Me.Read(m2, 1, U32.add(St.At(i), 1)), Some{hi}, back(m, m2, j, x, U32.add(St.At(i), 1), u, r), b)))))

def words.back(ws: S.Ws(), +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +x: U32, +i: Nat, +u: Wr(m, 1, j, x, m2), +r: {Me.Read(m, 1, j) == Some{x} : Mu()}, h: St.Words(ws, n, m2, 1, i)) -> St.Words(ws, n, m, 1, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{a, more}:
      (word.back(n, w, m, m2, j, x, i, u, r, a), words.back(rest, n, m, m2, j, x, 1n+i, u, r, more))

def good.back(+n: Re.Nums, +q: Nat, +ws: S.Ws(), +m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +x: U32, +u: Wr(m, 1, j, x, m2), +r: {Me.Read(m, 1, j) == Some{x} : Mu()}, h: Sp.Good(n, q, ws, m2)) -> Sp.Good(n, q, ws, m):
  (c, h1) = h
  (z, l) = h1
  (words.back(ws, n, m, m2, j, x, 0n, u, r, c), (Equal.trans(Mu(), W.Size(m, 1), W.Size(m2, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Equal.sym(Mu(), W.Size(m2, 1), W.Size(m, 1), W.size(m, 1, j, x, m2, 1, u)), z), l))

# Words of control
# ----------------

def Holds(+m: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(m, 0, i) == Some{x} : Mu()}

def holds.same(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +x: U32, e: Same(m, m2, 0), h: Holds(m, i, x)) -> Holds(m2, i, x):
  Equal.trans(Mu(), Me.Read(m2, 0, i), Me.Read(m, 0, i), Some{x}, same.read(m, m2, 0, i, e), h)

def holds.other(+m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +y: U32, +i: U32, +x: U32, w: Wr(m, 0, j, y, m2), +n: {U32.is_eq(i, j) == False{} : Bool}, h: Holds(m, i, x)) -> Holds(m2, i, x):
  Equal.trans(Mu(), Me.Read(m2, 0, i), Me.Read(m, 0, i), Some{x}, W.other(m, 0, j, y, m2, 0, i, w, (%Equal.sym(Bool, U32.is_eq(i, j), False{}, n) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==})), h)

def holds.new(+m: Mm.Buffers, +m2: Mm.Buffers, +j: U32, +y: U32, w: Wr(m, 0, j, y, m2)) -> Holds(m2, j, y):
  W.there(m, 0, j, y, m2, w)

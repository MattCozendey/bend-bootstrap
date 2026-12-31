# A code of the shader on a longer memory
# =======================================
#
# A code asks for no size of a buffer, but for that of control, which it takes at its start (Vars). So a code that has a meaning does the same when the host has made the memory or the arrays longer
# before: LAW run. It is needed for a lane whose turn is still to come when the host answers (Lane.leaves and Root.parks of lanes_now.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together_writes.bend as Tw
import ./lanes_host.bend as H

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MU() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the buffer a is there, and has no more words than k pages
def Big(+bs: Mm.Buffers, +a: U32, +k: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(bs, a) == Some{d} : MB()}, Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))))

# The three relations
# -------------------

# what m gives, m2 gives
def Same(m: MU(), +m2: MU()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+x}:
      {m2 == Some{x} : MU()}

# what m gives, m2 gives with the buffer a longer
def Wrote(m: Maybe<&2, Mm.Buffers>, +m2: Maybe<&2, Mm.Buffers>, +a: U32, +k: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+cs}:
      Gc.And({m2 == Some{H.Grown(cs, a, k)} : Maybe<&2, Mm.Buffers>}, Big(cs, a, k))

def Ran(m: Maybe<&2, Me.St>, +m2: Maybe<&2, Me.St>, +a: U32, +k: U32) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Me.St{+vs, +cs}}:
      Gc.And({m2 == Some{Me.St{vs, H.Grown(cs, a, k)}} : Maybe<&2, Me.St>}, Big(cs, a, k))

def same.refl(m: MU()) -> Same(m, m):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def same.bind(m: MU(), +m2: MU(), -f: U32 -> MU(), -g: U32 -> MU(), h: Same(m, m2), next: @+x: U32 -> Same(f(x), g(x))) -> Same(Maybe.bind(&2, U32, U32, m, f), Maybe.bind(&2, U32, U32, m2, g)):
  match m h:
    case None{} _:
      Unit{}
    case Some{+x} e:
      %Equal.sym(MU(), m2, Some{x}, e) : Same(f(x), Maybe.bind(&2, U32, U32, _, g))
      next(x)

def ran.bind(m: MU(), +m2: MU(), +a: U32, +k: U32, -f: U32 -> Maybe<&2, Me.St>, -g: U32 -> Maybe<&2, Me.St>, h: Same(m, m2), next: @+x: U32 -> Ran(f(x), g(x), a, k)) ->
  Ran(Maybe.bind(&2, U32, Me.St, m, f), Maybe.bind(&2, U32, Me.St, m2, g), a, k):
  match m h:
    case None{} _:
      Unit{}
    case Some{+x} e:
      %Equal.sym(MU(), m2, Some{x}, e) : Ran(f(x), Maybe.bind(&2, U32, Me.St, _, g), a, k)
      next(x)

def ran.write(m: Maybe<&2, Mm.Buffers>, +m2: Maybe<&2, Mm.Buffers>, +a: U32, +k: U32, -f: Mm.Buffers -> Maybe<&2, Me.St>, h: Wrote(m, m2, a, k), next: @+cs: Mm.Buffers -> @+g: Big(cs, a, k) -> Ran(f(cs), f(H.Grown(cs, a, k)), a, k)) ->
  Ran(Maybe.bind(&2, Mm.Buffers, Me.St, m, f), Maybe.bind(&2, Mm.Buffers, Me.St, m2, f), a, k):
  match m h:
    case None{} _:
      Unit{}
    case Some{+cs} Tuple{e, +g}:
      %Equal.sym(Maybe<&2, Mm.Buffers>, m2, Some{H.Grown(cs, a, k)}, e) : Ran(f(cs), Maybe.bind(&2, Mm.Buffers, Me.St, _, f), a, k)
      next(cs)(g)

def ran.then(m: Maybe<&2, Me.St>, +m2: Maybe<&2, Me.St>, +a: U32, +k: U32, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, h: Ran(m, m2, a, k),
  next: @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> @+g: Big(cs, a, k) -> Ran(f(ws)(cs), f(ws)(H.Grown(cs, a, k)), a, k)) -> Ran(Me.St.then(m, f), Me.St.then(m2, f), a, k):
  match m h:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +cs}} Tuple{e, +g}:
      %Equal.sym(Maybe<&2, Me.St>, m2, Some{Me.St{ws, H.Grown(cs, a, k)}}, e) : Ran(f(ws)(cs), Me.St.then(_, f), a, k)
      next(ws)(cs)(g)

def ran.pick(b: Bool, +m: Maybe<&2, Me.St>, +m2: Maybe<&2, Me.St>, +n: Maybe<&2, Me.St>, +n2: Maybe<&2, Me.St>, +a: U32, +k: U32, h: Ran(m, m2, a, k), g: Ran(n, n2, a, k)) -> Ran(Bool.pick(Maybe<&2, Me.St>, b, m, n), Bool.pick(Maybe<&2, Me.St>, b, m2, n2), a, k):
  match b:
    case True{}:
      h
    case False{}:
      g

# A word of the longer memory
# ---------------------------

def longer.lt(+k: U32, +s: U32, +j: U32, h: Yes(U32.is_lt(j, s)), +le: Gc.Le(U32.to_nat(s), U32.to_nat(U32.mul(k, 16384)))) -> Yes(U32.is_lt(j, U32.mul(k, 16384))):
  Equal.trans(Bool, U32.is_lt(j, U32.mul(k, 16384)), Nat.is_lt(U32.to_nat(j), U32.to_nat(U32.mul(k, 16384))), True{}, Na.lt.to(j, U32.mul(k, 16384)),
    K.lt.le.lt(U32.to_nat(j), U32.to_nat(s), U32.to_nat(U32.mul(k, 16384)), Q.lt.nat(j, s, h), le))

def longer.has(d: Mm.Buffer, +k: U32, +j: U32, +h: Yes(Me.Has(d, j)), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))) -> Yes(Me.Has(H.Long(k, d), j)):
  match d h le:
    case Mm.Buffer{+s, _, _} +h0 +le0:
      K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, U32.mul(k, 16384)), K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, s), h0), longer.lt(k, s, j, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, s), h0), le0))

def longer.word(d: Mm.Buffer, +k: U32, +j: U32) -> {Mm.Buffer.word(H.Long(k, d), j) == Mm.Buffer.word(d, j) : Word(32n)}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def read.if(t: Bool, +d: Mm.Buffer, +k: U32, +j: U32, +e: {Me.Has(d, j) == t : Bool}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))) -> Same(Bool.pick(MU(), t, Some{U32{Mm.Buffer.word(d, j)}}, None{}), Me.Read.of(H.Long(k, d), j)):
  match t:
    case False{}:
      Unit{}
    case True{}:
      %Equal.sym(Bool, Me.Has(H.Long(k, d), j), True{}, longer.has(d, k, j, e, le)) : {Bool.pick(MU(), _, Some{U32{Mm.Buffer.word(H.Long(k, d), j)}}, None{}) == Some{U32{Mm.Buffer.word(d, j)}} : MU()}
      Equal.cong(Word(32n), MU(), w => Some{U32{w}}, Mm.Buffer.word(H.Long(k, d), j), Mm.Buffer.word(d, j), longer.word(d, k, j))

def read.by(q: Bool, +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, +e: {U32.is_eq(b, a) == q : Bool}, g: Big(bs, a, k)) -> Same(Me.Read(bs, b, j), Me.Read(H.Grown(bs, a, k), b, j)):
  match q g:
    case True{} Tuple{+d, Tuple{+ed, +le}}:
      %Equal.sym(U32, b, a, Q.eq.of(b, a, e)) : Same(Me.Read(bs, _, j), Me.Read(H.Grown(bs, a, k), _, j))
      %Equal.sym(MB(), Mm.Buffers.at(H.Grown(bs, a, k), a), Some{H.Long(k, d)}, H.grown.same(bs, a, k, d, ed)) : Same(Me.Read(bs, a, j), H.Look(_, j))
      %Equal.sym(MB(), Mm.Buffers.at(bs, a), Some{d}, ed) : Same(H.Look(_, j), Me.Read.of(H.Long(k, d), j))
      read.if(Me.Has(d, j), d, k, j, {==}, le)
    case False{} _:
      %Equal.sym(MB(), Mm.Buffers.at(H.Grown(bs, a, k), b), Mm.Buffers.at(bs, b), H.grown.other(bs, a, k, b, e)) : Same(Me.Read(bs, b, j), H.Look(_, j))
      same.refl(Me.Read(bs, b, j))

# LEMMA
def read(+bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, g: Big(bs, a, k)) -> Same(Me.Read(bs, b, j), Me.Read(H.Grown(bs, a, k), b, j)):
  read.by(U32.is_eq(b, a), bs, a, k, b, j, {==}, g)

# A write
# -------

def Put(+bs: Mm.Buffers, +b: U32, +j: U32, +x: U32, m: MB()) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, m, c => Me.Write.of(bs, b, j, x, c))

def long.word(c: Mm.Buffer, +k: U32, +j: U32, +w: Word(32n)) -> {Mm.Buffer.with_word(H.Long(k, c), j, w) == H.Long(k, Mm.Buffer.with_word(c, j, w)) : Mm.Buffer}:
  match c:
    case Mm.Buffer{_, _, _}:
      {==}

def word.size(c: Mm.Buffer, +j: U32, +w: Word(32n)) -> {Mm.Buffer.size(Mm.Buffer.with_word(c, j, w)) == Mm.Buffer.size(c) : U32}:
  match c:
    case Mm.Buffer{_, _, _}:
      {==}

# the buffer a is c, and gets a word
def write.same(+bs: Mm.Buffers, +a: U32, +k: U32, +j: U32, +w: Word(32n), +c: Mm.Buffer) -> {Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, c)), a, Mm.Buffer.with_word(H.Long(k, c), j, w)) == H.Grown(Mm.Buffers.with(bs, a, Mm.Buffer.with_word(c, j, w)), a, k) : Mm.Buffers}:
  +v = {Mm.Buffer.with_word(c, j, w) : Mm.Buffer}
  +cs = {Mm.Buffers.with(bs, a, v) : Mm.Buffers}
  %Equal.sym(MB(), Mm.Buffers.at(cs, a), Some{v}, Tw.at.new(bs, a, v)) : {Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, c)), a, Mm.Buffer.with_word(H.Long(k, c), j, w)) == H.Grow.of(cs, a, k, _) : Mm.Buffers}
  Equal.trans(Mm.Buffers, Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, c)), a, Mm.Buffer.with_word(H.Long(k, c), j, w)), Mm.Buffers.with(bs, a, Mm.Buffer.with_word(H.Long(k, c), j, w)), Mm.Buffers.with(cs, a, H.Long(k, v)),
    Tw.with.twice(bs, a, H.Long(k, c), Mm.Buffer.with_word(H.Long(k, c), j, w)),
    (%Equal.sym(Mm.Buffer, Mm.Buffer.with_word(H.Long(k, c), j, w), H.Long(k, v), long.word(c, k, j, w)) : {Mm.Buffers.with(bs, a, _) == Mm.Buffers.with(cs, a, H.Long(k, v)) : Mm.Buffers};
      Equal.sym(Mm.Buffers, Mm.Buffers.with(cs, a, H.Long(k, v)), Mm.Buffers.with(bs, a, H.Long(k, v)), Tw.with.twice(bs, a, v, H.Long(k, v)))))

def wrote.same(t: Bool, +bs: Mm.Buffers, +a: U32, +k: U32, +j: U32, +x: U32, +c: Mm.Buffer, +e: {Me.Has(c, j) == t : Bool}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(c)), U32.to_nat(U32.mul(k, 16384)))) ->
  Wrote(Bool.pick(Maybe<&2, Mm.Buffers>, t, Some{Mm.Buffers.with(bs, a, Mm.Buffer.with_word(c, j, Me.Word.of(x)))}, None{}), Me.Write.of(Mm.Buffers.with(bs, a, H.Long(k, c)), a, j, x, H.Long(k, c)), a, k):
  match t:
    case False{}:
      Unit{}
    case True{}:
      +w = {Me.Word.of(x) : Word(32n)}
      ((%Equal.sym(Bool, Me.Has(H.Long(k, c), j), True{}, longer.has(c, k, j, e, le)) : {Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, c)), a, Mm.Buffer.with_word(H.Long(k, c), j, w))}, None{}) ==
          Some{H.Grown(Mm.Buffers.with(bs, a, Mm.Buffer.with_word(c, j, w)), a, k)} : Maybe<&2, Mm.Buffers>};
        Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, z => Some{z}, Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, c)), a, Mm.Buffer.with_word(H.Long(k, c), j, w)), H.Grown(Mm.Buffers.with(bs, a, Mm.Buffer.with_word(c, j, w)), a, k), write.same(bs, a, k, j, w, c))),
        (Mm.Buffer.with_word(c, j, w), (Tw.at.new(bs, a, Mm.Buffer.with_word(c, j, w)), (%Equal.sym(U32, Mm.Buffer.size(Mm.Buffer.with_word(c, j, w)), Mm.Buffer.size(c), word.size(c, j, w)) : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(k, 16384))); le))))

# another buffer gets a word. d: the buffer a
def wrote.other(t: Bool, +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, +x: U32, +c: Mm.Buffer, +d: Mm.Buffer, +n: {U32.is_eq(b, a) == False{} : Bool}, +ed: {Mm.Buffers.at(bs, a) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))) ->
  Wrote(Bool.pick(Maybe<&2, Mm.Buffers>, t, Some{Mm.Buffers.with(bs, b, Mm.Buffer.with_word(c, j, Me.Word.of(x)))}, None{}), Bool.pick(Maybe<&2, Mm.Buffers>, t, Some{Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, d)), b, Mm.Buffer.with_word(c, j, Me.Word.of(x)))}, None{}), a, k):
  match t:
    case False{}:
      Unit{}
    case True{}:
      +v = {Mm.Buffer.with_word(c, j, Me.Word.of(x)) : Mm.Buffer}
      +cs = {Mm.Buffers.with(bs, b, v) : Mm.Buffers}
      +ec = {Equal.trans(MB(), Mm.Buffers.at(cs, a), Mm.Buffers.at(bs, a), Some{d}, Tw.at.other(bs, b, a, v, Q.eq.sym(b, a, False{}, n)), ed) : {Mm.Buffers.at(cs, a) == Some{d} : MB()}}
      ((%Equal.sym(MB(), Mm.Buffers.at(cs, a), Some{d}, ec) : {Some{Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, d)), b, v)} == Some{H.Grow.of(cs, a, k, _)} : Maybe<&2, Mm.Buffers>};
        Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, z => Some{z}, Mm.Buffers.with(Mm.Buffers.with(bs, a, H.Long(k, d)), b, v), Mm.Buffers.with(cs, a, H.Long(k, d)), Tw.with.swap(bs, a, b, H.Long(k, d), v, n))), (d, (ec, le)))

def grown.is(+bs: Mm.Buffers, +a: U32, +k: U32, +d: Mm.Buffer, ed: {Mm.Buffers.at(bs, a) == Some{d} : MB()}) -> {H.Grown(bs, a, k) == Mm.Buffers.with(bs, a, H.Long(k, d)) : Mm.Buffers}:
  %Equal.sym(MB(), Mm.Buffers.at(bs, a), Some{d}, ed) : {H.Grow.of(bs, a, k, _) == Mm.Buffers.with(bs, a, H.Long(k, d)) : Mm.Buffers}
  {==}

def write.at(m: MB(), +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, +x: U32, +d: Mm.Buffer, +n: {U32.is_eq(b, a) == False{} : Bool}, +ed: {Mm.Buffers.at(bs, a) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(k, 16384)))) ->
  Wrote(Put(bs, b, j, x, m), Put(Mm.Buffers.with(bs, a, H.Long(k, d)), b, j, x, m), a, k):
  match m:
    case None{}:
      Unit{}
    case Some{+c}:
      wrote.other(Me.Has(c, j), bs, a, k, b, j, x, c, d, n, ed, le)

def write.by(q: Bool, +bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, +x: U32, +e: {U32.is_eq(b, a) == q : Bool}, g: Big(bs, a, k)) -> Wrote(Me.Write(bs, b, j, x), Me.Write(H.Grown(bs, a, k), b, j, x), a, k):
  match q g:
    case True{} Tuple{+d, Tuple{+ed, +le}}:
      %Equal.sym(U32, b, a, Q.eq.of(b, a, e)) : Wrote(Me.Write(bs, _, j, x), Me.Write(H.Grown(bs, a, k), _, j, x), a, k)
      %Equal.sym(Mm.Buffers, H.Grown(bs, a, k), Mm.Buffers.with(bs, a, H.Long(k, d)), grown.is(bs, a, k, d, ed)) : Wrote(Me.Write(bs, a, j, x), Me.Write(_, a, j, x), a, k)
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(bs, a, H.Long(k, d)), a), Some{H.Long(k, d)}, Tw.at.new(bs, a, H.Long(k, d))) : Wrote(Me.Write(bs, a, j, x), Put(Mm.Buffers.with(bs, a, H.Long(k, d)), a, j, x, _), a, k)
      %Equal.sym(MB(), Mm.Buffers.at(bs, a), Some{d}, ed) : Wrote(Put(bs, a, j, x, _), Me.Write.of(Mm.Buffers.with(bs, a, H.Long(k, d)), a, j, x, H.Long(k, d)), a, k)
      wrote.same(Me.Has(d, j), bs, a, k, j, x, d, {==}, le)
    case False{} Tuple{+d, Tuple{+ed, +le}}:
      %Equal.sym(Mm.Buffers, H.Grown(bs, a, k), Mm.Buffers.with(bs, a, H.Long(k, d)), grown.is(bs, a, k, d, ed)) : Wrote(Me.Write(bs, b, j, x), Me.Write(_, b, j, x), a, k)
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(bs, a, H.Long(k, d)), b), Mm.Buffers.at(bs, b), Tw.at.other(bs, a, b, H.Long(k, d), e)) : Wrote(Me.Write(bs, b, j, x), Put(Mm.Buffers.with(bs, a, H.Long(k, d)), b, j, x, _), a, k)
      write.at(Mm.Buffers.at(bs, b), bs, a, k, b, j, x, d, e, ed, le)

# LEMMA
def write(+bs: Mm.Buffers, +a: U32, +k: U32, +b: U32, +j: U32, +x: U32, g: Big(bs, a, k)) -> Wrote(Me.Write(bs, b, j, x), Me.Write(H.Grown(bs, a, k), b, j, x), a, k):
  write.by(U32.is_eq(b, a), bs, a, k, b, j, x, {==}, g)

# An expression, and a code
# -------------------------

# LEMMA
def eval(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, +k: U32, +g: Big(bs, a, k)) -> Same(Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, n, vs, H.Grown(bs, a, k))):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{+i}:
      same.refl(Me.At(U32, vs, i, 0))
    case Sh.Exp.at{+b, +i}:
      same.bind(Me.Exp.eval(i, n, vs, bs), Me.Exp.eval(i, n, vs, H.Grown(bs, a, k)), j => Me.Read(bs, b, j), j => Me.Read(H.Grown(bs, a, k), b, j), eval(i, n, vs, bs, a, k, g), +j => read(bs, a, k, b, j, g))
    case Sh.Exp.op{+o, +x, +y}:
      same.bind(Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, n, vs, H.Grown(bs, a, k)), p => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), q => Me.Bin.eval(o, p, q)), p => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, H.Grown(bs, a, k)), q => Me.Bin.eval(o, p, q)),
        eval(x, n, vs, bs, a, k, g), +p => same.bind(Me.Exp.eval(y, n, vs, bs), Me.Exp.eval(y, n, vs, H.Grown(bs, a, k)), q => Me.Bin.eval(o, p, q), q => Me.Bin.eval(o, p, q), eval(y, n, vs, bs, a, k, g), +q => same.refl(Me.Bin.eval(o, p, q))))
    case Sh.Exp.ones{+x}:
      same.bind(Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, n, vs, H.Grown(bs, a, k)), p => Some{Me.Ones(p)}, p => Some{Me.Ones(p)}, eval(x, n, vs, bs, a, k, g), +p => {==})
    case Sh.Exp.pick{+c, +x, +y}:
      same.bind(Me.Exp.eval(c, n, vs, bs), Me.Exp.eval(c, n, vs, H.Grown(bs, a, k)),
        p => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, bs), q => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), r => Some{Me.Pick(p, q, r)})),
        p => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, H.Grown(bs, a, k)), q => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, H.Grown(bs, a, k)), r => Some{Me.Pick(p, q, r)})), eval(c, n, vs, bs, a, k, g),
        +p => same.bind(Me.Exp.eval(x, n, vs, bs), Me.Exp.eval(x, n, vs, H.Grown(bs, a, k)), q => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, bs), r => Some{Me.Pick(p, q, r)}), q => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, H.Grown(bs, a, k)), r => Some{Me.Pick(p, q, r)}),
          eval(x, n, vs, bs, a, k, g), +q => same.bind(Me.Exp.eval(y, n, vs, bs), Me.Exp.eval(y, n, vs, H.Grown(bs, a, k)), r => Some{Me.Pick(p, q, r)}, r => Some{Me.Pick(p, q, r)}, eval(y, n, vs, bs, a, k, g), +r => {==})))
    case Sh.Exp.lane{}:
      {==}

# LAW: a code with a meaning has the same one on a longer memory
def run(c: Sh.Code, +n: U32, +z: U32, +i: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +a: U32, +k: U32, +g: Big(bs, a, k)) -> Ran(Me.Code.run(c, n, z, i, vs, bs), Me.Code.run(c, n, z, i, vs, H.Grown(bs, a, k)), a, k):
  match c:
    case Sh.Code.end{}:
      ({==}, g)
    case Sh.Code.set{+v, +e, +d}:
      ran.bind(Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, n, vs, H.Grown(bs, a, k)), a, k, x => Me.Code.run(d, n, z, i, Me.With(U32, vs, v, 0, x), bs), x => Me.Code.run(d, n, z, i, Me.With(U32, vs, v, 0, x), H.Grown(bs, a, k)),
        eval(e, n, vs, bs, a, k, g), +x => run(d, n, z, i, Me.With(U32, vs, v, 0, x), bs, a, k, g))
    case Sh.Code.put{+b, +at, +e, +d}:
      ran.bind(Me.Exp.eval(at, n, vs, bs), Me.Exp.eval(at, n, vs, H.Grown(bs, a, k)), a, k,
        j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, z, i, vs, cs))),
        j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, H.Grown(bs, a, k)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(H.Grown(bs, a, k), b, j, x), cs => Me.Code.run(d, n, z, i, vs, cs))), eval(at, n, vs, bs, a, k, g),
        +j => ran.bind(Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, n, vs, H.Grown(bs, a, k)), a, k, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, j, x), cs => Me.Code.run(d, n, z, i, vs, cs)),
          x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(H.Grown(bs, a, k), b, j, x), cs => Me.Code.run(d, n, z, i, vs, cs)), eval(e, n, vs, bs, a, k, g),
          +x => ran.write(Me.Write(bs, b, j, x), Me.Write(H.Grown(bs, a, k), b, j, x), a, k, cs => Me.Code.run(d, n, z, i, vs, cs), write(bs, a, k, b, j, x, g), +cs => +g2 => run(d, n, z, i, vs, cs, a, k, g2))))
    case Sh.Code.if{+t, +p, +q, +d}:
      ran.bind(Me.Exp.eval(t, n, vs, bs), Me.Exp.eval(t, n, vs, H.Grown(bs, a, k)), a, k,
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(p, n, z, i, vs, bs), Me.Code.run(q, n, z, i, vs, bs)), ws => cs => Me.Code.run(d, n, z, i, ws, cs)),
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(p, n, z, i, vs, H.Grown(bs, a, k)), Me.Code.run(q, n, z, i, vs, H.Grown(bs, a, k))), ws => cs => Me.Code.run(d, n, z, i, ws, cs)), eval(t, n, vs, bs, a, k, g),
        +x => ran.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(p, n, z, i, vs, bs), Me.Code.run(q, n, z, i, vs, bs)),
          Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(p, n, z, i, vs, H.Grown(bs, a, k)), Me.Code.run(q, n, z, i, vs, H.Grown(bs, a, k))), a, k, ws => cs => Me.Code.run(d, n, z, i, ws, cs),
          ran.pick(U32.is_ne(x, 0), Me.Code.run(p, n, z, i, vs, bs), Me.Code.run(p, n, z, i, vs, H.Grown(bs, a, k)), Me.Code.run(q, n, z, i, vs, bs), Me.Code.run(q, n, z, i, vs, H.Grown(bs, a, k)), a, k,
            run(p, n, z, i, vs, bs, a, k, g), run(q, n, z, i, vs, bs, a, k, g)), +ws => +cs => +g2 => run(d, n, z, i, ws, cs, a, k, g2)))
    case Sh.Code.switch{+e, +ps, +d}:
      ran.bind(Me.Exp.eval(e, n, vs, bs), Me.Exp.eval(e, n, vs, H.Grown(bs, a, k)), a, k, x => Me.St.then(Me.Code.run(ps, n, x, 0, vs, bs), ws => cs => Me.Code.run(d, n, z, i, ws, cs)),
        x => Me.St.then(Me.Code.run(ps, n, x, 0, vs, H.Grown(bs, a, k)), ws => cs => Me.Code.run(d, n, z, i, ws, cs)), eval(e, n, vs, bs, a, k, g),
        +x => ran.then(Me.Code.run(ps, n, x, 0, vs, bs), Me.Code.run(ps, n, x, 0, vs, H.Grown(bs, a, k)), a, k, ws => cs => Me.Code.run(d, n, z, i, ws, cs), run(ps, n, x, 0, vs, bs, a, k, g), +ws => +cs => +g2 => run(d, n, z, i, ws, cs, a, k, g2)))
    case Sh.Code.case{+p, +rest}:
      ran.pick(U32.is_eq(i, z), Me.Code.run(p, n, z, i, vs, bs), Me.Code.run(p, n, z, i, vs, H.Grown(bs, a, k)), Me.Code.run(rest, n, z, U32.inc(i), vs, bs), Me.Code.run(rest, n, z, U32.inc(i), vs, H.Grown(bs, a, k)), a, k,
        run(p, n, z, i, vs, bs, a, k, g), run(rest, n, z, U32.inc(i), vs, bs, a, k, g))

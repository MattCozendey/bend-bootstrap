import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_same.bend as Sa

# The real buffers and those of a way
# ===================================
#
# For Done.law. Ways.law speaks of a lane that only its turns and the host change. In the modules the start and the end of a dispatch write more: the words of control that say what the host did last, the counts of the pages, one word of the memory. So a way is made
# on buffers m of its own, and u are those that are there. Likes: each word that m has is in u with the same value, or it is free. u may have more words.
# LEMMA turn: a turn on m that reads no free word is a turn on u, and the two stay so

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

# The free words
# --------------

# links: where the words behind the machine begin. thirty, eight: whether the words 34 and 38, which count the pages, are free. waits: whether an answer of the host waits, and so the words 4 and 5 are not. spare: the word of the memory
type Free is Data:
  Free{links: Nat, thirty: Bool, eight: Bool, waits: Bool, spare: U32}

def When(b: Bool, +a: Nat, +n: Nat, rest: Ck.Spans()) -> Ck.Spans():
  match b:
    case True{}:
      Con{Ck.Span{a, n}, rest}
    case False{}:
      rest

# the words of control that are not free: the status, the registers and the frames, and the four words of the collector in bulk
def Control.kept(+links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool) -> Ck.Spans():
  When(waits, 4n, 2n, When(Bool.not(thirty), 34n, 1n, When(Bool.not(eight), 38n, 1n,
    [Ck.Span{0n, 1n}, Ck.Span{16n, 18n}, Ck.Span{35n, 3n}, Ck.Span{39n, 7n}, Ck.Span{50n, Nat.sub(links, 50n)}, Ck.Span{Nat.add(links, 96n), 4n}])))

def Control.free(+i: U32, +links: Nat, +thirty: Bool, +eight: Bool, +waits: Bool) -> Bool:
  Bool.not(Ck.In(Control.kept(links, thirty, eight, waits), U32.to_nat(i)))

def Is.free(f: Free, b: U32, +i: U32) -> Bool:
  match f:
    case Free{+links, +thirty, +eight, +waits, +spare}:
      match b:
        case 0: Control.free(i, links, thirty, eight, waits)
        case 1: U32.is_eq(i, spare)
        case _: False{}

# behind the machine, where no turn writes. u may have no such word
def Is.past(f: Free, b: U32, +i: U32) -> Bool:
  match f:
    case Free{+links, _, _, _, _}:
      match b:
        case 0: Nat.is_le(links, U32.to_nat(i))
        case _: False{}

# One word
# --------

def Same(x: Mu(), +y: Mu(), +free: Bool, +past: Bool) -> Data:
  match x:
    case None{}:
      Unit
    case Some{+a}:
      Sa.Alt({y == Some{a} : Mu()}, K.P2(Yes(free), Sa.Alt(Yes(past), Sigma<&2, &2, U32, z => {y == Some{z} : Mu()}>)))

type Pt is Data:
  Pt{f: Free, b: U32, m: Mm.Buffers, u: Mm.Buffers}

def At(p: Pt, +i: U32) -> Data:
  match p:
    case Pt{+f, +b, +m, +u}:
      Same(Me.Read(m, b, i), Me.Read(u, b, i), Is.free(f, b, i), Is.past(f, b, i))

def Each(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  Sa.All(~Pt, ~At, Pt{f, b, m, u}, n)

# the whole buffer b, with the words behind its end
def Whole(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(m, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}

# the arrays and the program have no free word
def Four(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Each(n, f, m, u, 0), K.P2(Each(n, f, m, u, 1), K.P2(Whole(m, u, 2), Whole(m, u, 3))))

def Most(+n: Nat) -> Data:
  {n == U32.to_nat(1073741824) : Nat}

def Likes(+f: Free, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Nat, n => K.P2(Most(n), Four(n, f, m, u))>

# what a turn reads and writes
def Bar(+f: Free, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{T.Touch{False{}, +b, +i}, rest}:
      Bool.not(Is.free(f, b, i)) && Bar(f, rest)
    case Con{T.Touch{True{}, +b, +i}, rest}:
      Bool.not(Is.past(f, b, i)) && Bar(f, rest)

def bar.one(t: T.Touch, +rest: T.Touches(), +f: Free, +b: U32, +i: U32, e: {T.Touch{False{}, b, i} == t : T.Touch}, h: Yes(Bar(f, Con{t, rest}))) -> Yes(Bool.not(Is.free(f, b, i))):
  K.and.l(Bool.not(Is.free(f, b, i)), Bar(f, rest), (%Equal.sym(T.Touch, T.Touch{False{}, b, i}, t, e) : Yes(Bar(f, Con{_, rest})); h))

def bar.rest(t: T.Touch, +rest: T.Touches(), +f: Free, h: Yes(Bar(f, Con{t, rest}))) -> Yes(Bar(f, rest)):
  match t h:
    case T.Touch{False{}, +b, +i} +h0:
      K.and.r(Bool.not(Is.free(f, b, i)), Bar(f, rest), h0)
    case T.Touch{True{}, +b, +i} +h0:
      K.and.r(Bool.not(Is.past(f, b, i)), Bar(f, rest), h0)

def bar.past(t: T.Touch, +rest: T.Touches(), +f: Free, +b: U32, +i: U32, e: {T.Touch{True{}, b, i} == t : T.Touch}, h: Yes(Bar(f, Con{t, rest}))) -> Yes(Bool.not(Is.past(f, b, i))):
  K.and.l(Bool.not(Is.past(f, b, i)), Bar(f, rest), (%Equal.sym(T.Touch, T.Touch{True{}, b, i}, t, e) : Yes(Bar(f, Con{_, rest})); h))

# a word that the turn writes
def bar.put(ts: T.Touches(), +f: Free, +b: U32, +i: U32, g: St.In(T.Touch{True{}, b, i}, ts), +h: Yes(Bar(f, ts))) -> Yes(Bool.not(Is.past(f, b, i))):
  match ts g:
    case Nil{} e:
      Empty.absurd(Yes(Bool.not(Is.past(f, b, i))), e)
    case Con{+t, +rest} Inl{e}:
      bar.past(t, rest, f, b, i, e, h)
    case Con{+t, +rest} Inr{m}:
      bar.put(rest, f, b, i, m, bar.rest(t, rest, f, h))

def bar.at(ts: T.Touches(), +f: Free, +b: U32, +i: U32, g: St.In(T.Touch{False{}, b, i}, ts), +h: Yes(Bar(f, ts))) -> Yes(Bool.not(Is.free(f, b, i))):
  match ts g:
    case Nil{} e:
      Empty.absurd(Yes(Bool.not(Is.free(f, b, i))), e)
    case Con{+t, +rest} Inl{e}:
      bar.one(t, rest, f, b, i, e, h)
    case Con{+t, +rest} Inr{g1}:
      bar.at(rest, f, b, i, g1, bar.rest(t, rest, f, h))

# Reads
# -----

def same.refl(x: Mu(), +free: Bool, +past: Bool) -> Same(x, x, free, past):
  match x:
    case None{}:
      Unit{}
    case Some{_}:
      Inl{{==}}

def each.whole(n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +e: Whole(m, u, b)) -> Each(n, f, m, u, b):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ((%e : Same(Me.Read(m, b, Gr.U(p)), W.Read.at(_, Gr.U(p)), Is.free(f, b, Gr.U(p)), Is.past(f, b, Gr.U(p))); same.refl(Me.Read(m, b, Gr.U(p)), Is.free(f, b, Gr.U(p)), Is.past(f, b, Gr.U(p)))), each.whole(p, f, m, u, b, e))

def each.of(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Four(n, f, m, u), lo: Sa.Four.is(b)) -> Each(n, f, m, u, b):
  (a0, (a1, (a2, a3))) = h
  match lo:
    case Inl{e}:
      Sa.back(x => Each(n, f, m, u, x), b, 0, e, a0)
    case Inr{Inl{e}}:
      Sa.back(x => Each(n, f, m, u, x), b, 1, e, a1)
    case Inr{Inr{Inl{e}}}:
      Sa.back(x => Each(n, f, m, u, x), b, 2, e, each.whole(n, f, m, u, 2, a2))
    case Inr{Inr{Inr{e}}}:
      Sa.back(x => Each(n, f, m, u, x), b, 3, e, each.whole(n, f, m, u, 3, a3))

def word.at(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +y: U32, +en: Most(n), h: Four(n, f, m, u), lo: Sa.Four.is(b), +g: {Me.Read(m, b, i) == Some{y} : Mu()}) -> Same(Some{y}, Me.Read(u, b, i), Is.free(f, b, i), Is.past(f, b, i)):
  %g : Same(_, Me.Read(u, b, i), Is.free(f, b, i), Is.past(f, b, i))
  Sa.all.at(~Pt, ~At, Pt{f, b, m, u}, n, i, each.of(n, f, m, u, b, h, lo), Sa.in.small(m, b, i, n, K.p2.snd({Sa.Raw(m, b, i) == Some{y} : Mu()}, W.In(m, b, i), Sa.raw.read(m, b, i, y, g)), en))

def word.same(+y: U32, +x: Mu(), free: Bool, +past: Bool, e: Yes(Bool.not(free)), h: Same(Some{y}, x, free, past)) -> {x == Some{y} : Mu()}:
  match free e h:
    case _ _ Inl{a}:
      a
    case True{} e0 Inr{_}:
      K.ff({x == Some{y} : Mu()}, e0)
    case False{} _ Inr{Tuple{a, _}}:
      K.ff({x == Some{y} : Mu()}, a)

def word.some(+y: U32, +x: Mu(), +free: Bool, past: Bool, e: Yes(Bool.not(past)), h: Same(Some{y}, x, free, past)) -> Sigma<&2, &2, U32, z => {x == Some{z} : Mu()}>:
  match past e h:
    case _ _ Inl{a}:
      (y, a)
    case False{} _ Inr{Tuple{_, Inr{a}}}:
      a
    case False{} _ Inr{Tuple{_, Inl{a}}}:
      K.ff(Sigma<&2, &2, U32, z => {x == Some{z} : Mu()}>, a)
    case True{} e0 Inr{_}:
      K.ff(Sigma<&2, &2, U32, z => {x == Some{z} : Mu()}>, e0)

# LEMMA: a word that is not free
def read(+f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +y: U32, h: Likes(f, m, u), lo: Sa.Four.is(b), +e: Yes(Bool.not(Is.free(f, b, i))), +g: {Me.Read(m, b, i) == Some{y} : Mu()}) -> {Me.Read(u, b, i) == Some{y} : Mu()}:
  (+n, h1) = h
  (+en, a) = h1
  word.same(y, Me.Read(u, b, i), Is.free(f, b, i), Is.past(f, b, i), e, word.at(n, f, m, u, b, i, y, en, a, lo, g))

def some(+f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +y: U32, h: Likes(f, m, u), lo: Sa.Four.is(b), +e: Yes(Bool.not(Is.past(f, b, i))), +g: {Me.Read(m, b, i) == Some{y} : Mu()}) -> Sigma<&2, &2, U32, z => {Me.Read(u, b, i) == Some{z} : Mu()}>:
  (+n, h1) = h
  (+en, a) = h1
  word.some(y, Me.Read(u, b, i), Is.free(f, b, i), Is.past(f, b, i), e, word.at(n, f, m, u, b, i, y, en, a, lo, g))

# Writes
# ------

# one write in both
def Both(p: Pt, q: Pt) -> Data:
  match p q:
    case Pt{+f, +c, +m, +u} Pt{+f2, +c2, +z, +y}:
      Sigma<&2, &2, U32, b => Sigma<&2, &2, U32, i => Sigma<&2, &2, U32, x => K.P2(K.P2({Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}), K.P2({f == f2 : Free}, {c == c2 : U32}))>>>

def put.here(c: Bool, d: Bool, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +j: U32, +ec: {U32.is_eq(k, b) == c : Bool}, +ed: {U32.is_eq(j, i) == d : Bool}, e: {W.Apart(b, i, k, j) == False{} : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}) -> At(Pt{f, k, z, y}, j):
  match c d:
    case True{} True{}:
      %Equal.sym(U32, k, b, Q.eq.of(k, b, ec)) : At(Pt{f, _, z, y}, j)
      %Equal.sym(U32, j, i, Q.eq.of(j, i, ed)) : At(Pt{f, b, z, y}, _)
      %Equal.sym(Mu(), Me.Read(z, b, i), Some{x}, W.there(m, b, i, x, z, h)) : Same(_, Me.Read(y, b, i), Is.free(f, b, i), Is.past(f, b, i))
      Inl{W.there(u, b, i, x, y, g)}
    case False{} _:
      K.ft(At(Pt{f, k, z, y}, j), (%ec : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, i))) == False{} : Bool}; e))
    case True{} False{}:
      K.ft(At(Pt{f, k, z, y}, j), Equal.trans(Bool, True{}, Bool.or(Bool.not(U32.is_eq(k, b)), True{}), False{}, Equal.sym(Bool, Bool.or(Bool.not(U32.is_eq(k, b)), True{}), True{}, K.or.t(Bool.not(U32.is_eq(k, b)))), (%ed : {Bool.or(Bool.not(U32.is_eq(k, b)), Bool.not(_)) == False{} : Bool}; e)))

def put.at(c: Bool, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +j: U32, +e: {W.Apart(b, i, k, j) == c : Bool}, +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, a: At(Pt{f, k, m, u}, j)) -> At(Pt{f, k, z, y}, j):
  match c:
    case True{}:
      %Equal.sym(Mu(), Me.Read(z, k, j), Me.Read(m, k, j), W.other(m, b, i, x, z, k, j, h, e)) : Same(_, Me.Read(y, k, j), Is.free(f, k, j), Is.past(f, k, j))
      %Equal.sym(Mu(), Me.Read(y, k, j), Me.Read(u, k, j), W.other(u, b, i, x, y, k, j, g, e)) : Same(Me.Read(m, k, j), _, Is.free(f, k, j), Is.past(f, k, j))
      a
    case False{}:
      put.here(U32.is_eq(k, b), U32.is_eq(j, i), f, m, u, z, y, b, i, x, k, j, {==}, {==}, e, h, g)

def put.step(+p: Pt, +q: Pt, +j: U32, c: Both(p, q), a: At(p, j)) -> At(q, j):
  match p q:
    case Pt{+f, +k, +m, +u} Pt{+f2, +k2, +z, +y}:
      (+b, c1) = c
      (+i, c2) = c1
      (+x, c3) = c2
      (c4, c5) = c3
      (+h, +g) = c4
      (e0, e1) = c5
      %e0 : At(Pt{_, k2, z, y}, j)
      %e1 : At(Pt{f, _, z, y}, j)
      put.at(W.Apart(b, i, k, j), f, m, u, z, y, b, i, x, k, j, {==}, h, g, a)

def each.put(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, a: Each(n, f, m, u, k)) -> Each(n, f, z, y, k):
  Sa.all.map(~Pt, ~At, ~Both, ~put.step, Pt{f, k, m, u}, Pt{f, k, z, y}, n, (b, (i, (x, ((h, g), ({==}, {==}))))), a)

def whole.off(+m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +ec: {U32.is_eq(k, b) == False{} : Bool}, h: W.Changed(m, b, i, x, z)) -> {Mm.Buffers.at(z, k) == Mm.Buffers.at(m, k) : Maybe<&2, Mm.Buffer>}:
  (+d, h1) = h
  (_, h2) = h1
  (_, e) = h2
  %e : {Mm.Buffers.at(_, k) == Mm.Buffers.at(m, k) : Maybe<&2, Mm.Buffer>}
  W.with.other(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), k, ec)

def whole.on(+m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +a: Whole(m, u, b), h: W.Changed(m, b, i, x, z), g: W.Changed(u, b, i, x, y)) -> Whole(z, y, b):
  (+d, h1) = h
  (+d1, h2) = h1
  (_, d2) = h2
  (+e, g1) = g
  (+e1, g2) = g1
  (_, e2) = g2
  +ed = {K.some.inj(Mm.Buffer, e, d, Equal.trans(Maybe<&2, Mm.Buffer>, Some{e}, Mm.Buffers.at(u, b), Some{d}, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Some{e}, e1), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Mm.Buffers.at(m, b), Some{d}, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Mm.Buffers.at(u, b), a), d1))) : {e == d : Mm.Buffer}}
  %d2 : Whole(_, y, b)
  %e2 : Whole(W.Written(m, b, i, x, d), _, b)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, b, i, x, d), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, Mm.Buffers.at(W.Written(u, b, i, x, e), b), W.with.same(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x))),
    Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(u, b, i, x, e), b), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, (%ed : {Mm.Buffers.at(W.Written(u, b, i, x, e), b) == Some{Mm.Buffer.with_word(_, i, Me.Word.of(x))} : Maybe<&2, Mm.Buffer>}; W.with.same(u, b, Mm.Buffer.with_word(e, i, Me.Word.of(x))))))

def whole.if(c: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +ec: {U32.is_eq(k, b) == c : Bool}, h: W.Changed(m, b, i, x, z), g: W.Changed(u, b, i, x, y), +a: Whole(m, u, k)) -> Whole(z, y, k):
  match c:
    case False{}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(z, k), Mm.Buffers.at(m, k), Mm.Buffers.at(y, k), whole.off(m, z, b, i, x, k, ec, h),
        Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, k), Mm.Buffers.at(u, k), Mm.Buffers.at(y, k), a, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(y, k), Mm.Buffers.at(u, k), whole.off(u, y, b, i, x, k, ec, g))))
    case True{}:
      +kb = {Q.eq.of(k, b, ec) : {k == b : U32}}
      %Equal.sym(U32, k, b, kb) : Whole(z, y, _)
      whole.on(m, u, z, y, b, i, x, (%kb : Whole(m, u, _); a), h, g)

def whole.put(+m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +k: U32, +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, a: Whole(m, u, k)) -> Whole(z, y, k):
  whole.if(U32.is_eq(k, b), m, u, z, y, b, i, x, k, {==}, W.changed(m, b, i, x, z, h), W.changed(u, b, i, x, y, g), a)

def four.put(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, +g: {Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, a: Four(n, f, m, u)) -> Four(n, f, z, y):
  (a0, (a1, (a2, a3))) = a
  (each.put(n, f, m, u, z, y, b, i, x, 0, h, g, a0), (each.put(n, f, m, u, z, y, b, i, x, 1, h, g, a1), (whole.put(m, u, z, y, b, i, x, 2, h, g, a2), whole.put(m, u, z, y, b, i, x, 3, h, g, a3))))

def Wrote(+f: Free, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, y => K.P2({Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, Likes(f, z, y))>

def wrote.can(+n: Nat, +f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, +en: Most(n), a: Four(n, f, m, u), +h: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}, c: W.Can(u, b, i, x)) -> Wrote(f, u, z, b, i, x):
  (+y, +g) = c
  (y, (g, (n, (en, four.put(n, f, m, u, z, y, b, i, x, h, g, a)))))

def in.some(+u: Mm.Buffers, +b: U32, +i: U32, h: Sigma<&2, &2, U32, z => {Me.Read(u, b, i) == Some{z} : Mu()}>) -> W.In(u, b, i):
  (+y, e) = h
  K.p2.snd({Sa.Raw(u, b, i) == Some{y} : Mu()}, W.In(u, b, i), Sa.raw.read(u, b, i, y, e))

def in.both(+f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, h: Likes(f, m, u), lo: Sa.Four.is(b), +p: Yes(Bool.not(Is.past(f, b, i))), g: Sigma<&2, &2, U32, y => {Me.Read(m, b, i) == Some{y} : Mu()}>) -> W.In(u, b, i):
  (+y, +e) = g
  in.some(u, b, i, some(f, m, u, b, i, y, h, lo, p, e))

# LEMMA: what is written in both is the same in both, free or not
def write(+f: Free, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, +h: Likes(f, m, u), lo: Sa.Four.is(b), +p: Yes(Bool.not(Is.past(f, b, i))), +g: {Me.Write(m, b, i, x) == Some{z} : Sa.Mb()}) -> Wrote(f, u, z, b, i, x):
  (+n, h1) = h
  (+en, a) = h1
  wrote.can(n, f, m, u, z, b, i, x, en, a, g, W.can(u, b, i, x, in.both(f, m, u, b, i, h, lo, p, Sa.in.some(m, b, i, Sa.wrote.in.of(m, b, i, x, z, W.changed(m, b, i, x, z, g))))))

# A turn
# ------

type Run is Data:
  Run{f: Free, ts: List<&2, T.Touch>}

def Run.ts(r: Run) -> T.Touches():
  match r:
    case Run{_, ts}:
      ts

def Rel(r: Run, +q: Unit, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match r:
    case Run{+f, +ts}:
      K.P2(Likes(f, m, u), Yes(Bar(f, ts)))

def clear(q: Unit, i: U32, e: Sh.Exp) -> Unit:
  Unit{}

def meet(q: Unit, r: Unit) -> Unit:
  Unit{}

def puts(q: Unit, +b: U32, y: Sh.Exp, e: Sh.Exp, d: Sh.Code) -> Maybe<&2, Unit>:
  Some{Unit{}}

def reads(+r: Run, +q: Unit, +vs: Vs(), +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Run.ts(r)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  match r:
    case Run{+f, +ts}:
      (l, +c) = a
      read(f, m, u, b, i, y, l, Sa.four.is(b, lo), bar.at(ts, f, b, i, g, c), h)

def sets(+r: Run, +q: Unit, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: Sh.Exp, +n: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Rel(r, q, vs, m, u)) -> Rel(r, clear(q, i, e), Me.With(U32, vs, i, 0, x), m, u):
  match r:
    case Run{_, _}:
      a

def one(+r: Run, +q: Unit, +q2: Unit, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q, vs, m, u)) -> Rel(r, meet(q, q2), vs, m, u):
  match r:
    case Run{_, _}:
      a

def other(+r: Run, +q: Unit, +q2: Unit, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(r, q2, vs, m, u)) -> Rel(r, meet(q, q2), vs, m, u):
  match r:
    case Run{_, _}:
      a

def wrote.rel(+f: Free, +ts: T.Touches(), +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: Yes(Bar(f, ts)), h: Wrote(f, u, z, b, i, x)) -> Sigma<&2, &2, Mm.Buffers, y => K.P2({Me.Write(u, b, i, x) == Some{y} : Sa.Mb()}, K.P2(Likes(f, z, y), Yes(Bar(f, ts))))>:
  (+y, h1) = h
  (e, l) = h1
  (y, (e, (l, c)))

def writes(+r: Run, +q: Unit, +q2: Unit, +w: Lf.Put.at, +u: Mm.Buffers, a: Rel(r, q, Lf.Put.vs(w), Lf.Put.m(w), u), f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Unit>}, ok: Lf.Put.ok(w, Run.ts(r))) ->
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Mm.Buffers>}, Rel(r, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match r w:
    case Run{+f0, +ts} Lf.Put.at{+b, +yy, +e, +d, +n, +kk, +i, +vs, +v, +x, +m, +z}:
      (+l, +c) = a
      (lo, g1) = ok
      (_, g2) = g1
      (_, g3) = g2
      (w, g4) = g3
      (_, +h) = g4
      wrote.rel(f0, ts, u, z, b, v, x, c, write(f0, m, u, z, b, v, x, l, Sa.four.is(b, lo), bar.put(ts, f0, b, v, w, c), h))

def turn.flow() -> {Lf.Flow(~Unit, ~clear, ~puts, ~meet, Ma.Turn(), Unit{}) == Some{Unit{}} : Maybe<&2, Unit>}:
  {==}

def turn.low() -> Yes(Lf.Code.low(Ma.Turn())):
  {==}

def Ts.of(+vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m)

# the turn that ends in ws and m2 goes the same way on u
def Turned(+f: Free, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u) == Some{Me.St{ws, u2}} : Maybe<&2, Me.St>}, K.P2(Likes(f, m2, u2), {Ts.of(vs, u) == Ts.of(vs, m) : T.Touches()}))>

def turn.out(+f: Free, +ts: T.Touches(), +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, h: Lf.Out(~Run, ~Unit, ~Rel, Run{f, ts}, Unit{}, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, u), Ts.of(vs, u), Ts.of(vs, m), Me.St{ws, m2})) -> Turned(f, vs, m, u, ws, m2):
  (+u2, h1) = h
  (e, h2) = h1
  (a, t) = h2
  (l, _) = a
  (u2, (e, (l, t)))

# LEMMA
def turn(+f: Free, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +m2: Mm.Buffers, +h: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, m) == Some{Me.St{ws, m2}} : Maybe<&2, Me.St>}, b: Yes(Bar(f, Ts.of(vs, m))), l: Likes(f, m, u)) -> Turned(f, vs, m, u, ws, m2):
  +ts = Ts.of(vs, m)
  turn.out(f, ts, vs, m, u, ws, m2, Lf.code(~Run, ~Unit, ~Rel, ~Run.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Run{f, ts}, Ma.Turn(), Unit{}, Unit{}, 0, 0, 0, vs, m, u, Me.St{ws, m2}, h, turn.flow(), turn.low(), Tl.subs.all(ts), (l, b)))

# An answer of the host, with other words of the host before and behind it
# ========================================================================
#
# One answer of Goes.go of ./lanes_solo_call.bend, where the words 1 and 46 to 49 get the same new values before and behind it. LEMMA same: words that were the same are the same then, those five too. LEMMA host: the answer with all that the walk
# says of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_writes.bend as Tw
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rides.bend as Ri
import ./lanes_x2_ask_on.bend as Xo
import ./lanes_x2_ask_step.bend as Xs

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# Words that were the same
# ------------------------

def New(+i: U32, +j: U32, +x: U32, +r: Mu()) -> Mu():
  Bool.pick(Mu(), U32.is_eq(j, i), Maybe.map(&2, U32, U32, _ => U32{Me.Word.of(x)}, r), r)

def new.none(z: Bool, +x: U32) -> {Bool.pick(Mu(), z, Maybe.map(&2, U32, U32, _ => U32{Me.Word.of(x)}, None{}), None{}) == None{} : Mu()}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def read.none(+m: Mm.Buffers, +j: U32, +e: {Mm.Buffers.at(m, 0) == None{} : MB()}) -> {Me.Read(m, 0, j) == None{} : Mu()}:
  Equal.cong(MB(), Mu(), q => Maybe.bind(&2, Mm.Buffer, U32, q, c => Me.Read.of(c, j)), Mm.Buffers.at(m, 0), None{}, e)

def put.read(q: MB(), +m: Mm.Buffers, +i: U32, +x: U32, +j: U32, +e: {Mm.Buffers.at(m, 0) == q : MB()}) -> {Me.Read(Tw.Put(m, 0, i, Me.Word.of(x)), 0, j) == New(i, j, x, Me.Read(m, 0, j)) : Mu()}:
  match q:
    case None{}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, Me.Word.of(x)), m, Tw.put.none(m, 0, i, Me.Word.of(x), e)) : {Me.Read(_, 0, j) == New(i, j, x, Me.Read(m, 0, j)) : Mu()}
      %Equal.sym(Mu(), Me.Read(m, 0, j), None{}, read.none(m, j, e)) : {_ == New(i, j, x, _) : Mu()}
      Equal.sym(Mu(), New(i, j, x, None{}), None{}, new.none(U32.is_eq(j, i), x))
    case Some{+d}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, Me.Word.of(x)), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x))), Tw.put.some(m, 0, i, Me.Word.of(x), d, e)) : {Me.Read(_, 0, j) == New(i, j, x, Me.Read(m, 0, j)) : Mu()}
      Sa.put.new(True{}, m, d, 0, j, 0, i, Me.Word.of(x), {==}, e)

def put.same(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +j: U32, +e: {Me.Read(v, 0, j) == Me.Read(w, 0, j) : Mu()}) -> {Me.Read(Tw.Put(v, 0, i, Me.Word.of(x)), 0, j) == Me.Read(Tw.Put(w, 0, i, Me.Word.of(x)), 0, j) : Mu()}:
  K.trans3(Mu(), Me.Read(Tw.Put(v, 0, i, Me.Word.of(x)), 0, j), New(i, j, x, Me.Read(v, 0, j)), New(i, j, x, Me.Read(w, 0, j)), Me.Read(Tw.Put(w, 0, i, Me.Word.of(x)), 0, j), put.read(Mm.Buffers.at(v, 0), v, i, x, j, {==}),
    Equal.cong(Mu(), Mu(), r => New(i, j, x, r), Me.Read(v, 0, j), Me.Read(w, 0, j), e), Equal.sym(Mu(), Me.Read(Tw.Put(w, 0, i, Me.Word.of(x)), 0, j), New(i, j, x, Me.Read(w, 0, j)), put.read(Mm.Buffers.at(w, 0), w, i, x, j, {==})))

# LEMMA
def same(ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +j: U32, +e: {Me.Read(v, 0, j) == Me.Read(w, 0, j) : Mu()}) -> {Me.Read(Bx.On(ms, v), 0, j) == Me.Read(Bx.On(ms, w), 0, j) : Mu()}:
  match ms:
    case Nil{}:
      e
    case Con{Bl.Mark{+i, +x}, +rest}:
      same(rest, Tw.Put(v, 0, i, Me.Word.of(x)), Tw.Put(w, 0, i, Me.Word.of(x)), j, put.same(v, w, i, x, j, e))

def same.words(n: Nat, +ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, h: S.Words.both(n, v, 0, i, w, 0, i)) -> S.Words.both(n, Bx.On(ms, v), 0, i, Bx.On(ms, w), 0, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, r}:
      (same(ms, v, w, Gr.U(Nat.add(i, p)), x), same.words(p, ms, v, w, i, r))

# the size of control stays
def size(ms: Bl.Marks(), +v: Mm.Buffers) -> {W.Size(Bx.On(ms, v), 0) == W.Size(v, 0) : Mu()}:
  match ms:
    case Nil{}:
      {==}
    case Con{Bl.Mark{+i, +x}, +rest}:
      Equal.trans(Mu(), W.Size(Bx.On(rest, Tw.Put(v, 0, i, Me.Word.of(x))), 0), W.Size(Tw.Put(v, 0, i, Me.Word.of(x)), 0), W.Size(v, 0), size(rest, Tw.Put(v, 0, i, Me.Word.of(x))), Ri.size.of(Mm.Buffers.at(v, 0), v, i, Me.Word.of(x), {==}))

# One word, one buffer
# --------------------

def At(+e: Mm.Buffers, +v: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(e, b) == Mm.Buffers.at(v, b) : MB()}

def said(+ms: Bl.Marks(), +v: Mm.Buffers, +j: U32, +x: U32, +o: Bl.Other(ms, 0, j), h: S.Control.is(v, j, x)) -> S.Control.is(Bx.On(ms, v), j, x):
  Equal.trans(Mu(), Me.Read(Bx.On(ms, v), 0, j), Me.Read(v, 0, j), Some{x}, Bx.on.read(ms, v, 0, j, o), h)

def buffer(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: At(Bx.On(ms, v), v, b), +r: At(Bx.On(ms, w), w, b), h: At(w, v, b)) -> At(Bx.On(ms, w), Bx.On(ms, v), b):
  K.trans3(MB(), Mm.Buffers.at(Bx.On(ms, w), b), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), Mm.Buffers.at(Bx.On(ms, v), b), r, h, Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, v), b), Mm.Buffers.at(v, b), q))

def words.back(n: Nat, +e: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +b: U32, +i: Nat, +q: At(w2, w, b), h: S.Words.both(n, e, b, i, w, b, i)) -> S.Words.both(n, e, b, i, w2, b, i):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{x, r}:
      +k = {Gr.U(Nat.add(i, p)) : U32}
      (Equal.trans(Mu(), Me.Read(e, b, k), Me.Read(w, b, k), Me.Read(w2, b, k), x, Equal.sym(Mu(), Me.Read(w2, b, k), Me.Read(w, b, k), Equal.cong(MB(), Mu(), d => W.Read.at(d, k), Mm.Buffers.at(w2, b), Mm.Buffers.at(w, b), q))), words.back(p, e, w, w2, b, i, q, r))

def longer.of(+v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +b: U32, +r: At(w2, w, b), h: N.Longer(v2, w, b)) -> N.Longer(v2, w2, b):
  (+n, (s, x)) = h
  (n, (s, words.back(U32.to_nat(n), v2, w, w2, b, 0n, r, x)))

def longer(+v: Mm.Buffers, +v2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +b: U32, +q: At(v2, v, b), +r: At(w2, w, b), h: N.Longer(v, w, b)) -> N.Longer(v2, w2, b):
  longer.of(v2, w, w2, b, r, Ri.longer(v2, v, w, b, q, h))

# b is the memory or the arrays
def One(+b: U32) -> Data:
  Gc.Alt({b == 1 : U32}, {b == 2 : U32})

def at.one(+ms: Bl.Marks(), +v: Mm.Buffers, +b: U32, t: One(b)) -> At(Bx.On(ms, v), v, b):
  match t:
    case Inl{+a}:
      %Equal.sym(U32, b, 1, a) : At(Bx.On(ms, v), v, _)
      Ri.on.at(ms, v, 1, {==})
    case Inr{+a}:
      %Equal.sym(U32, b, 2, a) : At(Bx.On(ms, v), v, _)
      Ri.on.at(ms, v, 2, {==})

def are(+ms: Bl.Marks(), +v: Mm.Buffers, +b: U32, +p: U32, +t: One(b), h: N.Pages.are(v, b, p)) -> N.Pages.are(Bx.On(ms, v), b, p):
  Ri.are(Bx.On(ms, v), v, b, p, at.one(ms, v, b, t), h)

def pages.said(+ms: Bl.Marks(), +v: Mm.Buffers, +b: U32, +t: One(b), +o4: Bl.Other(ms, 0, 4), h: N.Pages.said(v, b)) -> N.Pages.said(Bx.On(ms, v), b):
  (+p, (x, s)) = h
  (p, (said(ms, v, 4, p, o4, x), Ri.size.at(Bx.On(ms, v), v, b, at.one(ms, v, b, t), Some{U32.mul(p, 16384)}, s)))

def more(+ms: Bl.Marks(), +v: Mm.Buffers, +b: U32, +q: U32, +t: One(b), +o4: Bl.Other(ms, 0, 4), h: N.Pages.more(v, b, q)) -> N.Pages.more(Bx.On(ms, v), b, q):
  (+y, (+p, (c, (a, x)))) = h
  (y, (p, (said(ms, v, 4, y, o4, c), (are(ms, v, b, p, t, a), x))))

# the count of the pages of b stays
def count(+ms: Bl.Marks(), +w: Mm.Buffers, +b: U32, +q: U32, t: One(b), +o34: Bl.Other(ms, 0, 34), +o38: Bl.Other(ms, 0, 38), h: S.Control.is(w, N.Served.count(b), q)) -> S.Control.is(Bx.On(ms, w), N.Served.count(b), q):
  match t:
    case Inl{+a}:
      %Equal.sym(U32, b, 1, a) : S.Control.is(Bx.On(ms, w), N.Served.count(_), q)
      said(ms, w, 34, q, o34, (%a : S.Control.is(w, N.Served.count(_), q); h))
    case Inr{+a}:
      %Equal.sym(U32, b, 2, a) : S.Control.is(Bx.On(ms, w), N.Served.count(_), q)
      said(ms, w, 38, q, o38, (%a : S.Control.is(w, N.Served.count(_), q); h))

# What the host puts
# ------------------

def answers(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), +o4: Bl.Other(ms, 0, 4), +o5: Bl.Other(ms, 0, 5), h: N.Answer.puts(v, w)) -> N.Answer.puts(Bx.On(ms, v), Bx.On(ms, w)):
  match h:
    case Inl{a}:
      Inl{said(ms, v, 0, 0, o0, a)}
    case Inr{Tuple{w5, Inl{Tuple{+b, Tuple{c3, Tuple{+tw, Tuple{sd, Tuple{+p, Tuple{w4, Tuple{l, x}}}}}}}}}}:
      Inr{(said(ms, w, 5, 0, o5, w5), Inl{(b, (said(ms, v, 3, b, o3, c3), (tw, (pages.said(ms, w, b, tw, o4, sd), (p, (said(ms, w, 4, p, o4, w4), (l, more(ms, v, b, p, tw, o4, x))))))))})}
    case Inr{Tuple{w5, Inr{Tuple{w4, Tuple{a1, a2}}}}}:
      Inr{(said(ms, w, 5, 0, o5, w5), Inr{(said(ms, w, 4, 0, o4, w4), (buffer(ms, v, w, 1, Ri.on.at(ms, v, 1, {==}), Ri.on.at(ms, w, 1, {==}), a1), buffer(ms, v, w, 2, Ri.on.at(ms, v, 2, {==}), Ri.on.at(ms, w, 2, {==}), a2)))})}

def asked(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), h: N.Pages.asked(v, w)) -> N.Pages.asked(Bx.On(ms, v), Bx.On(ms, w)):
  ((a, b), c) = h
  ((said(ms, v, 0, 4, o0, a), said(ms, v, 3, 1, o3, b)), same(ms, w, v, 34, c))

def known(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +x: U32, +y: U32, +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), +o34: Bl.Other(ms, 0, 34), h: Gc.Alt({x == y : U32}, Gc.Alt(S.Control.is(w, 34, y), Gc.Alt(S.Control.is(w, 34, 0), N.Pages.asked(v, w))))) ->
  Gc.Alt({x == y : U32}, Gc.Alt(S.Control.is(Bx.On(ms, w), 34, y), Gc.Alt(S.Control.is(Bx.On(ms, w), 34, 0), N.Pages.asked(Bx.On(ms, v), Bx.On(ms, w))))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{said(ms, w, 34, y, o34, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{said(ms, w, 34, 0, o34, a)}}}
    case Inr{Inr{Inr{a}}}:
      Inr{Inr{Inr{asked(ms, v, w, o0, o3, a)}}}

def open(+ms: Bl.Marks(), +v: Mm.Buffers, +o0: Bl.Other(ms, 0, 0), h: N.Status.open(v)) -> N.Status.open(Bx.On(ms, v)):
  match h:
    case Inl{a}:
      Inl{said(ms, v, 0, 0, o0, a)}
    case Inr{a}:
      Inr{said(ms, v, 0, 4, o0, a)}

def same.four(+ms: Bl.Marks(), +w: Mm.Buffers, +i: U32, +oi: Bl.Other(ms, 0, i), +o4: Bl.Other(ms, 0, 4), h: {Me.Read(w, 0, i) == Me.Read(w, 0, 4) : Mu()}) -> {Me.Read(Bx.On(ms, w), 0, i) == Me.Read(Bx.On(ms, w), 0, 4) : Mu()}:
  K.trans3(Mu(), Me.Read(Bx.On(ms, w), 0, i), Me.Read(w, 0, i), Me.Read(w, 0, 4), Me.Read(Bx.On(ms, w), 0, 4), Bx.on.read(ms, w, 0, i, oi), h, Equal.sym(Mu(), Me.Read(Bx.On(ms, w), 0, 4), Me.Read(w, 0, 4), Bx.on.read(ms, w, 0, 4, o4)))

def page(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +b: U32, +t: One(b), +oi: Bl.Other(ms, 0, i), +o4: Bl.Other(ms, 0, 4), h: N.Page.puts(v, w, i, b)) -> N.Page.puts(Bx.On(ms, v), Bx.On(ms, w), i, b):
  match h:
    case Inl{a}:
      Inl{same(ms, w, v, i, a)}
    case Inr{Tuple{a, c}}:
      Inr{(same.four(ms, w, i, oi, o4, a), pages.said(ms, w, b, t, o4, c))}

def arrays(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, h: N.Arrays.stay(v, w)) -> N.Arrays.stay(Bx.On(ms, v), Bx.On(ms, w)):
  %Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, w), 2), Mm.Buffers.at(w, 2), Ri.on.at(ms, w, 2, {==})) : {N.Buffer.all(_) == N.Buffer.all(Mm.Buffers.at(Bx.On(ms, v), 2)) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}
  %Equal.sym(MB(), Mm.Buffers.at(Bx.On(ms, v), 2), Mm.Buffers.at(v, 2), Ri.on.at(ms, v, 2, {==})) : {N.Buffer.all(Mm.Buffers.at(w, 2)) == N.Buffer.all(_) : Maybe<&2, Mt.Tree<Word(Nu.n32())>>}
  h

def size.same(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, h: N.Size.stays(v, w, 0)) -> N.Size.stays(Bx.On(ms, v), Bx.On(ms, w), 0):
  K.trans3(Mu(), W.Size(Bx.On(ms, w), 0), W.Size(w, 0), W.Size(v, 0), W.Size(Bx.On(ms, v), 0), size(ms, w), h, Equal.sym(Mu(), W.Size(Bx.On(ms, v), 0), W.Size(v, 0), size(ms, v)))

# the words that no mark may have
def Free(+ms: Bl.Marks()) -> Data:
  Gc.And(Gc.And(Bl.Other(ms, 0, 0), Gc.And(Bl.Other(ms, 0, 3), Bl.Other(ms, 0, 4))), Gc.And(Bl.Other(ms, 0, 5), Gc.And(Bl.Other(ms, 0, 34), Bl.Other(ms, 0, 38))))

def puts(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, f: Free(ms), p: N.Break.puts(v, w, two)) -> N.Break.puts(Bx.On(ms, v), Bx.On(ms, w), two):
  ((+o0, (+o3, +o4)), (+o5, (+o34, +o38))) = f
  ((z0, (b, ((an, (+x, (+y, ((a1, a2), (ls, kn))))), (op, (m, (n, (p1, (p2, (l1, (l2, c3)))))))))), (ta, ts)) = p
  ((said(ms, w, 0, 0, o0, z0), (same.words(23n, ms, v, w, 11n, b), ((answers(ms, v, w, o0, o3, o4, o5, an), (x, (y, ((are(ms, v, 1, x, Inl{{==}}, a1), are(ms, w, 1, y, Inl{{==}}, a2)), (ls, known(ms, v, w, x, y, o0, o3, o34, kn)))))), (open(ms, v, o0, op),
    (same.words(3n, ms, v, w, 35n, m), (same.words(Nat.sub(Sl.Slice.size(two), 39n), ms, v, w, 39n, n), (page(ms, v, w, 34, 1, Inl{{==}}, o34, o4, p1), (page(ms, v, w, 38, 2, Inr{{==}}, o38, o4, p2), (longer(v, Bx.On(ms, v), w, Bx.On(ms, w), 1, Ri.on.at(ms, v, 1, {==}), Ri.on.at(ms, w, 1, {==}), l1),
      (longer(v, Bx.On(ms, v), w, Bx.On(ms, w), 2, Ri.on.at(ms, v, 2, {==}), Ri.on.at(ms, w, 2, {==}), l2), buffer(ms, v, w, 3, Ri.on.at(ms, v, 3, {==}), Ri.on.at(ms, w, 3, {==}), c3))))))))))), (arrays(ms, v, w, ta), size.same(ms, v, w, ts)))

def next(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +la: Bool, +b: Bool, +o0: Bl.Other(ms, 0, 0), h: N.Break.next(la, v, w, b)) -> N.Break.next(la, Bx.On(ms, v), Bx.On(ms, w), b):
  match h:
    case Inl{Tuple{a, x}}:
      Inl{(said(ms, v, 0, 4, o0, a), x)}
    case Inr{Tuple{Tuple{z, Tuple{+p, Tuple{+q, Tuple{Tuple{a1, a2}, l}}}}, x}}:
      Inr{((said(ms, v, 0, 0, o0, z), (p, (q, ((are(ms, v, 1, p, Inl{{==}}, a1), are(ms, w, 1, q, Inl{{==}}, a2)), l)))), x)}

# What the walk says of it
# ------------------------

def counts(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, +t: One(b), +o34: Bl.Other(ms, 0, 34), +o38: Bl.Other(ms, 0, 38), h: Gc.Alt(S.Control.is(w, N.Served.count(b), q), N.Word.stays(v, w, N.Served.count(b)))) -> Gc.Alt(S.Control.is(Bx.On(ms, w), N.Served.count(b), q), N.Word.stays(Bx.On(ms, v), Bx.On(ms, w), N.Served.count(b))):
  match h:
    case Inl{a}:
      Inl{count(ms, w, b, q, t, o34, o38, a)}
    case Inr{a}:
      Inr{same(ms, w, v, N.Served.count(b), a)}

def served.pages(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, f: Free(ms), h: N.Served.pages(v, w)) -> N.Served.pages(Bx.On(ms, v), Bx.On(ms, w)):
  ((_, (+o3, +o4)), (+o5, (+o34, +o38))) = f
  (+b, (+y, (+p, (+q, ((+t, (c3, c4)), ((a1, a2), ((w4, (w5, c)), x))))))) = h
  (b, (y, (p, (q, ((t, (said(ms, v, 3, b, o3, c3), said(ms, v, 4, y, o4, c4))), ((are(ms, v, b, p, t, a1), are(ms, w, b, q, t, a2)), ((said(ms, w, 4, q, o4, w4), (said(ms, w, 5, 0, o5, w5), counts(ms, v, w, b, q, t, o34, o38, c))), x)))))))

def served.memory.of(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), +o34: Bl.Other(ms, 0, 34), h: Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(N.Word.stays(v, w, 34), S.Control.is(w, 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(w, 34, q), N.Pages.asked(v, w))))) ->
  Gc.Alt(Gc.And({p == q : U32}, Gc.Alt(N.Word.stays(Bx.On(ms, v), Bx.On(ms, w), 34), S.Control.is(Bx.On(ms, w), 34, q))), Gc.And(S.Yes(U32.is_le(p, q)), Gc.Alt(S.Control.is(Bx.On(ms, w), 34, q), N.Pages.asked(Bx.On(ms, v), Bx.On(ms, w))))):
  match h:
    case Inl{Tuple{e, Inl{a}}}:
      Inl{(e, Inl{same(ms, w, v, 34, a)})}
    case Inl{Tuple{e, Inr{a}}}:
      Inl{(e, Inr{said(ms, w, 34, q, o34, a)})}
    case Inr{Tuple{l, Inl{a}}}:
      Inr{(l, Inl{said(ms, w, 34, q, o34, a)})}
    case Inr{Tuple{l, Inr{a}}}:
      Inr{(l, Inr{asked(ms, v, w, o0, o3, a)})}

def served.memory(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, f: Free(ms), h: N.Served.memory(v, w)) -> N.Served.memory(Bx.On(ms, v), Bx.On(ms, w)):
  ((+o0, (+o3, _)), (_, (+o34, _))) = f
  (+p, (+q, ((a1, a2), x))) = h
  (p, (q, ((are(ms, v, 1, p, Inl{{==}}, a1), are(ms, w, 1, q, Inl{{==}}, a2)), served.memory.of(ms, v, w, p, q, o0, o3, o34, x))))

def size.two(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, h: N.Size.stays(v, w, 2)) -> N.Size.stays(Bx.On(ms, v), Bx.On(ms, w), 2):
  Equal.trans(Mu(), W.Size(Bx.On(ms, w), 2), W.Size(v, 2), W.Size(Bx.On(ms, v), 2), Ri.size.at(Bx.On(ms, w), w, 2, Ri.on.at(ms, w, 2, {==}), W.Size(v, 2), h), Equal.sym(Mu(), W.Size(Bx.On(ms, v), 2), W.Size(v, 2), Ri.size.at(Bx.On(ms, v), v, 2, Ri.on.at(ms, v, 2, {==}), W.Size(v, 2), {==})))

def served.a(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +f: Free(ms), +o0: Bl.Other(ms, 0, 0), h: Gc.Alt(S.Control.is(v, 0, 0), N.Served.pages(v, w))) -> Gc.Alt(S.Control.is(Bx.On(ms, v), 0, 0), N.Served.pages(Bx.On(ms, v), Bx.On(ms, w))):
  match h:
    case Inl{a}:
      Inl{said(ms, v, 0, 0, o0, a)}
    case Inr{a}:
      Inr{served.pages(ms, v, w, f, a)}

def served.b(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), h: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(N.Size.stays(v, w, 2), N.Word.stays(v, w, 38)))) ->
  Gc.Alt(Gc.And(S.Control.is(Bx.On(ms, v), 0, 4), S.Control.is(Bx.On(ms, v), 3, 2)), Gc.And(N.Size.stays(Bx.On(ms, v), Bx.On(ms, w), 2), N.Word.stays(Bx.On(ms, v), Bx.On(ms, w), 38))):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(said(ms, v, 0, 4, o0, a), said(ms, v, 3, 2, o3, b))}
    case Inr{Tuple{a, b}}:
      Inr{(size.two(ms, v, w, a), same(ms, w, v, 38, b))}

def served.of(+ms: Bl.Marks(), +v: Mm.Buffers, +w: Mm.Buffers, +f: Free(ms), +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), +o5: Bl.Other(ms, 0, 5), h: N.Served(0n, v, w)) -> N.Served(0n, Bx.On(ms, v), Bx.On(ms, w)):
  ((w1, w5), (a, (b, c))) = h
  ((same(ms, w, v, 1, w1), said(ms, w, 5, 0, o5, w5)), (served.a(ms, v, w, f, o0, a), (served.b(ms, v, w, o0, o3, b), served.memory(ms, v, w, f, c))))

# One answer
# ----------

def Done(+g: N.Prog, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool) -> Data:
  Gc.And(N.Break.puts(v, u, N.Prog.two(g)), Gc.And(N.Break.next(waits, v, u, b), N.Served(0n, v, u)))

def host.of(+ms: Bl.Marks(), +g: N.Prog, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +f: Free(ms), +o0: Bl.Other(ms, 0, 0), +o3: Bl.Other(ms, 0, 3), +o5: Bl.Other(ms, 0, 5), h: Done(g, waits, v, u, b)) -> Done(g, waits, Bx.On(ms, v), Bx.On(ms, u), b):
  (p, (n, s)) = h
  (puts(ms, v, u, N.Prog.two(g), f, p), (next(ms, v, u, waits, b, o0, n), served.of(ms, v, u, f, o0, o3, o5, s)))

# LEMMA
def host(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +g: N.Prog, +waits: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +n: Bool, h: Done(g, waits, v, u, n)) -> Done(g, waits, Xs.V(a, b, c, d, e, v), Xs.V(a, b, c, d, e, u), n):
  +o = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 0)}
  +o3 = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 3)}
  +o4 = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 4)}
  +o5 = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 5)}
  +o34 = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 34)}
  +o38 = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Bl.Other(Xo.Marks(a, b, c, d, e), 0, 38)}
  host.of(Xo.Marks(a, b, c, d, e), g, waits, v, u, n, ((o, (o3, o4)), (o5, (o34, o38))), o, o3, o5, h)

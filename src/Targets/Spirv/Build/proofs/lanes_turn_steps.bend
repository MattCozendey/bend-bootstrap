# A step of the machine of the first lane
# =======================================
#
# For the most turns of a call (./lanes_most_turns.bend). A step is a turn, a turn at a mark, or an answer of the host, which may give more memory. LEMMA shape: it changes no number of variables. LEMMA move: from buffers with the same words
# there is a step that leaves the same words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/picture.bend as P
import ../../Shader/proofs/state_key.bend as Sk
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Vs() -> Data:
  List<&2, U32>

def Runs(c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  {Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}

# an answer to a question, or more memory
def Open(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 4), N.Break.grown(v, u))

def Answered(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(N.Break.reads(v, u, two), Open(v, u))

def Step(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.Alt(N.Turned(two, vs, v, ws, u), Gc.Alt(N.Bulk(two, vs, v, ws, u), Gc.And({ws == vs : Vs()}, Answered(two, v, u))))

def Same(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  {P.Pics.of(v) == P.Pics.of(w) : P.Pics}

# The same words
# --------------

def reads(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +i: U32, e: Same(v, w), +k: {P.Known(b) == True{} : Bool}) -> {Me.Read(w, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Read(w, b, i), P.Pics.read(P.Pics.of(w), b, i), P.reads(w, b, i, k)) : {_ == Me.Read(v, b, i) : Maybe<&2, U32>}
  %e : {P.Pics.read(_, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}
  Equal.sym(Maybe<&2, U32>, Me.Read(v, b, i), P.Pics.read(P.Pics.of(v), b, i), P.reads(v, b, i, k))

def Pic.size(q: P.Pic) -> Maybe<&2, U32>:
  match q:
    case P.Pic.none{}:
      None{}
    case P.Pic.some{n, _}:
      Some{n}

def pic.size(a: Maybe<&2, Mm.Buffer>) -> {Pic.size(P.Pic.of(a)) == Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), a) : Maybe<&2, U32>}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def size.at(+v: Mm.Buffers, +b: U32, k: {P.Known(b) == True{} : Bool}) -> {Pic.size(P.Pics.at(P.Pics.of(v), b)) == Wr.Size(v, b) : Maybe<&2, U32>}:
  %Equal.sym(P.Pic, P.Pics.at(P.Pics.of(v), b), P.Pic.of(Mm.Buffers.at(v, b)), P.pics.at(v, b, k)) : {Pic.size(_) == Wr.Size(v, b) : Maybe<&2, U32>}
  pic.size(Mm.Buffers.at(v, b))

def sizes(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, e: Same(v, w), +k: {P.Known(b) == True{} : Bool}) -> {Wr.Size(w, b) == Wr.Size(v, b) : Maybe<&2, U32>}:
  %size.at(w, b, k) : {_ == Wr.Size(v, b) : Maybe<&2, U32>}
  %e : {Pic.size(P.Pics.at(_, b)) == Wr.Size(v, b) : Maybe<&2, U32>}
  size.at(v, b, k)

# A code
# ------

def Found(+ws: Vs(), +ps: P.Pics, m: Maybe<&2, Me.St>) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And({m == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, {ps == P.Pics.of(u) : P.Pics}))

def Sv(d: Vs(), m: P.MS()) -> Vs():
  match m:
    case None{}:
      d
    case Some{P.Seen{vs, _}}:
      vs

def Sp(d: P.Pics, m: P.MS()) -> P.Pics:
  match m:
    case None{}:
      d
    case Some{P.Seen{_, ps}}:
      ps

def found.at(+ws: Vs(), +xs: Vs(), +u: Mm.Buffers, +ps: P.Pics, a: {xs == ws : Vs()}, b: {P.Pics.of(u) == ps : P.Pics}) -> Found(ws, ps, Some{Me.St{xs, u}}):
  %a : Found(_, ps, Some{Me.St{xs, u}})
  (u, ({==}, Equal.sym(P.Pics, P.Pics.of(u), ps, b)))

def found(m: Maybe<&2, Me.St>, +ws: Vs(), +ps: P.Pics, +h: {P.Sees(m) == Some{P.Seen{ws, ps}} : P.MS()}) -> Found(ws, ps, m):
  match m:
    case None{}:
      K.none.some(P.Seen, Found(ws, ps, None{}), P.Seen{ws, ps}, h)
    case Some{Me.St{+xs, +u}}:
      found.at(ws, xs, u, ps, Equal.cong(P.MS(), Vs(), z => Sv(ws, z), Some{P.Seen{xs, P.Pics.of(u)}}, Some{P.Seen{ws, ps}}, h), Equal.cong(P.MS(), P.Pics, z => Sp(ps, z), Some{P.Seen{xs, P.Pics.of(u)}}, Some{P.Seen{ws, ps}}, h))

# LEMMA
def runs.move(+c: Sh.Code, +k: {P.Code.knows(c) == True{} : Bool}, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, e: Same(v, w), h: Runs(c, vs, v, ws, u)) -> Found(ws, P.Pics.of(u), Me.Code.run(c, 0, 0, 0, vs, w)):
  found(Me.Code.run(c, 0, 0, 0, vs, w), ws, P.Pics.of(u), (%Equal.sym(P.MS(), P.Sees(Me.Code.run(c, 0, 0, 0, vs, w)), P.Pic.run(c, 0, 0, 0, vs, P.Pics.of(w)), P.run(c, 0, 0, 0, vs, w, k)) : {_ == Some{P.Seen{ws, P.Pics.of(u)}} : P.MS()}; %e : {P.Pic.run(c, 0, 0, 0, vs, _) == Some{P.Seen{ws, P.Pics.of(u)}} : P.MS()};
    %P.run(c, 0, 0, 0, vs, v, k) : {_ == Some{P.Seen{ws, P.Pics.of(u)}} : P.MS()}; Equal.cong(Maybe<&2, Me.St>, P.MS(), z => P.Sees(z), Me.Code.run(c, 0, 0, 0, vs, v), Some{Me.St{ws, u}}, h)))

# LEMMA
def runs.shape(+c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Runs(c, vs, v, ws, u)) -> Sk.Shape(vs, v, ws, u):
  (%h : Sk.Keeps(vs, v, _); Sk.keeps(c, 0, 0, 0, vs, v))

def knows.turn() -> {P.Code.knows(Ma.Turn()) == True{} : Bool}:
  {==}

def knows.group() -> {P.Code.knows(G.Group.turn()) == True{} : Bool}:
  {==}

def Moves(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, t => Gc.And(Step(two, vs, w, ws, t), Same(u, t)))

# A turn with a mark
# ------------------

def marked(+vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, e: Same(v, w), h: N.Marked(vs, v)) -> N.Marked(vs, w):
  (+pc, (+k, (a, (b, c)))) = h
  (pc, (k, (a, ((%Equal.sym(Maybe<&2, U32>, Me.Read(w, 3, pc), Me.Read(v, 3, pc), reads(v, w, 3, pc, e, {==})) : {_ == Some{k} : Maybe<&2, U32>}; b), c))))

def control(+v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, e: Same(v, w), h: S.Control.is(v, i, x)) -> S.Control.is(w, i, x):
  %Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, i), Me.Read(v, 0, i), reads(v, w, 0, i, e, {==})) : {_ == Some{x} : Maybe<&2, U32>}
  h

def unmarked(+vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, e: Same(v, w), h: N.Unmarked(vs, v)) -> N.Unmarked(vs, w):
  (+pc, (+k, (a, (b, c)))) = h
  (pc, (k, (a, ((%Equal.sym(Maybe<&2, U32>, Me.Read(w, 3, pc), Me.Read(v, 3, pc), reads(v, w, 3, pc, e, {==})) : {_ == Some{k} : Maybe<&2, U32>}; b), c))))

def link(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, e: Same(v, w), h: S.Link.is(v, two, i, x)) -> S.Link.is(w, two, i, x):
  (%Equal.sym(Maybe<&2, U32>, S.Link(w, two, i), S.Link(v, two, i), reads(v, w, 0, U32.add(Gr.U(Sl.Slice.links(two)), i), e, {==})) : {_ == Some{x} : Maybe<&2, U32>}; h)

def may(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +e: Same(v, w), h: N.Turn.may(two, vs, v)) -> N.Turn.may(two, vs, w):
  match h:
    case Inl{h}:
      Inl{unmarked(vs, v, w, e, h)}
    case Inr{Tuple{a, b}}:
      Inr{(link(two, v, w, G.At.follow(), 0, e, a), link(two, v, w, G.At.copy(), 0, e, b))}

def turn.of(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, q: Gc.And(S.Control.is(w, 0, 0), N.Turn.may(two, vs, w)), h: Found(ws, P.Pics.of(u), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, w))) -> Moves(two, vs, w, ws, u):
  (+t, (r, e)) = h
  (t, (Inl{(q, r)}, e))

def turned(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: Same(v, w), h: N.Turned(two, vs, v, ws, u)) -> Moves(two, vs, w, ws, u):
  ((q, m), r) = h
  turn.of(two, vs, w, ws, u, (control(v, w, 0, 0, e, q), may(two, vs, v, w, e, m)), runs.move(Ma.Turn(), knows.turn(), vs, v, w, ws, u, e, r))

def More(+two: Nat, +xs: Vs()) -> Data:
  Gc.And(N.More.has(xs, G.On(), 1), Gc.And(N.More.has(xs, G.Rel(), Gr.U(Sl.Slice.links(two))), Gc.And(N.More.has(xs, G.Goes(), 0), N.More.has(xs, G.Again(), 0))))

def bulk.of(+two: Nat, +vs: Vs(), +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +ys: Vs(), a: Gc.And(S.Control.is(w, 0, 0), N.Marked(vs, w)), b: More(two, xs), c: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat},
  h: Found(List.append(&2, U32, ws, ys), P.Pics.of(u), Me.Code.run(G.Group.turn(), 0, 0, 0, List.append(&2, U32, vs, xs), w))) -> Moves(two, vs, w, ws, u):
  (+t, (r, e)) = h
  (t, (Inr{Inl{(xs, (ys, (a, (b, (c, r)))))}}, e))

def bulk(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: Same(v, w), h: N.Bulk(two, vs, v, ws, u)) -> Moves(two, vs, w, ws, u):
  (+xs, (+ys, ((q, m), (b, (c, r))))) = h
  bulk.of(two, vs, w, ws, u, xs, ys, (control(v, w, 0, 0, e, q), marked(vs, v, w, e, m)), b, c, runs.move(G.Group.turn(), knows.group(), List.append(&2, U32, vs, xs), v, w, List.append(&2, U32, ws, ys), u, e, r))

def len.eq(xs: Vs()) -> {Sk.Len(U32, xs) == List.length(&2, U32, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, Sk.Len(U32, r), List.length(&2, U32, r), len.eq(r))

def len.of(+ws: Vs(), +vs: Vs(), h: {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}) -> {Sk.Len(U32, ws) == Sk.Len(U32, vs) : Nat}:
  Equal.trans(Nat, Sk.Len(U32, ws), List.length(&2, U32, ws), Sk.Len(U32, vs), len.eq(ws), Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Sk.Len(U32, vs), h, Equal.sym(Nat, Sk.Len(U32, vs), List.length(&2, U32, vs), len.eq(vs))))

def Long(+vs: Vs(), +ws: Vs()) -> Data:
  {Sk.Len(U32, ws) == Sk.Len(U32, vs) : Nat}

def bulk.long(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: N.Bulk(two, vs, v, ws, u)) -> Long(vs, ws):
  (+xs, (+ys, (_, (_, (c, _))))) = h
  len.of(ws, vs, c)

# The answer of the host
# ----------------------

# as Sc.Buffer.same: the buffer b is the same one
def At.same(+t: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(t, b) == Mm.Buffers.at(u, b) : Maybe<&2, Mm.Buffer>}

def at.read(+t: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, e: At.same(t, u, b)) -> {Me.Read(t, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Maybe.bind(&2, Mm.Buffer, U32, z, c => Me.Read.of(c, i)), Mm.Buffers.at(t, b), Mm.Buffers.at(u, b), e)

def at.size(+t: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: At.same(t, u, b)) -> {Wr.Size(t, b) == Wr.Size(u, b) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), z), Mm.Buffers.at(t, b), Mm.Buffers.at(u, b), e)

def both.move(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +i: Nat, +j: Nat, +e: Same(v, w), +c: At.same(t, u, 0), h: S.Words.both(n, v, 0, i, u, 0, j)) -> S.Words.both(n, w, 0, i, t, 0, j):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (a, b) = h
      (Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Gr.U(Nat.add(i, p))), Me.Read(v, 0, Gr.U(Nat.add(i, p))), Me.Read(t, 0, Gr.U(Nat.add(j, p))), reads(v, w, 0, Gr.U(Nat.add(i, p)), e, {==}),
        Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(Nat.add(i, p))), Me.Read(u, 0, Gr.U(Nat.add(j, p))), Me.Read(t, 0, Gr.U(Nat.add(j, p))), a, Equal.sym(Maybe<&2, U32>, Me.Read(t, 0, Gr.U(Nat.add(j, p))), Me.Read(u, 0, Gr.U(Nat.add(j, p))), at.read(t, u, 0, Gr.U(Nat.add(j, p)), c)))), both.move(p, v, w, u, t, i, j, e, c, b))

def both.same(n: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +b: U32, +c: At.same(t, w, b)) -> S.Words.both(n, w, b, 0n, t, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Equal.sym(Maybe<&2, U32>, Me.Read(t, b, Gr.U(p)), Me.Read(w, b, Gr.U(p)), at.read(t, w, b, Gr.U(p), c)), both.same(p, w, t, b, c))

def told(+u: Mm.Buffers, +t: Mm.Buffers, +i: U32, +x: U32, +c: At.same(t, u, 0), h: S.Control.is(u, i, x)) -> S.Control.is(t, i, x):
  %Equal.sym(Maybe<&2, U32>, Me.Read(t, 0, i), Me.Read(u, 0, i), at.read(t, u, 0, i, c)) : {_ == Some{x} : Maybe<&2, U32>}
  h

# the size of a buffer that got nothing
def Sized(+u: Mm.Buffers, +t: Mm.Buffers, +b: U32) -> Data:
  {Wr.Size(t, b) == Wr.Size(u, b) : Maybe<&2, U32>}

def pages(+u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +c: At.same(t, u, 0), s: Sized(u, t, b), h: N.Pages.said(u, b)) -> N.Pages.said(t, b):
  (+p, (a, z)) = h
  (p, (told(u, t, 4, p, c, a), (%Equal.sym(Maybe<&2, U32>, Wr.Size(t, b), Wr.Size(u, b), s) : {_ == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}; z)))

def pages.one(+u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +c: At.same(t, u, 0), s1: Sized(u, t, 1), s2: Sized(u, t, 2), o: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), h: N.Pages.said(u, b)) -> N.Pages.said(t, b):
  match o:
    case Inl{+e}:
      %Equal.sym(U32, b, 1, e) : N.Pages.said(t, _)
      pages(u, t, 1, c, s1, (%e : N.Pages.said(u, _); h))
    case Inr{+e}:
      %Equal.sym(U32, b, 2, e) : N.Pages.said(t, _)
      pages(u, t, 2, c, s2, (%e : N.Pages.said(u, _); h))

def page.puts(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +i: U32, +b: U32, +e: Same(v, w), +c: At.same(t, u, 0), s: Sized(u, t, b), h: N.Page.puts(v, u, i, b)) -> N.Page.puts(w, t, i, b):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, i), Me.Read(u, 0, i), Me.Read(w, 0, i), at.read(t, u, 0, i, c), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(v, 0, i), Me.Read(w, 0, i), a, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, i), Me.Read(v, 0, i), reads(v, w, 0, i, e, {==}))))}
    case Inr{x}:
      (a, q) = x
      Inr{(Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, i), Me.Read(u, 0, i), Me.Read(t, 0, 4), at.read(t, u, 0, i, c), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, i), Me.Read(u, 0, 4), Me.Read(t, 0, 4), a, Equal.sym(Maybe<&2, U32>, Me.Read(t, 0, 4), Me.Read(u, 0, 4), at.read(t, u, 0, 4, c)))), pages(u, t, b, c, s, q))}

def longer(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, c: At.same(t, w, b), h: N.Longer(v, u, b)) -> N.Longer(w, t, b):
  (+n, (a, _)) = h
  (n, ((%Equal.sym(Maybe<&2, U32>, Wr.Size(w, b), Wr.Size(v, b), sizes(v, w, b, e, k)) : {_ == Some{n} : Maybe<&2, U32>}; a), both.same(U32.to_nat(n), w, t, b, c)))

def open.move(+v: Mm.Buffers, +w: Mm.Buffers, +e: Same(v, w), h: N.Status.open(v)) -> N.Status.open(w):
  match h:
    case Inl{a}:
      Inl{control(v, w, 0, 0, e, a)}
    case Inr{a}:
      Inr{control(v, w, 0, 4, e, a)}

# b has the size in u that it has in v
def sized(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, c: At.same(t, w, b), s: {Wr.Size(u, b) == Wr.Size(v, b) : Maybe<&2, U32>}) -> Sized(u, t, b):
  Equal.trans(Maybe<&2, U32>, Wr.Size(t, b), Wr.Size(w, b), Wr.Size(u, b), at.size(t, w, b, c), Equal.trans(Maybe<&2, U32>, Wr.Size(w, b), Wr.Size(v, b), Wr.Size(u, b), sizes(v, w, b, e, k), Equal.sym(Maybe<&2, U32>, Wr.Size(u, b), Wr.Size(v, b), s)))

# The picture after the answer
# ----------------------------

def words.eq(n: Nat, +d: Mm.Buffer, +f: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +ev: {Mm.Buffers.at(v, b) == Some{d} : Maybe<&2, Mm.Buffer>}, +eu: {Mm.Buffers.at(u, b) == Some{f} : Maybe<&2, Mm.Buffer>}, h: S.Words.both(n, v, b, 0n, u, b, 0n)) -> {P.Words(n, d) == P.Words(n, f) : P.Ws()}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      (a, r) = h
      %{(%ev : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, Gr.U(p))) == Me.Read.of(f, Gr.U(p)) : Maybe<&2, U32>}; %eu : {Me.Read(v, b, Gr.U(p)) == Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, Gr.U(p))) : Maybe<&2, U32>}; a) : {Me.Read.of(d, Gr.U(p)) == Me.Read.of(f, Gr.U(p)) : Maybe<&2, U32>}} :
        {Con{Me.Read.of(d, Gr.U(p)), P.Words(p, d)} == Con{_, P.Words(p, f)} : P.Ws()}
      Equal.cong(P.Ws(), P.Ws(), z => Con{Me.Read.of(d, Gr.U(p)), z}, P.Words(p, d), P.Words(p, f), words.eq(p, d, f, v, u, b, ev, eu, r))

def size.some(+n: U32, +m: U32, h: {Some{n} == Some{m} : Maybe<&2, U32>}) -> {n == m : U32}:
  K.some.inj(U32, n, m, h)

def pic.eq(+n: U32, +d: Mm.Buffer, +f: Mm.Buffer, a: {Mm.Buffer.size(d) == n : U32}, b: {Mm.Buffer.size(f) == n : U32}, h: {P.Words(U32.to_nat(n), d) == P.Words(U32.to_nat(n), f) : P.Ws()}) -> {P.Pic.of(Some{f}) == P.Pic.of(Some{d}) : P.Pic}:
  %Equal.sym(U32, Mm.Buffer.size(d), n, a) : {P.Pic.of(Some{f}) == P.Pic.some{_, P.Words(U32.to_nat(_), d)} : P.Pic}
  %Equal.sym(U32, Mm.Buffer.size(f), n, b) : {P.Pic.some{_, P.Words(U32.to_nat(_), f)} == P.Pic.some{n, P.Words(U32.to_nat(n), d)} : P.Pic}
  Equal.cong(P.Ws(), P.Pic, z => P.Pic.some{n, z}, P.Words(U32.to_nat(n), f), P.Words(U32.to_nat(n), d), Equal.sym(P.Ws(), P.Words(U32.to_nat(n), d), P.Words(U32.to_nat(n), f), h))

def map.size(m: Maybe<&2, Mm.Buffer>) -> Maybe<&2, U32>:
  Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), m)

# buffers with the same first words, as many as they have
def pic.longer(a: Maybe<&2, Mm.Buffer>, c: Maybe<&2, Mm.Buffer>, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +n: U32, +ea: {Mm.Buffers.at(v, b) == a : Maybe<&2, Mm.Buffer>}, +ec: {Mm.Buffers.at(u, b) == c : Maybe<&2, Mm.Buffer>}, sv: {map.size(a) == Some{n} : Maybe<&2, U32>}, su: {map.size(c) == Some{n} : Maybe<&2, U32>},
  h: S.Words.both(U32.to_nat(n), v, b, 0n, u, b, 0n)) -> {P.Pic.of(c) == P.Pic.of(a) : P.Pic}:
  match a c:
    case Some{+d} Some{+f}:
      pic.eq(n, d, f, size.some(Mm.Buffer.size(d), n, sv), size.some(Mm.Buffer.size(f), n, su), words.eq(U32.to_nat(n), d, f, v, u, b, ea, ec, h))
    case None{} +c0:
      K.none.some(U32, {P.Pic.of(c0) == P.Pic.of(None{}) : P.Pic}, n, sv)
    case Some{+d} None{}:
      K.none.some(U32, {P.Pic.of(None{}) == P.Pic.of(Some{d}) : P.Pic}, n, su)

def grown(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: N.Longer(v, u, b), s: {Wr.Size(u, b) == Wr.Size(v, b) : Maybe<&2, U32>}) -> {P.Pic.of(Mm.Buffers.at(u, b)) == P.Pic.of(Mm.Buffers.at(v, b)) : P.Pic}:
  (+n, (+a, w)) = h
  pic.longer(Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), v, u, b, n, {==}, {==}, a, Equal.trans(Maybe<&2, U32>, Wr.Size(u, b), Wr.Size(v, b), Some{n}, s, a), w)

def pic.at(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, e: Same(v, w), +k: {P.Known(b) == True{} : Bool}) -> {P.Pic.of(Mm.Buffers.at(v, b)) == P.Pic.of(Mm.Buffers.at(w, b)) : P.Pic}:
  %P.pics.at(v, b, k) : {_ == P.Pic.of(Mm.Buffers.at(w, b)) : P.Pic}
  %P.pics.at(w, b, k) : {P.Pics.at(P.Pics.of(v), b) == _ : P.Pic}
  Equal.cong(P.Pics, P.Pic, z => P.Pics.at(z, b), P.Pics.of(v), P.Pics.of(w), e)

# the buffer b of t is that of w, and u has in it what v has
def pic.copy(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, c: At.same(t, w, b), h: {P.Pic.of(Mm.Buffers.at(u, b)) == P.Pic.of(Mm.Buffers.at(v, b)) : P.Pic}) -> {P.Pic.of(Mm.Buffers.at(u, b)) == P.Pic.of(Mm.Buffers.at(t, b)) : P.Pic}:
  Equal.trans(P.Pic, P.Pic.of(Mm.Buffers.at(u, b)), P.Pic.of(Mm.Buffers.at(v, b)), P.Pic.of(Mm.Buffers.at(t, b)), h, Equal.trans(P.Pic, P.Pic.of(Mm.Buffers.at(v, b)), P.Pic.of(Mm.Buffers.at(w, b)), P.Pic.of(Mm.Buffers.at(t, b)), pic.at(v, w, b, e, k),
    Equal.cong(Maybe<&2, Mm.Buffer>, P.Pic, z => P.Pic.of(z), Mm.Buffers.at(w, b), Mm.Buffers.at(t, b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, b), Mm.Buffers.at(w, b), c))))

def of.at(+t: Mm.Buffers, +u: Mm.Buffers, +b: U32, c: At.same(t, u, b)) -> {P.Pic.of(Mm.Buffers.at(t, b)) == P.Pic.of(Mm.Buffers.at(u, b)) : P.Pic}:
  Equal.cong(Maybe<&2, Mm.Buffer>, P.Pic, z => P.Pic.of(z), Mm.Buffers.at(t, b), Mm.Buffers.at(u, b), c)

def is.some(q: P.Pic) -> Bool:
  match q:
    case P.Pic.none{}:
      False{}
    case P.Pic.some{_, _}:
      True{}

# w has the words of v, and u is v after the answer. t is built from both, buffer by buffer: b is that of u, or it is that of w, and then the answer left it as it was
def From(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32) -> Data:
  Gc.Alt(At.same(t, u, b), Gc.And(At.same(t, w, b), At.same(u, v, b)))

def from.size(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, h: From(v, w, u, t, b)) -> Sized(u, t, b):
  match h:
    case Inl{c}:
      at.size(t, u, b, c)
    case Inr{Tuple{c, z}}:
      sized(v, w, u, t, b, e, k, c, at.size(u, v, b, z))

def longer.up(n: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, +c: At.same(t, u, b), h: S.Words.both(n, v, b, 0n, u, b, 0n)) -> S.Words.both(n, w, b, 0n, t, b, 0n):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (a, r) = h
      (Equal.trans(Maybe<&2, U32>, Me.Read(w, b, Gr.U(p)), Me.Read(v, b, Gr.U(p)), Me.Read(t, b, Gr.U(p)), reads(v, w, b, Gr.U(p), e, k), Equal.trans(Maybe<&2, U32>, Me.Read(v, b, Gr.U(p)), Me.Read(u, b, Gr.U(p)), Me.Read(t, b, Gr.U(p)), a, Equal.sym(Maybe<&2, U32>, Me.Read(t, b, Gr.U(p)), Me.Read(u, b, Gr.U(p)), at.read(t, u, b, Gr.U(p), c)))),
        longer.up(p, v, w, u, t, b, e, k, c, r))

def longer.of(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, +c: At.same(t, u, b), h: N.Longer(v, u, b)) -> N.Longer(w, t, b):
  (+n, (a, x)) = h
  (n, ((%Equal.sym(Maybe<&2, U32>, Wr.Size(w, b), Wr.Size(v, b), sizes(v, w, b, e, k)) : {_ == Some{n} : Maybe<&2, U32>}; a), longer.up(U32.to_nat(n), v, w, u, t, b, e, k, c, x)))

def from.longer(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, h: From(v, w, u, t, b), l: N.Longer(v, u, b)) -> N.Longer(w, t, b):
  match h:
    case Inl{c}:
      longer.of(v, w, u, t, b, e, k, c, l)
    case Inr{Tuple{c, _}}:
      longer(v, w, u, t, b, e, k, c, l)

def from.pic(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +b: U32, +e: Same(v, w), +k: {P.Known(b) == True{} : Bool}, h: From(v, w, u, t, b)) -> {P.Pic.of(Mm.Buffers.at(u, b)) == P.Pic.of(Mm.Buffers.at(t, b)) : P.Pic}:
  match h:
    case Inl{c}:
      Equal.sym(P.Pic, P.Pic.of(Mm.Buffers.at(t, b)), P.Pic.of(Mm.Buffers.at(u, b)), of.at(t, u, b, c))
    case Inr{Tuple{c, z}}:
      pic.copy(v, w, u, t, b, e, k, c, of.at(u, v, b, z))

def are.sized(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +p: U32, s: Sized(v, w, b), h: N.Pages.are(v, b, p)) -> N.Pages.are(w, b, p):
  (l, z) = h
  (l, (%Equal.sym(Maybe<&2, U32>, Wr.Size(w, b), Wr.Size(v, b), s) : {_ == Some{U32.mul(p, 16384)} : Maybe<&2, U32>}; z))

def one.of(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: Same(v, w), o: Gc.Alt({b == 1 : U32}, {b == 2 : U32})) -> Sized(v, w, b):
  match o:
    case Inl{+x}:
      %Equal.sym(U32, b, 1, x) : Sized(v, w, _)
      sizes(v, w, 1, e, {==})
    case Inr{+x}:
      %Equal.sym(U32, b, 2, x) : Sized(v, w, _)
      sizes(v, w, 2, e, {==})

def more.move(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: U32, +e: Same(v, w), o: Gc.Alt({b == 1 : U32}, {b == 2 : U32}), h: N.Pages.more(v, b, q)) -> N.Pages.more(w, b, q):
  (+y, (+p, (a, (z, g)))) = h
  (y, (p, (control(v, w, 4, y, e, a), (are.sized(v, w, b, p, one.of(v, w, b, e, o), z), g))))

def known.asked(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +c0: At.same(t, u, 0), h: N.Pages.asked(v, u)) -> N.Pages.asked(w, t):
  ((a, b), c) = h
  ((control(v, w, 0, 4, e, a), control(v, w, 3, 1, e, b)), Equal.trans(Maybe<&2, U32>, Me.Read(t, 0, 34), Me.Read(u, 0, 34), Me.Read(w, 0, 34), at.read(t, u, 0, 34, c0),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 34), Me.Read(v, 0, 34), Me.Read(w, 0, 34), c, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, 34), Me.Read(v, 0, 34), reads(v, w, 0, 34, e, {==})))))

def known.said(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +q: U32, +e: Same(v, w), +c0: At.same(t, u, 0), h: Gc.Alt(S.Control.is(u, 34, q), Gc.Alt(S.Control.is(u, 34, 0), N.Pages.asked(v, u)))) -> Gc.Alt(S.Control.is(t, 34, q), Gc.Alt(S.Control.is(t, 34, 0), N.Pages.asked(w, t))):
  match h:
    case Inl{a}:
      Inl{told(u, t, 34, q, c0, a)}
    case Inr{Inl{a}}:
      Inr{Inl{told(u, t, 34, 0, c0, a)}}
    case Inr{Inr{a}}:
      Inr{Inr{known.asked(v, w, u, t, e, c0, a)}}

def known.if(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +p: U32, +q: U32, +e: Same(v, w), +c0: At.same(t, u, 0), h: Gc.Alt({p == q : U32}, Gc.Alt(S.Control.is(u, 34, q), Gc.Alt(S.Control.is(u, 34, 0), N.Pages.asked(v, u))))) ->
  Gc.Alt({p == q : U32}, Gc.Alt(S.Control.is(t, 34, q), Gc.Alt(S.Control.is(t, 34, 0), N.Pages.asked(w, t)))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{known.said(v, w, u, t, q, e, c0, a)}

def known(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +c0: At.same(t, u, 0), f1: From(v, w, u, t, 1), h: N.Pages.known(v, u)) -> N.Pages.known(w, t):
  (+p, (+q, ((a, b), (l, g)))) = h
  (p, (q, ((are.sized(v, w, 1, p, sizes(v, w, 1, e, {==}), a), are.sized(u, t, 1, q, from.size(v, w, u, t, 1, e, {==}, f1), b)), (l, known.if(v, w, u, t, p, q, e, c0, g)))))

# the answer from w to t
def puts(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +c0: At.same(t, u, 0), +f1: From(v, w, u, t, 1), +f2: From(v, w, u, t, 2), +c3: At.same(t, w, 3), q: N.Answer.puts(w, t), h: N.Break.reads(v, u, two)) -> N.Break.reads(w, t, two):
  (a, (b, ((_, k), (o, (m, (n, (p1, (p2, (l1, (l2, _)))))))))) = h
  (told(u, t, 0, 0, c0, a), (both.move(23n, v, w, u, t, 11n, 11n, e, c0, b), ((q, known(v, w, u, t, e, c0, f1, k)), (open.move(v, w, e, o), (both.move(3n, v, w, u, t, 35n, 35n, e, c0, m), (both.move(Nat.sub(Sl.Slice.size(two), 39n), v, w, u, t, 39n, 39n, e, c0, n),
    (page.puts(v, w, u, t, 34, 1, e, c0, from.size(v, w, u, t, 1, e, {==}, f1), p1), (page.puts(v, w, u, t, 38, 2, e, c0, from.size(v, w, u, t, 2, e, {==}, f2), p2), (from.longer(v, w, u, t, 1, e, {==}, f1, l1), (from.longer(v, w, u, t, 2, e, {==}, f2, l2), c3))))))))))

def three(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: N.Break.reads(v, u, two)) -> At.same(u, v, 3):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, (_, c)))))))))) = h
  c

def open.same(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +z: Sized(u, t, 1), h: Open(v, u)) -> Open(w, t):
  match h:
    case Inl{o}:
      Inl{control(v, w, 0, 4, e, o)}
    case Inr{Tuple{o, Tuple{+p, Tuple{+q, Tuple{Tuple{a, b}, l}}}}}:
      Inr{(control(v, w, 0, 0, e, o), (p, (q, ((are.sized(v, w, 1, p, sizes(v, w, 1, e, {==}), a), are.sized(u, t, 1, q, z, b)), l))))}

def moved(+two: Nat, +vs: Vs(), +ws: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), ev: {ws == vs : Vs()}, +c0: At.same(t, u, 0), +f1: From(v, w, u, t, 1), +f2: From(v, w, u, t, 2), +c3: At.same(t, w, 3), q: N.Answer.puts(w, t), +h: N.Break.reads(v, u, two), o: Open(v, u)) -> Moves(two, vs, w, ws, u):
  (t, (Inr{Inr{(ev, (puts(two, v, w, u, t, e, c0, f1, f2, c3, q, h), open.same(v, w, u, t, e, from.size(v, w, u, t, 1, e, {==}, f1), o)))}}, Sk.four(t, u, from.pic(v, w, u, t, 0, e, {==}, Inl{c0}), from.pic(v, w, u, t, 1, e, {==}, f1), from.pic(v, w, u, t, 2, e, {==}, f2), from.pic(v, w, u, t, 3, e, {==}, Inr{(c3, three(two, v, u, h))}))))

# the host gave pages of b
def Gives(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Gc.And(S.Control.is(v, 3, b), Gc.And(Gc.Alt({b == 1 : U32}, {b == 2 : U32}), Gc.And(N.Pages.said(u, b), Hp.Ex(U32, p => Gc.And(S.Control.is(u, 4, p), Gc.And(S.Yes(U32.is_lt(p, 65536)), N.Pages.more(v, b, p))))))))

def gives(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +c0: At.same(t, u, 0), +c1: At.same(t, u, 1), +c2: At.same(t, u, 2), a: S.Control.is(u, 5, 0), h: Gives(v, u)) -> N.Answer.puts(w, t):
  (+b, (x, (+o, (q, (+p, (y, (z, g))))))) = h
  Inr{(told(u, t, 5, 0, c0, a), Inl{(b, (control(v, w, 3, b, e, x), (o, (pages.one(u, t, b, c0, at.size(t, u, 1, c1), at.size(t, u, 2, c2), o, q), (p, (told(u, t, 4, p, c0, y), (z, more.move(v, w, b, p, e, o, g))))))))})}

# w has a buffer 3, or none, as v
def none.of(a: Maybe<&2, Mm.Buffer>, h: {P.Pic.of(a) == P.Pic.none{} : P.Pic}) -> {a == None{} : Maybe<&2, Mm.Buffer>}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      K.ft({Some{d} == None{} : Maybe<&2, Mm.Buffer>}, Equal.cong(P.Pic, Bool, z => is.some(z), P.Pic.of(Some{d}), P.Pic.none{}, h))

# there was no question, or the host gave pages
def Given(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(v, 0, 0), Gc.And(S.Control.is(u, 5, 0), Gives(v, u)))

def given(+v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +e: Same(v, w), +c0: At.same(t, u, 0), +c1: At.same(t, u, 1), +c2: At.same(t, u, 2), h: Given(v, u)) -> N.Answer.puts(w, t):
  match h:
    case Inl{z}:
      Inl{control(v, w, 0, 0, e, z)}
    case Inr{Tuple{a, g}}:
      gives(v, w, u, t, e, c0, c1, c2, a, g)

def grants(m: Maybe<&2, Mm.Buffer>, +two: Nat, +vs: Vs(), +ws: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +em: {Mm.Buffers.at(w, 3) == m : Maybe<&2, Mm.Buffer>}, +e: Same(v, w), ev: {ws == vs : Vs()}, g: Given(v, u), +h: N.Break.reads(v, u, two), o: Open(v, u)) -> Moves(two, vs, w, ws, u):
  match m:
    case Some{+d}:
      +t = Mm.Buffers.with(u, 3, d)
      +c0 = {Wr.with.other(u, 3, d, 0, {==}) : At.same(t, u, 0)}
      +c1 = {Wr.with.other(u, 3, d, 1, {==}) : At.same(t, u, 1)}
      +c2 = {Wr.with.other(u, 3, d, 2, {==}) : At.same(t, u, 2)}
      moved(two, vs, ws, v, w, u, t, e, ev, c0, Inl{c1}, Inl{c2}, Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 3), Some{d}, Mm.Buffers.at(w, 3), Wr.with.same(u, 3, d), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Some{d}, em)), given(v, w, u, t, e, c0, c1, c2, g), h, o)
    case None{}:
      +nv = {none.of(Mm.Buffers.at(v, 3), Equal.trans(P.Pic, P.Pic.of(Mm.Buffers.at(v, 3)), P.Pic.of(Mm.Buffers.at(w, 3)), P.Pic.none{}, pic.at(v, w, 3, e, {==}), Equal.cong(Maybe<&2, Mm.Buffer>, P.Pic, z => P.Pic.of(z), Mm.Buffers.at(w, 3), None{}, em))) : {Mm.Buffers.at(v, 3) == None{} : Maybe<&2, Mm.Buffer>}}
      moved(two, vs, ws, v, w, u, u, e, ev, {==}, Inl{{==}}, Inl{{==}}, K.trans3(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 3), Mm.Buffers.at(v, 3), None{}, Mm.Buffers.at(w, 3), three(two, v, u, h), nv, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), None{}, em)), given(v, w, u, u, e, {==}, {==}, {==}, g), h, o)

# the host gave nothing
def nothing(m: Maybe<&2, Mm.Buffer>, +two: Nat, +vs: Vs(), +ws: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +em: {Mm.Buffers.at(u, 0) == m : Maybe<&2, Mm.Buffer>}, +e: Same(v, w), ev: {ws == vs : Vs()}, a: S.Control.is(u, 5, 0), b: S.Control.is(u, 4, 0), +z1: At.same(u, v, 1), +z2: At.same(u, v, 2), +h: N.Break.reads(v, u, two), o: Open(v, u),
  r: {Maybe.bind(&2, Mm.Buffer, U32, m, c => Me.Read.of(c, 5)) == Some{0} : Maybe<&2, U32>}) -> Moves(two, vs, w, ws, u):
  match m:
    case Some{+d}:
      +t = Mm.Buffers.with(w, 0, d)
      +c0 = {Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(t, 0), Some{d}, Mm.Buffers.at(u, 0), Wr.with.same(w, 0, d), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 0), Some{d}, em)) : At.same(t, u, 0)}
      +c1 = {Wr.with.other(w, 0, d, 1, {==}) : At.same(t, w, 1)}
      +c2 = {Wr.with.other(w, 0, d, 2, {==}) : At.same(t, w, 2)}
      moved(two, vs, ws, v, w, u, t, e, ev, c0, Inr{(c1, z1)}, Inr{(c2, z2)}, Wr.with.other(w, 0, d, 3, {==}), Inr{(told(u, t, 5, 0, c0, a), Inr{(told(u, t, 4, 0, c0, b), (c1, c2))})}, h, o)
    case None{}:
      K.none.some(U32, Moves(two, vs, w, ws, u), 0, r)

def answers(+two: Nat, +vs: Vs(), +ws: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +e: Same(v, w), ev: {ws == vs : Vs()}, q: N.Answer.puts(v, u), +h: N.Break.reads(v, u, two), +o: Open(v, u)) -> Moves(two, vs, w, ws, u):
  match q o:
    case Inl{z} Inl{o}:
      K.ft(Moves(two, vs, w, ws, u), Equal.cong(U32, Bool, x => U32.is_eq(x, 0), 0, 4, K.some.inj(U32, 0, 4, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Read(v, 0, 0), Some{4}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, 0), Some{0}, z), o))))
    case Inl{z} Inr{o}:
      grants(Mm.Buffers.at(w, 3), two, vs, ws, v, w, u, {==}, e, ev, Inl{z}, h, Inr{o})
    case Inr{Tuple{a, Inl{g}}} +o:
      grants(Mm.Buffers.at(w, 3), two, vs, ws, v, w, u, {==}, e, ev, Inr{(a, g)}, h, o)
    case Inr{Tuple{+a, Inr{Tuple{b, Tuple{z1, z2}}}}} +o:
      nothing(Mm.Buffers.at(u, 0), two, vs, ws, v, w, u, {==}, e, ev, a, b, z1, z2, h, o, a)

def answer.of(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, h: N.Break.reads(v, u, two)) -> N.Answer.puts(v, u):
  (_, (_, ((q, _), _))) = h
  q

# A step
# ------

# LEMMA
def shape(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Step(two, vs, v, ws, u)) -> Long(vs, ws):
  match h:
    case Inl{Tuple{_, r}}:
      K.p2.fst(Long(vs, ws), Sk.Sizes(v, u), runs.shape(Ma.Turn(), vs, v, ws, u, r))
    case Inr{Inl{b}}:
      bulk.long(two, vs, v, ws, u, b)
    case Inr{Inr{Tuple{e, _}}}:
      Equal.cong(Vs(), Nat, z => Sk.Len(U32, z), ws, vs, e)

# LEMMA
def move(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: Same(v, w), h: Step(two, vs, v, ws, u)) -> Moves(two, vs, w, ws, u):
  match h:
    case Inl{r}:
      turned(two, vs, v, w, ws, u, e, r)
    case Inr{Inl{b}}:
      bulk(two, vs, v, w, ws, u, e, b)
    case Inr{Inr{Tuple{ev, Tuple{+r, o}}}}:
      answers(two, vs, ws, v, w, u, e, ev, answer.of(two, v, u, r), r, o)

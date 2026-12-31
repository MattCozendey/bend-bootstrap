# What a turn on the view of its lane leaves as it was
# ====================================================
#
# For any kind of turn: from its writes on the view (J.Writes of ./lanes_jumps.bend) to Keeps of ./lanes_saved.bend, which Rest.law asks. The run of the slice changes no word outside of the slice (slice of
# ../../Machine/proofs/slice.bend), and in it only the words that the turn writes on the view. Then the lane saves its words, which are in the zones too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/together_marks.bend as Mk
import ../../Machine/proofs/touched_there.bend as Th
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_on_view.bend as V
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Js() -> Data:
  List<&2, U32>

# The words of the turn are in the zones
# --------------------------------------

# js: words of the slice that starts at start
def Control.in(js: Js(), +zs: Zo.Zones(), +start: U32) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Gc.And(Yes(Tt.Writes(zs, 0, U32.add(start, j))), Control.in(rest, zs, start))

# ks: words of the cells
def Cells.in(ks: Js(), +zs: Zo.Zones()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Gc.And(Yes(Tt.Writes(zs, 1, j)), Cells.in(rest, zs))

def control.at(js: Js(), +zs: Zo.Zones(), +start: U32, +i: U32, a: Control.in(js, zs, start), m: J.Word.in(js, i)) -> Yes(Tt.Writes(zs, 0, U32.add(start, i))):
  match js a m:
    case Nil{} _ m:
      Empty.absurd(Yes(Tt.Writes(zs, 0, U32.add(start, i))), m)
    case Con{+j, +rest} Tuple{x, r} Inl{e}:
      %Equal.sym(U32, i, j, e) : Yes(Tt.Writes(zs, 0, U32.add(start, _)))
      x
    case Con{+j, +rest} Tuple{x, r} Inr{e}:
      control.at(rest, zs, start, i, r, e)

def cells.at(ks: Js(), +zs: Zo.Zones(), +i: U32, a: Cells.in(ks, zs), m: J.Word.in(ks, i)) -> Yes(Tt.Writes(zs, 1, i)):
  match ks a m:
    case Nil{} _ m:
      Empty.absurd(Yes(Tt.Writes(zs, 1, i)), m)
    case Con{+j, +rest} Tuple{x, r} Inl{e}:
      %Equal.sym(U32, i, j, e) : Yes(Tt.Writes(zs, 1, _))
      x
    case Con{+j, +rest} Tuple{x, r} Inr{e}:
      cells.at(rest, zs, i, r, e)

def other(q: Bool, -f: U32 -> Bool, +j: U32, +i: U32, +e: {U32.is_eq(j, i) == q : Bool}, w: Yes(f(j)), n: No(f(i))) -> No(q):
  match q:
    case True{}:
      Equal.trans(Bool, True{}, f(j), False{}, Equal.sym(Bool, f(j), True{}, w), (%Equal.sym(U32, j, i, Q.eq.of(j, i, e)) : No(f(_)); n))
    case False{}:
      {==}

# no write is to the word i of the slice
def not.control(cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +start: U32, +i: U32, +n: No(Tt.Writes(zs, 0, U32.add(start, i))), +a: Control.in(js, zs, start), s: J.Stores.in(cs, js, ks)) -> Yes(St.Not(cs, 0, i)):
  match cs s:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inl{Tuple{e, m}}, r}:
      %Equal.sym(U32, b, 0, e) : Yes(Bool.and(Bool.not(St.Same(_, j, 0, i)), St.Not(rest, 0, i)))
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, other(U32.is_eq(j, i), y => Tt.Writes(zs, 0, U32.add(start, y)), j, i, {==}, control.at(js, zs, start, j, a, m), n)) : Yes(Bool.and(Bool.not(Bool.and(U32.is_eq(0, 0), _)), St.Not(rest, 0, i)))
      not.control(rest, js, ks, zs, start, i, n, a, r)
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inr{Tuple{e, m}}, r}:
      %Equal.sym(U32, b, 1, e) : Yes(Bool.and(Bool.not(St.Same(_, j, 0, i)), St.Not(rest, 0, i)))
      not.control(rest, js, ks, zs, start, i, n, a, r)

def not.cells(cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +i: U32, +n: No(Tt.Writes(zs, 1, i)), +a: Cells.in(ks, zs), s: J.Stores.in(cs, js, ks)) -> Yes(St.Not(cs, 1, i)):
  match cs s:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inl{Tuple{e, m}}, r}:
      %Equal.sym(U32, b, 0, e) : Yes(Bool.and(Bool.not(St.Same(_, j, 1, i)), St.Not(rest, 1, i)))
      not.cells(rest, js, ks, zs, i, n, a, r)
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inr{Tuple{e, m}}, r}:
      %Equal.sym(U32, b, 1, e) : Yes(Bool.and(Bool.not(St.Same(_, j, 1, i)), St.Not(rest, 1, i)))
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, other(U32.is_eq(j, i), y => Tt.Writes(zs, 1, y), j, i, {==}, cells.at(ks, zs, j, a, m), n)) : Yes(Bool.and(Bool.not(Bool.and(U32.is_eq(1, 1), _)), St.Not(rest, 1, i)))
      not.cells(rest, js, ks, zs, i, n, a, r)

# Buffers without a write
# -----------------------

def Far(cs: St.Stores(), +c: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, _, _}, rest}:
      Gc.And(No(U32.is_eq(c, b)), Far(rest, c))

def far.two(cs: St.Stores(), +js: Js(), +ks: Js(), +c: U32, +h0: No(U32.is_eq(c, 0)), +h1: No(U32.is_eq(c, 1)), s: J.Stores.in(cs, js, ks)) -> Far(cs, c):
  match cs s:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inl{Tuple{e, m}}, r}:
      ((%Equal.sym(U32, b, 0, e) : No(U32.is_eq(c, _)); h0), far.two(rest, js, ks, c, h0, h1, r))
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inr{Tuple{e, m}}, r}:
      ((%Equal.sym(U32, b, 1, e) : No(U32.is_eq(c, _)); h1), far.two(rest, js, ks, c, h0, h1, r))

def far.one(cs: St.Stores(), +js: Js(), s: J.Stores.in(cs, js, Nil{})) -> Far(cs, 1):
  match cs s:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inl{Tuple{e, m}}, r}:
      ((%Equal.sym(U32, b, 0, e) : No(U32.is_eq(1, _)); {==}), far.one(rest, js, r))
    case Con{St.Store{+b, +j, +x}, +rest} Tuple{Inr{Tuple{e, m}}, r}:
      Empty.absurd(Far(Con{St.Store{b, j, x}, rest}, 1), m)

def after.same(cs: St.Stores(), +v: Mm.Buffers, +c: U32, f: Far(cs, c), t: St.There(cs, v)) -> Sc.Buffer.same(St.After(cs, v), v, c):
  match cs f t:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{o, r} Tuple{a, +t2}:
      Equal.trans(Mb(), Mm.Buffers.at(St.Do(St.After(rest, v), b, i, x), c), Mm.Buffers.at(St.After(rest, v), c), Mm.Buffers.at(v, c),
        Sc.buffer.keep(St.After(rest, v), b, i, x, St.Do(St.After(rest, v), b, i, x), c, o, St.do.is(St.After(rest, v), b, i, x, St.after.in(rest, v, b, i, t2, a))), after.same(rest, v, c, r, t2))

def after.word(+cs: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, +t: St.There(cs, v), n: Yes(St.Not(cs, b, i))) -> {Me.Read(St.After(cs, v), b, i) == Me.Read(v, b, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(St.After(cs, v), b, i), St.Get(cs, v, b, i), Me.Read(v, b, i), St.get(cs, v, b, i, t), St.get.not(cs, v, b, i, n))

# The run on the buffers
# ----------------------

# the run c on the view, from vs, v to ws, u, and on the buffers from bs to ds
def Turn(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Gc.And(Yes(Sc.Code.is_local(c)), Gc.And(V.Sees(vs, v, bs, start, size), Gc.And(J.Runs(c, vs, v, ws, u), {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>})))

def Seen(+u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +q: U32) -> Data:
  Gc.And(Sc.View(u, ds, start, size), Sc.Kept(start, size, bs, ds, q))

def seen.of(+c: Sh.Code, +n: U32, +vs: Js(), +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +e: {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Sc.Ends(L.Does(c, n, Me.St{vs, bs}), start, size, bs, ws, u, q)) -> Seen(u, bs, ds, start, size, q):
  match h:
    case Tuple{+cs, Tuple{+a, Tuple{w, Tuple{_, k}}}}:
      %Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{ws, cs}, Me.St{ws, ds}, K.some.inj(Me.St, Me.St{ws, cs}, Me.St{ws, ds}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, cs}}, L.Does(c, n, Me.St{vs, bs}), Some{Me.St{ws, ds}}, Equal.sym(Maybe<&2, Me.St>, L.Does(c, n, Me.St{vs, bs}), Some{Me.St{ws, cs}}, a), e))) : Seen(u, bs, _, start, size, q)
      (w, k)

def seen(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +q: U32, t: Turn(c, n, vs, v, bs, ws, u, ds, start, size)) -> Seen(u, bs, ds, start, size, q):
  match t:
    case Tuple{ok, Tuple{Tuple{+f, Tuple{+b, w}}, Tuple{run, e}}}:
      seen.of(c, n, vs, bs, ws, u, ds, start, size, q, e, Sc.slice(c, n, 0, 0, 0, vs, v, bs, start, size, ws, u, q, f, ok, b, w, run))

# the run changes no size
def size.turn(+c: Sh.Code, +n: U32, +vs: Js(), +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +b: U32, e: {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}) -> {W.Size(bs, b) == W.Size(ds, b) : Mu()}:
  Equal.trans(Mu(), W.Size(bs, b), Tr.Tree.get(U32, Mk.Sizes(bs), b), W.Size(ds, b), Equal.sym(Mu(), Tr.Tree.get(U32, Mk.Sizes(bs), b), W.Size(bs, b), Mk.size.at(bs, b)),
    Equal.trans(Mu(), Tr.Tree.get(U32, Mk.Sizes(bs), b), Tr.Tree.get(U32, Mk.Sizes(ds), b), W.Size(ds, b), Equal.cong(Tr.Tree<U32>, Mu(), z => Tr.Tree.get(U32, z, b), Mk.Sizes(bs), Mk.Sizes(ds),
      Equal.sym(Tr.Tree<U32>, Mk.Sizes(ds), Mk.Sizes(bs), Th.sizes(G.Group.slice(c), n, 0, 0, vs, bs, Mk.Sizes(bs), Me.St{ws, ds}, e, {==}))), Mk.size.at(ds, b)))

# Words of control
# ----------------

def back(+a: U32, +x: U32) -> {U32.add(a, U32.sub(x, a)) == x : U32}:
  Gr.eq(Nil{}, [a, x], Gr.G.a{Gr.G.v{0n}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{0n}}}, Gr.G.v{1n}, {==})

# a word of the slice that no zone has
def word.in(+cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +i: U32, +n: No(Tt.Writes(zs, 0, U32.add(start, i))), +f: Yes(Nm.fits(Nu.n32(), size)), +l: {U32.is_lt(i, Gr.U(size)) == True{} : Bool},
  w: Sc.Words.same(size, v, bs, start), w2: Sc.Words.same(size, St.After(cs, v), ds, start), t: St.There(cs, v), a: Control.in(js, zs, start), s: J.Stores.in(cs, js, ks)) -> {Me.Read(bs, 0, U32.add(start, i)) == Me.Read(ds, 0, U32.add(start, i)) : Mu()}:
  Equal.trans(Mu(), Me.Read(bs, 0, U32.add(start, i)), Me.Read(v, 0, i), Me.Read(ds, 0, U32.add(start, i)), Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(bs, 0, U32.add(start, i)), Sc.word.at(v, bs, start, size, i, f, l, w)),
    Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(St.After(cs, v), 0, i), Me.Read(ds, 0, U32.add(start, i)), Equal.sym(Mu(), Me.Read(St.After(cs, v), 0, i), Me.Read(v, 0, i), after.word(cs, v, 0, i, t, not.control(cs, js, ks, zs, start, i, n, a, s))),
      Sc.word.at(St.After(cs, v), ds, start, size, i, f, l, w2)))

def word.if(q: Bool, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +e: {Sc.Slice.has(start, size, j) == q : Bool}, +n: No(Tt.Writes(zs, 0, j)), +f: Yes(Nm.fits(Nu.n32(), size)),
  w: Sc.Words.same(size, v, bs, start), w2: Sc.Words.same(size, St.After(cs, v), ds, start), k: Sc.Kept.if(q, bs, ds, j), t: St.There(cs, v), a: Control.in(js, zs, start), s: J.Stores.in(cs, js, ks)) -> {Me.Read(bs, 0, j) == Me.Read(ds, 0, j) : Mu()}:
  match q:
    case True{}:
      %back(start, j) : {Me.Read(bs, 0, _) == Me.Read(ds, 0, _) : Mu()}
      word.in(cs, js, ks, zs, v, bs, ds, start, size, U32.sub(j, start), (%Equal.sym(U32, U32.add(start, U32.sub(j, start)), j, back(start, j)) : No(Tt.Writes(zs, 0, _)); n), f, e, w, w2, t, a, s)
    case False{}:
      Equal.sym(Mu(), Me.Read(ds, 0, j), Me.Read(bs, 0, j), k)

# what the turn writes, and that it is in the zones
def Puts(+cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +v: Mm.Buffers, +start: U32) -> Data:
  Gc.And(St.There(cs, v), Gc.And(J.Stores.in(cs, js, ks), Gc.And(Control.in(js, zs, start), Cells.in(ks, zs))))

def word.free(+cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +n: No(Tt.Writes(zs, 0, j)), +f: Yes(Nm.fits(Nu.n32(), size)), w: Sc.View(v, bs, start, size), h: Seen(St.After(cs, v), bs, ds, start, size, j), p: Puts(cs, js, ks, zs, v, start)) ->
    {Me.Read(bs, 0, j) == Me.Read(ds, 0, j) : Mu()}:
  match w h p:
    case Tuple{w1, _} Tuple{Tuple{w2, _}, k} Tuple{t, Tuple{s, Tuple{a, _}}}:
      word.if(Sc.Slice.has(start, size, j), cs, js, ks, zs, v, bs, ds, start, size, j, {==}, n, f, w1, w2, k, t, a, s)

def view.of(+vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(vs, v, bs, start, size)) -> Sc.View(v, bs, start, size):
  (_, (_, w)) = s
  w

def fits.of(+vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, s: V.Sees(vs, v, bs, start, size)) -> Yes(Nm.fits(Nu.n32(), size)):
  (f, _) = s
  f

def sees.of(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, t: Turn(c, n, vs, v, bs, ws, u, ds, start, size)) -> V.Sees(vs, v, bs, start, size):
  (_, (s, _)) = t
  s

def does.of(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, t: Turn(c, n, vs, v, bs, ws, u, ds, start, size)) -> {L.Does(c, n, Me.St{vs, bs}) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}:
  (_, (_, (_, e))) = t
  e

def control.word(q: Bool, +c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +j: U32, +e: {Tt.Writes(zs, 0, j) == q : Bool}, +t: Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +p: Puts(cs, js, ks, zs, v, start)) -> Pl.Same.but(zs, bs, ds, 0, j):
  match q:
    case True{}:
      Inl{e}
    case False{}:
      Inr{word.free(cs, js, ks, zs, v, bs, ds, start, size, j, e, fits.of(vs, v, bs, start, size, sees.of(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, t)), view.of(vs, v, bs, start, size, sees.of(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, t)), seen(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, j, t), p)}

def control.words(m: Nat, +c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +t: Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +p: Puts(cs, js, ks, zs, v, start)) -> Sa.Words.but(m, zs, bs, ds, 0):
  match m:
    case 0n:
      Unit{}
    case 1n+(+i):
      (control.word(Tt.Writes(zs, 0, Gr.U(i)), c, n, vs, v, bs, ws, ds, start, size, cs, js, ks, zs, Gr.U(i), {==}, t, p), control.words(i, c, n, vs, v, bs, ws, ds, start, size, cs, js, ks, zs, t, p))

# The other buffers
# -----------------

def shared.at(+v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, w: Sc.View(v, bs, start, size)) -> Sc.Shared.same(v, bs):
  (_, (_, s)) = w
  s

def same.one(+v: Mm.Buffers, +bs: Mm.Buffers, s: Sc.Shared.same(v, bs)) -> Sc.Buffer.same(v, bs, 1):
  (a, _) = s
  a

def same.two(+v: Mm.Buffers, +bs: Mm.Buffers, s: Sc.Shared.same(v, bs)) -> Sc.Buffer.same(v, bs, 2):
  (_, (a, _)) = s
  a

def same.three(+v: Mm.Buffers, +bs: Mm.Buffers, s: Sc.Shared.same(v, bs)) -> Sc.Buffer.same(v, bs, 3):
  (_, (_, a)) = s
  a

# the buffer b of the turn is that of the view, before and after it
def same.back(+v: Mm.Buffers, +bs: Mm.Buffers, +u: Mm.Buffers, +ds: Mm.Buffers, +b: U32, a: Sc.Buffer.same(v, bs, b), c: Sc.Buffer.same(u, ds, b), h: Sc.Buffer.same(u, v, b)) -> {Mm.Buffers.at(bs, b) == Mm.Buffers.at(ds, b) : Mb()}:
  Equal.trans(Mb(), Mm.Buffers.at(bs, b), Mm.Buffers.at(v, b), Mm.Buffers.at(ds, b), Equal.sym(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), a), Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(ds, b), Equal.sym(Mb(), Mm.Buffers.at(u, b), Mm.Buffers.at(v, b), h), c))

def read.one(+v: Mm.Buffers, +bs: Mm.Buffers, +j: U32, a: Sc.Buffer.same(v, bs, 1)) -> {Me.Read(v, 1, j) == Me.Read(bs, 1, j) : Mu()}:
  Equal.cong(Mb(), Mu(), m => W.Read.at(m, j), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), a)

def cell.word(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +j: U32, +e: {Tt.Writes(zs, 1, j) == q : Bool}, +a: Sc.Buffer.same(v, bs, 1), +c: Sc.Buffer.same(St.After(cs, v), ds, 1), +t: St.There(cs, v), +s: J.Stores.in(cs, js, ks), +i: Cells.in(ks, zs)) -> Pl.Same.but(zs, bs, ds, 1, j):
  match q:
    case True{}:
      Inl{e}
    case False{}:
      Inr{Equal.trans(Mu(), Me.Read(bs, 1, j), Me.Read(v, 1, j), Me.Read(ds, 1, j), Equal.sym(Mu(), Me.Read(v, 1, j), Me.Read(bs, 1, j), read.one(v, bs, j, a)),
        Equal.trans(Mu(), Me.Read(v, 1, j), Me.Read(St.After(cs, v), 1, j), Me.Read(ds, 1, j), Equal.sym(Mu(), Me.Read(St.After(cs, v), 1, j), Me.Read(v, 1, j), after.word(cs, v, 1, j, t, not.cells(cs, js, ks, zs, j, e, i, s))), read.one(St.After(cs, v), ds, j, c)))}

def cell.words(m: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +a: Sc.Buffer.same(v, bs, 1), +c: Sc.Buffer.same(St.After(cs, v), ds, 1), +t: St.There(cs, v), +s: J.Stores.in(cs, js, ks), +i: Cells.in(ks, zs)) -> Sa.Words.but(m, zs, bs, ds, 1):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (cell.word(Tt.Writes(zs, 1, Gr.U(p)), v, bs, ds, cs, js, ks, zs, Gr.U(p), {==}, a, c, t, s, i), cell.words(p, v, bs, ds, cs, js, ks, zs, a, c, t, s, i))

# a word that may be written is in a zone of its buffer
def on.if(a: Bool, r: Bool, +o: Bool, +w: Bool, h: Yes((a && w) || r), g: Yes(r) -> Yes(o)) -> Yes(a || o):
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def on(zs: Zo.Zones(), +b: U32, +i: U32, h: Yes(Tt.Writes(zs, b, i))) -> Yes(Sa.Zones.on(zs, b)):
  match zs h:
    case Nil{} h:
      h
    case Con{Zo.Zone{+w, +c, +a, +n}, +rest} h:
      on.if(U32.is_eq(b, c), Tt.Writes(rest, b, i), Sa.Zones.on(rest, b), (Bool.not(True{}) || w) && (Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(a, n))), h, g => on(rest, b, i, g))

def cells.like(ks: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +js: Js(), +zs: Zo.Zones(), +a: Sc.Buffer.same(v, bs, 1), +c: Sc.Buffer.same(St.After(cs, v), ds, 1), +t: St.There(cs, v), +s: J.Stores.in(cs, js, ks), +i: Cells.in(ks, zs), z: {W.Size(bs, 1) == W.Size(ds, 1) : Mu()}) -> Sa.Like.at(zs, bs, ds, 1):
  match ks s i:
    case Nil{} s0 _:
      Inl{same.back(v, bs, St.After(cs, v), ds, 1, a, c, after.same(cs, v, 1, far.one(cs, js, s0), t))}
    case Con{+k, +rest} +s1 Tuple{+x, +r}:
      Inr{(on(zs, 1, k, x), (z, cell.words(Sa.Long(bs, 1), v, bs, ds, cs, js, Con{k, rest}, zs, a, c, t, s1, (x, r))))}

# Together
# --------

def like.of(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +js: Js(), +ks: Js(), +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size), +p: Puts(cs, js, ks, zs, v, start),
  +a: Sc.Shared.same(v, bs), +b: Sc.Shared.same(St.After(cs, v), ds)) -> Sa.Like(zs, bs, ds):
  (+th, (+st, (+ic, +ik))) = p
  +e = does.of(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, t)
  (Inr{(o, (size.turn(c, n, vs, bs, ws, ds, 0, e), control.words(Sa.Long(bs, 0), c, n, vs, v, bs, ws, ds, start, size, cs, js, ks, zs, t, p)))},
    (cells.like(ks, v, bs, ds, cs, js, zs, same.one(v, bs, a), same.one(St.After(cs, v), ds, b), th, st, ik, size.turn(c, n, vs, bs, ws, ds, 1, e)),
      (Inl{same.back(v, bs, St.After(cs, v), ds, 2, same.two(v, bs, a), same.two(St.After(cs, v), ds, b), after.same(cs, v, 2, far.two(cs, js, ks, 2, {==}, {==}, st), th))},
        Inl{same.back(v, bs, St.After(cs, v), ds, 3, same.three(v, bs, a), same.three(St.After(cs, v), ds, b), after.same(cs, v, 3, far.two(cs, js, ks, 3, {==}, {==}, st), th))})))

def seen.view(+u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +q: U32, h: Seen(u, bs, ds, start, size, q)) -> Sc.View(u, ds, start, size):
  (w, _) = h
  w

# LEMMA: the buffers before and after a turn are alike, but for the words that it writes on the view
def like(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +js: Js(), +ks: Js(), +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +ic: Control.in(js, zs, start), +ik: Cells.in(ks, zs), w: J.Writes(v, u, js, ks)) -> Sa.Like(zs, bs, ds):
  (+cs, (+e, (+th, +st))) = w
  +t2 = {(%e : Turn(c, n, vs, v, bs, ws, _, ds, start, size); t) : Turn(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size)}
  like.of(c, n, vs, v, bs, ws, ds, start, size, cs, js, ks, zs, o, t2, (th, (st, (ic, ik))), shared.at(v, bs, start, size, view.of(vs, v, bs, start, size, sees.of(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, t2))),
    shared.at(St.After(cs, v), ds, start, size, seen.view(St.After(cs, v), bs, ds, start, size, 0, seen(c, n, vs, v, bs, ws, St.After(cs, v), ds, start, size, 0, t2))))

# LEMMA. x: what the lane saves before the turn, y: what it saves after it, both by writes in the zones
def keeps(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +js: Js(), +ks: Js(), +zs: Zo.Zones(), +x: Mm.Buffers, +y: Mm.Buffers, +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +ic: Control.in(js, zs, start), +ik: Cells.in(ks, zs), w: J.Writes(v, u, js, ks),
  a: Sa.From(zs, bs, x), b: Sa.From(zs, ds, y)) -> Sa.Keeps(zs, x, y):
  (bs, (ds, (like(c, n, vs, v, bs, ws, u, ds, start, size, js, ks, zs, o, t, ic, ik, w), (a, b))))

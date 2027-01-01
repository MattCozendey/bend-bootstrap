# Two memories with the same words, whose cells were not built by the same writes
# ==============================================================================
#
# A lane writes a word that is there already. Then no word of the cells changed, and the tree of their buffer can be another one. Only: control, the arrays and the program are the same, and the cells have the same words. LEMMAS: the words (read), the
# zones of any lane (keeps), and the view of a lane (view).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_alike.bend as Al
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Cells(+u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And({W.Size(u, 1) == W.Size(w, 1) : Mu()}, Sa.Words.but(Sa.Long(u, 1), Nil{}, u, w, 1))

def Only(+u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Sc.Buffer.same(w, u, 0), Gc.And(Cells(u, w), Gc.And(Sc.Buffer.same(w, u, 2), Sc.Buffer.same(w, u, 3))))

def control(+u: Mm.Buffers, +w: Mm.Buffers, h: Only(u, w)) -> Sc.Buffer.same(w, u, 0):
  match h:
    case Tuple{+a, _}:
      a

# a word of a buffer that is the same
def same(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +j: U32, +e: Sc.Buffer.same(w, u, b)) -> {Me.Read(w, b, j) == Me.Read(u, b, j) : Mu()}:
  Equal.cong(Mb(), Mu(), a => W.Read.at(a, j), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), e)

def size.same(+u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: Sc.Buffer.same(w, u, b)) -> {W.Size(w, b) == W.Size(u, b) : Mu()}:
  Equal.cong(Mb(), Mu(), a => W.Size.of(a), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), e)

# LEMMA. Each word of the cells
def read(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, h: Only(u, w)) -> {Me.Read(u, 1, j) == Me.Read(w, 1, j) : Mu()}:
  match h:
    case Tuple{_, Tuple{Tuple{+s, +x}, _}}:
      Pl.but.word(U32.is_lt(j, Maybe.default(&2, U32, W.Size(u, 1), 0)), Nil{}, u, w, 1, j, {==}, s, x, {==})

# The zones of a lane
# -------------------

def wide.one(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +j: U32, h: Pl.Same.but(Nil{}, u, w, 1, j)) -> Pl.Same.but(zs, u, w, 1, j):
  match h:
    case Inl{e}:
      K.ff(Pl.Same.but(zs, u, w, 1, j), e)
    case Inr{e}:
      Inr{e}

def wide(n: Nat, +zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, h: Sa.Words.but(n, Nil{}, u, w, 1)) -> Sa.Words.but(n, zs, u, w, 1):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (wide.one(zs, u, w, Gr.U(p), a), wide(p, zs, u, w, r))

# LEMMA
def keeps(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +o: {Sa.Zones.on(zs, 1) == True{} : Bool}, h: Only(u, w)) -> Sa.Keeps(zs, u, w):
  match h:
    case Tuple{+a, Tuple{Tuple{+s, +x}, Tuple{+c, +d}}}:
      Al.keeps(zs, u, w, (Inl{Equal.sym(Mb(), Mm.Buffers.at(w, 0), Mm.Buffers.at(u, 0), a)}, (Inr{(o, (s, wide(Sa.Long(u, 1), zs, u, w, x)))}, (Inl{Equal.sym(Mb(), Mm.Buffers.at(w, 2), Mm.Buffers.at(u, 2), c)}, Inl{Equal.sym(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(u, 3), d)}))))

# What a lane sees
# ----------------

def first(n: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +start: U32, +a: Sc.Buffer.same(x, v, 0), +b: Sc.Buffer.same(w, u, 0), h: Sc.Words.same(n, v, u, start)) -> Sc.Words.same(n, x, w, start):
  match n h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{e, r}:
      (Equal.trans(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Me.Read(w, 0, U32.add(start, Gr.U(p))), same(v, x, 0, Gr.U(p), a),
        Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, U32.add(start, Gr.U(p))), Me.Read(w, 0, U32.add(start, Gr.U(p))), e, Equal.sym(Mu(), Me.Read(w, 0, U32.add(start, Gr.U(p))), Me.Read(u, 0, U32.add(start, Gr.U(p))), same(u, w, 0, U32.add(start, Gr.U(p)), b)))),
        first(p, v, x, u, w, start, a, b, r))

# v, with the cells of w
def At(+v: Mm.Buffers, +d: Mm.Buffer) -> Mm.Buffers:
  Mm.Buffers.with(v, 1, d)

def zero(+v: Mm.Buffers, +d: Mm.Buffer) -> Sc.Buffer.same(At(v, d), v, 0):
  W.with.other(v, 1, d, 0, {==})

def third(+b: U32, +v: Mm.Buffers, +x: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +a: Sc.Buffer.same(x, v, b), +e: Sc.Buffer.same(v, u, b), +c: Sc.Buffer.same(w, u, b)) -> Sc.Buffer.same(x, w, b):
  Equal.trans(Mb(), Mm.Buffers.at(x, b), Mm.Buffers.at(v, b), Mm.Buffers.at(w, b), a, Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(u, b), Mm.Buffers.at(w, b), e, Equal.sym(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(u, b), c)))

# LEMMA
def view(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: {Mm.Buffers.at(w, 1) == Some{d} : Mb()}, h: Only(u, w), y: S.View.of(u, l, two, v)) -> S.View.of(w, l, two, At(v, d)):
  match h y:
    case Tuple{+a, Tuple{_, Tuple{+c, +p}}} Tuple{+ws, Tuple{+sz, Tuple{_, Tuple{+s2, +s3}}}}:
      (first(Sl.Slice.size(two), v, At(v, d), u, w, Gr.U(Nat.mul(l, Sl.Slice.size(two))), zero(v, d), a, ws), (Equal.trans(Mu(), W.Size(At(v, d), 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, size.same(v, At(v, d), 0, zero(v, d)), sz),
        (Equal.trans(Mb(), Mm.Buffers.at(At(v, d), 1), Some{d}, Mm.Buffers.at(w, 1), W.with.same(v, 1, d), Equal.sym(Mb(), Mm.Buffers.at(w, 1), Some{d}, e)), (third(2, v, At(v, d), u, w, W.with.other(v, 1, d, 2, {==}), s2, c), third(3, v, At(v, d), u, w, W.with.other(v, 1, d, 3, {==}), s3, p)))))

# a link of a lane
def link(+two: Nat, +l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, +d: Mm.Buffer, +e: {Mm.Buffers.at(w, 1) == Some{d} : Mb()}, +o: Only(u, w), h: N.Lane.link(u, two, l, i, x)) -> N.Lane.link(w, two, l, i, x):
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      (At(v, d), (view(two, l, u, w, v, d, e, o, vw), Equal.trans(Mu(), S.Link(At(v, d), two, i), S.Link(v, two, i), Some{x}, same(v, At(v, d), 0, U32.add(Gr.U(Sl.Slice.links(two)), i), zero(v, d)), a)))

def size.cells(+u: Mm.Buffers, +w: Mm.Buffers, h: Only(u, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Mu()}:
  match h:
    case Tuple{_, Tuple{Tuple{+s, _}, _}}:
      Equal.sym(Mu(), W.Size(u, 1), W.Size(w, 1), s)

# a half of a record
def note(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +o: Only(u, w), h: S.Note.is(u, id, i, x)) -> S.Note.is(w, id, i, x):
  +j = U32.add(Ls.At(id), i)
  Equal.trans(Mu(), Me.Read(w, 1, j), Me.Read(u, 1, j), Some{x}, Equal.sym(Mu(), Me.Read(u, 1, j), Me.Read(w, 1, j), read(u, w, j, o)), h)

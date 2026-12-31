import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_turn_keeps.bend as Tk

# Buffers that are alike, one after the other
# ===========================================
#
# Like of ./lanes_saved.bend goes both ways, and over more than one step. So a turn of some parts gives Keeps from what each part writes.

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The other way
# -------------

def flip(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +j: U32, h: Pl.Same.but(zs, z, y, b, j)) -> Pl.Same.but(zs, y, z, b, j):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{e}:
      Inr{Equal.sym(Mu(), Me.Read(z, b, j), Me.Read(y, b, j), e)}

def flips(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, h: Sa.Words.but(n, zs, z, y, b)) -> Sa.Words.but(n, zs, y, z, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (flip(zs, z, y, b, Gr.U(p), a), flips(p, zs, z, y, b, r))

def long(+z: Mm.Buffers, +y: Mm.Buffers, +b: U32, s: {W.Size(z, b) == W.Size(y, b) : Mu()}) -> {Sa.Long(z, b) == Sa.Long(y, b) : Nat}:
  Equal.cong(Mu(), Nat, m => U32.to_nat(Maybe.default(&2, U32, m, 0)), W.Size(z, b), W.Size(y, b), s)

def back.at(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, h: Sa.Like.at(zs, z, y, b)) -> Sa.Like.at(zs, y, z, b):
  match h:
    case Inl{e}:
      Inl{Equal.sym(Mb(), Mm.Buffers.at(z, b), Mm.Buffers.at(y, b), e)}
    case Inr{Tuple{o, Tuple{+s, w}}}:
      Inr{(o, (Equal.sym(Mu(), W.Size(z, b), W.Size(y, b), s), (%long(z, y, b, s) : Sa.Words.but(_, zs, y, z, b); flips(Sa.Long(z, b), zs, z, y, b, w))))}

def back(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, h: Sa.Like(zs, z, y)) -> Sa.Like(zs, y, z):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, d}}}:
      (back.at(zs, z, y, 0, a), (back.at(zs, z, y, 1, b), (back.at(zs, z, y, 2, c), back.at(zs, z, y, 3, d))))

# Two steps
# ---------

def two(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, +b: U32, +j: U32, h: Pl.Same.but(zs, z, y, b, j), g: Pl.Same.but(zs, y, x, b, j)) -> Pl.Same.but(zs, z, x, b, j):
  match h g:
    case Inl{w} _:
      Inl{w}
    case Inr{_} Inl{w}:
      Inl{w}
    case Inr{e} Inr{f}:
      Inr{Equal.trans(Mu(), Me.Read(z, b, j), Me.Read(y, b, j), Me.Read(x, b, j), e, f)}

def twos(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, +b: U32, h: Sa.Words.but(n, zs, z, y, b), g: Sa.Words.but(n, zs, y, x, b)) -> Sa.Words.but(n, zs, z, x, b):
  match n h g:
    case 0n _ _:
      Unit{}
    case 1n+(+p) Tuple{a, r} Tuple{c, s}:
      (two(zs, z, y, x, b, Gr.U(p), a, c), twos(p, zs, z, y, x, b, r, s))

# the same buffer
def of.same(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +e: {Mm.Buffers.at(z, b) == Mm.Buffers.at(y, b) : Mb()}) -> Sa.Words.but(n, zs, z, y, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Inr{Equal.cong(Mb(), Mu(), m => W.Read.at(m, Gr.U(p)), Mm.Buffers.at(z, b), Mm.Buffers.at(y, b), e)}, of.same(p, zs, z, y, b, e))

def size.same(+z: Mm.Buffers, +y: Mm.Buffers, +b: U32, e: {Mm.Buffers.at(z, b) == Mm.Buffers.at(y, b) : Mb()}) -> {W.Size(z, b) == W.Size(y, b) : Mu()}:
  Equal.cong(Mb(), Mu(), m => W.Size.of(m), Mm.Buffers.at(z, b), Mm.Buffers.at(y, b), e)

def words(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, +b: U32, +o: {Sa.Zones.on(zs, b) == True{} : Bool}, +s: {W.Size(z, b) == W.Size(y, b) : Mu()}, +t: {W.Size(y, b) == W.Size(x, b) : Mu()}, h: Sa.Words.but(Sa.Long(z, b), zs, z, y, b), g: Sa.Words.but(Sa.Long(y, b), zs, y, x, b)) -> Sa.Like.at(zs, z, x, b):
  Inr{(o, (Equal.trans(Mu(), W.Size(z, b), W.Size(y, b), W.Size(x, b), s, t), twos(Sa.Long(z, b), zs, z, y, x, b, h, (%Equal.sym(Nat, Sa.Long(z, b), Sa.Long(y, b), long(z, y, b, s)) : Sa.Words.but(_, zs, y, x, b); g))))}

def then.at(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, +b: U32, h: Sa.Like.at(zs, z, y, b), g: Sa.Like.at(zs, y, x, b)) -> Sa.Like.at(zs, z, x, b):
  match h g:
    case Inl{e} Inl{f}:
      Inl{Equal.trans(Mb(), Mm.Buffers.at(z, b), Mm.Buffers.at(y, b), Mm.Buffers.at(x, b), e, f)}
    case Inl{+e} Inr{Tuple{+o, Tuple{+t, w}}}:
      words(zs, z, y, x, b, o, size.same(z, y, b, e), t, of.same(Sa.Long(z, b), zs, z, y, b, e), w)
    case Inr{Tuple{+o, Tuple{+s, w}}} Inl{+f}:
      words(zs, z, y, x, b, o, s, size.same(y, x, b, f), w, of.same(Sa.Long(y, b), zs, y, x, b, f))
    case Inr{Tuple{+o, Tuple{+s, w}}} Inr{Tuple{_, Tuple{+t, u}}}:
      words(zs, z, y, x, b, o, s, t, w, u)

# LEMMA
def then(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +x: Mm.Buffers, h: Sa.Like(zs, z, y), g: Sa.Like(zs, y, x)) -> Sa.Like(zs, z, x):
  match h g:
    case Tuple{a, Tuple{b, Tuple{c, d}}} Tuple{e, Tuple{f, Tuple{i, j}}}:
      (then.at(zs, z, y, x, 0, a, e), (then.at(zs, z, y, x, 1, b, f), (then.at(zs, z, y, x, 2, c, i), then.at(zs, z, y, x, 3, d, j))))

# One write
# ---------

def put.word(q: Bool, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +j: U32, +o: {Tt.Writes(zs, b, i) == True{} : Bool}, +w: {Me.Write(z, b, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}, +e: {U32.is_eq(j, i) == q : Bool}) -> Pl.Same.but(zs, z, y, b, j):
  match q:
    case True{}:
      Inl{(%Equal.sym(U32, j, i, Q.eq.of(j, i, e)) : {Tt.Writes(zs, b, _) == True{} : Bool}; o)}
    case False{}:
      Inr{Equal.sym(Mu(), Me.Read(y, b, j), Me.Read(z, b, j), W.other(z, b, i, x, y, b, j, w, Sc.apart.word(b, i, j, e)))}

def put.words(n: Nat, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +o: {Tt.Writes(zs, b, i) == True{} : Bool}, +w: {Me.Write(z, b, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}) -> Sa.Words.but(n, zs, z, y, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (put.word(U32.is_eq(Gr.U(p), i), zs, z, y, b, i, x, Gr.U(p), o, w, {==}), put.words(p, zs, z, y, b, i, x, o, w))

# a write to control
def put(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +i: U32, +x: U32, +o: {Tt.Writes(zs, 0, i) == True{} : Bool}, +w: {Me.Write(z, 0, i, x) == Some{y} : Maybe<&2, Mm.Buffers>}) -> Sa.Like(zs, z, y):
  (Inr{(Tk.on(zs, 0, i, o), (Equal.sym(Mu(), W.Size(y, 0), W.Size(z, 0), W.size(z, 0, i, x, y, 0, w)), put.words(Sa.Long(z, 0), zs, z, y, 0, i, x, o, w)))},
    (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 1), Mm.Buffers.at(z, 1), Sc.buffer.keep(z, 0, i, x, y, 1, {==}, w))}, (Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Sc.buffer.keep(z, 0, i, x, y, 2, {==}, w))}, Inl{Equal.sym(Mb(), Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Sc.buffer.keep(z, 0, i, x, y, 3, {==}, w))})))

# LEMMA: Keeps, when the buffers after a turn are like those before it
def keeps(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, h: Sa.Like(zs, u, w)) -> Sa.Keeps(zs, u, w):
  (u, (w, (h, (Pl.from.none(zs, u), Pl.from.none(zs, w)))))

# Two runs from the same buffers that differ in one word
# ======================================================
#
# c and d run on the slice of one lane, from the same variables and buffers. On the view of the lane the end of d is the end of c, with one word more, at p of the slice. LEMMA like: then the same is so on the buffers: all else is alike.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/park_pass.bend as Pp
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_turn_keeps.bend as Tk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Js() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# a word of the slice
def own.if(q: Bool, +zs: Zo.Zones(), +u: Bs(), +ds: Bs(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +i: U32, +e: {U32.is_eq(p, i) == q : Bool}, +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p), +f: Yes(Nm.fits(Nu.n32(), size)), +l: {U32.is_lt(i, Gr.U(size)) == True{} : Bool},
  w: Sc.Words.same(size, u, ds, start), w2: Sc.Words.same(size, St.Do(u, 0, p, x), es, start)) -> Pl.Same.but(zs, ds, es, 0, U32.add(start, i)):
  match q:
    case True{}:
      %Q.eq.of(p, i, e) : Pl.Same.but(zs, ds, es, 0, U32.add(start, _))
      Inl{z}
    case False{}:
      +j = U32.add(start, i)
      Inr{K.trans3(Mu(), Me.Read(ds, 0, j), Me.Read(u, 0, i), Me.Read(St.Do(u, 0, p, x), 0, i), Me.Read(es, 0, j), Equal.sym(Mu(), Me.Read(u, 0, i), Me.Read(ds, 0, j), Sc.word.at(u, ds, start, size, i, f, l, w)),
        Equal.sym(Mu(), Me.Read(St.Do(u, 0, p, x), 0, i), Me.Read(u, 0, i), Pp.stays(u, 0, p, x, 0, i, h, e)), Sc.word.at(St.Do(u, 0, p, x), es, start, size, i, f, l, w2))}

def word.if(q: Bool, +zs: Zo.Zones(), +bs: Bs(), +u: Bs(), +ds: Bs(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +j: U32, +e: {Sc.Slice.has(start, size, j) == q : Bool}, +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p), +f: Yes(Nm.fits(Nu.n32(), size)),
  w: Sc.Words.same(size, u, ds, start), w2: Sc.Words.same(size, St.Do(u, 0, p, x), es, start), k: Sc.Kept.if(q, bs, ds, j), k2: Sc.Kept.if(q, bs, es, j)) -> Pl.Same.but(zs, ds, es, 0, j):
  match q:
    case True{}:
      %Tk.back(start, j) : Pl.Same.but(zs, ds, es, 0, _)
      own.if(U32.is_eq(p, U32.sub(j, start)), zs, u, ds, es, start, size, p, x, U32.sub(j, start), {==}, z, h, f, e, w, w2)
    case False{}:
      Inr{Equal.trans(Mu(), Me.Read(ds, 0, j), Me.Read(bs, 0, j), Me.Read(es, 0, j), k, Equal.sym(Mu(), Me.Read(es, 0, j), Me.Read(bs, 0, j), k2))}

def word.of(+zs: Zo.Zones(), +bs: Bs(), +u: Bs(), +ds: Bs(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +j: U32, +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p), +f: Yes(Nm.fits(Nu.n32(), size)), a: Tk.Seen(u, bs, ds, start, size, j), b: Tk.Seen(St.Do(u, 0, p, x), bs, es, start, size, j)) -> Pl.Same.but(zs, ds, es, 0, j):
  match a b:
    case Tuple{Tuple{w, _}, k} Tuple{Tuple{w2, _}, k2}:
      word.if(Sc.Slice.has(start, size, j), zs, bs, u, ds, es, start, size, p, x, j, {==}, z, h, f, w, w2, k, k2)

def words(m: Nat, +c: Sh.Code, +d: Sh.Code, +n: U32, +zs: Zo.Zones(), +vs: Js(), +v: Bs(), +bs: Bs(), +ws: Js(), +u: Bs(), +ds: Bs(), +ys: Js(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p), +f: Yes(Nm.fits(Nu.n32(), size)),
  +a: Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size), +b: Tk.Turn(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size)) -> Sa.Words.but(m, zs, ds, es, 0):
  match m:
    case 0n:
      Unit{}
    case 1n+(+i):
      (word.of(zs, bs, u, ds, es, start, size, p, x, Gr.U(i), z, h, f, Tk.seen(c, n, vs, v, bs, ws, u, ds, start, size, Gr.U(i), a), Tk.seen(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size, Gr.U(i), b)),
        words(i, c, d, n, zs, vs, v, bs, ws, u, ds, ys, es, start, size, p, x, z, h, f, a, b))

# another buffer
def same(+u: Bs(), +ds: Bs(), +es: Bs(), +p: U32, +x: U32, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, +h: W.In(u, 0, p), a: Sc.Buffer.same(u, ds, b), c: Sc.Buffer.same(St.Do(u, 0, p, x), es, b)) -> Sc.Buffer.same(ds, es, b):
  Tk.same.back(u, ds, St.Do(u, 0, p, x), es, b, a, c, Sc.buffer.keep(u, 0, p, x, St.Do(u, 0, p, x), b, o, St.do.is(u, 0, p, x, h)))

def like.of(+c: Sh.Code, +d: Sh.Code, +n: U32, +zs: Zo.Zones(), +vs: Js(), +v: Bs(), +bs: Bs(), +ws: Js(), +u: Bs(), +ds: Bs(), +ys: Js(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +o: Yes(Sa.Zones.on(zs, 0)), +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p),
  +a: Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size), +b: Tk.Turn(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size), +s: Sc.Shared.same(u, ds), +t: Sc.Shared.same(St.Do(u, 0, p, x), es)) -> Sa.Like(zs, ds, es):
  (Inr{(o, (Equal.trans(Mu(), W.Size(ds, 0), W.Size(bs, 0), W.Size(es, 0), Equal.sym(Mu(), W.Size(bs, 0), W.Size(ds, 0), Tk.size.turn(c, n, vs, bs, ws, ds, 0, Tk.does.of(c, n, vs, v, bs, ws, u, ds, start, size, a))), Tk.size.turn(d, n, vs, bs, ys, es, 0, Tk.does.of(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size, b))),
      words(Sa.Long(ds, 0), c, d, n, zs, vs, v, bs, ws, u, ds, ys, es, start, size, p, x, z, h, Tk.fits.of(vs, v, bs, start, size, Tk.sees.of(c, n, vs, v, bs, ws, u, ds, start, size, a)), a, b)))},
    (Inl{same(u, ds, es, p, x, 1, {==}, h, Tk.same.one(u, ds, s), Tk.same.one(St.Do(u, 0, p, x), es, t))}, (Inl{same(u, ds, es, p, x, 2, {==}, h, Tk.same.two(u, ds, s), Tk.same.two(St.Do(u, 0, p, x), es, t))}, Inl{same(u, ds, es, p, x, 3, {==}, h, Tk.same.three(u, ds, s), Tk.same.three(St.Do(u, 0, p, x), es, t))})))

def shared(+c: Sh.Code, +n: U32, +vs: Js(), +v: Bs(), +bs: Bs(), +ws: Js(), +u: Bs(), +ds: Bs(), +start: U32, +size: Nat, +a: Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size)) -> Sc.Shared.same(u, ds):
  Tk.shared.at(u, ds, start, size, Tk.seen.view(u, bs, ds, start, size, 0, Tk.seen(c, n, vs, v, bs, ws, u, ds, start, size, 0, a)))

# LEMMA
def like(+c: Sh.Code, +d: Sh.Code, +n: U32, +zs: Zo.Zones(), +vs: Js(), +v: Bs(), +bs: Bs(), +ws: Js(), +u: Bs(), +ds: Bs(), +ys: Js(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +o: Yes(Sa.Zones.on(zs, 0)), +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p),
  +a: Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size), +b: Tk.Turn(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size)) -> Sa.Like(zs, ds, es):
  like.of(c, d, n, zs, vs, v, bs, ws, u, ds, ys, es, start, size, p, x, o, z, h, a, b, shared(c, n, vs, v, bs, ws, u, ds, start, size, a), shared(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size, b))

# LEMMA
def keeps(+c: Sh.Code, +d: Sh.Code, +n: U32, +zs: Zo.Zones(), +vs: Js(), +v: Bs(), +bs: Bs(), +ws: Js(), +u: Bs(), +ds: Bs(), +ys: Js(), +es: Bs(), +start: U32, +size: Nat, +p: U32, +x: U32, +o: Yes(Sa.Zones.on(zs, 0)), +z: Yes(Tt.Writes(zs, 0, U32.add(start, p))), +h: W.In(u, 0, p),
  +a: Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size), +b: Tk.Turn(d, n, vs, v, bs, ys, St.Do(u, 0, p, x), es, start, size)) -> Sa.Keeps(zs, ds, es):
  (ds, (es, (like(c, d, n, zs, vs, v, bs, ws, u, ds, ys, es, start, size, p, x, o, z, h, a, b), (Pl.from.none(zs, ds), Pl.from.none(zs, es)))))

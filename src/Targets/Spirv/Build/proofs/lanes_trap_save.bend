# The lane saves from a memory where the status is written again
# ==============================================================
#
# Wrong of ../../Machine/group.bend writes 0 over the 6 of the status. So the lane has the words again that it had before the 6 (ds), but the memory is another tree when nobody wrote that word before (d2).
# The save reads and writes the same then, and what ./lanes_quits_after.bend says behind the save from ds (Done) holds behind that from d2: LEMMA done

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Machine/proofs/note_code.bend as Nc
import ./lanes_jumps.bend as J
import ../../Link/proofs/state.bend as Ls
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_links.bend as Ln
import ./lanes_lane.bend as L
import ./lanes_own_view.bend as O
import ./lanes_rest.bend as Re
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_writes.bend as Sw2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_alike.bend as Ah
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zones.bend as Qz

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A zero is written over a zero
# -----------------------------

def Zero(+j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers) -> Data:
  Gc.And({Me.Read(ds, 0, j) == Some{0} : Mu()}, {Me.Write(ds, 0, j, 0) == Some{d2} : Ms()})

def read.if(q: Bool, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +i: U32, +e: {U32.is_eq(i, j) == q : Bool}, +a: {Me.Read(ds, 0, j) == Some{0} : Mu()}, +w: {Me.Write(ds, 0, j, 0) == Some{d2} : Ms()}) -> {Me.Read(d2, 0, i) == Me.Read(ds, 0, i) : Mu()}:
  match q:
    case True{}:
      %Equal.sym(U32, i, j, Q.eq.of(i, j, e)) : {Me.Read(d2, 0, _) == Me.Read(ds, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(d2, 0, j), Some{0}, Me.Read(ds, 0, j), W.there(ds, 0, j, 0, d2, w), Equal.sym(Mu(), Me.Read(ds, 0, j), Some{0}, a))
    case False{}:
      W.other(ds, 0, j, 0, d2, 0, i, w, Sc.apart.word(0, j, i, e))

def read(+j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +i: U32, h: Zero(j, ds, d2)) -> {Me.Read(d2, 0, i) == Me.Read(ds, 0, i) : Mu()}:
  match h:
    case Tuple{+a, +w}:
      read.if(U32.is_eq(i, j), j, ds, d2, i, {==}, a, w)

def other(+j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +b: U32, +o: {U32.is_eq(b, 0) == False{} : Bool}, h: Zero(j, ds, d2)) -> Sc.Buffer.same(ds, d2, b):
  match h:
    case Tuple{_, +w}:
      Equal.sym(Mb(), Mm.Buffers.at(d2, b), Mm.Buffers.at(ds, b), Sc.buffer.keep(ds, 0, j, 0, d2, b, o, w))

def size(+j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, h: Zero(j, ds, d2)) -> {W.Size(d2, 0) == W.Size(ds, 0) : Mu()}:
  match h:
    case Tuple{_, +w}:
      W.size(ds, 0, j, 0, d2, 0, w)

def words(n: Nat, +v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +s: U32, +h: Zero(j, ds, d2), w: Sc.Words.same(n, v, ds, s)) -> Sc.Words.same(n, v, d2, s):
  match n w:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{a, r}:
      (Equal.trans(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(ds, 0, U32.add(s, Gr.U(p))), Me.Read(d2, 0, U32.add(s, Gr.U(p))), a, Equal.sym(Mu(), Me.Read(d2, 0, U32.add(s, Gr.U(p))), Me.Read(ds, 0, U32.add(s, Gr.U(p))), read(j, ds, d2, U32.add(s, Gr.U(p)), h))), words(p, v, j, ds, d2, s, h, r))

def same(+v: Mm.Buffers, +ds: Mm.Buffers, +d2: Mm.Buffers, +b: U32, a: Sc.Buffer.same(v, ds, b), e: Sc.Buffer.same(ds, d2, b)) -> Sc.Buffer.same(v, d2, b):
  Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(ds, b), Mm.Buffers.at(d2, b), a, e)

def view(+v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +s: U32, +size: Nat, +h: Zero(j, ds, d2), w: Sc.View(v, ds, s, size)) -> Sc.View(v, d2, s, size):
  match w:
    case Tuple{w1, Tuple{z, Tuple{a, Tuple{b, c}}}}:
      (words(size, v, j, ds, d2, s, h, w1), (z, (same(v, ds, d2, 1, a, other(j, ds, d2, 1, {==}, h)), (same(v, ds, d2, 2, b, other(j, ds, d2, 2, {==}, h)), same(v, ds, d2, 3, c, other(j, ds, d2, 3, {==}, h))))))

# The run
# -------

def Ran(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +s: U32, +size: Nat) -> Data:
  Hp.Ex(Mm.Buffers, w2 => Tk.Turn(c, n, vs, v, d2, ws, y, w2, s, size))

def ran.of(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +s: U32, +size: Nat, +ok: Yes(Sc.Code.is_local(c)), +f: Yes(Nm.fits(Nu.n32(), size)), +b: Sc.Based(vs, s), +w: Sc.View(v, d2, s, size), +run: {Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, y}} : Maybe<&2, Me.St>}, h: Sc.Ends(L.Does(c, n, Me.St{vs, d2}), s, size, d2, ws, y, 0)) -> Ran(c, n, vs, v, d2, ws, y, s, size):
  match h:
    case Tuple{+w2, Tuple{e, _}}:
      (w2, (ok, ((f, (b, w)), (run, e))))

def ran(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +wd: Mm.Buffers, +s: U32, +size: Nat, +h: Zero(j, ds, d2), t: Tk.Turn(c, n, vs, v, ds, ws, y, wd, s, size)) -> Ran(c, n, vs, v, d2, ws, y, s, size):
  match t:
    case Tuple{+ok, Tuple{Tuple{+f, Tuple{+b, +w}}, Tuple{+run, _}}}:
      +w2 = {view(v, j, ds, d2, s, size, h, w) : Sc.View(v, d2, s, size)}
      ran.of(c, n, vs, v, d2, ws, y, s, size, ok, f, b, w2, run, Sc.slice(c, n, 0, 0, 0, vs, v, d2, s, size, ws, y, 0, f, ok, b, w2, run))

# The same words behind it
# ------------------------

def word.if(q: Bool, +y: Mm.Buffers, +ds: Mm.Buffers, +d2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size: Nat, +i: U32, +e: {Sc.Slice.has(s, size, i) == q : Bool}, +f: Yes(Nm.fits(Nu.n32(), size)), a: Sc.Words.same(size, y, w, s), b: Sc.Words.same(size, y, w2, s), k: Sc.Kept.if(q, ds, w, i), k2: Sc.Kept.if(q, d2, w2, i), r: {Me.Read(d2, 0, i) == Me.Read(ds, 0, i) : Mu()}) -> {Me.Read(w, 0, i) == Me.Read(w2, 0, i) : Mu()}:
  match q:
    case True{}:
      +z = U32.sub(i, s)
      %Tk.back(s, i) : {Me.Read(w, 0, _) == Me.Read(w2, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(w, 0, U32.add(s, z)), Me.Read(y, 0, z), Me.Read(w2, 0, U32.add(s, z)), Equal.sym(Mu(), Me.Read(y, 0, z), Me.Read(w, 0, U32.add(s, z)), Sc.word.at(y, w, s, size, z, f, e, a)), Sc.word.at(y, w2, s, size, z, f, e, b))
    case False{}:
      Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(ds, 0, i), Me.Read(w2, 0, i), k, Equal.trans(Mu(), Me.Read(ds, 0, i), Me.Read(d2, 0, i), Me.Read(w2, 0, i), Equal.sym(Mu(), Me.Read(d2, 0, i), Me.Read(ds, 0, i), r), Equal.sym(Mu(), Me.Read(w2, 0, i), Me.Read(d2, 0, i), k2)))

def word.seen(+y: Mm.Buffers, +ds: Mm.Buffers, +d2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size: Nat, +i: U32, +f: Yes(Nm.fits(Nu.n32(), size)), a: Tk.Seen(y, ds, w, s, size, i), b: Tk.Seen(y, d2, w2, s, size, i), r: {Me.Read(d2, 0, i) == Me.Read(ds, 0, i) : Mu()}) -> {Me.Read(w, 0, i) == Me.Read(w2, 0, i) : Mu()}:
  match a b:
    case Tuple{Tuple{a1, _}, k} Tuple{Tuple{b1, _}, k2}:
      word.if(Sc.Slice.has(s, size, i), y, ds, d2, w, w2, s, size, i, {==}, f, a1, b1, k, k2, r)

def word(+c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size: Nat, +i: U32, +h: Zero(j, ds, d2), +t: Tk.Turn(c, n, vs, v, ds, ws, y, w, s, size), +t2: Tk.Turn(c, n, vs, v, d2, ws, y, w2, s, size)) -> {Me.Read(w, 0, i) == Me.Read(w2, 0, i) : Mu()}:
  word.seen(y, ds, d2, w, w2, s, size, i, Tk.fits.of(vs, v, ds, s, size, Tk.sees.of(c, n, vs, v, ds, ws, y, w, s, size, t)), Tk.seen(c, n, vs, v, ds, ws, y, w, s, size, i, t), Tk.seen(c, n, vs, v, d2, ws, y, w2, s, size, i, t2), read(j, ds, d2, i, h))

def but(k: Nat, +zs: Zo.Zones(), +c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size: Nat, +h: Zero(j, ds, d2), +t: Tk.Turn(c, n, vs, v, ds, ws, y, w, s, size), +t2: Tk.Turn(c, n, vs, v, d2, ws, y, w2, s, size)) -> Sa.Words.but(k, zs, w, w2, 0):
  match k:
    case 0n:
      Unit{}
    case 1n+(+p):
      (Inr{word(c, n, vs, v, j, ds, d2, ws, y, w, w2, s, size, Gr.U(p), h, t, t2)}, but(p, zs, c, n, vs, v, j, ds, d2, ws, y, w, w2, s, size, h, t, t2))

def both(+y: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, a: Sc.Shared.same(y, w), b: Sc.Shared.same(y, w2)) -> Sc.Shared.same(w, w2):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      (Equal.trans(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(y, 1), Mm.Buffers.at(w2, 1), Equal.sym(Mb(), Mm.Buffers.at(y, 1), Mm.Buffers.at(w, 1), a1), b1),
        (Equal.trans(Mb(), Mm.Buffers.at(w, 2), Mm.Buffers.at(y, 2), Mm.Buffers.at(w2, 2), Equal.sym(Mb(), Mm.Buffers.at(y, 2), Mm.Buffers.at(w, 2), a2), b2),
          Equal.trans(Mb(), Mm.Buffers.at(w, 3), Mm.Buffers.at(y, 3), Mm.Buffers.at(w2, 3), Equal.sym(Mb(), Mm.Buffers.at(y, 3), Mm.Buffers.at(w, 3), a3), b3)))

def shared(+y: Mm.Buffers, +ds: Mm.Buffers, +d2: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size: Nat, a: Tk.Seen(y, ds, w, s, size, 0), b: Tk.Seen(y, d2, w2, s, size, 0)) -> Sc.Shared.same(w, w2):
  match a b:
    case Tuple{Tuple{_, Tuple{_, a1}}, _} Tuple{Tuple{_, Tuple{_, b1}}, _}:
      both(y, w, w2, a1, b1)

def like.of(+zs: Zo.Zones(), +w: Mm.Buffers, +w2: Mm.Buffers, +o: Yes(Sa.Zones.on(zs, 0)), z: {W.Size(w, 0) == W.Size(w2, 0) : Mu()}, b: Sa.Words.but(Sa.Long(w, 0), zs, w, w2, 0), h: Sc.Shared.same(w, w2)) -> Sa.Like(zs, w, w2):
  match h:
    case Tuple{a1, Tuple{a2, a3}}:
      (Inr{(o, (z, b))}, (Inl{a1}, (Inl{a2}, Inl{a3})))

def like(+zs: Zo.Zones(), +c: Sh.Code, +n: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +ds: Mm.Buffers, +d2: Mm.Buffers, +ws: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, +s: U32, +size1: Nat, +o: Yes(Sa.Zones.on(zs, 0)), +h: Zero(j, ds, d2), +t: Tk.Turn(c, n, vs, v, ds, ws, y, w, s, size1), +t2: Tk.Turn(c, n, vs, v, d2, ws, y, w2, s, size1)) -> Sa.Like(zs, w, w2):
  +a = {Tk.size.turn(c, n, vs, ds, ws, w, 0, Tk.does.of(c, n, vs, v, ds, ws, y, w, s, size1, t)) : {W.Size(ds, 0) == W.Size(w, 0) : Mu()}}
  +b = {Tk.size.turn(c, n, vs, d2, ws, w2, 0, Tk.does.of(c, n, vs, v, d2, ws, y, w2, s, size1, t2)) : {W.Size(d2, 0) == W.Size(w2, 0) : Mu()}}
  like.of(zs, w, w2, o, Equal.trans(Mu(), W.Size(w, 0), W.Size(ds, 0), W.Size(w2, 0), Equal.sym(Mu(), W.Size(ds, 0), W.Size(w, 0), a), Equal.trans(Mu(), W.Size(ds, 0), W.Size(d2, 0), W.Size(w2, 0), Equal.sym(Mu(), W.Size(d2, 0), W.Size(ds, 0), size(j, ds, d2, h)), b)),
    but(Sa.Long(w, 0), zs, c, n, vs, v, j, ds, d2, ws, y, w, w2, s, size1, h, t, t2), shared(y, ds, d2, w, w2, s, size1, Tk.seen(c, n, vs, v, ds, ws, y, w, s, size1, 0, t), Tk.seen(c, n, vs, v, d2, ws, y, w2, s, size1, 0, t2)))

# Writes in the zones
# -------------------

def put.at(q: Bool, +zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, +o: Yes(Tt.Writes(zs, b, i)), +w: {Me.Write(z, b, i, x) == Some{y} : Ms()}, +e: {U32.is_eq(c, b) == q : Bool}) -> Sa.Like.at(zs, z, y, c):
  match q:
    case True{}:
      %Equal.sym(U32, c, b, Q.eq.of(c, b, e)) : Sa.Like.at(zs, z, y, _)
      Inr{(Tk.on(zs, b, i, o), (Equal.sym(Mu(), W.Size(y, b), W.Size(z, b), W.size(z, b, i, x, y, b, w)), Ah.put.words(Sa.Long(z, b), zs, z, y, b, i, x, o, w)))}
    case False{}:
      Inl{Equal.sym(Mb(), Mm.Buffers.at(y, c), Mm.Buffers.at(z, c), Sc.buffer.keep(z, b, i, x, y, c, e, w))}

def put(+zs: Zo.Zones(), +z: Mm.Buffers, +y: Mm.Buffers, +b: U32, +i: U32, +x: U32, +o: Yes(Tt.Writes(zs, b, i)), +w: {Me.Write(z, b, i, x) == Some{y} : Ms()}) -> Sa.Like(zs, z, y):
  (put.at(U32.is_eq(0, b), zs, z, y, b, i, x, 0, o, w, {==}), (put.at(U32.is_eq(1, b), zs, z, y, b, i, x, 1, o, w, {==}), (put.at(U32.is_eq(2, b), zs, z, y, b, i, x, 2, o, w, {==}), put.at(U32.is_eq(3, b), zs, z, y, b, i, x, 3, o, w, {==}))))

def puts.mid(m: O.Ms(), +rest: O.Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +o: Yes(Tt.Writes(zs, b, i)), +e: {Me.Write(z, b, i, x) == m : O.Ms()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, k => O.Puts(rest, k)) == Some{u} : O.Ms()}, next: @+k: Mm.Buffers -> {O.Puts(rest, k) == Some{u} : O.Ms()} -> Sa.Like(zs, k, u)) -> Sa.Like(zs, z, u):
  match m e h:
    case None{} _ h:
      K.none.some(Mm.Buffers, Sa.Like(zs, z, u), u, h)
    case Some{+k} +e h:
      Ah.then(zs, z, k, u, put(zs, z, k, b, i, x, o, e), next(k)(h))

def puts(ps: O.Ps(), +zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, h: {O.Puts(ps, z) == Some{u} : O.Ms()}, g: Sa.Puts.in(ps, zs)) -> Sa.Like(zs, z, u):
  match ps h g:
    case Nil{} h _:
      %K.some.inj(Mm.Buffers, z, u, h) : Sa.Like(zs, z, _)
      Pl.like.self(zs, z)
    case Con{Nc.Note{+b, +i, +x}, +rest} h Tuple{+a, r}:
      puts.mid(Me.Write(z, b, i, x), rest, zs, z, u, b, i, x, a, {==}, h, +k => q => puts(rest, zs, k, u, q, r))

def from(+zs: Zo.Zones(), +z: Mm.Buffers, +u: Mm.Buffers, h: Sa.From(zs, z, u)) -> Sa.Like(zs, z, u):
  match h:
    case Tuple{+ps, Tuple{e, i}}:
      puts(ps, zs, z, u, e, i)

def keeps(+zs: Zo.Zones(), +u: Mm.Buffers, +w: Mm.Buffers, +w2: Mm.Buffers, k: Sa.Like(zs, w, w2), h: Sa.Keeps(zs, u, w)) -> Sa.Keeps(zs, u, w2):
  match h:
    case Tuple{+z, Tuple{+y, Tuple{a, Tuple{+b, +c}}}}:
      Ah.keeps(zs, u, w2, Ah.then(zs, u, z, w2, Ah.back(zs, z, u, from(zs, z, u, b)), Ah.then(zs, z, y, w2, a, Ah.then(zs, y, w, w2, from(zs, y, w, c), k))))

# The offers are noted alike
# --------------------------

def marks(es: Es(), +b: U32, +w: Mm.Buffers, +w2: Mm.Buffers, +e: Sc.Buffer.same(w, w2, 1)) -> {Qr.Marks(es, b, w) == Qr.Marks(es, b, w2) : Re.Recs()}:
  match es:
    case Nil{}:
      {==}
    case Con{S.Entry.closed{_, _}, rest}:
      marks(rest, b, w, w2, e)
    case Con{S.Entry{+id, _, _, _}, +rest}:
      +i = U32.add(9, J.Other(b))
      %marks(rest, b, w, w2, e) : {Con{Re.Rec{id, i, Qr.Val(w, id, i)}, Qr.Marks(rest, b, w)} == Con{Re.Rec{id, i, Qr.Val(w2, id, i)}, _} : Re.Recs()}
      Equal.cong(Mb(), Re.Recs(), m => Con{Re.Rec{id, i, Maybe.default(&2, U32, W.Read.at(m, U32.add(Ls.At(id), i)), 0)}, Qr.Marks(rest, b, w)}, Mm.Buffers.at(w, 1), Mm.Buffers.at(w2, 1), e)

def zones(+g: N.Prog, +l: Nat, +cs: S.Cells, +id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers, +w2: Mm.Buffers, +e: Sc.Buffer.same(w, w2, 1)) -> {Qz.Zones(g, l, cs, id, es, b, w) == Qz.Zones(g, l, cs, id, es, b, w2) : Zo.Zones()}:
  Equal.cong(Re.Recs(), Zo.Zones(), rs => Re.Zones(g, l, cs, Con{Re.Rec{id, U32.add(2, J.Other(b)), 3}, rs}, Qz.Links(), Nil{}), Qr.Marks(es, b, w), Qr.Marks(es, b, w2), marks(es, b, w, w2, e))

# The end
# -------

# as Took of ./lanes_quits_turn.bend, for a save that starts with d2. What the turn did is said of ds
def Took(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Qs.Saves(g, l, cs, ps, id, es, b, u, ys, d2, v, us, y, w), Gc.And(Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), Gc.And(Qd.Shared(l, N.Prog.two(g), ps, u, ds), S.View.of(ds, l, N.Prog.two(g), v))))

def Done(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Took(g, l, cs, ps, id, es, b, u, ys, ds, d2, v, us, y, w)))))

def saves(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +j: U32, +h: Zero(j, ds, d2), +w2: Mm.Buffers, +t2: Tk.Turn(L.Save.code(), Gr.U(l), ys, v, d2, us, y, w2, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))),
  s: Qs.Saves(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w)) -> Qs.Saves(g, l, cs, ps, id, es, b, u, ys, d2, v, us, y, w2):
  match s:
    case Tuple{+t, Tuple{lf, Tuple{Tuple{kp, kb}, th}}}:
      +two = N.Prog.two(g)
      +n = Ln.Start(l, two)
      +z = Sl.Slice.size(two)
      +c = L.Save.code()
      +e = {K.p2.fst(Sc.Buffer.same(w, w2, 1), K.P2(Sc.Buffer.same(w, w2, 2), Sc.Buffer.same(w, w2, 3)), shared(y, ds, d2, w, w2, n, z, Tk.seen(c, Gr.U(l), ys, v, ds, us, y, w, n, z, 0, t), Tk.seen(c, Gr.U(l), ys, v, d2, us, y, w2, n, z, 0, t2))) : Sc.Buffer.same(w, w2, 1)}
      +q = {zones(g, l, cs, id, es, b, w, w2, e) : {Qz.Zones(g, l, cs, id, es, b, w) == Qz.Zones(g, l, cs, id, es, b, w2) : Zo.Zones()}}
      +q1 = {zones(g, l, Qs.Bare(), id, es, b, w, w2, e) : {Qz.Zones(g, l, Qs.Bare(), id, es, b, w) == Qz.Zones(g, l, Qs.Bare(), id, es, b, w2) : Zo.Zones()}}
      (t2, (lf, (((%q : Sa.Keeps(_, u, w2); keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w, w2, like(Qz.Zones(g, l, cs, id, es, b, w), c, Gr.U(l), ys, v, j, ds, d2, us, y, w, w2, n, z, {==}, h, t, t2), kp)),
        (%q1 : Sa.Keeps(List.append(&2, Zo.Zone, _, Wi.Cells(ps)), u, w2); keeps(Qz.Plus(g, l, Qs.Bare(), id, es, b, w, ps), u, w, w2, like(Qz.Plus(g, l, Qs.Bare(), id, es, b, w, ps), c, Gr.U(l), ys, v, j, ds, d2, us, y, w, w2, n, z, {==}, h, t, t2), kb))),
          keeps(Qth.Zones(l, two, Qth.Ls(ps, Sw2.Notes(es, b, id))), u, w, w2, like(Qth.Zones(l, two, Qth.Ls(ps, Sw2.Notes(es, b, id))), c, Gr.U(l), ys, v, j, ds, d2, us, y, w, w2, n, z, {==}, h, t, t2), th))))

def took.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +j: U32, +h: Zero(j, ds, d2), s: Qs.Saves(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w), r: Gc.And(Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), Gc.And(Qd.Shared(l, N.Prog.two(g), ps, u, ds), S.View.of(ds, l, N.Prog.two(g), v))),
  k: Ran(L.Save.code(), Gr.U(l), ys, v, d2, us, y, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)))) -> Done(g, l, cs, ps, id, es, b, u, ys, ds, d2):
  match k:
    case Tuple{+w2, +t2}:
      (v, (us, (y, (w2, (saves(g, l, cs, ps, id, es, b, u, ys, ds, d2, v, us, y, w, j, h, w2, t2, s), r)))))

def turn.of(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, s: Qs.Saves(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w)) -> Tk.Turn(L.Save.code(), Gr.U(l), ys, v, ds, us, y, w, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g))):
  (t, _) = s
  t

# LEMMA
def done(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +j: U32, +h: Zero(j, ds, d2), k: Qa.Done(g, l, cs, ps, id, es, b, u, ys, ds)) -> Done(g, l, cs, ps, id, es, b, u, ys, ds, d2):
  match k:
    case Tuple{+v, Tuple{+us, Tuple{+y, Tuple{+w, Tuple{+s, r}}}}}:
      took.of(g, l, cs, ps, id, es, b, u, ys, ds, d2, v, us, y, w, j, h, s, r, ran(L.Save.code(), Gr.U(l), ys, v, j, ds, d2, us, y, w, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)), h, turn.of(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w, s)))

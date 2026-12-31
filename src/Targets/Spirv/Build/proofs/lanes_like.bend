import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/num.bend as Nx
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/sizes.bend as Si
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_saved.bend as Sa

# What a code writes on the view of a lane, on the buffers
# ========================================================
#
# A code of the lane, run on what the lane sees, makes the writes ss. On the buffers its slice does the same (M2 of ../../Machine/proofs/slice.bend), so the buffers before and after are alike but for the zones zs, when each
# write is in one of them (Like of ./lanes_saved.bend). For any code and any lane.

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# each write is in one of the zones, at its place on the buffers. start: where the slice of the lane starts
def In(ss: St.Stores(), +zs: Zo.Zones(), +start: U32) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      K.P2(Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i))), In(rest, zs, start))

# All that is known of the run
def Ran(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers) -> Data:
  K.P2(K.P2(Sc.Yes(Nx.fits(Nm.n32(), size)), K.P2(Sc.Yes(Sc.Code.is_local(c)), {Si.Plain(c) == True{} : Bool})), K.P2(K.P2(Sc.Based(vs, start), Sc.View(v, bs, start, size)),
    K.P2(St.There(ss, v), K.P2({Me.Code.run(c, 0, 0, 0, vs, v) == Some{Me.St{ws, St.After(ss, v)}} : Maybe<&2, Me.St>}, {T.Code(c, n, vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}))))

# The zones
# ---------

def on.if(q: Bool, p: Bool, +r: Bool, f: Yes(p) -> Yes(r), h: Yes(Bool.or(q, p))) -> Yes(Bool.or(q, r)):
  match q:
    case True{}:
      {==}
    case False{}:
      f(h)

def on.both(+q: Bool, +a: Bool, +p: Bool, +r: Bool, f: Yes(p) -> Yes(r), h: Yes(Bool.or(q && a, p))) -> Yes(Bool.or(q, r)):
  match q:
    case True{}:
      {==}
    case False{}:
      f(h)

# a zone that has a word of the buffer b is in b
def on(zs: Zo.Zones(), +b: U32, +i: U32, h: Yes(Tt.Writes(zs, b, i))) -> Yes(Sa.Zones.on(zs, b)):
  match zs:
    case Nil{}:
      h
    case Con{Zo.Zone{+w, +c, +a, +n}, +rest}:
      on.both(U32.is_eq(b, c), (Bool.not(True{}) || w) && (Nat.is_le(a, U32.to_nat(i)) && Nat.is_lt(U32.to_nat(i), Nat.add(a, n))), Tt.Writes(rest, b, i), Sa.Zones.on(rest, b), g => on(rest, b, i, g), h)

# A word that is written is in a zone
# -----------------------------------

def same.word(+c: U32, +j: U32, +b: U32, +i: U32, +zs: Zo.Zones(), +start: U32, +h: {St.Same(c, j, b, i) == True{} : Bool}, w: Yes(Tt.Writes(zs, c, Sc.Slot(c, start, j)))) -> Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i))):
  %Q.eq.of(c, b, K.and.l(U32.is_eq(c, b), U32.is_eq(j, i), h)) : Yes(Tt.Writes(zs, _, Sc.Slot(_, start, i)))
  %Q.eq.of(j, i, K.and.r(U32.is_eq(c, b), U32.is_eq(j, i), h)) : Yes(Tt.Writes(zs, c, Sc.Slot(c, start, _)))
  w

def written.if(q: Bool, +c: U32, +j: U32, +b: U32, +i: U32, +rest: St.Stores(), +zs: Zo.Zones(), +start: U32, +e: {St.Same(c, j, b, i) == q : Bool}, w: Yes(Tt.Writes(zs, c, Sc.Slot(c, start, j))), h: {Bool.and(Bool.not(q), St.Not(rest, b, i)) == False{} : Bool}, more: {St.Not(rest, b, i) == False{} : Bool} -> Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i)))) ->
  Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i))):
  match q:
    case True{}:
      same.word(c, j, b, i, zs, start, e, w)
    case False{}:
      more(h)

def written(ss: St.Stores(), +b: U32, +i: U32, +zs: Zo.Zones(), +start: U32, t: In(ss, zs, start), h: {St.Not(ss, b, i) == False{} : Bool}) -> Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i))):
  match ss t:
    case Nil{} _:
      K.ft(Yes(Tt.Writes(zs, b, Sc.Slot(b, start, i))), h)
    case Con{St.Store{+c, +j, _}, +rest} Tuple{w, t}:
      written.if(St.Same(c, j, b, i), c, j, b, i, rest, zs, start, {==}, w, h, g => written(rest, b, i, zs, start, t, g))

# One word of what the lane sees
# ------------------------------

def Alike(+zs: Zo.Zones(), +b: U32, +j: U32, +x: Mu(), +y: Mu()) -> Data:
  Gc.Alt(Yes(Tt.Writes(zs, b, j)), {x == y : Mu()})

def seen.if(q: Bool, +ss: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, +zs: Zo.Zones(), +start: U32, +t: St.There(ss, v), +z: In(ss, zs, start), +e: {St.Not(ss, b, i) == q : Bool}) -> Alike(zs, b, Sc.Slot(b, start, i), Me.Read(v, b, i), Me.Read(St.After(ss, v), b, i)):
  match q:
    case True{}:
      Inr{Equal.sym(Mu(), Me.Read(St.After(ss, v), b, i), Me.Read(v, b, i), St.kept(ss, v, b, i, t, e))}
    case False{}:
      Inl{written(ss, b, i, zs, start, z, e)}

def seen(+ss: St.Stores(), +v: Mm.Buffers, +b: U32, +i: U32, +zs: Zo.Zones(), +start: U32, +t: St.There(ss, v), +z: In(ss, zs, start)) -> Alike(zs, b, Sc.Slot(b, start, i), Me.Read(v, b, i), Me.Read(St.After(ss, v), b, i)):
  seen.if(St.Not(ss, b, i), ss, v, b, i, zs, start, t, z, {==})

# The words of control
# --------------------

def same.st(+ws: List<&2, U32>, +cs: Mm.Buffers, +ds: Mm.Buffers, h: {Some{Me.St{ws, ds}} == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> {ds == cs : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, x => Sp.St.buffers(x), Me.St{ws, ds}, Me.St{ws, cs}, K.some.inj(Me.St, Me.St{ws, ds}, Me.St{ws, cs}, h))

# what M2 says, of the buffers ds
def ends.of(+m: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +q: U32, +ds: Mm.Buffers, +e: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, x: Sc.Ends(m, start, size, bs, ws, u, q)) -> K.P2(Sc.View(u, ds, start, size), Sc.Kept(start, size, bs, ds, q)):
  match x:
    case (+cs, (+run, (+vw, (_, +kp)))):
      %same.st(ws, ds, cs, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ws, cs}}, m, Some{Me.St{ws, ds}}, Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, run), e)) : K.P2(Sc.View(u, _, start, size), Sc.Kept(start, size, bs, _, q))
      (vw, kp)

# LEMMA: the lane sees the writes, and another word of control stays
def ends(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +q: U32, h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> K.P2(Sc.View(St.After(ss, v), ds, start, size), Sc.Kept(start, size, bs, ds, q)):
  match h:
    case ((+f, (+l, _)), ((+ba, +vw), (_, (+r1, +r2)))):
      ends.of(T.Code(c, n, vs, bs), start, size, bs, ws, St.After(ss, v), q, ds, r2, Sc.slice(c, n, 0, 0, 0, vs, v, bs, start, size, ws, St.After(ss, v), q, f, l, ba, vw, r1))

def low.in(+v: Mm.Buffers, +bs: Mm.Buffers, +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +i: U32, +zs: Zo.Zones(), +f: Sc.Yes(Nx.fits(Nm.n32(), size)), +l: Yes(U32.is_lt(i, Gr.U(size))), +a: Sc.View(v, bs, start, size), +b: Sc.View(u, ds, start, size), h: Alike(zs, 0, U32.add(start, i), Me.Read(v, 0, i), Me.Read(u, 0, i))) -> Alike(zs, 0, U32.add(start, i), Me.Read(bs, 0, U32.add(start, i)), Me.Read(ds, 0, U32.add(start, i))):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{+e}:
      +x = {Sc.word.at(v, bs, start, size, i, f, l, K.p2.fst(Sc.Words.same(size, v, bs, start), K.P2({W.Size(v, 0) == Some{Gr.U(size)} : Mu()}, Sc.Shared.same(v, bs)), a)) : {Me.Read(v, 0, i) == Me.Read(bs, 0, U32.add(start, i)) : Mu()}}
      +y = {Sc.word.at(u, ds, start, size, i, f, l, K.p2.fst(Sc.Words.same(size, u, ds, start), K.P2({W.Size(u, 0) == Some{Gr.U(size)} : Mu()}, Sc.Shared.same(u, ds)), b)) : {Me.Read(u, 0, i) == Me.Read(ds, 0, U32.add(start, i)) : Mu()}}
      Inr{Equal.trans(Mu(), Me.Read(bs, 0, U32.add(start, i)), Me.Read(v, 0, i), Me.Read(ds, 0, U32.add(start, i)), Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(bs, 0, U32.add(start, i)), x), Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(u, 0, i), Me.Read(ds, 0, U32.add(start, i)), e, y))}

def back(+start: U32, +j: U32) -> {U32.add(start, U32.sub(j, start)) == j : U32}:
  Equal.trans(U32, U32.add(start, U32.sub(j, start)), U32.add(U32.sub(j, start), start), j, Gr.comm(start, U32.sub(j, start)), Gr.back(j, start))

def low.if(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +ss: St.Stores(), +start: U32, +size: Nat, +j: U32, +zs: Zo.Zones(), +e: {Sc.Slice.has(start, size, j) == q : Bool}, +f: Sc.Yes(Nx.fits(Nm.n32(), size)), +a: Sc.View(v, bs, start, size), +t: St.There(ss, v), +z: In(ss, zs, start), +b: Sc.View(St.After(ss, v), ds, start, size), k: Sc.Kept.if(q, bs, ds, j)) -> Alike(zs, 0, j, Me.Read(bs, 0, j), Me.Read(ds, 0, j)):
  match q:
    case True{}:
      +i = U32.sub(j, start)
      %back(start, j) : Alike(zs, 0, _, Me.Read(bs, 0, _), Me.Read(ds, 0, _))
      low.in(v, bs, St.After(ss, v), ds, start, size, i, zs, f, e, a, b, seen(ss, v, 0, i, zs, start, t, z))
    case False{}:
      Inr{Equal.sym(Mu(), Me.Read(ds, 0, j), Me.Read(bs, 0, j), k)}

def low.of(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +j: U32, +z: In(ss, zs, start), h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds), g: K.P2(Sc.View(St.After(ss, v), ds, start, size), Sc.Kept(start, size, bs, ds, j))) -> Alike(zs, 0, j, Me.Read(bs, 0, j), Me.Read(ds, 0, j)):
  match h g:
    case Tuple{Tuple{+f, _}, Tuple{Tuple{_, +vw}, Tuple{+t, _}}} Tuple{+b, k}:
      low.if(Sc.Slice.has(start, size, j), v, bs, ds, ss, start, size, j, zs, {==}, f, vw, t, z, b, k)

def low(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +j: U32, +z: In(ss, zs, start), +h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> Alike(zs, 0, j, Me.Read(bs, 0, j), Me.Read(ds, 0, j)):
  low.of(c, n, vs, v, bs, start, size, ws, ss, ds, zs, j, z, h, ends(c, n, vs, v, bs, start, size, ws, ss, ds, j, h))

# The words of another buffer
# ---------------------------

def read.same(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +j: U32, e: Sc.Buffer.same(v, bs, b)) -> {Me.Read(v, b, j) == Me.Read(bs, b, j) : Mu()}:
  Equal.cong(Mb(), Mu(), m => W.Read.at(m, j), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), e)

def slot(+b: U32, +start: U32, +j: U32, +k: Sc.Yes(Sc.Buffer.is_known(b)), +nz: {U32.is_eq(b, 0) == False{} : Bool}) -> {Sc.Slot(b, start, j) == j : U32}:
  Sc.known(b, i => {U32.is_eq(i, 0) == False{} : Bool} -> {Sc.Slot(i, start, j) == j : U32}, k, e => K.ft({U32.add(start, j) == j : U32}, e), e => {==}, e => {==}, e => {==})(nz)

def high.of(+v: Mm.Buffers, +bs: Mm.Buffers, +u: Mm.Buffers, +ds: Mm.Buffers, +zs: Zo.Zones(), +b: U32, +j: U32, +a: Sc.Buffer.same(v, bs, b), +d: Sc.Buffer.same(u, ds, b), h: Alike(zs, b, j, Me.Read(v, b, j), Me.Read(u, b, j))) -> Alike(zs, b, j, Me.Read(bs, b, j), Me.Read(ds, b, j)):
  match h:
    case Inl{w}:
      Inl{w}
    case Inr{e}:
      Inr{Equal.trans(Mu(), Me.Read(bs, b, j), Me.Read(v, b, j), Me.Read(ds, b, j), Equal.sym(Mu(), Me.Read(v, b, j), Me.Read(bs, b, j), read.same(v, bs, b, j, a)), Equal.trans(Mu(), Me.Read(v, b, j), Me.Read(u, b, j), Me.Read(ds, b, j), e, read.same(u, ds, b, j, d)))}

def high.words(n: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +ss: St.Stores(), +start: U32, +zs: Zo.Zones(), +b: U32, +k: Sc.Yes(Sc.Buffer.is_known(b)), +nz: {U32.is_eq(b, 0) == False{} : Bool}, +t: St.There(ss, v), +z: In(ss, zs, start), +a: Sc.Buffer.same(v, bs, b), +d: Sc.Buffer.same(St.After(ss, v), ds, b)) -> Sa.Words.but(n, zs, bs, ds, b):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (high.of(v, bs, St.After(ss, v), ds, zs, b, Gr.U(p), a, d, (%slot(b, start, Gr.U(p), k, nz) : Alike(zs, b, _, Me.Read(v, b, Gr.U(p)), Me.Read(St.After(ss, v), b, Gr.U(p))); seen(ss, v, b, Gr.U(p), zs, start, t, z))), high.words(p, v, bs, ds, ss, start, zs, b, k, nz, t, z, a, d))

# when no zone is in the buffer b, no write is
def apart.if(q: Bool, +c: U32, +b: U32, +zs: Zo.Zones(), +e: {U32.is_eq(b, c) == q : Bool}, +n: {Sa.Zones.on(zs, b) == False{} : Bool}, w: Yes(Sa.Zones.on(zs, c))) -> {q == False{} : Bool}:
  match q:
    case True{}:
      Equal.trans(Bool, True{}, Sa.Zones.on(zs, b), False{}, Equal.sym(Bool, Sa.Zones.on(zs, b), True{}, (%Equal.sym(U32, b, c, Q.eq.of(b, c, e)) : Yes(Sa.Zones.on(zs, _)); w)), n)
    case False{}:
      {==}

def none(ss: St.Stores(), +v: Mm.Buffers, +b: U32, +zs: Zo.Zones(), +start: U32, +n: {Sa.Zones.on(zs, b) == False{} : Bool}, t: St.There(ss, v), z: In(ss, zs, start)) -> Sc.Buffer.same(v, St.After(ss, v), b):
  match ss t z:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest} Tuple{+a, +t} Tuple{w, z}:
      +m = St.After(rest, v)
      Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(m, b), Mm.Buffers.at(St.Do(m, c, j, x), b), none(rest, v, b, zs, start, n, t, z),
        Equal.sym(Mb(), Mm.Buffers.at(St.Do(m, c, j, x), b), Mm.Buffers.at(m, b), Sc.buffer.keep(m, c, j, x, St.Do(m, c, j, x), b, apart.if(U32.is_eq(b, c), c, b, zs, {==}, n, on(zs, c, Sc.Slot(c, start, j), w)), St.do.is(m, c, j, x, St.after.in(rest, v, c, j, t, a)))))

def high.if(q: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +ss: St.Stores(), +start: U32, +zs: Zo.Zones(), +b: U32, +e: {Sa.Zones.on(zs, b) == q : Bool}, +k: Sc.Yes(Sc.Buffer.is_known(b)), +nz: {U32.is_eq(b, 0) == False{} : Bool}, +t: St.There(ss, v), +z: In(ss, zs, start), +a: Sc.Buffer.same(v, bs, b), +d: Sc.Buffer.same(St.After(ss, v), ds, b), s: {W.Size(ds, b) == W.Size(bs, b) : Mu()}) -> Sa.Like.at(zs, bs, ds, b):
  match q:
    case True{}:
      Inr{(e, (Equal.sym(Mu(), W.Size(ds, b), W.Size(bs, b), s), high.words(Sa.Long(bs, b), v, bs, ds, ss, start, zs, b, k, nz, t, z, a, d)))}
    case False{}:
      Inl{Equal.trans(Mb(), Mm.Buffers.at(bs, b), Mm.Buffers.at(v, b), Mm.Buffers.at(ds, b), Equal.sym(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), a), Equal.trans(Mb(), Mm.Buffers.at(v, b), Mm.Buffers.at(St.After(ss, v), b), Mm.Buffers.at(ds, b), none(ss, v, b, zs, start, e, t, z), d))}

# All buffers
# -----------

def low.words(i: Nat, +c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +z: In(ss, zs, start), +h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> Sa.Words.but(i, zs, bs, ds, 0):
  match i:
    case 0n:
      Unit{}
    case 1n+(+p):
      (low(c, n, vs, v, bs, start, size, ws, ss, ds, zs, Gr.U(p), z, h), low.words(p, c, n, vs, v, bs, start, size, ws, ss, ds, zs, z, h))

def sizes(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +b: U32, h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> {W.Size(ds, b) == W.Size(bs, b) : Mu()}:
  match h:
    case ((_, (_, p)), (_, (_, (_, r)))):
      Si.sizes(c, b, p)(n)(vs)(bs)(ws)(ds)(r)

def like.of(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +z: In(ss, zs, start), +h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds), +t: St.There(ss, v), a: Sc.View(v, bs, start, size), b: Sc.View(St.After(ss, v), ds, start, size)) -> Sa.Like(zs, bs, ds):
  match a b:
    case Tuple{_, Tuple{_, Tuple{+a1, Tuple{+a2, +a3}}}} Tuple{_, Tuple{_, Tuple{+b1, Tuple{+b2, +b3}}}}:
      (Inr{(o, (Equal.sym(Mu(), W.Size(ds, 0), W.Size(bs, 0), sizes(c, n, vs, v, bs, start, size, ws, ss, ds, 0, h)), low.words(Sa.Long(bs, 0), c, n, vs, v, bs, start, size, ws, ss, ds, zs, z, h)))},
        (high.if(Sa.Zones.on(zs, 1), v, bs, ds, ss, start, zs, 1, {==}, {==}, {==}, t, z, a1, b1, sizes(c, n, vs, v, bs, start, size, ws, ss, ds, 1, h)), (high.if(Sa.Zones.on(zs, 2), v, bs, ds, ss, start, zs, 2, {==}, {==}, {==}, t, z, a2, b2, sizes(c, n, vs, v, bs, start, size, ws, ss, ds, 2, h)),
          high.if(Sa.Zones.on(zs, 3), v, bs, ds, ss, start, zs, 3, {==}, {==}, {==}, t, z, a3, b3, sizes(c, n, vs, v, bs, start, size, ws, ss, ds, 3, h)))))

def like.with(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +z: In(ss, zs, start), +h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds), g: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> Sa.Like(zs, bs, ds):
  match g:
    case (_, ((_, +vw), (+t, _))):
      like.of(c, n, vs, v, bs, start, size, ws, ss, ds, zs, o, z, h, t, vw, K.p2.fst(Sc.View(St.After(ss, v), ds, start, size), Sc.Kept(start, size, bs, ds, 0), ends(c, n, vs, v, bs, start, size, ws, ss, ds, 0, h)))

# LEMMA: the buffers after the run are like those before it
def like(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +ss: St.Stores(), +ds: Mm.Buffers, +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +z: In(ss, zs, start), +h: Ran(c, n, vs, v, bs, start, size, ws, ss, ds)) -> Sa.Like(zs, bs, ds):
  like.with(c, n, vs, v, bs, start, size, ws, ss, ds, zs, o, z, h, h)

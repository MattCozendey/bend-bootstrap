# What a turn touches, and what its lane leaves as it was
# =======================================================
#
# As ./lanes_turn_keeps.bend, for a turn of which only the words are known that it touches, and that may write the arrays too. LEMMA stores: a run leaves the buffers as they were but for some writes, each at a place that it
# touches. LEMMA like: so when each place that it writes on the view of the lane is in the zones (Touches.ok), the buffers before and after the turn are alike but for the zones. LEMMA keeps: with the saves before and after it.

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
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/like_code.bend as Lc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/writes_split.bend as Ws
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_jumps.bend as J
import ./lanes_on_view.bend as V
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_turn_keeps.bend as Tk

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Js() -> Data:
  List<&2, U32>

# The writes of a run
# -------------------

# each write is at a place that ts writes
def Made(cs: St.Stores(), +ts: T.Touches()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      Gc.And(Ts.In(T.Touch{True{}, b, i}, ts), Made(rest, ts))

# u is v after such writes
def Wrote(+v: Mm.Buffers, +ts: T.Touches(), +u: Mm.Buffers) -> Data:
  Hp.Ex(St.Stores(), cs => Gc.And({u == St.After(cs, v) : Mm.Buffers}, Gc.And(St.There(cs, v), Made(cs, ts))))

# the run beside itself
def Rel(+v: Mm.Buffers, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And({m == u : Mm.Buffers}, Wrote(v, ts, u))

def reads(+v: Mm.Buffers, +ts: T.Touches(), +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: Rel(v, ts, m, u), g: Ts.In(T.Touch{False{}, b, i}, ts)) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Mu()}:
  (e, _) = a
  Equal.cong(Mm.Buffers, Mu(), z => Me.Read(z, b, i), m, u, e)

def Goal(+v: Mm.Buffers, +ts: T.Touches(), +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Ms()}, Rel(v, ts, z, z2))>

def writes.of(+v: Mm.Buffers, +ts: T.Touches(), +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, +z: Mm.Buffers, +cs: St.Stores(), +e: {u == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), m: Made(cs, ts), g: Ts.In(T.Touch{True{}, b, i}, ts), +p: {Me.Write(u, b, i, x) == Some{z} : Ms()}) -> Goal(v, ts, u, b, i, x, z):
  +p2 = {(%e : {Me.Write(_, b, i, x) == Some{z} : Ms()}; p) : {Me.Write(St.After(cs, v), b, i, x) == Some{z} : Ms()}}
  +n = {W.in.move(St.After(cs, v), v, b, i, Equal.sym(Mu(), W.Size(St.After(cs, v), b), W.Size(v, b), St.after.size(cs, v, b, t)), Ws.in.write(St.After(cs, v), b, i, x, z, p2)) : W.In(v, b, i)}
  +q = {K.some.inj(Mm.Buffers, z, St.After(Con{St.Store{b, i, x}, cs}, v), Equal.trans(Ms(), Some{z}, Me.Write(St.After(cs, v), b, i, x), Some{St.After(Con{St.Store{b, i, x}, cs}, v)}, Equal.sym(Ms(), Me.Write(St.After(cs, v), b, i, x), Some{z}, p2), St.write(cs, v, b, i, x, t, n))) : {z == St.After(Con{St.Store{b, i, x}, cs}, v) : Mm.Buffers}}
  (z, (p, ({==}, (Con{St.Store{b, i, x}, cs}, (q, ((n, t), (g, m)))))))

def writes(+v: Mm.Buffers, +ts: T.Touches(), +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: Rel(v, ts, m, u), g: Ts.In(T.Touch{True{}, b, i}, ts), +p: {Me.Write(m, b, i, x) == Some{z} : Ms()}) -> Goal(v, ts, u, b, i, x, z):
  (+e, (+cs, (+f, (+t, +k)))) = a
  writes.of(v, ts, b, i, x, u, z, cs, f, t, k, g, (%e : {Me.Write(_, b, i, x) == Some{z} : Ms()}; p))

def stores.of(+ts: T.Touches(), +v: Mm.Buffers, +r: Maybe<&2, Me.St>, +s: Me.St, h: Lc.Res(~Mm.Buffers, ~Rel, v, ts, r, s)) -> Wrote(v, ts, C.St.bs(s)):
  (+u, (_, (+e, w))) = h
  %Equal.sym(Mm.Buffers, C.St.bs(s), u, e) : Wrote(v, ts, _)
  w

# LEMMA
def stores(+c: Sh.Code, +vs: Js(), +v: Mm.Buffers, +s: Me.St, +run: {Me.Code.run(c, 0, 0, 0, vs, v) == Some{s} : Maybe<&2, Me.St>}) -> Wrote(v, T.Code.touches(c, 0, 0, 0, vs, v), C.St.bs(s)):
  +ts = T.Code.touches(c, 0, 0, 0, vs, v)
  stores.of(ts, v, Me.Code.run(c, 0, 0, 0, vs, v), s, Lc.code(~Mm.Buffers, ~Rel, ~reads, ~writes, v, c, 0, 0, 0, vs, ts, v, v, s, run, Tl.subs.all(ts), ({==}, (Nil{}, ({==}, (Unit{}, Unit{}))))))

# The places that it writes
# -------------------------

# the word i of the buffer b of the view may be written. The slice starts at start
def Ok(+zs: Zo.Zones(), +start: U32, +b: U32, +i: U32) -> Bool:
  Tt.Writes(zs, b, Bool.pick(U32, U32.is_eq(b, 0), U32.add(start, i), i))

def Touch.ok(t: T.Touch, +zs: Zo.Zones(), +start: U32) -> Data:
  match t:
    case T.Touch{False{}, _, _}:
      Unit
    case T.Touch{True{}, +b, +i}:
      Yes(Ok(zs, start, b, i))

# OF WHAT A TURN READS NOTHING IS ASKED
def Touches.ok(ts: T.Touches(), +zs: Zo.Zones(), +start: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Touch.ok(t, zs, start), Touches.ok(rest, zs, start))

def Stores.ok(cs: St.Stores(), +zs: Zo.Zones(), +start: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{+b, +i, _}, rest}:
      Gc.And(Yes(Ok(zs, start, b, i)), Stores.ok(rest, zs, start))

def touch.ok(ts: T.Touches(), +zs: Zo.Zones(), +start: U32, +t: T.Touch, h: Touches.ok(ts, zs, start), g: Ts.In(t, ts)) -> Touch.ok(t, zs, start):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(Touch.ok(t, zs, start), z)
    case Con{+x, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(T.Touch, t, x, e) : Touch.ok(_, zs, start)
      a
    case Con{+x, rest} Tuple{_, r} Inr{z}:
      touch.ok(rest, zs, start, t, r, z)

def stores.ok(cs: St.Stores(), +ts: T.Touches(), +zs: Zo.Zones(), +start: U32, +h: Touches.ok(ts, zs, start), m: Made(cs, ts)) -> Stores.ok(cs, zs, start):
  match cs m:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{g, r}:
      (touch.ok(ts, zs, start, T.Touch{True{}, b, i}, h, g), stores.ok(rest, ts, zs, start, h, r))

def not.same(p: Bool, q: Bool, +zs: Zo.Zones(), +start: U32, +c: U32, +j: U32, +b: U32, +i: U32, +e: {U32.is_eq(c, b) == p : Bool}, +f: {U32.is_eq(j, i) == q : Bool}, +o: Yes(Ok(zs, start, c, j)), +n: No(Ok(zs, start, b, i))) -> Yes(Bool.not(Bool.and(p, q))):
  match p q:
    case True{} True{}:
      K.ff(Yes(False{}), Equal.trans(Bool, False{}, Ok(zs, start, b, i), True{}, Equal.sym(Bool, Ok(zs, start, b, i), False{}, n), (%Q.eq.of(c, b, e) : Yes(Ok(zs, start, _, i)); (%Q.eq.of(j, i, f) : Yes(Ok(zs, start, c, _)); o))))
    case True{} False{}:
      {==}
    case False{} _:
      {==}

# no write is to a word that may not be written
def not.at(cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +b: U32, +i: U32, +n: No(Ok(zs, start, b, i)), h: Stores.ok(cs, zs, start)) -> Yes(St.Not(cs, b, i)):
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+c, +j, +x}, +rest} Tuple{+o, r}:
      K.and.i(Bool.not(St.Same(c, j, b, i)), St.Not(rest, b, i), not.same(U32.is_eq(c, b), U32.is_eq(j, i), zs, start, c, j, b, i, {==}, {==}, o, n), not.at(rest, zs, start, b, i, n, r))

# nor to a buffer that has no zone
def far.if(q: Bool, +zs: Zo.Zones(), +start: U32, +b: U32, +i: U32, +c: U32, +e: {U32.is_eq(c, b) == q : Bool}, +o: Yes(Ok(zs, start, b, i)), +n: No(Sa.Zones.on(zs, c))) -> No(q):
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Sa.Zones.on(zs, c), False{}, Equal.sym(Bool, Sa.Zones.on(zs, c), True{}, (%Equal.sym(U32, c, b, Q.eq.of(c, b, e)) : Yes(Sa.Zones.on(zs, _)); Tk.on(zs, b, Bool.pick(U32, U32.is_eq(b, 0), U32.add(start, i), i), o))), n)

def far(cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +c: U32, +n: No(Sa.Zones.on(zs, c)), h: Stores.ok(cs, zs, start)) -> Tk.Far(cs, c):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+o, r}:
      (far.if(U32.is_eq(c, b), zs, start, b, i, c, {==}, o, n), far(rest, zs, start, c, n, r))

# The buffers of the turn
# -----------------------

def Turn(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat) -> Data:
  Tk.Turn(c, n, vs, v, bs, ws, u, ds, start, size)

# a word of the view that no write is to, before and after the turn
def word.view(+cs: St.Stores(), +v: Mm.Buffers, +u: Mm.Buffers, +e: {u == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), +b: U32, +i: U32, n: Yes(St.Not(cs, b, i))) -> {Me.Read(v, b, i) == Me.Read(u, b, i) : Mu()}:
  %Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : {Me.Read(v, b, i) == Me.Read(_, b, i) : Mu()}
  Equal.sym(Mu(), Me.Read(St.After(cs, v), b, i), Me.Read(v, b, i), St.kept(cs, v, b, i, t, n))

def word.if(q: Bool, +cs: St.Stores(), +zs: Zo.Zones(), +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +eq: {Sc.Slice.has(start, size, j) == q : Bool}, +n: No(Tt.Writes(zs, 0, j)), +f: Yes(Nm.fits(Nu.n32(), size)), +e: {u == St.After(cs, v) : Mm.Buffers},
  w: Sc.Words.same(size, v, bs, start), w2: Sc.Words.same(size, u, ds, start), k: Sc.Kept.if(q, bs, ds, j), +t: St.There(cs, v), s: Stores.ok(cs, zs, start)) -> {Me.Read(bs, 0, j) == Me.Read(ds, 0, j) : Mu()}:
  match q:
    case True{}:
      +i = {U32.sub(j, start) : U32}
      %Tk.back(start, j) : {Me.Read(bs, 0, _) == Me.Read(ds, 0, _) : Mu()}
      Equal.trans(Mu(), Me.Read(bs, 0, U32.add(start, i)), Me.Read(v, 0, i), Me.Read(ds, 0, U32.add(start, i)), Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(bs, 0, U32.add(start, i)), Sc.word.at(v, bs, start, size, i, f, eq, w)),
        Equal.trans(Mu(), Me.Read(v, 0, i), Me.Read(u, 0, i), Me.Read(ds, 0, U32.add(start, i)), word.view(cs, v, u, e, t, 0, i, not.at(cs, zs, start, 0, i, (%Equal.sym(U32, U32.add(start, U32.sub(j, start)), j, Tk.back(start, j)) : No(Tt.Writes(zs, 0, _)); n), s)), Sc.word.at(u, ds, start, size, i, f, eq, w2)))
    case False{}:
      Equal.sym(Mu(), Me.Read(ds, 0, j), Me.Read(bs, 0, j), k)

def word.free(+cs: St.Stores(), +zs: Zo.Zones(), +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +j: U32, +n: No(Tt.Writes(zs, 0, j)), +f: Yes(Nm.fits(Nu.n32(), size)), +e: {u == St.After(cs, v) : Mm.Buffers}, w: Sc.View(v, bs, start, size), h: Tk.Seen(u, bs, ds, start, size, j), +t: St.There(cs, v), s: Stores.ok(cs, zs, start)) ->
    {Me.Read(bs, 0, j) == Me.Read(ds, 0, j) : Mu()}:
  (w1, _) = w
  ((w2, _), k) = h
  word.if(Sc.Slice.has(start, size, j), cs, zs, v, u, bs, ds, start, size, j, {==}, n, f, e, w1, w2, k, t, s)

def control.word(q: Bool, +c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +zs: Zo.Zones(), +j: U32, +eq: {Tt.Writes(zs, 0, j) == q : Bool}, +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +e: {u == St.After(cs, v) : Mm.Buffers}, +th: St.There(cs, v), +s: Stores.ok(cs, zs, start)) -> Pl.Same.but(zs, bs, ds, 0, j):
  match q:
    case True{}:
      Inl{eq}
    case False{}:
      +se = {Tk.sees.of(c, n, vs, v, bs, ws, u, ds, start, size, t) : V.Sees(vs, v, bs, start, size)}
      Inr{word.free(cs, zs, v, u, bs, ds, start, size, j, eq, Tk.fits.of(vs, v, bs, start, size, se), e, Tk.view.of(vs, v, bs, start, size, se), Tk.seen(c, n, vs, v, bs, ws, u, ds, start, size, j, t), th, s)}

def control.words(m: Nat, +c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +cs: St.Stores(), +zs: Zo.Zones(), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +e: {u == St.After(cs, v) : Mm.Buffers}, +th: St.There(cs, v), +s: Stores.ok(cs, zs, start)) -> Sa.Words.but(m, zs, bs, ds, 0):
  match m:
    case 0n:
      Unit{}
    case 1n+(+i):
      (control.word(Tt.Writes(zs, 0, Gr.U(i)), c, n, vs, v, bs, ws, u, ds, start, size, cs, zs, Gr.U(i), {==}, t, e, th, s), control.words(i, c, n, vs, v, bs, ws, u, ds, start, size, cs, zs, t, e, th, s))

# The other buffers
# -----------------

def read.at(+v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, +j: U32, a: Sc.Buffer.same(v, bs, b)) -> {Me.Read(v, b, j) == Me.Read(bs, b, j) : Mu()}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Mu(), m => W.Read.at(m, j), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), a)

def other.word(q: Bool, +b: U32, +h0: No(U32.is_eq(b, 0)), +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +j: U32, +eq: {Tt.Writes(zs, b, j) == q : Bool}, +a: Sc.Buffer.same(v, bs, b), +c: Sc.Buffer.same(u, ds, b), +e: {u == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), +s: Stores.ok(cs, zs, start)) -> Pl.Same.but(zs, bs, ds, b, j):
  match q:
    case True{}:
      Inl{eq}
    case False{}:
      +n = {(%Equal.sym(Bool, U32.is_eq(b, 0), False{}, h0) : No(Tt.Writes(zs, b, Bool.pick(U32, _, U32.add(start, j), j))); eq) : No(Ok(zs, start, b, j))}
      Inr{Equal.trans(Mu(), Me.Read(bs, b, j), Me.Read(v, b, j), Me.Read(ds, b, j), Equal.sym(Mu(), Me.Read(v, b, j), Me.Read(bs, b, j), read.at(v, bs, b, j, a)),
        Equal.trans(Mu(), Me.Read(v, b, j), Me.Read(u, b, j), Me.Read(ds, b, j), word.view(cs, v, u, e, t, b, j, not.at(cs, zs, start, b, j, n, s)), read.at(u, ds, b, j, c)))}

def other.words(m: Nat, +b: U32, +h0: No(U32.is_eq(b, 0)), +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +a: Sc.Buffer.same(v, bs, b), +c: Sc.Buffer.same(u, ds, b), +e: {u == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), +s: Stores.ok(cs, zs, start)) -> Sa.Words.but(m, zs, bs, ds, b):
  match m:
    case 0n:
      Unit{}
    case 1n+(+p):
      (other.word(Tt.Writes(zs, b, Gr.U(p)), b, h0, v, u, bs, ds, cs, zs, start, Gr.U(p), {==}, a, c, e, t, s), other.words(p, b, h0, v, u, bs, ds, cs, zs, start, a, c, e, t, s))

def other.like(q: Bool, +b: U32, +h0: No(U32.is_eq(b, 0)), +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +cs: St.Stores(), +zs: Zo.Zones(), +start: U32, +on: {Sa.Zones.on(zs, b) == q : Bool}, +a: Sc.Buffer.same(v, bs, b), +c: Sc.Buffer.same(u, ds, b), +e: {u == St.After(cs, v) : Mm.Buffers}, +t: St.There(cs, v), +s: Stores.ok(cs, zs, start), z: {W.Size(bs, b) == W.Size(ds, b) : Mu()}) -> Sa.Like.at(zs, bs, ds, b):
  match q:
    case True{}:
      Inr{(on, (z, other.words(Sa.Long(bs, b), b, h0, v, u, bs, ds, cs, zs, start, a, c, e, t, s)))}
    case False{}:
      Inl{Tk.same.back(v, bs, u, ds, b, a, c, (%Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Sc.Buffer.same(_, v, b); Tk.after.same(cs, v, b, far(cs, zs, start, b, on, s), t)))}

# Together
# --------

def like.of(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +cs: St.Stores(), +e: {u == St.After(cs, v) : Mm.Buffers}, +th: St.There(cs, v), +s: Stores.ok(cs, zs, start), a: Sc.Shared.same(v, bs), b: Sc.Shared.same(u, ds)) -> Sa.Like(zs, bs, ds):
  (+a1, (+a2, +a3)) = a
  (+b1, (+b2, +b3)) = b
  +r = Tk.does.of(c, n, vs, v, bs, ws, u, ds, start, size, t)
  (Inr{(o, (Tk.size.turn(c, n, vs, bs, ws, ds, 0, r), control.words(Sa.Long(bs, 0), c, n, vs, v, bs, ws, u, ds, start, size, cs, zs, t, e, th, s)))},
    (other.like(Sa.Zones.on(zs, 1), 1, {==}, v, u, bs, ds, cs, zs, start, {==}, a1, b1, e, th, s, Tk.size.turn(c, n, vs, bs, ws, ds, 1, r)),
      (other.like(Sa.Zones.on(zs, 2), 2, {==}, v, u, bs, ds, cs, zs, start, {==}, a2, b2, e, th, s, Tk.size.turn(c, n, vs, bs, ws, ds, 2, r)),
        other.like(Sa.Zones.on(zs, 3), 3, {==}, v, u, bs, ds, cs, zs, start, {==}, a3, b3, e, th, s, Tk.size.turn(c, n, vs, bs, ws, ds, 3, r)))))

# LEMMA. ts: the places that the turn touches on the view of its lane
def like(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +ts: T.Touches(), +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +ok: Touches.ok(ts, zs, start), w: Wrote(v, ts, u)) -> Sa.Like(zs, bs, ds):
  (+cs, (+e, (+th, +m))) = w
  like.of(c, n, vs, v, bs, ws, u, ds, start, size, zs, o, t, cs, e, th, stores.ok(cs, ts, zs, start, ok, m), Tk.shared.at(v, bs, start, size, Tk.view.of(vs, v, bs, start, size, Tk.sees.of(c, n, vs, v, bs, ws, u, ds, start, size, t))),
    Tk.shared.at(u, ds, start, size, Tk.seen.view(u, bs, ds, start, size, 0, Tk.seen(c, n, vs, v, bs, ws, u, ds, start, size, 0, t))))

# LEMMA. x: what the lane saves before the turn, y: what it saves after it
def keeps(+c: Sh.Code, +n: U32, +vs: Js(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws: Js(), +u: Mm.Buffers, +ds: Mm.Buffers, +start: U32, +size: Nat, +zs: Zo.Zones(), +ts: T.Touches(), +x: Mm.Buffers, +y: Mm.Buffers, +o: Yes(Sa.Zones.on(zs, 0)), +t: Turn(c, n, vs, v, bs, ws, u, ds, start, size), +ok: Touches.ok(ts, zs, start), w: Wrote(v, ts, u),
  a: Sa.From(zs, bs, x), b: Sa.From(zs, ds, y)) -> Sa.Keeps(zs, x, y):
  (bs, (ds, (like(c, n, vs, v, bs, ws, u, ds, start, size, zs, ts, o, t, ok, w), (a, b))))

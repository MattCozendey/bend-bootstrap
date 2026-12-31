# The state before the lane saved what it keeps
# =============================================
#
# Decides of ./lanes_lane.bend has the state in the buffers after Kept.code, and the lane decides in those before it. Kept.code writes six links of the lane. So each other word is the same in both, and here a word of the buffers after it
# is one of those before it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_enter_join.bend as Ej
import ./lanes_first.bend as Fi
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as La
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_takes_on.bend as To

def Xs() -> Data:
  List<&2, U32>

def V(+vs: Xs(), +i: U32) -> U32:
  T.D(vs, i)

# What it writes
# --------------

def At(+two: Nat, +i: U32) -> U32:
  J.Link.word(two, i)

def One(+two: Nat, +vs: Xs()) -> St.Stores():
  [St.Store{0, At(two, 45), V(vs, G.Ripe())}]

def Two(+two: Nat, +vs: Xs()) -> St.Stores():
  Con{St.Store{0, At(two, 20), V(vs, G.Ent())}, One(two, vs)}

def Three(+two: Nat, +vs: Xs()) -> St.Stores():
  Con{St.Store{0, At(two, 21), V(vs, G.Join())}, Two(two, vs)}

def Four(+two: Nat, +vs: Xs()) -> St.Stores():
  Con{St.Store{0, At(two, 22), V(vs, G.Spec())}, Three(two, vs)}

def Five(+two: Nat, +vs: Xs()) -> St.Stores():
  Con{St.Store{0, At(two, 44), V(vs, G.Fc())}, Four(two, vs)}

def Six(+two: Nat, +vs: Xs()) -> St.Stores():
  Con{St.Store{0, At(two, G.At.ready()), V(vs, G.Ready())}, Five(two, vs)}

def In(+two: Nat, +v: Mm.Buffers, +i: U32) -> Data:
  W.In(v, 0, At(two, i))

def Room(+two: Nat, +v: Mm.Buffers) -> Data:
  Gc.And(In(two, v, 45), Gc.And(In(two, v, 20), Gc.And(In(two, v, 21), Gc.And(In(two, v, 22), Gc.And(In(two, v, 44), In(two, v, G.At.ready()))))))

def there(+two: Nat, +vs: Xs(), +v: Mm.Buffers, h: Room(two, v)) -> St.There(Six(two, vs), v):
  (a, (b, (c, (d, (e, f))))) = h
  (f, (e, (d, (c, (b, (a, Unit{}))))))

# The run
# -------

def H5() -> Sh.Code:
  G.Hold(G.K(G.At.ready()), G.V(G.Ready()), Ma.End())

def H4() -> Sh.Code:
  G.Hold(G.K(44), G.V(G.Fc()), H5())

def H3() -> Sh.Code:
  G.Hold(G.K(22), G.V(G.Spec()), H4())

def H2() -> Sh.Code:
  G.Hold(G.K(21), G.V(G.Join()), H3())

def H1() -> Sh.Code:
  G.Hold(G.K(20), G.V(G.Ent()), H2())

def spot(+vs: Xs(), +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: U32, hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> T.Ev(Ma.Add(G.V(G.Rel()), G.K(i)), Nil{}, vs, cs, v, At(two, i)):
  T.ev.op(Sh.Bin.add{}, G.V(G.Rel()), G.K(i), Nil{}, vs, cs, v, Gr.U(Sl.Slice.links(two)), i, At(two, i), hr, {==}, {==})

def runs(+vs: Xs(), +v: Mm.Buffers, +two: Nat, +ro: Le.Room(vs), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), h: Room(two, v)) -> J.Runs(La.Kept.code(), vs, v, vs, St.After(Six(two, vs), v)):
  (+a, (+b, (+c, (+d, (+f, +g))))) = h
  +e = {Some{Me.St{vs, St.After(Six(two, vs), v)}} : R.End()}
  +t1 = {(a, Unit{}) : St.There(One(two, vs), v)}
  +t2 = {(b, t1) : St.There(Two(two, vs), v)}
  +t3 = {(c, t2) : St.There(Three(two, vs), v)}
  +t4 = {(d, t3) : St.There(Four(two, vs), v)}
  +t5 = {(f, t4) : St.There(Five(two, vs), v)}
  T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(45)), G.V(G.Ripe()), H1(), Nil{}, vs, Nil{}, v, At(two, 45), V(vs, G.Ripe()), e, ro, {==}, Unit{}, spot(vs, Nil{}, v, two, 45, hr), T.held(vs, G.Ripe(), ro, {==}), a,
    T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(20)), G.V(G.Ent()), H2(), Nil{}, vs, One(two, vs), v, At(two, 20), V(vs, G.Ent()), e, ro, {==}, t1, spot(vs, One(two, vs), v, two, 20, hr), T.held(vs, G.Ent(), ro, {==}), b,
    T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(21)), G.V(G.Join()), H3(), Nil{}, vs, Two(two, vs), v, At(two, 21), V(vs, G.Join()), e, ro, {==}, t2, spot(vs, Two(two, vs), v, two, 21, hr), T.held(vs, G.Join(), ro, {==}), c,
    T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(22)), G.V(G.Spec()), H4(), Nil{}, vs, Three(two, vs), v, At(two, 22), V(vs, G.Spec()), e, ro, {==}, t3, spot(vs, Three(two, vs), v, two, 22, hr), T.held(vs, G.Spec(), ro, {==}), d,
    T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(44)), G.V(G.Fc()), H5(), Nil{}, vs, Four(two, vs), v, At(two, 44), V(vs, G.Fc()), e, ro, {==}, t4, spot(vs, Four(two, vs), v, two, 44, hr), T.held(vs, G.Fc(), ro, {==}), f,
    T.go.put(0, Ma.Add(G.V(G.Rel()), G.K(G.At.ready())), G.V(G.Ready()), Ma.End(), Nil{}, vs, Five(two, vs), v, At(two, G.At.ready()), V(vs, G.Ready()), e, ro, {==}, t5, spot(vs, Five(two, vs), v, two, G.At.ready(), hr), T.held(vs, G.Ready(), ro, {==}), g, {==}))))))

# the six links are there
def in.some(+v: Mm.Buffers, +j: U32, h: Sigma<&2, &2, U32, x => {Me.Read(v, 0, j) == Some{x} : Maybe<&2, U32>}>) -> W.In(v, 0, j):
  T.in.some(v, 0, j, h)

def in.link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, +q: U32, +hi: Li.Le(1n+i, 128n), +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e: {Gr.U(i) == q : U32}) -> In(two, v, q):
  %e : In(two, v, _)
  in.some(v, At(two, Gr.U(i)), Ln.there(bs, two, l, v, i, hi, sm, vw))

def room(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v)) -> Room(two, v):
  (in.link(bs, two, l, v, 45n, 45, {==}, sm, vw, {==}), (in.link(bs, two, l, v, 20n, 20, {==}, sm, vw, {==}), (in.link(bs, two, l, v, 21n, 21, {==}, sm, vw, {==}), (in.link(bs, two, l, v, 22n, 22, {==}, sm, vw, {==}), (in.link(bs, two, l, v, 44n, 44, {==}, sm, vw, {==}), in.link(bs, two, l, v, 103n, G.At.ready(), {==}, sm, vw, {==}))))))

# WHAT IS KNOWN. The lane l has the variables vs and sees v in the buffers bs; after Kept.code the buffers are cs, and it has the variables ws
def Saves(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, l, two, v)), Gc.And(Gc.And(Le.Room(vs), Gc.And(S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), Sc.Based(vs, Ln.Start(l, two)))), {T1.Code(La.Kept.code(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}))

def ran(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, h: Saves(l, two, n, vs, bs, v, ws, cs)) -> To.Ran(Some{Me.St{ws, cs}}, l, two, bs, vs, St.After(Six(two, vs), v)):
  ((+sm, +vw), ((+ro, (+hr, +ba)), +e)) = h
  %e : To.Ran(_, l, two, bs, vs, St.After(Six(two, vs), v))
  To.ran(La.Kept.code(), l, n, two, vs, v, bs, vs, St.After(Six(two, vs), v), sm, {==}, ba, vw, runs(vs, v, two, ro, hr, room(bs, two, l, v, sm, vw)))

# Words of others
# ---------------

# U(b) is U(k) after U(a), with k < n
def near(+a: Nat, +n: Nat, +b: Nat, +fb: {Nu.fits(Nm.n32(), b) == True{} : Bool}, +fs: {Nu.fits(Nm.n32(), Nat.add(n, a)) == True{} : Bool}, +lt: {U32.is_lt(U32.sub(Gr.U(b), Gr.U(a)), Gr.U(n)) == True{} : Bool}) -> K.P2({Nat.add(U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), a) == b : Nat}, Gc.Le(1n+U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), n)):
  +x = U32.sub(Gr.U(b), Gr.U(a))
  +k = U32.to_nat(x)
  +fn = {Nu.fits.le(Nm.n32(), n, Nat.add(n, a), K.le.add(n, a), fs) : {Nu.fits(Nm.n32(), n) == True{} : Bool}}
  +en = {Nu.fits.eq(Nm.n32(), n, fn) : {U32.to_nat(Gr.U(n)) == n : Nat}}
  +l1 = {(%en : {Nat.is_lt(k, _) == True{} : Bool}; %Na.lt.to(x, Gr.U(n)) : {_ == True{} : Bool}; lt) : {Nat.is_lt(k, n) == True{} : Bool}}
  +le = {K.lt.le(k, n, l1) : Gc.Le(1n+k, n)}
  +sum = {K.le.trans(Nat.add(k, a), 1n+Nat.add(k, a), Nat.add(n, a), K.le.right(1n, Nat.add(k, a)), Li.le([k, a, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (le, Unit{}), {==})) : Gc.Le(Nat.add(k, a), Nat.add(n, a))}
  +f2 = {Nu.fits.le(Nm.n32(), Nat.add(k, a), Nat.add(n, a), sum, fs) : {Nu.fits(Nm.n32(), Nat.add(k, a)) == True{} : Bool}}
  +ux = {Equal.trans(U32, Gr.U(k), U32.from_nat(k), x, Equal.sym(U32, U32.from_nat(k), Gr.U(k), Nu.u32.from(k)), Na.from.to(x)) : {Gr.U(k) == x : U32}}
  +e = {Equal.trans(U32, Gr.U(Nat.add(k, a)), U32.add(Gr.U(k), Gr.U(a)), Gr.U(b), Gr.nat(k, a), (%Equal.sym(U32, Gr.U(k), x, ux) : {U32.add(_, Gr.U(a)) == Gr.U(b) : U32}; Gr.back(Gr.U(b), Gr.U(a)))) : {Gr.U(Nat.add(k, a)) == Gr.U(b) : U32}}
  (Equal.trans(Nat, Nat.add(k, a), U32.to_nat(Gr.U(Nat.add(k, a))), b, Equal.sym(Nat, U32.to_nat(Gr.U(Nat.add(k, a))), Nat.add(k, a), Nu.fits.eq(Nm.n32(), Nat.add(k, a), f2)), Equal.trans(Nat, U32.to_nat(Gr.U(Nat.add(k, a))), U32.to_nat(Gr.U(b)), b, Equal.cong(U32, Nat, z => U32.to_nat(z), Gr.U(Nat.add(k, a)), Gr.U(b), e), Nu.fits.eq(Nm.n32(), b, fb))), le)

# the place b is not one of the n words from a on
def Off(+a: Nat, +n: Nat, +b: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+b, a), Gc.Le(Nat.add(n, a), b))

def off.never(+a: Nat, +n: Nat, +b: Nat, +k: Nat, +e: {Nat.add(k, a) == b : Nat}, +le: Gc.Le(1n+k, n), o: Off(a, n, b)) -> Empty:
  match o:
    case Inl{x}:
      As.never(a, K.le.trans(1n+a, 1n+Nat.add(k, a), a, K.le.right(k, a), (%Equal.sym(Nat, Nat.add(k, a), b, e) : Gc.Le(1n+_, a); x)))
    case Inr{x}:
      As.never(b, K.le.trans(1n+b, Nat.add(n, a), b, (%e : Gc.Le(1n+_, Nat.add(n, a)); Li.le([k, a, n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (le, Unit{}), {==})), x))

def outside.if(q: Bool, +a: Nat, +n: Nat, +b: Nat, +e: {Sc.Slice.has(Gr.U(a), n, Gr.U(b)) == q : Bool}, +fb: {Nu.fits(Nm.n32(), b) == True{} : Bool}, +fs: {Nu.fits(Nm.n32(), Nat.add(n, a)) == True{} : Bool}, +o: Off(a, n, b)) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +z = {near(a, n, b, fb, fs, e) : K.P2({Nat.add(U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), a) == b : Nat}, Gc.Le(1n+U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), n))}
      Empty.absurd({True{} == False{} : Bool}, off.never(a, n, b, U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), K.p2.fst({Nat.add(U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), a) == b : Nat}, Gc.Le(1n+U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), n), z), K.p2.snd({Nat.add(U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), a) == b : Nat}, Gc.Le(1n+U32.to_nat(U32.sub(Gr.U(b), Gr.U(a))), n), z), o))

# LEMMA: a place that is before or behind a slice is not in it
def outside(+a: Nat, +n: Nat, +b: Nat, +fb: {Nu.fits(Nm.n32(), b) == True{} : Bool}, +fs: {Nu.fits(Nm.n32(), Nat.add(n, a)) == True{} : Bool}, +o: Off(a, n, b)) -> {Sc.Slice.has(Gr.U(a), n, Gr.U(b)) == False{} : Bool}:
  outside.if(Sc.Slice.has(Gr.U(a), n, Gr.U(b)), a, n, b, {==}, fb, fs, o)

# A word that was not written
# ---------------------------

# the end of the run, for the buffers cs
def End(+l: Nat, +two: Nat, +bs: Mm.Buffers, +vs: Xs(), +v: Mm.Buffers, +cs: Mm.Buffers, +q: U32) -> Data:
  Gc.And(S.View.of(cs, l, two, St.After(Six(two, vs), v)), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, q))

def end.bs(m: Maybe<&2, Me.St>, +d: Mm.Buffers) -> Mm.Buffers:
  match m:
    case None{}:
      d
    case Some{Me.St{_, bs}}:
      bs

def end.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +vs: Xs(), +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +q: U32, h: To.Ran(Some{Me.St{ws, cs}}, l, two, bs, vs, St.After(Six(two, vs), v))) -> End(l, two, bs, vs, v, cs, q):
  (+ds, (+e, (+vw, (_, k)))) = h
  +s = {Equal.cong(Maybe<&2, Me.St>, Mm.Buffers, m => end.bs(m, cs), Some{Me.St{ws, cs}}, Some{Me.St{vs, ds}}, e) : {cs == ds : Mm.Buffers}}
  %Equal.sym(Mm.Buffers, cs, ds, s) : End(l, two, bs, vs, v, _, q)
  (vw, k(q))

def end(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +q: U32, h: Saves(l, two, n, vs, bs, v, ws, cs)) -> End(l, two, bs, vs, v, cs, q):
  end.of(l, two, bs, vs, v, ws, cs, q, ran(l, two, n, vs, bs, v, ws, cs, h))

def view.of(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, h: Saves(l, two, n, vs, bs, v, ws, cs)) -> K.P2(Sw.Small(two), S.View.of(bs, l, two, v)):
  (a, _) = h
  a

def kept.word(+start: U32, +size: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +q: U32, +x: U32, +no: {Sc.Slice.has(start, size, q) == False{} : Bool}, k: Sc.Kept(start, size, bs, cs, q), h: {Me.Read(cs, 0, q) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, q) == Some{x} : Maybe<&2, U32>}:
  +g = {(%no : Sc.Kept.if(_, bs, cs, q); k) : {Me.Read(cs, 0, q) == Me.Read(bs, 0, q) : Maybe<&2, U32>}}
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, q), Me.Read(cs, 0, q), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, q), Me.Read(bs, 0, q), g), h)

# LEMMA: a word q that is not in the slice of the lane
def far(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +q: U32, +x: U32, +h: Saves(l, two, n, vs, bs, v, ws, cs), +no: {Sc.Slice.has(Ln.Start(l, two), Sl.Slice.size(two), q) == False{} : Bool}, g: {Me.Read(cs, 0, q) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, q) == Some{x} : Maybe<&2, U32>}:
  kept.word(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, q, x, no, K.p2.snd(S.View.of(cs, l, two, St.After(Six(two, vs), v)), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, q), end(l, two, n, vs, bs, v, ws, cs, q, h)), g)

# LEMMA: the word p of the slice of the lane, when it is none of the six. u: what the lane sees after it
def own(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +x: U32, +h: Saves(l, two, n, vs, bs, v, ws, cs), +vu: S.View.of(cs, l, two, u), +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +no: {St.Not(Six(two, vs), 0, Gr.U(p)) == True{} : Bool}, g: {Me.Read(u, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(v, 0, Gr.U(p)) == Some{x} : Maybe<&2, U32>}:
  +z = {view.of(l, two, n, vs, bs, v, ws, cs, h) : K.P2(Sw.Small(two), S.View.of(bs, l, two, v))}
  +sm = K.p2.fst(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +vw = K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +size = Sl.Slice.size(two)
  +s = Ln.Start(l, two)
  +w = {St.After(Six(two, vs), v) : Mm.Buffers}
  +vq = {K.p2.fst(S.View.of(cs, l, two, w), Sc.Kept(s, size, bs, cs, 0), end(l, two, n, vs, bs, v, ws, cs, 0, h)) : S.View.of(cs, l, two, w)}
  +j = Gr.U(p)
  +a = {Sc.words.at(size, u, cs, s, p, lt, K.p2.fst(Sc.Words.same(size, u, cs, s), K.P2({W.Size(u, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Sc.Shared.same(u, cs)), vu)) : {Me.Read(u, 0, j) == Me.Read(cs, 0, U32.add(s, j)) : Maybe<&2, U32>}}
  +b = {Sc.words.at(size, w, cs, s, p, lt, K.p2.fst(Sc.Words.same(size, w, cs, s), K.P2({W.Size(w, 0) == Some{Gr.U(size)} : Maybe<&2, U32>}, Sc.Shared.same(w, cs)), vq)) : {Me.Read(w, 0, j) == Me.Read(cs, 0, U32.add(s, j)) : Maybe<&2, U32>}}
  +c = {St.kept(Six(two, vs), v, 0, j, there(two, vs, v, room(bs, two, l, v, sm, vw)), no) : {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Maybe<&2, U32>}}
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, j), Me.Read(w, 0, j), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(v, 0, j), c),
    Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, j), Me.Read(cs, 0, U32.add(s, j)), Some{x}, b, Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, U32.add(s, j)), Me.Read(u, 0, j), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(u, 0, j), Me.Read(cs, 0, U32.add(s, j)), a), g)))

# The other buffers
# -----------------

def Low(cs: St.Stores(), +b: U32) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{c, _, _}, rest}:
      Gc.And({U32.is_eq(b, c) == False{} : Bool}, Low(rest, b))

def do.same(+v: Mm.Buffers, +c: U32, +i: U32, +x: U32, +b: U32, +ne: {U32.is_eq(b, c) == False{} : Bool}, h: W.In(v, c, i)) -> Sc.Buffer.same(St.Do(v, c, i, x), v, b):
  Sc.buffer.keep(v, c, i, x, St.Do(v, c, i, x), b, ne, St.do.is(v, c, i, x, h))

def after.same(cs: St.Stores(), +v: Mm.Buffers, +b: U32, t: St.There(cs, v), h: Low(cs, b)) -> Sc.Buffer.same(St.After(cs, v), v, b):
  match cs t h:
    case Nil{} _ _:
      {==}
    case Con{St.Store{+c, +i, +x}, +rest} Tuple{+p, +more} Tuple{+ne, +low}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(St.Do(St.After(rest, v), c, i, x), b), Mm.Buffers.at(St.After(rest, v), b), Mm.Buffers.at(v, b), do.same(St.After(rest, v), c, i, x, b, ne, St.after.in(rest, v, c, i, more, p)), after.same(rest, v, b, more, low))

def one(+cs: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +bs: Mm.Buffers, +b: U32, x: Sc.Buffer.same(w, cs, b), y: Sc.Buffer.same(w, v, b), z: Sc.Buffer.same(v, bs, b)) -> Sc.Buffer.same(cs, bs, b):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(cs, b), Mm.Buffers.at(w, b), Mm.Buffers.at(bs, b), Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, b), Mm.Buffers.at(cs, b), x), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), Mm.Buffers.at(bs, b), y, z))

def shared.of(+l: Nat, +two: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +cs: Mm.Buffers, +h1: Sc.Buffer.same(w, v, 1), +h2: Sc.Buffer.same(w, v, 2), +h3: Sc.Buffer.same(w, v, 3), a: S.View.of(bs, l, two, v), b: S.View.of(cs, l, two, w)) -> Sc.Shared.same(cs, bs):
  (_, (_, (+a1, (+a2, +a3)))) = a
  (_, (_, (+b1, (+b2, +b3)))) = b
  (one(cs, w, v, bs, 1, b1, h1, a1), (one(cs, w, v, bs, 2, b2, h2, a2), one(cs, w, v, bs, 3, b3, h3, a3)))

# LEMMA: they are the same
def shared(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +h: Saves(l, two, n, vs, bs, v, ws, cs)) -> Sc.Shared.same(cs, bs):
  +z = {view.of(l, two, n, vs, bs, v, ws, cs, h) : K.P2(Sw.Small(two), S.View.of(bs, l, two, v))}
  +sm = K.p2.fst(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +vw = K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), z)
  +t = {there(two, vs, v, room(bs, two, l, v, sm, vw)) : St.There(Six(two, vs), v)}
  +no = {({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))) : Low(Six(two, vs), 1)}
  shared.of(l, two, bs, v, St.After(Six(two, vs), v), cs, after.same(Six(two, vs), v, 1, t, no), after.same(Six(two, vs), v, 2, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), after.same(Six(two, vs), v, 3, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), vw,
    K.p2.fst(S.View.of(cs, l, two, St.After(Six(two, vs), v)), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, 0), end(l, two, n, vs, bs, v, ws, cs, 0, h)))

# The slices of all lanes
# -----------------------

def in.view(+v: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, +two: Nat, +p: Nat, +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, vw: S.View.of(bs, l, two, v)) -> {Me.Read(v, 0, Gr.U(p)) == Me.Read(bs, 0, U32.add(Ln.Start(l, two), Gr.U(p))) : Maybe<&2, U32>}:
  Sc.words.at(Sl.Slice.size(two), v, bs, Ln.Start(l, two), p, lt, K.p2.fst(Sc.Words.same(Sl.Slice.size(two), v, bs, Ln.Start(l, two)), K.P2({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Sc.Shared.same(v, bs)), vw))

# the word p of the slice of the lane itself
def mine(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +p: Nat, +x: U32, +h: Saves(l, two, n, vs, bs, v, ws, cs), +lt: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +no: {St.Not(Six(two, vs), 0, Gr.U(p)) == True{} : Bool}, g: {Me.Read(cs, 0, U32.add(Ln.Start(l, two), Gr.U(p))) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(bs, 0, U32.add(Ln.Start(l, two), Gr.U(p))) == Some{x} : Maybe<&2, U32>}:
  +w = {St.After(Six(two, vs), v) : Mm.Buffers}
  +j = U32.add(Ln.Start(l, two), Gr.U(p))
  +vq = {K.p2.fst(S.View.of(cs, l, two, w), Sc.Kept(Ln.Start(l, two), Sl.Slice.size(two), bs, cs, 0), end(l, two, n, vs, bs, v, ws, cs, 0, h)) : S.View.of(cs, l, two, w)}
  +vw = {K.p2.snd(Sw.Small(two), S.View.of(bs, l, two, v), view.of(l, two, n, vs, bs, v, ws, cs, h)) : S.View.of(bs, l, two, v)}
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, j), Me.Read(v, 0, Gr.U(p)), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(v, 0, Gr.U(p)), Me.Read(bs, 0, j), in.view(v, bs, l, two, p, lt, vw)),
    own(l, two, n, vs, bs, v, ws, cs, w, p, x, h, vq, lt, no, Equal.trans(Maybe<&2, U32>, Me.Read(w, 0, Gr.U(p)), Me.Read(cs, 0, j), Some{x}, in.view(w, cs, l, two, p, lt, vq), g)))

# all slices together are small
def Fits(+two: Nat) -> Data:
  {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}

def nat.other(q: Bool, +a: Nat, +b: Nat, +e: {Nat.is_eq(a, b) == q : Bool}, +no: {Nat.is_eq(b, a) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Nat.is_eq(b, a), False{}, Equal.sym(Bool, Nat.is_eq(b, a), True{}, (%K.eq.nat(a, b, e) : {Nat.is_eq(_, a) == True{} : Bool}; K.eq.refl(a))), no)

def over(+l: Nat, +j: Nat, +le: Gc.Le(l, j), +ne: {Nat.is_eq(j, l) == False{} : Bool}) -> {Nat.is_lt(l, j) == True{} : Bool}:
  K.lt.before(l, j, K.le.lt(l, 1n+j, le), nat.other(Nat.is_eq(l, j), l, j, {==}, ne))

def off.lanes(q: Bool, +l: Nat, +j: Nat, +p: Nat, +size: Nat, +e: {Nat.is_lt(j, l) == q : Bool}, +ne: {Nat.is_eq(j, l) == False{} : Bool}, +hp: Gc.Le(1n+p, size)) -> Off(Nat.mul(l, size), size, Nat.add(Nat.mul(j, size), p)):
  match q:
    case True{}:
      Inl{K.le.trans(1n+Nat.add(Nat.mul(j, size), p), Nat.mul(1n+j, size), Nat.mul(l, size), Li.le([Nat.mul(j, size), p, size], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, (hp, Unit{}), {==}), Fi.le.times(1n+j, l, size, K.lt.le(j, l, e)))}
    case False{}:
      Inr{K.le.trans(Nat.mul(1n+l, size), Nat.mul(j, size), Nat.add(Nat.mul(j, size), p), Fi.le.times(1n+l, j, size, K.lt.le(l, j, over(l, j, K.lt.not(j, l, e), ne))), K.le.add(Nat.mul(j, size), p))}

def top(+j: Nat, +p: Nat, +two: Nat, +f: Fits(two), +hj: Gc.Le(1n+j, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> {Nu.fits(Nm.n32(), Nat.add(Nat.mul(j, Sl.Slice.size(two)), p)) == True{} : Bool}:
  +b = Nat.add(Nat.mul(j, Sl.Slice.size(two)), p)
  +all = Nat.mul(64n, Sl.Slice.size(two))
  Nu.fits.more(Nm.n30(), 2n, b, Nu.fits.le(Nm.n30(), b, all, K.le.trans(b, 1n+b, all, K.le.right(1n, b), Fi.inside(j, p, Sl.Slice.size(two), hj, hp)), f))

def whole.fits(+l: Nat, +two: Nat, +f: Fits(two), +hl: Gc.Le(1n+l, 64n)) -> {Nu.fits(Nm.n32(), Nat.add(Sl.Slice.size(two), Nat.mul(l, Sl.Slice.size(two)))) == True{} : Bool}:
  +all = Nat.mul(64n, Sl.Slice.size(two))
  Nu.fits.more(Nm.n30(), 2n, Nat.mul(1n+l, Sl.Slice.size(two)), Nu.fits.le(Nm.n30(), Nat.mul(1n+l, Sl.Slice.size(two)), all, Fi.le.times(1n+l, 64n, Sl.Slice.size(two), hl), f))

def place(+l: Nat, +two: Nat, +p: Nat) -> {Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), p)) == U32.add(Ln.Start(l, two), Gr.U(p)) : U32}:
  Gr.nat(Nat.mul(l, Sl.Slice.size(two)), p)

def word.if(q: Bool, +l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +j: Nat, +p: Nat, +x: U32, +e: {Nat.is_eq(j, l) == q : Bool}, +h: Saves(l, two, n, vs, bs, v, ws, cs), +f: Fits(two), +hl: Gc.Le(1n+l, 64n), +hj: Gc.Le(1n+j, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +no: {St.Not(Six(two, vs), 0, Gr.U(p)) == True{} : Bool},
  g: {Me.Read(cs, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}:
  match q:
    case True{}:
      +jl = {K.eq.nat(j, l, e) : {j == l : Nat}}
      %Equal.sym(Nat, j, l, jl) : {Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(_, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}
      %Equal.sym(U32, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), p)), U32.add(Ln.Start(l, two), Gr.U(p)), place(l, two, p)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
      mine(l, two, n, vs, bs, v, ws, cs, p, x, h, K.le.lt(p, Sl.Slice.size(two), hp), no, (%place(l, two, p) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; %jl : {Me.Read(cs, 0, Gr.U(Nat.add(Nat.mul(_, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}; g))
    case False{}:
      far(l, two, n, vs, bs, v, ws, cs, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), p)), x, h, outside(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two), Nat.add(Nat.mul(j, Sl.Slice.size(two)), p), top(j, p, two, f, hj, hp), whole.fits(l, two, f, hl), off.lanes(Nat.is_lt(j, l), l, j, p, Sl.Slice.size(two), {==}, e, hp)), g)

# LEMMA: the word p of the slice of any lane j, when it is none of the six links
def word(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +j: Nat, +p: Nat, +x: U32, +h: Saves(l, two, n, vs, bs, v, ws, cs), +f: Fits(two), +hl: Gc.Le(1n+l, 64n), +hj: Gc.Le(1n+j, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +no: {St.Not(Six(two, vs), 0, Gr.U(p)) == True{} : Bool},
  g: {Me.Read(cs, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, Gr.U(Nat.add(Nat.mul(j, Sl.Slice.size(two)), p))) == Some{x} : Maybe<&2, U32>}:
  word.if(Nat.is_eq(j, l), l, two, n, vs, bs, v, ws, cs, j, p, x, {==}, h, f, hl, hj, hp, no, g)

# the link i is none of the six
def Free(+i: U32) -> Data:
  K.P2({U32.is_eq(G.At.ready(), i) == False{} : Bool}, K.P2({U32.is_eq(44, i) == False{} : Bool}, K.P2({U32.is_eq(22, i) == False{} : Bool}, K.P2({U32.is_eq(21, i) == False{} : Bool}, K.P2({U32.is_eq(20, i) == False{} : Bool}, {U32.is_eq(45, i) == False{} : Bool})))))

def ne(+two: Nat, +k: U32, +i: U32, +no: {U32.is_eq(k, i) == False{} : Bool}) -> {U32.is_eq(At(two, k), At(two, i)) == False{} : Bool}:
  Ej.ne.if(U32.is_eq(At(two, k), At(two, i)), Gr.U(Sl.Slice.links(two)), k, i, {==}, no)

def not.one(+a: U32, +i: U32, +m: Bool, +e: {U32.is_eq(a, i) == False{} : Bool}, h: {m == True{} : Bool}) -> {Bool.and(Bool.not(Bool.and(U32.is_eq(0, 0), U32.is_eq(a, i))), m) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, i), False{}, e) : {Bool.and(Bool.not(Bool.and(True{}, _)), m) == True{} : Bool}
  h

def free.not(+two: Nat, +vs: Xs(), +i: U32, h: Free(i)) -> {St.Not(Six(two, vs), 0, At(two, i)) == True{} : Bool}:
  (+a, (+b, (+c, (+d, (+e, +f))))) = h
  +j = At(two, i)
  +n1 = {not.one(At(two, 45), j, True{}, ne(two, 45, i, f), {==}) : {St.Not(One(two, vs), 0, j) == True{} : Bool}}
  +n2 = {not.one(At(two, 20), j, St.Not(One(two, vs), 0, j), ne(two, 20, i, e), n1) : {St.Not(Two(two, vs), 0, j) == True{} : Bool}}
  +n3 = {not.one(At(two, 21), j, St.Not(Two(two, vs), 0, j), ne(two, 21, i, d), n2) : {St.Not(Three(two, vs), 0, j) == True{} : Bool}}
  +n4 = {not.one(At(two, 22), j, St.Not(Three(two, vs), 0, j), ne(two, 22, i, c), n3) : {St.Not(Four(two, vs), 0, j) == True{} : Bool}}
  +n5 = {not.one(At(two, 44), j, St.Not(Four(two, vs), 0, j), ne(two, 44, i, b), n4) : {St.Not(Five(two, vs), 0, j) == True{} : Bool}}
  not.one(At(two, G.At.ready()), j, St.Not(Five(two, vs), 0, j), ne(two, G.At.ready(), i, a), n5)

# LEMMA: a link of any lane
def slot(+l: Nat, +two: Nat, +n: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +j: Nat, +i: Nat, +x: U32, +h: Saves(l, two, n, vs, bs, v, ws, cs), +f: Fits(two), +hl: Gc.Le(1n+l, 64n), +hj: Gc.Le(1n+j, 64n), +hi: Gc.Le(1n+i, 128n), +fr: Free(Gr.U(i)), g: Bt.Slot.is(cs, two, j, i, x)) -> Bt.Slot.is(bs, two, j, i, x):
  word(l, two, n, vs, bs, v, ws, cs, j, Nat.add(Sl.Slice.links(two), i), x, h, f, hl, hj, Fi.link.lt(i, two, hi), (%Equal.sym(U32, Gr.U(Nat.add(Sl.Slice.links(two), i)), At(two, Gr.U(i)), Gr.nat(Sl.Slice.links(two), i)) : {St.Not(Six(two, vs), 0, _) == True{} : Bool}; free.not(two, vs, Gr.U(i), fr)), g)

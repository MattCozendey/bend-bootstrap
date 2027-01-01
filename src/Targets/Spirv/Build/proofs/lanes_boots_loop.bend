# The turns of the first lane in a dispatch, before the first call of a turn
# ==========================================================================
#
# A Road of ./lanes_boots.bend says what one turn does, or a look for forks and the turn after it. Here is the loop of a dispatch, on all buffers: it stops where a shorter Road goes on, or the lane comes to the call, with passes of the loop left.
# Held says what these turns leave: the slices of the other lanes, the words of the first lane that the others read, and the variables that no turn sets. As lanes_solo_turns.bend for the first module.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/touched.bend as Tc
import ../../Machine/proofs/touched_there.bend as Tt
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/code_kept.bend as Ckd
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_solo_turns.bend as St
import ./lanes_idle_after.bend as Af
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_seen.bend as Sn
import ./lanes_boots_laps.bend as Lp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The variables
# -------------

# those that no turn sets: where the slice starts, how many turns a dispatch has, the bank that is read, and how many lanes there are
def Names() -> Vs():
  [G.Base(), G.Turns(), G.Bank(), G.Vars()]

# LEMMA: a run leaves as many variables as there were
def shape.run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +z: Vs(), +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +o: {Gt.Shape(vs) == z : Vs()}) -> {Gt.Shape(C.St.vs(s)) == z : Vs()}:
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : {Gt.Shape(C.St.vs(_)) == z : Vs()}
      o
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, +x => p => q => shape.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m, z, s, q, Equal.trans(Vs(), Gt.Shape(Me.With(U32, vs, v, 0, x)), Gt.Shape(vs), z, Gt.shape.with(vs, v, 0, x), o)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => q =>
        X.given(U32, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q, x => p2 => q2 =>
          X.given(Mm.Buffers, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2, cs => p3 => q3 => shape.run(d, n, k, i, vs, cs, z, s, q3, o))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran({Gt.Shape(C.St.vs(s)) == z : Vs()}, Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 => shape.run(d, n, k, i, us, cs, z, s, q2,
          Tc.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), {Gt.Shape(us) == z : Vs()}, Me.St{us, cs}, p2, g => shape.run(a, n, k, i, vs, m, z, Me.St{us, cs}, g, o), g => shape.run(b, n, k, i, vs, m, z, Me.St{us, cs}, g, o)))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, {Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran({Gt.Shape(C.St.vs(s)) == z : Vs()}, Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 => shape.run(d, n, k, i, us, cs, z, s, q2, shape.run(a, n, x, 0, vs, m, z, Me.St{us, cs}, p2, o))))
    case Sh.Code.case{+a, +d}:
      Tc.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), {Gt.Shape(C.St.vs(s)) == z : Vs()}, s, h, g => shape.run(a, n, k, i, vs, m, z, s, g, o), g => shape.run(d, n, k, U32.inc(i), vs, m, z, s, g, o))

def kept.then(fs: Vs(), +vs: Vs(), +us: Vs(), +ws: Vs(), a: Tc.Kept(fs, vs, us), b: Tc.Kept(fs, us, ws)) -> Tc.Kept(fs, vs, ws):
  match fs a b:
    case Nil{} _ _:
      Unit{}
    case Con{+v, +rest} Tuple{x, xs} Tuple{y, ys}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, v, 0), Me.At(U32, us, v, 0), Me.At(U32, ws, v, 0), x, y), kept.then(rest, vs, us, ws, xs, ys))

# The words behind the machine of the first lane
# ----------------------------------------------

# all but the mode, and the four of the collector in bulk
def Links(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  +o = Sl.Slice.links(two)
  Gc.And(Gc.And(S.Words.both(49n, u, 0, o, w, 0, o), S.Words.both(46n, u, 0, Nat.add(o, 50n), w, 0, Nat.add(o, 50n))), Gc.And(S.Words.both(23n, u, 0, Nat.add(o, 100n), w, 0, Nat.add(o, 100n)), S.Words.both(4n, u, 0, Nat.add(o, 124n), w, 0, Nat.add(o, 124n))))

# and the words 1 and 2 of control
def Words(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(B.Host.stay(u, w), Links(two, u, w))

def words.refl(+two: Nat, +u: Mm.Buffers) -> Words(two, u, u):
  +o = Sl.Slice.links(two)
  (Bh.both(2n, u, 0, 1n), ((Bh.both(49n, u, 0, o), Bh.both(46n, u, 0, Nat.add(o, 50n))), (Bh.both(23n, u, 0, Nat.add(o, 100n)), Bh.both(4n, u, 0, Nat.add(o, 124n)))))

def class.at(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +c: U32, h: Words(two, u, w), +l: S.Link.is(u, two, G.At.class(), c)) -> S.Link.is(w, two, G.At.class(), c):
  match h:
    case Tuple{_, Tuple{_, Tuple{+b, _}}}:
      +o = Sl.Slice.links(two)
      +e = {(%K.add.zero(Nat.add(o, 100n)) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : Maybe<&2, U32>}; Bh.both.at(23n, 0n, u, 0, Nat.add(o, 100n), w, {==}, b)) : {Me.Read(u, 0, Gr.U(Nat.add(o, 100n))) == Me.Read(w, 0, Gr.U(Nat.add(o, 100n))) : Maybe<&2, U32>}}
      %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(100n)), Gr.U(Nat.add(o, 100n)), Gr.add.nat(o, 100n)) : {Me.Read(w, 0, _) == Some{c} : Maybe<&2, U32>}
      %e : {_ == Some{c} : Maybe<&2, U32>}
      %Gr.add.nat(o, 100n) : {Me.Read(u, 0, _) == Some{c} : Maybe<&2, U32>}
      l

# the first lane has no checkpoint
def Ground(+two: Nat, +u: Mm.Buffers) -> Data:
  S.Link.is(u, two, G.At.ground(), 0)

# it waits for no answer, and has none
def Still(+two: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(u, two, G.At.asks(), 0), Ground(two, u))

def ground(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, h: Words(two, u, w), +l: Ground(two, u)) -> Ground(two, w):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, +b}}}:
      +o = Sl.Slice.links(two)
      +e = {(%K.add.zero(Nat.add(o, 124n)) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : Maybe<&2, U32>}; Bh.both.at(4n, 0n, u, 0, Nat.add(o, 124n), w, {==}, b)) : {Me.Read(u, 0, Gr.U(Nat.add(o, 124n))) == Me.Read(w, 0, Gr.U(Nat.add(o, 124n))) : Maybe<&2, U32>}}
      %Equal.sym(U32, U32.add(Gr.U(o), Gr.U(124n)), Gr.U(Nat.add(o, 124n)), Gr.add.nat(o, 124n)) : {Me.Read(w, 0, _) == Some{0} : Maybe<&2, U32>}
      %e : {_ == Some{0} : Maybe<&2, U32>}
      %Gr.add.nat(o, 124n) : {Me.Read(u, 0, _) == Some{0} : Maybe<&2, U32>}
      l

def words.then(+two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, a: Words(two, u, v), b: Words(two, v, w)) -> Words(two, u, w):
  (a0, ((a1, a2), (a3, a4))) = a
  (b0, ((b1, b2), (b3, b4))) = b
  +o = Sl.Slice.links(two)
  (Bh.both.trans(2n, u, v, w, 1n, a0, b0), ((Bh.both.trans(49n, u, v, w, o, a1, b1), Bh.both.trans(46n, u, v, w, Nat.add(o, 50n), a2, b2)), (Bh.both.trans(23n, u, v, w, Nat.add(o, 100n), a3, b3), Bh.both.trans(4n, u, v, w, Nat.add(o, 124n), a4, b4))))

# the first k words of more
def first(m: Nat, +k: Nat, +u: Mm.Buffers, +i: Nat, +w: Mm.Buffers, h: S.Words.both(Nat.add(m, k), u, 0, i, w, 0, i)) -> S.Words.both(k, u, 0, i, w, 0, i):
  match m:
    case 0n:
      h
    case 1n++p:
      (_, rest) = h
      first(p, k, u, i, w, rest)

# and those from the word j on
def tail(k: Nat, +n: Nat, +u: Mm.Buffers, +i: Nat, +j: Nat, +w: Mm.Buffers, +le: Gc.Le(Nat.add(j, k), n), +h: S.Words.both(n, u, 0, i, w, 0, i)) -> S.Words.both(k, u, 0, Nat.add(i, j), w, 0, Nat.add(i, j)):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +lt = {(%K.add.succ(j, p) : Gc.Le(_, n); le) : Gc.Le(1n+Nat.add(j, p), n)}
      ((%Equal.sym(Nat, Nat.add(Nat.add(i, j), p), Nat.add(i, Nat.add(j, p)), K.add.assoc(i, j, p)) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : Maybe<&2, U32>}; Bh.both.at(n, Nat.add(j, p), u, 0, i, w, K.le.lt(Nat.add(j, p), n, lt), h)),
        tail(p, n, u, i, j, w, K.le.trans(Nat.add(j, p), 1n+Nat.add(j, p), n, K.le.succ(Nat.add(j, p), Nat.add(j, p), K.le.refl(Nat.add(j, p))), lt), h))

def link(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +n: Nat, +x: U32, +l: Yes(Nat.is_lt(i, n)), +b: S.Words.both(n, u, 0, Sl.Slice.links(two), w, 0, Sl.Slice.links(two)), h: S.Link.is(u, two, Gr.U(i), x)) -> S.Link.is(w, two, Gr.U(i), x):
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Gr.add.nat(Sl.Slice.links(two), i)) : {Me.Read(w, 0, _) == Some{x} : Maybe<&2, U32>}
  %Bh.both.at(n, i, u, 0, Sl.Slice.links(two), w, l, b) : {_ == Some{x} : Maybe<&2, U32>}
  %Gr.add.nat(Sl.Slice.links(two), i) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
  h

# the mode of the first lane is m, in its variables and behind its machine. Behind the start of a dispatch the lane does not ask for itself
def Moded(+two: Nat, +m: U32, +u: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(u, two, G.At.mode(), m), B.Short.is(two, u, False{}))

def Mode(+two: Nat, +m: U32, +u: Mm.Buffers) -> Data:
  Gc.And(B.Calm.mode(m), Moded(two, m, u))

def short(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +e: {S.Link(u, two, G.At.short()) == S.Link(w, two, G.At.short()) : Maybe<&2, U32>}, h: B.Short.is(two, u, False{})) -> B.Short.is(two, w, False{}):
  (+x, (+a, n)) = h
  (x, ((%e : {_ == Some{x} : Maybe<&2, U32>}; a), n))

# a word behind the machine that both have
def both.link(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, h: {Me.Read(u, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) == Me.Read(w, 0, Gr.U(Nat.add(Sl.Slice.links(two), i))) : Maybe<&2, U32>}) -> {S.Link(u, two, Gr.U(i)) == S.Link(w, two, Gr.U(i)) : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Gr.add.nat(Sl.Slice.links(two), i)) : {Me.Read(u, 0, _) == Me.Read(w, 0, _) : Maybe<&2, U32>}
  h

def stays(+two: Nat, +m: U32, +u: Mm.Buffers, +w: Mm.Buffers, +hs: B.Host.stay(u, w), h: B.Links.stay(two, u, w), md: Mode(two, m, u)) -> Gc.And(Words(two, u, w), Mode(two, m, w)):
  match h md:
    case Tuple{+a, Tuple{+b, +c}} Tuple{+cm, Tuple{+l, sh}}:
      +o = Sl.Slice.links(two)
      ((hs, ((first(47n, 49n, u, o, w, a), tail(46n, 96n, u, o, 50n, w, {==}, a)), (b, c))), (cm, (link(two, u, w, 49n, 96n, m, {==}, a, l), short(two, u, w, both.link(two, u, w, 89n, Bh.both.at(96n, 89n, u, 0, o, w, {==}, a)), sh))))

def looks(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +hs: B.Host.stay(u, w), h: B.Links.look(two, u, w), sh: B.Short.is(two, u, False{})) -> Gc.And(Words(two, u, w), Mode(two, G.Mode.none(), w)):
  match h:
    case Tuple{Tuple{+a, Tuple{+md, +b}}, Tuple{Tuple{_, +c}, +d}}:
      +o = Sl.Slice.links(two)
      ((hs, ((a, b), (c, d))), (Inl{{==}}, (md, short(two, u, w, both.link(two, u, w, 89n, (%K.add.assoc(o, 50n, 39n) : {Me.Read(u, 0, Gr.U(_)) == Me.Read(w, 0, Gr.U(_)) : Maybe<&2, U32>}; Bh.both.at(46n, 39n, u, 0, Nat.add(o, 50n), w, {==}, b))), sh))))

# What a dispatch keeps
# ---------------------

# no buffer gets another size, and the code stays
def Space(+cs: Mm.Buffers, +ds: Mm.Buffers) -> Data:
  Gc.And({Mz.Sizes(ds) == Mz.Sizes(cs) : Tr.Tree<U32>}, {Mm.Buffers.at(ds, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>})

def space.then(+bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, a: Space(bs, cs), b: Space(cs, ds)) -> Space(bs, ds):
  match a b:
    case Tuple{+a1, +a2} Tuple{+b1, +b2}:
      (Equal.trans(Tr.Tree<U32>, Mz.Sizes(ds), Mz.Sizes(cs), Mz.Sizes(bs), b1, a1), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(ds, 3), Mm.Buffers.at(cs, 3), Mm.Buffers.at(bs, 3), b2, a2))

# vs1, cs1, u1: the variables, all buffers and the view of the first lane, some turns ago
def Held(+two: Nat, +vs1: Vs(), +cs1: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.View.of(cs, 0n, two, u), Af.Slices.kept(64n, 0n, two, cs1, cs)), Gc.And(Space(cs1, cs), Gc.And(Gc.And(Tc.Kept(Names(), vs1, vs), {Gt.Shape(vs) == Gt.Shape(vs1) : Vs()}), Words(two, u1, u))))

def slices.refl.one(n: Nat, +a: Nat, +cs: Mm.Buffers) -> Af.Words.kept(n, a, cs, cs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      ({==}, slices.refl.one(p, a, cs))

def slices.refl(k: Nat, +l: Nat, +two: Nat, +cs: Mm.Buffers) -> Af.Slices.kept(k, l, two, cs, cs):
  match k:
    case 0n:
      Unit{}
    case 1n++q:
      (Inr{slices.refl.one(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), cs)}, slices.refl(q, l, two, cs))

def held.refl(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers, +v: S.View.of(cs, 0n, two, u)) -> Held(two, vs, cs, u, vs, cs, u):
  ((v, slices.refl(64n, 0n, two, cs)), (({==}, {==}), ((Tc.kept.all(Names(), vs), {==}), words.refl(two, u))))

def held.then(+two: Nat, +vs1: Vs(), +cs1: Mm.Buffers, +u1: Mm.Buffers, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +w: Mm.Buffers, a: Held(two, vs1, cs1, u1, vs, cs, u), b: Held(two, vs, cs, u, ws, ds, w)) -> Held(two, vs1, cs1, u1, ws, ds, w):
  match a b:
    case Tuple{Tuple{_, +s1}, Tuple{+z1, Tuple{Tuple{+k1, +h1}, +w1}}} Tuple{Tuple{+v, +s2}, Tuple{+z2, Tuple{Tuple{+k2, +h2}, +w2}}}:
      ((v, Bp.kept.then(64n, 0n, two, cs1, cs, ds, s1, s2)), (space.then(cs1, cs, ds, z1, z2), ((kept.then(Names(), vs1, vs, ws, k1, k2), Equal.trans(Vs(), Gt.Shape(ws), Gt.Shape(vs), Gt.Shape(vs1), h2, h1)), words.then(two, u1, u, w, w1, w2))))

def based(+vs1: Vs(), +vs: Vs(), b: Sc.Based(vs1, Gr.U(0n)), h: Tc.Kept(Names(), vs1, vs)) -> Sc.Based(vs, Gr.U(0n)):
  match h:
    case Tuple{+e, _}:
      %e : {_ == Some{Gr.U(0n)} : Maybe<&2, U32>}
      b

# ONE PASS. c: what it is
def Passed(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, ds => Gc.And({Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}, Gc.And(Gc.And(S.View.of(ds, 0n, two, w), Af.Slices.kept(64n, 0n, two, cs, ds)), Gc.And(Space(cs, ds), Gc.And(Tc.Kept(Names(), vs, ws), {Gt.Shape(ws) == Gt.Shape(vs) : Vs()}))))>

def passed.of(+c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +o: Yes(Tc.Code.leaves(c, Names())), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()}, x: Bp.Both(two, Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), cs, ws, w)) -> Passed(two, vs, cs, ws, w):
  match x:
    case (+ds, (+r, (+v, +s))):
      (ds, (r, ((v, s), ((Tt.sizes(Re.Loop(), 0, 0, 0, vs, cs, Mz.Sizes(cs), Me.St{ws, ds}, r, {==}), Ckd.code(Re.Loop(), 0, 0, 0, vs, cs, 3, Me.St{ws, ds}, {==}, r)), (Tc.kept(c, 0, 0, 0, Names(), vs, vs, u, Me.St{ws, w}, e, o, Tc.kept.all(Names(), vs)), shape.run(c, 0, 0, 0, vs, u, Gt.Shape(vs), Me.St{ws, w}, e, {==}))))))

def passed(+c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +o: Yes(Tc.Code.leaves(c, Names())), +f: A.Fits(two), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +p: {Bp.Pass(vs, u) == Me.Code.run(c, 0, 0, 0, vs, u) : Mst()}, +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()}) -> Passed(two, vs, cs, ws, w):
  passed.of(c, two, vs, u, cs, ws, w, o, e, Bp.pass(two, vs, u, cs, ws, w, f, base, view, Equal.trans(Mst(), Bp.Pass(vs, u), Me.Code.run(c, 0, 0, 0, vs, u), Some{Me.St{ws, w}}, p, e)))

def turn.leaves() -> Yes(Tc.Code.leaves(G.Group.turn(), Names())):
  {==}

def learn.leaves() -> Yes(Tc.Code.leaves(G.Learn.pass(), Names())):
  {==}

# The variables of a lane, in two parts
# -------------------------------------

def All(+vs: Vs(), +more: Vs()) -> Vs():
  List.append(&2, U32, vs, more)

def run.on(+vs: Vs(), +more: Vs(), +two: Nat, +z: S.Cpu, +i: U32, h: B.Runs(vs, two, z, i)) -> S.Vars.has(All(vs, more), Ma.Run(), 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+r, _}}}}:
      Gt.at.app(vs, more, Ma.Run(), 0, 1, r)

def full.of(n: Nat, vs: Vs(), h: {List.length(&2, U32, vs) == n : Nat}) -> {Gt.Shape(vs) == Sd.Zeros(n) : Vs()}:
  match n vs:
    case 0n Nil{}:
      {==}
    case 0n Con{+x, +rest}:
      K.zero.succ({Gt.Shape(Con{x, rest}) == Nil{} : Vs()}, List.length(&2, U32, rest), Equal.sym(Nat, 1n+List.length(&2, U32, rest), 0n, h))
    case 1n++p Nil{}:
      K.zero.succ({Nil{} == Sd.Zeros(1n+p) : Vs()}, p, h)
    case 1n++p Con{+x, +rest}:
      Equal.cong(Vs(), Vs(), t => Con{0, t}, Gt.Shape(rest), Sd.Zeros(p), full.of(p, rest, K.succ.inj(List.length(&2, U32, rest), p, h)))

def full(+vs: Vs(), h: B.Full(vs, Ma.Vars.count())) -> Gt.Full(vs):
  full.of(28n, vs, h)

# the own variables of the lane
def own(+vs: Vs(), +more: Vs(), +i: U32, +x: U32, f: B.Full(vs, Ma.Vars.count()), o: B.Own.is(more, i, x), n: {Gt.Has(Gt.First(), i, 0) == False{} : Bool}) -> S.Vars.has(All(vs, more), i, x):
  Gt.own(vs, more, i, x, full(vs, f), n, o)

# The loop
# --------

# the turns that are left, and the passes that a lane needs besides: for the last array, and to park
def Left(+two: Nat, +i: U32) -> Nat:
  Nat.add(U32.to_nat(i), Nat.add(4n, two))

# what the lane is like between two turns: i turns after the next one, the mode md, the registers z, and the status 0
def At(+two: Nat, +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool) -> Data:
  Gc.And(Gc.And(B.Runs(vs, two, z, i), Gc.And(B.Idle(two, md, more), Mode(two, md, u))), Gc.And(Gc.And(S.Control.is(u, 0, 0), Still(two, u)), Gc.And(Gc.And(S.View.of(cs, 0n, two, u), Sc.Based(All(vs, more), Gr.U(0n))), Gc.And(B.Count.zero(u), B.Kept(keep, u)))))

# the loop on all buffers is over, with the status q, and a shorter Road goes on
def Halted(+rm: Lp.Room, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Vs(), ws => Sigma<Vs(), ys => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, ds => Sigma<U32, q => Sigma<U32, md => Sigma<Nat, j => Gc.And(Gc.And({Bp.Loop(m, vs, cs) == Some{Me.St{All(ws, ys), ds}} : Mst()}, Zo.Inside(Lp.Loop(m, vs, cs), Lp.Zs(N.Prog.two(g), rm))), Gc.And(Gc.And(B.Full(ws, Ma.Vars.count()), Gc.And(S.Vars.cpu(ws, y), S.Vars.has(ws, Ma.Two(), Gr.U(N.Prog.two(g))))),
    Gc.And(Held(N.Prog.two(g), vs, cs, u, All(ws, ys), ds, w), Gc.And(Gc.And(S.Control.is(w, 0, q), B.Asks.open(N.Prog.two(g), w, q)), Gc.And(Gc.And(B.Idle(N.Prog.two(g), md, ys), Mode(N.Prog.two(g), md, w)), Gc.And(B.Count.zero(w), Gc.Le(1n+j, k))))))) & B.Road(j, d, g, fx, s, St.Asked(q), o, xs, y, w)>>>>>>>>

# or the lane is at the call, and the loop goes on from there
def Came(+rm: Lp.Room, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +m: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Sigma<Vs(), ws => Sigma<Vs(), ys => Sigma<S.Cpu, y => Sigma<Mm.Buffers, w => Sigma<Mm.Buffers, ds => Sigma<U32, i => Sigma<U32, md => Sigma<Nat, n => Gc.And(Gc.And({Bp.Loop(m, vs, cs) == Bp.Loop(n, All(ws, ys), ds) : Mst()}, Lp.Near(Lp.Zs(N.Prog.two(g), rm), m, vs, cs, n, All(ws, ys), ds)), Gc.And(Gc.And(Gc.Le(1n+Left(N.Prog.two(g), i), n), Gc.Le(n, m)),
    Gc.And(Held(N.Prog.two(g), vs, cs, u, All(ws, ys), ds, w), Gc.And(At(N.Prog.two(g), i, md, ws, ys, y, w, ds, False{}), Gc.And({o == B.Says.has{} : B.Says}, Sn.Seeing(o, N.Prog.two(g), All(ws, ys), w, ds)))))) & B.Came(False{}, g, fx, s, y, w)>>>>>>>>

def After(+rm: Lp.Room, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers) -> Type:
  Either<Halted(rm, k, d, g, fx, s, o, xs, m, vs, u, cs), Came(rm, g, fx, s, o, m, vs, u, cs)>

# the same from some passes before
def lift(+rm: Lp.Room, +p: Nat, +k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m1: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +m: Nat, +us: Vs(), +v: Mm.Buffers, +cs1: Mm.Buffers, +le: Gc.Le(p, k), +lm: Gc.Le(m, m1), +e: {Bp.Loop(m1, vs, cs) == Bp.Loop(m, us, cs1) : Mst()}, +nr: Lp.Near(Lp.Zs(N.Prog.two(g), rm), m1, vs, cs, m, us, cs1), +b: Held(N.Prog.two(g), vs, cs, u, us, cs1, v),
  h: After(rm, p, d, g, fx, s, o, xs, m, us, v, cs1)) -> After(rm, k, d, g, fx, s, o, xs, m1, vs, u, cs):
  match h:
    case Inl{Tuple{+ws, Tuple{+ys, Tuple{+y, Tuple{+w, Tuple{+ds, Tuple{+q, Tuple{+md, Tuple{+j, Tuple{Tuple{Tuple{+l, +il}, Tuple{a, Tuple{+c, Tuple{st, Tuple{i, Tuple{z, +lj}}}}}}, road}}}}}}}}}}:
      Inl{(ws, (ys, (y, (w, (ds, (q, (md, (j, (((Equal.trans(Mst(), Bp.Loop(m1, vs, cs), Bp.Loop(m, us, cs1), Some{Me.St{All(ws, ys), ds}}, e, l), Lp.over(Lp.Zs(N.Prog.two(g), rm), m1, vs, cs, m, us, cs1, nr, il)), (a, (held.then(N.Prog.two(g), vs, cs, u, us, cs1, v, All(ws, ys), ds, w, b, c), (st, (i, (z, K.le.trans(1n+j, p, k, lj, le))))))), road)))))))))}
    case Inr{Tuple{+ws, Tuple{+ys, Tuple{+y, Tuple{+w, Tuple{+ds, Tuple{+i, Tuple{+md, Tuple{+n, Tuple{Tuple{Tuple{+l, +nl}, Tuple{Tuple{+f, +fm}, Tuple{+c, a}}}, x}}}}}}}}}}:
      Inr{(ws, (ys, (y, (w, (ds, (i, (md, (n, (((Equal.trans(Mst(), Bp.Loop(m1, vs, cs), Bp.Loop(m, us, cs1), Bp.Loop(n, All(ws, ys), ds), e, l), Lp.near.then(Lp.Zs(N.Prog.two(g), rm), m1, vs, cs, m, us, cs1, n, All(ws, ys), ds, nr, nl)), ((f, K.le.trans(n, m, m1, fm, lm)), (held.then(N.Prog.two(g), vs, cs, u, us, cs1, v, All(ws, ys), ds, w, b, c), a))), x)))))))))}

# how many passes there must be: the look for forks takes one more
def Need(+two: Nat, +md: U32, +i: U32) -> Nat:
  Nat.add(Bool.pick(Nat, U32.is_eq(md, G.Mode.new()), 1n, 0n), 1n+Left(two, i))

# the loop from any place that the Road p steps before the call may have
def Rest(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes()) -> Type:
  @+m: Nat -> @+i: U32 -> @+md: U32 -> @+vs: Vs() -> @+more: Vs() -> @+z: S.Cpu -> @+u: Mm.Buffers -> @+cs: Mm.Buffers -> @+keep: Bool -> Gc.Le(Need(N.Prog.two(g), md, i), m) -> At(N.Prog.two(g), i, md, vs, more, z, u, cs, keep) ->
    Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs) -> Lp.Sized(rm, cs) -> B.Road(p, d, g, fx, s, keep, o, xs, z, u) -> After(rm, p, d, g, fx, s, o, xs, m, All(vs, more), u, cs)

def asks.none(+two: Nat, +w: Mm.Buffers, h: B.Asks.open(two, w, 0)) -> S.Link.is(w, two, G.At.asks(), 0):
  match h:
    case Tuple{+x, Tuple{+l, Inl{Tuple{+e, _}}}}:
      %e : S.Link.is(w, two, G.At.asks(), _)
      l
    case Tuple{+x, Tuple{_, Inr{Tuple{_, Tuple{+e, _}}}}}:
      K.ft(S.Link.is(w, two, G.At.asks(), 0), Equal.cong(U32, Bool, y => U32.is_eq(4, y), 4, 0, Equal.sym(U32, 0, 4, e)))

# a turn less
def less(+two: Nat, +md: U32, +i: U32, +m: Nat, +h: {U32.is_lt(0, i) == True{} : Bool}, le: Gc.Le(Need(two, md, i), 1n+m)) -> Gc.Le(Need(two, md, U32.sub(i, 1)), m):
  +a = Bool.pick(Nat, U32.is_eq(md, G.Mode.new()), 1n, 0n)
  %St.pred(i, h) : Gc.Le(Nat.add(a, Nat.add(_, Nat.add(4n, two))), m)
  %K.add.succ(a, Left(two, i)) : Gc.Le(_, 1n+m)
  le

def went(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(Need(N.Prog.two(g), md, i), 1n+m), +base: Sc.Based(vs, Gr.U(0n)), +ws: Vs(), +ys: Vs(), +y: S.Cpu, +w: Mm.Buffers, +ds: Mm.Buffers, +q: U32,
  +e: {Bp.Loop(1n+m, vs, cs) == Bp.Loop(m, All(ws, ys), ds) : Mst()}, +nr: Lp.Near(Lp.Zs(N.Prog.two(g), rm), 1n+m, vs, cs, m, All(ws, ys), ds), +sz: Lp.Sized(rm, cs), +held: Held(N.Prog.two(g), vs, cs, u, All(ws, ys), ds, w), ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q), +asks: B.Asks.open(N.Prog.two(g), w, q), +idle: B.Idle(N.Prog.two(g), md, ys), +mode: Mode(N.Prog.two(g), md, w), +c: B.Count.zero(w), +sn: Sn.Seeing(o, N.Prog.two(g), All(ws, ys), w, ds),
  road: B.Road(p, d, g, fx, s, St.Asked(q), o, xs, y, w), +gr: Ground(N.Prog.two(g), w), go: Rest(rm, p, d, g, fx, s, o, xs)) -> After(rm, 1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  match held ran:
    case Tuple{Tuple{+v, _}, Tuple{Tuple{+ez, _}, Tuple{Tuple{+kp, _}, _}}} Tuple{+f, Tuple{+cpu, Tuple{+n, Inl{Tuple{+on, Tuple{+run, +left}}}}}}:
      +q0 : {q == 0 : U32} = Q.eq.of(q, 0, K.and.l(U32.is_eq(q, 0), U32.is_lt(0, i), on))
      +i0 : {U32.is_lt(0, i) == True{} : Bool} = K.and.r(U32.is_eq(q, 0), U32.is_lt(0, i), on)
      lift(rm, p, 1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs, m, All(ws, ys), w, ds, K.le.succ(p, p, K.le.refl(p)), K.le.succ(m, m, K.le.refl(m)), e, nr, held,
        go(m)(U32.sub(i, 1))(md)(ws)(ys)(y)(w)(ds)(St.Asked(q))(less(N.Prog.two(g), md, i, m, i0, le))((((f, (cpu, (n, (run, left)))), (idle, mode)), (((%q0 : S.Control.is(w, 0, _); st), (asks.none(N.Prog.two(g), w, (%q0 : B.Asks.open(N.Prog.two(g), w, _); asks)), gr)), ((v, based(vs, All(ws, ys), base, kp)), (c, Inl{(%Equal.sym(U32, q, 0, q0) : {St.Asked(_) == False{} : Bool}; {==})})))))(sn)(Lp.sized.same(rm, cs, ds, ez, sz))(road))
    case +hd Tuple{+f, Tuple{+cpu, Tuple{+n, Inr{+off}}}}:
      Inl{(ws, (ys, (y, (w, (ds, (q, (md, (p, (((Equal.trans(Mst(), Bp.Loop(1n+m, vs, cs), Bp.Loop(m, All(ws, ys), ds), Some{Me.St{All(ws, ys), ds}}, e, Bp.stop(m, All(ws, ys), ds, Gt.at.app(ws, ys, Ma.Run(), 0, 0, off))), Lp.ended(Lp.Zs(N.Prog.two(g), rm), 1n+m, vs, cs, m, All(ws, ys), ds, Gt.at.app(ws, ys, Ma.Run(), 0, 0, off), nr)),
        ((f, (cpu, n)), (hd, ((st, asks), ((idle, mode), (c, K.le.refl(1n+p))))))), road)))))))))}

def stage(+two: Nat, +i: U32, +z: S.Cpu, +md: U32, +vs: Vs(), +more: Vs(), r: B.Runs(vs, two, z, i), h: B.Idle(two, md, more)) -> S.Vars.has(All(vs, more), G.Stage(), 0):
  match r h:
    case Tuple{+f, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +g}}}}, _}:
      own(vs, more, G.Stage(), 0, f, g, {==})

def turned.of(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +le: Gc.Le(Need(N.Prog.two(g), md, i), 1n+m), +run: S.Vars.has(vs, Ma.Run(), 1), +base: Sc.Based(vs, Gr.U(0n)), +ws: Vs(), +ys: Vs(), +y: S.Cpu, +w: Mm.Buffers, +q: U32,
  ran: B.Ran(ws, N.Prog.two(g), y, i, q), +st: S.Control.is(w, 0, q), +asks: B.Asks.open(N.Prog.two(g), w, q), +idle: B.Idle(N.Prog.two(g), md, ys), +wo: Gc.And(Words(N.Prog.two(g), u, w), Mode(N.Prog.two(g), md, w)), +c: B.Count.zero(w), sn: @+ds: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{All(ws, ys), ds}} : Mst()} -> Sn.Seeing(o, N.Prog.two(g), All(ws, ys), w, ds), +sz: Lp.Sized(rm, cs), ti: @+ds: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{All(ws, ys), ds}} : Mst()} -> Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Lp.Zs(N.Prog.two(g), rm)), road: B.Road(p, d, g, fx, s, St.Asked(q), o, xs, y, w), +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs),
  x: Passed(N.Prog.two(g), vs, cs, All(ws, ys), w)) -> After(rm, 1n+p, d, g, fx, s, o, xs, 1n+m, vs, u, cs):
  match wo x:
    case Tuple{+wd, +mode} Tuple{+ds, Tuple{+r, Tuple{+v, Tuple{+z, +k}}}}:
      went(rm, p, d, g, fx, s, o, xs, m, i, md, vs, u, cs, le, base, ws, ys, y, w, ds, q, Bp.step(m, vs, cs, All(ws, ys), ds, run, r), Lp.step(Lp.Zs(N.Prog.two(g), rm), m, vs, cs, All(ws, ys), ds, run, r, ti(ds)(r)), sz, (v, (z, (k, wd))), ran, st, asks, idle, mode, c, sn(ds)(r), road, ground(N.Prog.two(g), u, w, wd, gr), go)

def Next(+p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step) -> B.Later():
  keep => o => xs => z => w => B.Road(p, d, g, fx, s, keep, o, xs, z, w)

def class.on(+two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +h: Words(two, u, w)) -> @+c: U32 -> S.Link.is(u, two, G.At.class(), c) -> S.Link.is(w, two, G.At.class(), c):
  +c => l => class.at(two, u, w, c, h, l)

def idle.ent(+two: Nat, +md: U32, +more: Vs(), h: B.Idle(two, md, more)) -> B.Own.is(more, G.Ent(), 0):
  match h:
    case Tuple{_, Tuple{Tuple{+e, _}, _}}:
      e

def idle.fc(+two: Nat, +md: U32, +more: Vs(), h: B.Idle(two, md, more)) -> B.Own.is(more, G.Fc(), 0):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{+e, _}}, _}}:
      e

def runs.full(+vs: Vs(), +two: Nat, +z: S.Cpu, +i: U32, h: B.Runs(vs, two, z, i)) -> Gt.Full(vs):
  full(vs, K.p2.fst(B.Full(vs, Ma.Vars.count()), Gc.And(S.Vars.cpu(vs, z), Gc.And(S.Vars.has(vs, Ma.Two(), Gr.U(two)), Gc.And(S.Vars.has(vs, Ma.Run(), 1), S.Vars.has(vs, Ma.Left(), i)))), h))

def ran.full(+ws: Vs(), +two: Nat, +z: S.Cpu, +i: U32, +q: U32, h: B.Ran(ws, two, z, i, q)) -> Gt.Full(ws):
  match h:
    case Tuple{+f, _}:
      full(ws, f)

# one turn, and what comes after it
def turned(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Need(N.Prog.two(g), md, i), 1n+m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +idle: B.Idle(N.Prog.two(g), md, more), +mode: Mode(N.Prog.two(g), md, u),
  +view: S.View.of(cs, 0n, N.Prog.two(g), u), +base: Sc.Based(All(vs, more), Gr.U(0n)), +sn: Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs), h: B.Turned(Next(p, d, g, fx, s), N.Prog.two(g), md, o, xs, i, vs, more, u)) -> After(rm, 1n+p, d, g, fx, s, o, xs, 1n+m, All(vs, more), u, cs):
  match h:
    case Tuple{+ws, Tuple{+ys, Tuple{+y, Tuple{+w, Tuple{+q, Tuple{Tuple{Tuple{+e, +my}, Tuple{+ran, Tuple{+idle2, Tuple{+st, Tuple{+links, Tuple{+asks, Tuple{+c, Tuple{+hs, +tp}}}}}}}}, road}}}}}}:
      turned.of(rm, p, d, g, fx, s, o, xs, m, i, md, All(vs, more), u, cs, le, run.on(vs, more, N.Prog.two(g), z, i, runs), base, ws, ys, y, w, q, ran, st, asks, idle2, stays(N.Prog.two(g), md, u, w, hs, links, mode), c,
        +ds => +r => Sn.seeing(o, N.Prog.two(g), 1n, vs, more, u, cs, ws, ys, w, ds, runs.full(vs, N.Prog.two(g), z, i, runs), ran.full(ws, N.Prog.two(g), y, i, q, ran), idle.ent(N.Prog.two(g), md, more, idle), idle.fc(N.Prog.two(g), md, more, idle), idle.ent(N.Prog.two(g), md, ys, idle2), idle.fc(N.Prog.two(g), md, ys, idle2),
          class.on(N.Prog.two(g), u, w, K.p2.fst(Words(N.Prog.two(g), u, w), Mode(N.Prog.two(g), md, w), stays(N.Prog.two(g), md, u, w, hs, links, mode))), Sn.pass(All(vs, more), cs, All(ws, ys), ds, run.on(vs, more, N.Prog.two(g), z, i, runs), r), tp, sn), sz,
        +ds => +r => Lp.pass(G.Group.turn(), N.Prog.two(g), rm, All(vs, more), u, cs, All(ws, ys), w, Me.St{All(ws, ys), ds}, fw, base, view, sz, Equal.trans(Mst(), Bp.Pass(All(vs, more), u), Bp.Turn(All(vs, more), u), Some{Me.St{All(ws, ys), w}}, Bp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), e),
          Lp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), r, my), road, gr, go,
        passed(G.Group.turn(), N.Prog.two(g), All(vs, more), u, cs, All(ws, ys), w, turn.leaves(), fw, base, view, Bp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), e))

def two.passes(+two: Nat, +vs: Vs(), +cs: Mm.Buffers, +u: Mm.Buffers, +m: Nat, +ls: Vs(), +us: Vs(), +w: Mm.Buffers, +cs1: Mm.Buffers, +cs2: Mm.Buffers) -> Data:
  Gc.And({Bp.Loop(2n+m, vs, cs) == Bp.Loop(m, us, cs2) : Mst()}, Held(two, vs, cs, u, us, cs2, w))

# the jump that begins the walk, and the walk
def looked.of(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Left(N.Prog.two(g), i), 1n+m), +i0: {U32.is_lt(0, i) == True{} : Bool}, +run: S.Vars.has(vs, Ma.Run(), 1), +base: Sc.Based(vs, Gr.U(0n)), +ls: Vs(), +bs: Mm.Buffers, +cs1: Mm.Buffers, +ws: Vs(), +ys: Vs(), +z: S.Cpu, +w: Mm.Buffers,
  +e1: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ls, cs1}} : Mst()}, +s1: Af.Slices.kept(64n, 0n, N.Prog.two(g), cs, cs1), +z1: Space(cs, cs1), +k1: Tc.Kept(Names(), vs, ls), +h1: {Gt.Shape(ls) == Gt.Shape(vs) : Vs()}, +run1: S.Vars.has(ls, Ma.Run(), 1),
  +runs: B.Runs(ws, N.Prog.two(g), z, U32.sub(i, 1)), +idle: B.Idle(N.Prog.two(g), G.Mode.none(), ys), +wd: Words(N.Prog.two(g), u, w), +mode: Mode(N.Prog.two(g), G.Mode.none(), w), sn: @+cs2: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, ls, cs1) == Some{Me.St{All(ws, ys), cs2}} : Mst()} -> Sn.Seeing(o, N.Prog.two(g), All(ws, ys), w, cs2), +sz: Lp.Sized(rm, cs), +n1: Lp.Near(Lp.Zs(N.Prog.two(g), rm), 3n+m, vs, cs, 2n+m, ls, cs1), ti: @+cs2: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, ls, cs1) == Some{Me.St{All(ws, ys), cs2}} : Mst()} -> Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, ls, cs1), Lp.Zs(N.Prog.two(g), rm)),
  +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs), t: B.Turned(Next(p, d, g, fx, s), N.Prog.two(g), G.Mode.none(), o, xs, U32.sub(i, 1), ws, ys, w),
  x: Passed(N.Prog.two(g), ls, cs1, All(ws, ys), w)) -> After(rm, 1n+p, d, g, fx, s, o, xs, 3n+m, vs, u, cs):
  match x:
    case Tuple{+cs2, Tuple{+r, Tuple{Tuple{+v, +s2}, Tuple{+z2, Tuple{+k2, +h2}}}}}:
      +kk = kept.then(Names(), vs, ls, All(ws, ys), k1, k2)
      +zz = space.then(cs, cs1, cs2, z1, z2)
      lift(rm, 1n+p, 1n+p, d, g, fx, s, o, xs, 3n+m, vs, u, cs, 1n+m, All(ws, ys), w, cs2, K.le.refl(1n+p), K.le.right(2n, 1n+m),
        Equal.trans(Mst(), Bp.Loop(3n+m, vs, cs), Bp.Loop(2n+m, ls, cs1), Bp.Loop(1n+m, All(ws, ys), cs2), Bp.step(2n+m, vs, cs, ls, cs1, run, e1), Bp.step(1n+m, ls, cs1, All(ws, ys), cs2, run1, r)),
        Lp.near.then(Lp.Zs(N.Prog.two(g), rm), 3n+m, vs, cs, 2n+m, ls, cs1, 1n+m, All(ws, ys), cs2, n1, Lp.step(Lp.Zs(N.Prog.two(g), rm), 1n+m, ls, cs1, All(ws, ys), cs2, run1, r, ti(cs2)(r))),
        ((v, Bp.kept.then(64n, 0n, N.Prog.two(g), cs, cs1, cs2, s1, s2)), (zz, ((kk, Equal.trans(Vs(), Gt.Shape(All(ws, ys)), Gt.Shape(ls), Gt.Shape(vs), h2, h1)), wd))),
        turned(rm, p, d, g, fx, s, o, xs, m, U32.sub(i, 1), G.Mode.none(), ws, ys, z, w, cs2, fw, (%St.pred(i, i0) : Gc.Le(Nat.add(_, Nat.add(4n, N.Prog.two(g))), 1n+m); le), runs, idle, mode, v, based(vs, All(ws, ys), base, kk), sn(cs2)(r), Lp.sized.same(rm, cs, cs2, K.p2.fst({Mz.Sizes(cs2) == Mz.Sizes(cs) : Tr.Tree<U32>}, {Mm.Buffers.at(cs2, 3) == Mm.Buffers.at(cs, 3) : Maybe<&2, Mm.Buffer>}, zz), sz), ground(N.Prog.two(g), u, w, wd, gr), go, t))

def looked.walk(+rm: Lp.Room, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Left(N.Prog.two(g), i), 1n+m), +i0: {U32.is_lt(0, i) == True{} : Bool}, +run: S.Vars.has(vs, Ma.Run(), 1), +base: Sc.Based(vs, Gr.U(0n)), +ls: Vs(), +bs: Mm.Buffers, +ws: Vs(), +ys: Vs(), +z: S.Cpu, +w: Mm.Buffers,
  +run1: S.Vars.has(ls, Ma.Run(), 1), +st1: S.Vars.has(ls, G.Stage(), 12), +e2: {Me.Code.run(G.Learn.pass(), 0, 0, 0, ls, bs) == Some{Me.St{All(ws, ys), w}} : Mst()}, +runs: B.Runs(ws, N.Prog.two(g), z, U32.sub(i, 1)), +idle: B.Idle(N.Prog.two(g), G.Mode.none(), ys), +wo: Gc.And(Words(N.Prog.two(g), u, w), Mode(N.Prog.two(g), G.Mode.none(), w)),
  sn: @+cs1: Mm.Buffers -> @+cs2: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ls, cs1}} : Mst()} -> {Me.Code.run(Re.Loop(), 0, 0, 0, ls, cs1) == Some{Me.St{All(ws, ys), cs2}} : Mst()} -> Sn.Seeing(o, N.Prog.two(g), All(ws, ys), w, cs2),
  +sz: Lp.Sized(rm, cs), ti: @+cs1: Mm.Buffers -> {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ls, cs1}} : Mst()} -> Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Lp.Zs(N.Prog.two(g), rm)), +my: B.Touching(N.Prog.two(g), G.Learn.pass(), ls, bs),
  +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs), t: B.Turned(Next(p, d, g, fx, s), N.Prog.two(g), G.Mode.none(), o, xs, U32.sub(i, 1), ws, ys, w), x: Passed(N.Prog.two(g), vs, cs, ls, bs)) -> After(rm, 1n+p, d, g, fx, s, o, xs, 3n+m, vs, u, cs):
  match wo x:
    case Tuple{+wd, +mode} Tuple{+cs1, Tuple{+r, Tuple{Tuple{+v, +s1}, Tuple{Tuple{+z0, +z3}, Tuple{+k1, +h1}}}}}:
      +z1 = {(z0, z3) : Space(cs, cs1)}
      looked.of(rm, p, d, g, fx, s, o, xs, m, i, vs, u, cs, fw, le, i0, run, base, ls, bs, cs1, ws, ys, z, w, r, s1, z1, k1, h1, run1, runs, idle, wd, mode, +cs2 => r2 => sn(cs1)(cs2)(r)(r2), sz, Lp.step(Lp.Zs(N.Prog.two(g), rm), 2n+m, vs, cs, ls, cs1, run, r, ti(cs1)(r)),
        +cs2 => +r2 => Lp.pass(G.Learn.pass(), N.Prog.two(g), rm, ls, bs, cs1, All(ws, ys), w, Me.St{All(ws, ys), cs2}, fw, based(vs, ls, base, k1), v, Lp.sized.same(rm, cs, cs1, z0, sz), Equal.trans(Mst(), Bp.Pass(ls, bs), Me.Code.run(G.Learn.pass(), 0, 0, 0, ls, bs), Some{Me.St{All(ws, ys), w}}, Bp.learn(ls, bs, st1), e2), Lp.learn(ls, bs, st1), r2, my), gr, go, t,
        passed(G.Learn.pass(), N.Prog.two(g), ls, bs, cs1, All(ws, ys), w, learn.leaves(), fw, based(vs, ls, base, k1), v, Bp.learn(ls, bs, st1), e2))

def few.of(n: Nat, +two: Nat, +j: U32, e: {n == 1n+U32.to_nat(j) : Nat}, le: Gc.Le(2n+Nat.add(n, Nat.add(4n, two)), 2n)) -> {False{} == True{} : Bool}:
  match n:
    case 0n:
      K.zero.succ({False{} == True{} : Bool}, U32.to_nat(j), e)
    case 1n+_:
      le

def two.few(+two: Nat, +i: U32, +i0: {U32.is_lt(0, i) == True{} : Bool}, le: Gc.Le(2n+Left(two, i), 2n)) -> {False{} == True{} : Bool}:
  few.of(U32.to_nat(i), two, U32.sub(i, 1), St.pred(i, i0), le)

def looked(+rm: Lp.Room, m: Nat, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(2n+Left(N.Prog.two(g), i), m), +i0: {U32.is_lt(0, i) == True{} : Bool}, +sh: B.Short.is(N.Prog.two(g), u, False{}), +runs: B.Runs(vs, N.Prog.two(g), z, i), +idle: B.Idle(N.Prog.two(g), md, more),
  +view: S.View.of(cs, 0n, N.Prog.two(g), u), +base: Sc.Based(All(vs, more), Gr.U(0n)), +sn: Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs), h: B.Looked(Next(p, d, g, fx, s), N.Prog.two(g), o, xs, z, i, vs, more, u)) -> After(rm, 1n+p, d, g, fx, s, o, xs, m, All(vs, more), u, cs):
  match m h:
    case 0n _:
      K.ff(After(rm, 1n+p, d, g, fx, s, o, xs, 0n, All(vs, more), u, cs), le)
    case 1n _:
      K.ff(After(rm, 1n+p, d, g, fx, s, o, xs, 1n, All(vs, more), u, cs), le)
    case 2n _:
      K.ff(After(rm, 1n+p, d, g, fx, s, o, xs, 2n, All(vs, more), u, cs), two.few(N.Prog.two(g), i, i0, le))
    case 3n++n Tuple{+ls, Tuple{+bs, Tuple{+ws, Tuple{+ys, Tuple{+w, Tuple{Tuple{Tuple{Tuple{+e1, +my1}, Tuple{+run1, +st1}}, Tuple{Tuple{+e2, +my2}, Tuple{+runs2, Tuple{+idle2, Tuple{+links, Tuple{_, Tuple{+hs, +tp}}}}}}}, t}}}}}}:
      looked.walk(rm, p, d, g, fx, s, o, xs, n, i, All(vs, more), u, cs, fw, le, i0, run.on(vs, more, N.Prog.two(g), z, i, runs), base, ls, bs, ws, ys, z, w, run1, st1, e2, runs2, idle2, looks(N.Prog.two(g), u, w, hs, links, sh),
        +cs1 => +cs2 => +r1 => +r2 => Sn.seeing(o, N.Prog.two(g), 2n, vs, more, u, cs, ws, ys, w, cs2, runs.full(vs, N.Prog.two(g), z, i, runs), runs.full(ws, N.Prog.two(g), z, U32.sub(i, 1), runs2), idle.ent(N.Prog.two(g), md, more, idle), idle.fc(N.Prog.two(g), md, more, idle), idle.ent(N.Prog.two(g), G.Mode.none(), ys, idle2), idle.fc(N.Prog.two(g), G.Mode.none(), ys, idle2),
          class.on(N.Prog.two(g), u, w, K.p2.fst(Words(N.Prog.two(g), u, w), Mode(N.Prog.two(g), G.Mode.none(), w), looks(N.Prog.two(g), u, w, hs, links, sh))), Sn.append(1n, 1n, 0, Me.St{All(vs, more), cs}, Me.St{ls, cs1}, Me.St{All(ws, ys), cs2}, Sn.pass(All(vs, more), cs, ls, cs1, run.on(vs, more, N.Prog.two(g), z, i, runs), r1), Sn.pass(ls, cs1, All(ws, ys), cs2, run1, r2)), tp, sn),
        sz, +cs1 => +r1 => Lp.pass(G.Group.turn(), N.Prog.two(g), rm, All(vs, more), u, cs, ls, bs, Me.St{ls, cs1}, fw, base, view, sz, Equal.trans(Mst(), Bp.Pass(All(vs, more), u), Bp.Turn(All(vs, more), u), Some{Me.St{ls, bs}}, Bp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), e1),
          Lp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), r1, my1), my2,
        gr, go, t,
        passed(G.Group.turn(), N.Prog.two(g), All(vs, more), u, cs, ls, bs, turn.leaves(), fw, base, view, Bp.turn(All(vs, more), u, stage(N.Prog.two(g), i, z, md, vs, more, runs, idle)), e1))

def need.none(a: Nat, +b: Nat, le: Gc.Le(Nat.add(a, 1n+b), 0n)) -> {False{} == True{} : Bool}:
  match a:
    case 0n:
      le
    case 1n+_:
      le

def turn.at(+rm: Lp.Room, m: Nat, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Need(N.Prog.two(g), md, i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +idle: B.Idle(N.Prog.two(g), md, more), +mode: Mode(N.Prog.two(g), md, u),
  +view: S.View.of(cs, 0n, N.Prog.two(g), u), +base: Sc.Based(All(vs, more), Gr.U(0n)), +sn: Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), +gr: Ground(N.Prog.two(g), u), go: Rest(rm, p, d, g, fx, s, o, xs),
  h: Either<B.Turned(Next(p, d, g, fx, s), N.Prog.two(g), md, o, xs, i, vs, more, u), (Gc.And(S.Yes(U32.is_lt(0, i)), B.Looks(md, more)) & B.Looked(Next(p, d, g, fx, s), N.Prog.two(g), o, xs, z, i, vs, more, u))>) -> After(rm, 1n+p, d, g, fx, s, o, xs, m, All(vs, more), u, cs):
  match m h:
    case 0n _:
      K.ff(After(rm, 1n+p, d, g, fx, s, o, xs, 0n, All(vs, more), u, cs), need.none(Bool.pick(Nat, U32.is_eq(md, G.Mode.new()), 1n, 0n), Left(N.Prog.two(g), i), le))
    case 1n++n Inl{t}:
      turned(rm, p, d, g, fx, s, o, xs, n, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, view, base, sn, sz, gr, go, t)
    case 1n++n Inr{Tuple{Tuple{+i0, Tuple{+e, _}}, t}}:
      looked(rm, 1n+n, p, d, g, fx, s, o, xs, i, md, vs, more, z, u, cs, fw, (%e : Gc.Le(Need(N.Prog.two(g), _, i), 1n+n); le), i0, K.p2.snd(S.Link.is(u, N.Prog.two(g), G.At.mode(), md), B.Short.is(N.Prog.two(g), u, False{}), K.p2.snd(B.Calm.mode(md), Moded(N.Prog.two(g), md, u), mode)), runs, idle, view, base, sn, sz, gr, go, t)

def few(+a: Nat, +b: Nat, +m: Nat, le: Gc.Le(Nat.add(a, b), m)) -> Gc.Le(b, m):
  K.le.trans(b, Nat.add(a, b), m, K.le.right(a, b), le)

def at(+rm: Lp.Room, o: B.Says, +p: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +xs: Md.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Need(N.Prog.two(g), md, i), m), +runs: B.Runs(vs, N.Prog.two(g), z, i), +idle: B.Idle(N.Prog.two(g), md, more), +mode: Mode(N.Prog.two(g), md, u),
  +st: S.Control.is(u, 0, 0), +asks: Still(N.Prog.two(g), u), +view: S.View.of(cs, 0n, N.Prog.two(g), u), +base: Sc.Based(All(vs, more), Gr.U(0n)), +c: B.Count.zero(u), +sn: Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), go: Rest(rm, p, d, g, fx, s, o, xs), h: B.Road.at(Next(p, d, g, fx, s), d, g, fx, s, xs, z, u, 0n, o)) -> After(rm, 1n+p, d, g, fx, s, o, xs, m, All(vs, more), u, cs):
  match o sn go h:
    case B.Says.has{} +sn _ Inl{a}:
      Inr{(vs, (more, (z, (u, (cs, (i, (md, (m, ((({==}, Lp.near.refl(Lp.Zs(N.Prog.two(g), rm), m, All(vs, more), cs)), ((few(Bool.pick(Nat, U32.is_eq(md, G.Mode.new()), 1n, 0n), 1n+Left(N.Prog.two(g), i), m, le), K.le.refl(m)), (held.refl(N.Prog.two(g), All(vs, more), cs, u, view), (((runs, (idle, mode)), ((st, asks), ((view, base), (c, Inl{{==}})))), ({==}, sn))))), a)))))))))}
    case B.Says.has{} +sn f Inr{t}:
      turn.at(rm, m, p, d, g, fx, s, B.Says.has{}, xs, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, view, base, sn, sz, K.p2.snd(S.Link.is(u, N.Prog.two(g), G.At.asks(), 0), Ground(N.Prog.two(g), u), asks), f, t(i)(md)(vs)(more)(K.p2.fst(B.Calm.mode(md), Moded(N.Prog.two(g), md, u), mode))(runs)(idle)(asks))
    case B.Says.wants{} +sn f t:
      turn.at(rm, m, p, d, g, fx, s, B.Says.wants{}, xs, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, view, base, sn, sz, K.p2.snd(S.Link.is(u, N.Prog.two(g), G.At.asks(), 0), Ground(N.Prog.two(g), u), asks), f, t(i)(md)(vs)(more)(K.p2.fst(B.Calm.mode(md), Moded(N.Prog.two(g), md, u), mode))(runs)(idle)(asks))
    case B.Says.gives{+y} +sn f t:
      turn.at(rm, m, p, d, g, fx, s, B.Says.gives{y}, xs, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, view, base, sn, sz, K.p2.snd(S.Link.is(u, N.Prog.two(g), G.At.asks(), 0), Ground(N.Prog.two(g), u), asks), f, t(i)(md)(vs)(more)(K.p2.fst(B.Calm.mode(md), Moded(N.Prog.two(g), md, u), mode))(runs)(idle)(asks))

# LEMMA: the loop of a dispatch, k steps before the call
def turns(+rm: Lp.Room, k: Nat, +d: B.Driver, +g: N.Prog, +fx: Ss.Fix, +s: Fl.Step, +o: B.Says, +xs: Md.Bytes(), +m: Nat, +i: U32, +md: U32, +vs: Vs(), +more: Vs(), +z: S.Cpu, +u: Mm.Buffers, +cs: Mm.Buffers, +keep: Bool, +fw: A.Fits(N.Prog.two(g)), +le: Gc.Le(Need(N.Prog.two(g), md, i), m), h: At(N.Prog.two(g), i, md, vs, more, z, u, cs, keep), +sn: Sn.Seeing(o, N.Prog.two(g), All(vs, more), u, cs), +sz: Lp.Sized(rm, cs), road: B.Road(k, d, g, fx, s, keep, o, xs, z, u)) ->
  After(rm, k, d, g, fx, s, o, xs, m, All(vs, more), u, cs):
  match k h road:
    case 0n _ no:
      Bh.never(After(rm, 0n, d, g, fx, s, o, xs, m, All(vs, more), u, cs), no)
    case 1n++p Tuple{Tuple{+runs, Tuple{+idle, +mode}}, Tuple{Tuple{+st, +asks}, Tuple{Tuple{+view, +base}, Tuple{+c, +kept}}}} Tuple{_, f}:
      at(rm, o, p, d, g, fx, s, xs, m, i, md, vs, more, z, u, cs, fw, le, runs, idle, mode, st, asks, view, base, c, sn, sz, +m2 => +i2 => +md2 => +us => +ys => +y => +w => +ds => +keep2 => +l2 => h2 => +s2 => +z2 => r2 => turns(rm, p, d, g, fx, s, o, xs, m2, i2, md2, us, ys, y, w, ds, keep2, fw, l2, h2, s2, z2, r2),
        (%St.status(u, st) : B.Road.at(Next(p, d, g, fx, s), d, g, fx, s, xs, z, u, _, o); f(u)(Bh.near.refl(keep, N.Prog.two(g), u, K.p2.snd(S.Link.is(u, N.Prog.two(g), G.At.mode(), md), B.Short.is(N.Prog.two(g), u, False{}), K.p2.snd(B.Calm.mode(md), Moded(N.Prog.two(g), md, u), mode)), kept))))

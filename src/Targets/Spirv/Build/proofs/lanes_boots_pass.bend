# The first lane in the module of many lanes, on all buffers
# ===========================================================
#
# The laws before the first call speak of the view of the first lane (Road of ./lanes_boots.bend). The slice of a code on all buffers does the same (../../Machine/proofs/slice.bend). Here: and it leaves the slices of all other lanes, and a pass
# of the loop is a turn, or a step of the walk that looks for forks.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/reads.bend as Re
import ./lanes_state.bend as S
import ./lanes_boots_act.bend as A
import ./lanes_first_turn.bend as Ft
import ./lanes_idle_after.bend as Af

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The other slices
# ----------------

# what a run on all buffers leaves: u was the view of the first lane, w is it now
def Both(+two: Nat, +r: Mst(), +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs2 => Gc.And({r == Some{Me.St{ws, cs2}} : Mst()}, Gc.And(S.View.of(cs2, 0n, two, w), Af.Slices.kept(64n, 0n, two, cs, cs2)))>

def word.of(+two: Nat, +r: Mst(), +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +cs2: Mm.Buffers, +q: Nat, +e2: {r == Some{Me.St{ws, cs2}} : Mst()}, +h: {Sc.Slice.has(Gr.U(0n), Sl.Slice.size(two), Gr.U(q)) == False{} : Bool}, x: Sc.Ends(r, Gr.U(0n), Sl.Slice.size(two), cs, ws, w, Gr.U(q))) -> Af.Same.word(cs, cs2, q):
  match x:
    case (+ds, (+e3, (_, (_, k)))):
      %Ft.one.end(r, ws, ds, cs2, e3, e2) : Af.Same.word(cs, _, q)
      (%h : Sc.Kept.if(_, cs, ds, Gr.U(q)); k)

# a word that is not in the slice of the first lane
def word(+c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +cs2: Mm.Buffers, +q: Nat, +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  +e2: {Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}, +h: {Sc.Slice.has(Gr.U(0n), Sl.Slice.size(two), Gr.U(q)) == False{} : Bool}) -> Af.Same.word(cs, cs2, q):
  word.of(two, Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs), cs, ws, w, cs2, q, e2, h, Sc.slice(c, 0, 0, 0, 0, vs, u, cs, Gr.U(0n), Sl.Slice.size(two), ws, w, Gr.U(q), A.size.fits(two, f), ok, base, view, e))

# the word p of the slice of the lane 1 + l is behind the slice of the first lane
def behind(+l: Nat, +p: Nat, +two: Nat, +f: A.Fits(two), +hl: Gc.Le(2n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> {Sc.Slice.has(Gr.U(0n), Sl.Slice.size(two), Gr.U(Nat.add(Nat.mul(1n+l, Sl.Slice.size(two)), p))) == False{} : Bool}:
  +size = Sl.Slice.size(two)
  +q = Nat.add(Nat.mul(1n+l, size), p)
  +lt = A.inside(1n+l, p, size, hl, hp)
  Ft.behind(q, size, Nm.fits.more(Nu.n30(), 2n, q, Nm.fits.le(Nu.n30(), q, Nat.mul(64n, size), K.lt.weak(q, Nat.mul(64n, size), K.le.lt(q, Nat.mul(64n, size), lt)), f)), A.size.fits(two, f),
    (%Equal.sym(Nat, Nat.add(Nat.add(size, Nat.mul(l, size)), p), Nat.add(size, Nat.add(Nat.mul(l, size), p)), K.add.assoc(size, Nat.mul(l, size), p)) : Gc.Le(size, _); K.le.add(size, Nat.add(Nat.mul(l, size), p))))

def words(n: Nat, +l: Nat, +c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +cs2: Mm.Buffers, +hn: Gc.Le(n, Sl.Slice.size(two)), +hl: Gc.Le(2n+l, 64n), +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  +e2: {Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}) -> Af.Words.kept(n, Nat.mul(1n+l, Sl.Slice.size(two)), cs, cs2):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (word(c, two, vs, u, cs, ws, w, cs2, Nat.add(Nat.mul(1n+l, Sl.Slice.size(two)), p), f, ok, base, view, e, e2, behind(l, p, two, f, hl, hn)),
        words(p, l, c, two, vs, u, cs, ws, w, cs2, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hn), hl, f, ok, base, view, e, e2))

def slices(k: Nat, +c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +cs2: Mm.Buffers, +hk: Gc.Le(k, 64n), +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  +e2: {Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}) -> Af.Slices.kept(k, 0n, two, cs, cs2):
  match k:
    case 0n:
      Unit{}
    case 1n:
      (Inl{{==}}, Unit{})
    case 2n++l:
      (Inr{words(Sl.Slice.size(two), l, c, two, vs, u, cs, ws, w, cs2, K.le.refl(Sl.Slice.size(two)), hk, f, ok, base, view, e, e2)}, slices(1n+l, c, two, vs, u, cs, ws, w, cs2, K.le.trans(1n+l, 2n+l, 64n, K.le.succ(l, l, K.le.refl(l)), hk), f, ok, base, view, e, e2))

def both.of(+c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()},
  x: Sc.Ends(Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs), Gr.U(0n), Sl.Slice.size(two), cs, ws, w, 0)) -> Both(two, Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs), cs, ws, w):
  match x:
    case (+cs2, (+e2, (+view2, _))):
      (cs2, (e2, (view2, slices(64n, c, two, vs, u, cs, ws, w, cs2, {==}, f, ok, base, view, e, e2))))

# LEMMA: a code of the first lane does on all buffers what it does on its view, and leaves the slices of the others
def both(+c: Sh.Code, +two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +f: A.Fits(two), +ok: Yes(Sc.Code.is_local(c)), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Me.Code.run(c, 0, 0, 0, vs, u) == Some{Me.St{ws, w}} : Mst()}) ->
  Both(two, Me.Code.run(G.Group.slice(c), 0, 0, 0, vs, cs), cs, ws, w):
  both.of(c, two, vs, u, cs, ws, w, f, ok, base, view, e, Sc.slice(c, 0, 0, 0, 0, vs, u, cs, Gr.U(0n), Sl.Slice.size(two), ws, w, 0, A.size.fits(two, f), ok, base, view, e))

# The passes
# ----------

def then.end(r: Mst()) -> {Me.St.then(r, ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds)) == r : Mst()}:
  match r:
    case None{}:
      {==}
    case Some{Me.St{ws, ds}}:
      {==}

def Turn(+vs: Vs(), +u: Mm.Buffers) -> Mst():
  Me.Code.run(G.Group.turn(), 0, 0, 0, vs, u)

def Pass(+vs: Vs(), +u: Mm.Buffers) -> Mst():
  Me.Code.run(G.Group.pass(), 0, 0, 0, vs, u)

def Rest3() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}

def Rest2() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Rest3(), Ma.End()}

def Rest() -> Sh.Code:
  Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Rest2(), Ma.End()}

# in the stage 0 a pass is a turn
def turn(+vs: Vs(), +u: Mm.Buffers, h: S.Vars.has(vs, G.Stage(), 0)) -> {Pass(vs, u) == Turn(vs, u) : Mst()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Rest(), 0, 0, 0, vs, u), Turn(vs, u)), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds))) == Turn(vs, u) : Mst()}
  then.end(Turn(vs, u))

def pick.of(z: Bool, +a: Mst(), +b: Mst()) -> {Me.St.then(Bool.pick(Mst(), U32.is_ne(Me.Bit(z), 0), a, b), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds)) == Bool.pick(Mst(), z, a, b) : Mst()}:
  match z:
    case True{}:
      then.end(a)
    case False{}:
      then.end(b)

def pick(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: Vs(), +u: Mm.Buffers, +z: Bool, h: {Me.Exp.eval(t, 0, vs, u) == Some{Me.Bit(z)} : Maybe<&2, U32>}) -> {Me.Code.run(Sh.Code.if{t, a, b, Ma.End()}, 0, 0, 0, vs, u) == Bool.pick(Mst(), z, Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)) : Mst()}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, u), Some{Me.Bit(z)}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds))) == Bool.pick(Mst(), z, Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)) : Mst()}
  pick.of(z, Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u))

def stage(+o: Sh.Bin, +n: U32, +vs: Vs(), +u: Mm.Buffers, +z: Bool, h: S.Vars.has(vs, G.Stage(), 12), e: {Me.Bin.eval(o, 12, n) == Some{Me.Bit(z)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Sh.Exp.op{o, G.V(G.Stage()), G.K(n)}, 0, vs, u) == Some{Me.Bit(z)} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{12}, h) : {Maybe.bind(&2, U32, U32, _, x => Maybe.bind(&2, U32, U32, Some{n}, y => Me.Bin.eval(o, x, y))) == Some{Me.Bit(z)} : Maybe<&2, U32>}
  e

def walk(+vs: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 12)) -> {Me.Code.run(Rest(), 0, 0, 0, vs, u) == Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, u) : Mst()}:
  +r = Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, u)
  Equal.trans(Mst(), Me.Code.run(Rest(), 0, 0, 0, vs, u), Me.Code.run(Rest2(), 0, 0, 0, vs, u), r, pick(Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Rest2(), vs, u, False{}, stage(Sh.Bin.lt{}, 9, vs, u, False{}, h, {==})),
    Equal.trans(Mst(), Me.Code.run(Rest2(), 0, 0, 0, vs, u), Me.Code.run(Rest3(), 0, 0, 0, vs, u), r, pick(Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Rest3(), vs, u, False{}, stage(Sh.Bin.eq{}, 9, vs, u, False{}, h, {==})),
      pick(Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), vs, u, True{}, stage(Sh.Bin.eq{}, 12, vs, u, True{}, h, {==}))))

# and in the stage 12 a step of the walk
def learn(+vs: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 12)) -> {Pass(vs, u) == Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, u) : Mst()}:
  +r = Me.Code.run(G.Learn.pass(), 0, 0, 0, vs, u)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{12}, h) : {Maybe.bind(&2, U32, Me.St, _, x => Me.St.then(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Rest(), 0, 0, 0, vs, u), Turn(vs, u)), ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds))) == r : Mst()}
  %Equal.sym(Mst(), Me.Code.run(Rest(), 0, 0, 0, vs, u), r, walk(vs, u, h)) : {Me.St.then(_, ws => ds => Me.Code.run(Ma.End(), 0, 0, 0, ws, ds)) == r : Mst()}
  then.end(r)

# LEMMA: a pass of the loop on all buffers
def pass(+two: Nat, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +f: A.Fits(two), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +e: {Pass(vs, u) == Some{Me.St{ws, w}} : Mst()}) -> Both(two, Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), cs, ws, w):
  both(G.Group.pass(), two, vs, u, cs, ws, w, f, Gt.pass.local(), base, view, e)

# The loop
# --------

def Loop(+m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Mst():
  Lo.Loop.run(m, Ma.V(Ma.Run()), Re.Loop(), 0, vs, cs)

def step(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +cs2: Mm.Buffers, r: S.Vars.has(vs, Ma.Run(), 1), e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, cs2}} : Mst()}) -> {Loop(1n+p, vs, cs) == Loop(p, ws, cs2) : Mst()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => ds => Loop(p, us, ds)), Some{Me.St{vs, cs}})) == Loop(p, ws, cs2) : Mst()}
  %Equal.sym(Mst(), Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), Some{Me.St{ws, cs2}}, e) : {Me.St.then(_, us => ds => Loop(p, us, ds)) == Loop(p, ws, cs2) : Mst()}
  {==}

def stop(m: Nat, +vs: Vs(), +cs: Mm.Buffers, r: S.Vars.has(vs, Ma.Run(), 0)) -> {Loop(m, vs, cs) == Some{Me.St{vs, cs}} : Mst()}:
  match m:
    case 0n:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, cs}})) == Some{Me.St{vs, cs}} : Mst()}
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, r) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => ds => Loop(p, us, ds)), Some{Me.St{vs, cs}})) == Some{Me.St{vs, cs}} : Mst()}
      {==}

# The slices, by two runs
# -----------------------

def kept.words(n: Nat, +a: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, x: Af.Words.kept(n, a, bs, cs), y: Af.Words.kept(n, a, cs, ds)) -> Af.Words.kept(n, a, bs, ds):
  match n x y:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{+e, more} Tuple{+f, mores}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, Gr.U(Nat.add(a, p))), Me.Read(cs, 0, Gr.U(Nat.add(a, p))), Me.Read(bs, 0, Gr.U(Nat.add(a, p))), f, e), kept.words(p, a, bs, cs, ds, more, mores))

def kept.one(+q: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, x: Either<&2, &2, {q == l : Nat}, Af.Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, cs)>, y: Either<&2, &2, {q == l : Nat}, Af.Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), cs, ds)>) ->
  Either<&2, &2, {q == l : Nat}, Af.Words.kept(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, ds)>:
  match x y:
    case Inl{e} _:
      Inl{e}
    case Inr{_} Inl{e}:
      Inl{e}
    case Inr{+a} Inr{+b}:
      Inr{kept.words(Sl.Slice.size(two), Nat.mul(q, Sl.Slice.size(two)), bs, cs, ds, a, b)}

def kept.then(k: Nat, +l: Nat, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ds: Mm.Buffers, x: Af.Slices.kept(k, l, two, bs, cs), y: Af.Slices.kept(k, l, two, cs, ds)) -> Af.Slices.kept(k, l, two, bs, ds):
  match k x y:
    case 0n _ _:
      Unit{}
    case 1n++q Tuple{a, more} Tuple{b, mores}:
      (kept.one(q, l, two, bs, cs, ds, a, b), kept.then(q, l, two, bs, cs, ds, more, mores))

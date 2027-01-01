# What the loop of the first lane touches, pass by pass
# =====================================================
#
# The laws of ./lanes_boots_loop.bend say that the loop goes on from another state after some passes. Here is the same for what it touches: Near. A pass that may touch only what ../../Machine/proofs/first_may.bend says stays
# in the part of the deal (./lanes_boots_zones.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/first_may.bend as Fm
import ../../Machine/proofs/lane_union.bend as Lu
import ../../Machine/proofs/lane_zones.bend as Lz
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slice_touched.bend as Sd
import ../../Machine/proofs/slice_zones.bend as Zn
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_marks.bend as Mz
import ../../Machine/proofs/touched.bend as To
import ../../Machine/proofs/zones.bend as Zo
import ./lanes_state.bend as S
import ./lanes_boots_act.bend as A
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_zones.bend as Bz

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The numbers of a deal
# ---------------------

# the bank that is read is the second one, how many lanes there are, and the words of the program, the arrays and the memory
type Room is Data:
  Room{other: Bool, wide: U32, code: U32, arr: U32, mem: U32}

def Zs(+two: Nat, r: Room) -> Zo.Zones():
  match r:
    case Room{+b, +w, +code, +arr, +mem}:
      Bz.Part(two, b, w, code, arr, mem)

def Sized.of(r: Room, +z: Tr.Tree<U32>) -> Data:
  match r:
    case Room{_, _, +code, +arr, +mem}:
      Bz.Sizes(z, code, arr, mem)

# they are those of the buffers cs
def Sized(+r: Room, +cs: Mm.Buffers) -> Data:
  Sized.of(r, Mz.Sizes(cs))

def sized.same(+r: Room, +cs: Mm.Buffers, +ds: Mm.Buffers, +e: {Mz.Sizes(ds) == Mz.Sizes(cs) : Tr.Tree<U32>}, h: Sized(r, cs)) -> Sized(r, ds):
  %Equal.sym(Tr.Tree<U32>, Mz.Sizes(ds), Mz.Sizes(cs), e) : Sized.of(r, _)
  h

# Lists of touches
# ----------------

def none(s: Mst()) -> {T.After(s, ws => cs => Nil{}) == Nil{} : T.Touches()}:
  match s:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def all(ts: T.Touches()) -> {T.Both(ts, Nil{}) == ts : T.Touches()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(T.Touches(), T.Touches(), x => Con{t, x}, T.Both(rest, Nil{}), rest, all(rest))

def three(xs: T.Touches(), +ys: T.Touches(), +zs: T.Touches()) -> {T.Both(T.Both(xs, ys), zs) == T.Both(xs, T.Both(ys, zs)) : T.Touches()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(T.Touches(), T.Touches(), x => Con{t, x}, T.Both(T.Both(rest, ys), zs), T.Both(rest, T.Both(ys, zs)), three(rest, ys, zs))

# Near
# ----

def Loop(+m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> T.Touches():
  T.Loop.touches(m, Ma.V(Ma.Run()), Re.Loop(), 0, vs, cs)

# the loop from vs touches what is in zs, and then what the loop from ws touches
def Near(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers, +n: Nat, +ws: Vs(), +ds: Mm.Buffers) -> Data:
  Sigma<&2, &2, T.Touches(), ts => K.P2(Zo.Inside(ts, zs), {Loop(m, vs, cs) == T.Both(ts, Loop(n, ws, ds)) : T.Touches()})>

def near.refl(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers) -> Near(zs, m, vs, cs, m, vs, cs):
  (Nil{}, (Unit{}, {==}))

def near.then(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers, +n: Nat, +ws: Vs(), +ds: Mm.Buffers, +p: Nat, +xs: Vs(), +es: Mm.Buffers, a: Near(zs, m, vs, cs, n, ws, ds), b: Near(zs, n, ws, ds, p, xs, es)) -> Near(zs, m, vs, cs, p, xs, es):
  match a b:
    case Tuple{+ts, Tuple{i, +e}} Tuple{+us, Tuple{j, +f}}:
      (T.Both(ts, us), (Lu.both(ts, us, zs, i, j), Equal.trans(T.Touches(), Loop(m, vs, cs), T.Both(ts, Loop(n, ws, ds)), T.Both(T.Both(ts, us), Loop(p, xs, es)), e,
        Equal.trans(T.Touches(), T.Both(ts, Loop(n, ws, ds)), T.Both(ts, T.Both(us, Loop(p, xs, es))), T.Both(T.Both(ts, us), Loop(p, xs, es)), Equal.cong(T.Touches(), T.Touches(), x => T.Both(ts, x), Loop(n, ws, ds), T.Both(us, Loop(p, xs, es)), f),
          Equal.sym(T.Touches(), T.Both(T.Both(ts, us), Loop(p, xs, es)), T.Both(ts, T.Both(us, Loop(p, xs, es))), three(ts, us, Loop(p, xs, es)))))))

def step.is(+p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: S.Vars.has(vs, Ma.Run(), 1), +e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}) -> {Loop(1n+p, vs, cs) == T.Both(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Loop(p, ws, ds)) : T.Touches()}:
  +ts = T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs)
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{1}, r) : {T.Next(_, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(ts, T.After(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => es => Loop(p, us, es))), Nil{})) == T.Both(ts, Loop(p, ws, ds)) : T.Touches()}
  %Equal.sym(Mst(), Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), Some{Me.St{ws, ds}}, e) : {T.Both(ts, T.After(_, us => es => Loop(p, us, es))) == T.Both(ts, Loop(p, ws, ds)) : T.Touches()}
  {==}

# one pass
def step(+zs: Zo.Zones(), +p: Nat, +vs: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +r: S.Vars.has(vs, Ma.Run(), 1), +e: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{Me.St{ws, ds}} : Mst()}, i: Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), zs)) -> Near(zs, 1n+p, vs, cs, p, ws, ds):
  (T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), (i, step.is(p, vs, cs, ws, ds, r, e)))

# what comes after is there too
def over(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers, +n: Nat, +ws: Vs(), +ds: Mm.Buffers, h: Near(zs, m, vs, cs, n, ws, ds), j: Zo.Inside(Loop(n, ws, ds), zs)) -> Zo.Inside(Loop(m, vs, cs), zs):
  match h:
    case Tuple{+ts, Tuple{i, +e}}:
      %Equal.sym(T.Touches(), Loop(m, vs, cs), T.Both(ts, Loop(n, ws, ds)), e) : Zo.Inside(_, zs)
      Lu.both(ts, Loop(n, ws, ds), zs, i, j)

# the loop is over
def stop(m: Nat, +vs: Vs(), +cs: Mm.Buffers, +r: S.Vars.has(vs, Ma.Run(), 0)) -> {Loop(m, vs, cs) == Nil{} : T.Touches()}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, r) : {T.Next(_, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), T.After(Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs), us => es => Loop(p, us, es))), Nil{})) == Nil{} : T.Touches()}
      {==}

def ended(+zs: Zo.Zones(), +m: Nat, +vs: Vs(), +cs: Mm.Buffers, +n: Nat, +ws: Vs(), +ds: Mm.Buffers, +r: S.Vars.has(ws, Ma.Run(), 0), h: Near(zs, m, vs, cs, n, ws, ds)) -> Zo.Inside(Loop(m, vs, cs), zs):
  over(zs, m, vs, cs, n, ws, ds, h, (%Equal.sym(T.Touches(), Loop(n, ws, ds), Nil{}, stop(n, ws, ds, r)) : Zo.Inside(_, zs); Unit{}))

# A pass
# ------

def Of(+c: Sh.Code, +vs: Vs(), +u: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, 0, 0, 0, vs, u)

# in the stage 0 a pass touches what the turn touches
def turn(+vs: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 0)) -> {Of(G.Group.pass(), vs, u) == Of(G.Group.turn(), vs, u) : T.Touches()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, h) : {T.Next(_, x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(Bp.Rest(), vs, u), Of(G.Group.turn(), vs, u)),
      T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => cs => Nil{}))) == Of(G.Group.turn(), vs, u) : T.Touches()}
  %Equal.sym(T.Touches(), T.After(Bp.Turn(vs, u), ws => cs => Nil{}), Nil{}, none(Bp.Turn(vs, u))) : {T.Both(Of(G.Group.turn(), vs, u), _) == Of(G.Group.turn(), vs, u) : T.Touches()}
  all(Of(G.Group.turn(), vs, u))

def pick.of(z: Bool, +a: Sh.Code, +b: Sh.Code, +vs: Vs(), +u: Mm.Buffers) -> {T.Both(Bool.pick(T.Touches(), U32.is_ne(Me.Bit(z), 0), Of(a, vs, u), Of(b, vs, u)), T.After(Bool.pick(Mst(), U32.is_ne(Me.Bit(z), 0), Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)), ws => cs => Nil{})) ==
    Bool.pick(T.Touches(), z, Of(a, vs, u), Of(b, vs, u)) : T.Touches()}:
  match z:
    case True{}:
      %Equal.sym(T.Touches(), T.After(Me.Code.run(a, 0, 0, 0, vs, u), ws => cs => Nil{}), Nil{}, none(Me.Code.run(a, 0, 0, 0, vs, u))) : {T.Both(Of(a, vs, u), _) == Of(a, vs, u) : T.Touches()}
      all(Of(a, vs, u))
    case False{}:
      %Equal.sym(T.Touches(), T.After(Me.Code.run(b, 0, 0, 0, vs, u), ws => cs => Nil{}), Nil{}, none(Me.Code.run(b, 0, 0, 0, vs, u))) : {T.Both(Of(b, vs, u), _) == Of(b, vs, u) : T.Touches()}
      all(Of(b, vs, u))

def pick(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +vs: Vs(), +u: Mm.Buffers, +z: Bool, +h: {Me.Exp.eval(t, 0, vs, u) == Some{Me.Bit(z)} : Maybe<&2, U32>}, +f: {T.Exp.touches(t, 0, vs, u) == Nil{} : T.Touches()}) -> {Of(Sh.Code.if{t, a, b, Ma.End()}, vs, u) == Bool.pick(T.Touches(), z, Of(a, vs, u), Of(b, vs, u)) : T.Touches()}:
  %Equal.sym(T.Touches(), T.Exp.touches(t, 0, vs, u), Nil{}, f) : {T.Both(_, T.Next(Me.Exp.eval(t, 0, vs, u), x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, vs, u), Of(b, vs, u)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)), ws => cs => Nil{})))) == Bool.pick(T.Touches(), z, Of(a, vs, u), Of(b, vs, u)) : T.Touches()}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, vs, u), Some{Me.Bit(z)}, h) : {T.Next(_, x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, vs, u), Of(b, vs, u)), T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, vs, u), Me.Code.run(b, 0, 0, 0, vs, u)), ws => cs => Nil{}))) == Bool.pick(T.Touches(), z, Of(a, vs, u), Of(b, vs, u)) : T.Touches()}
  pick.of(z, a, b, vs, u)

def learn.in(+vs: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 12)) -> {Of(G.Group.pass(), vs, u) == Of(Bp.Rest(), vs, u) : T.Touches()}:
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{12}, h) : {T.Next(_, x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(Bp.Rest(), vs, u), Of(G.Group.turn(), vs, u)),
      T.After(Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u), Bp.Turn(vs, u)), ws => cs => Nil{}))) == Of(Bp.Rest(), vs, u) : T.Touches()}
  +q = Me.Code.run(Bp.Rest(), 0, 0, 0, vs, u)
  %Equal.sym(T.Touches(), T.After(q, ws => cs => Nil{}), Nil{}, none(q)) : {T.Both(Of(Bp.Rest(), vs, u), _) == Of(Bp.Rest(), vs, u) : T.Touches()}
  all(Of(Bp.Rest(), vs, u))

# and in the stage 12 what a step of the walk touches
def learn(+vs: Vs(), +u: Mm.Buffers, +h: S.Vars.has(vs, G.Stage(), 12)) -> {Of(G.Group.pass(), vs, u) == Of(G.Learn.pass(), vs, u) : T.Touches()}:
  +r = Of(G.Learn.pass(), vs, u)
  Equal.trans(T.Touches(), Of(G.Group.pass(), vs, u), Of(Bp.Rest(), vs, u), r, learn.in(vs, u, h),
    Equal.trans(T.Touches(), Of(Bp.Rest(), vs, u), Of(Bp.Rest2(), vs, u), r, pick(Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Bp.Rest2(), vs, u, False{}, Bp.stage(Sh.Bin.lt{}, 9, vs, u, False{}, h, {==}), {==}),
      Equal.trans(T.Touches(), Of(Bp.Rest2(), vs, u), Of(Bp.Rest3(), vs, u), r, pick(Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Bp.Rest3(), vs, u, False{}, Bp.stage(Sh.Bin.eq{}, 9, vs, u, False{}, h, {==}), {==}),
        pick(Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), vs, u, True{}, Bp.stage(Sh.Bin.eq{}, 12, vs, u, True{}, h, {==}), {==}))))

def fair(+vs: Vs(), +u: Mm.Buffers) -> Zn.All.fair(Of(G.Group.pass(), vs, u)):
  Lz.fair(Of(G.Group.pass(), vs, u), To.Code.sites(G.Group.pass(), Nil{}), Nil{}, 0, vs, {==}, To.code(G.Group.pass(), Nil{}, 0, 0, 0, Nil{}, vs, vs, u, Lz.leaves.none(G.Group.pass()), Unit{}))

def pass.at(+two: Nat, r: Room, +vs: Vs(), +cs: Mm.Buffers, +s: Me.St, z: Sized(r, cs), +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{s} : Mst()}, +h: Yes(Fm.Touches.may(two, T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs)))) -> Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Zs(two, r)):
  match r z:
    case Room{+b, +w, +code, +arr, +mem} +z:
      Bz.code(Re.Loop(), vs, cs, s, two, b, w, code, arr, mem, z, {==}, run, h)

# LEMMA: a pass that touches what it may, on all buffers. c: what the pass is
def pass(+c: Sh.Code, +two: Nat, +r: Room, +vs: Vs(), +u: Mm.Buffers, +cs: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +s: Me.St, +f: A.Fits(two), +base: Sc.Based(vs, Gr.U(0n)), +view: S.View.of(cs, 0n, two, u), +z: Sized(r, cs), +p: {Bp.Pass(vs, u) == Some{Me.St{ws, w}} : Mst()},
  +e: {Of(G.Group.pass(), vs, u) == Of(c, vs, u) : T.Touches()}, +run: {Me.Code.run(Re.Loop(), 0, 0, 0, vs, cs) == Some{s} : Mst()}, +h: Yes(Fm.Touches.may(two, Of(c, vs, u)))) -> Zo.Inside(T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Zs(two, r)):
  pass.at(two, r, vs, cs, s, z, run, (%Equal.sym(T.Touches(), T.Code.touches(Re.Loop(), 0, 0, 0, vs, cs), Sd.Moved(Of(G.Group.pass(), vs, u), 0),
      Sd.code(G.Group.pass(), 0, 0, 0, 0, vs, u, cs, 0, Sl.Slice.size(two), ws, w, A.size.fits(two, f), Gt.pass.local(), base, view, p)) : Yes(Fm.Touches.may(two, _));
    Fm.moved(Of(G.Group.pass(), vs, u), two, fair(vs, u), (%Equal.sym(T.Touches(), Of(G.Group.pass(), vs, u), Of(c, vs, u), e) : Yes(Fm.Touches.may(two, _)); h))))

# A lane that has its turn, and stays in its zones
# ================================================
#
# The join of lanes_lane_proof.bend once more, but each law also says that its passes stay in the zones zs of the lane (Within). So one law of one kind of pass gives the next state and the touches, and the state of the lane, which can be
# used once, is enough for both. LAW lane: the lane ends with the state behind it, and all that it touched is in zs. This is One.law of ./lanes_stay_one.bend.
#
# Mine is a type, as it has the meaning of the lanes once more. It is what the owner keeps beside the state of ./lanes_lane.bend: which cells of the start the lane knows. The state of now also has the cells that a lane before this one shows in this very dispatch, and this lane must not read them.
# Seen is what is known when the lane begins: the state at the start of the dispatch, with its deal, and that the lanes before stayed in it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_start.bend as Ps
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/turn_touches.bend as Tt
import ../../Machine/proofs/lane_union.bend as Un
import ./lanes_lane_proof.bend as Lj

def Mst() -> Data:
  Maybe<&2, Me.St>

def Keep() -> Type:
  L.Here -> Zo.Zones() -> Me.St -> Type

# where the lane is
type Part is Data:
  Part.works{}
  Part.over{}
  Part.backs{}
  Part.resumes{}

def Mine() -> Type:
  Part -> Keep()

def Known() -> Type:
  L.Here -> Zo.Zones() -> Type

# The states
# ----------

# The program is right. The fact is a function, and a turn uses it twice: for what the lane does, and for what it touches
def Right(+t: N.Turn) -> Type:
  M.Right(t) & M.Right(t)

def Rights(k: Nat, +t: N.Turn) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Right(t) & Rights(p, t)

# j passes from x to y, and each one stays in zs
def Within(j: Nat, +n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones()) -> Data:
  match j:
    case 0n:
      {x == y : Me.St}
    case 1n+i:
      Hp.Ex(Me.St, z => Gc.And(Gc.And(Tt.Touches(n, x, zs), L.Pass(n, x, z)), Within(i, n, z, y, zs)))

def Works(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  L.Works(h, x) & Mine(Part.works{})(h)(zs)(x)

def Over(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  L.Over(h, x) & Mine(Part.over{})(h)(zs)(x)

def Goal(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Either<&1, &1, Works(h, zs, Mine, x), Over(h, zs, Mine, x)>

def Goes(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Within(1n+j, L.Here.n(h), x, y, zs) & Goal(h, zs, Mine, y)>>

def Backs(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  L.Backs(h, x) & Mine(Part.backs{})(h)(zs)(x)

def Resumes(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  L.Resumes(h, x) & Mine(Part.resumes{})(h)(zs)(x)

# The laws
# --------

# LAW, open: a pass with a turn, of the kind q
def Turn.law(-Mine: Mine(), +q: L.Deed) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> @+x: Me.St -> Right(L.Here.t(h)) -> Lj.In(h) -> {L.Deed.of(L.Here.n(h), x) == q : L.Deed} -> Works(h, zs, Mine, x) -> Goes(h, zs, Mine, x)

# LAW, open: the pass in which the lane decides, for the way q. Asks is as Mine, for a lane that has read the boards only
def Decide.law(-Mine: Mine(), -Asks: Keep(), +q: L.Way) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> @+x: Me.St -> Right(L.Here.t(h)) -> Lj.In(h) -> {L.Way.of(h, x) == q : L.Way} -> L.Decides(h, x) & Asks(h)(zs)(x) ->
    Sigma<&2, &1, Me.St, y => Within(1n, L.Here.n(h), x, y, zs) & Either<&1, &1, Goal(h, zs, Mine, y), Either<&1, &1, Backs(h, zs, Mine, y), Resumes(h, zs, Mine, y)>>>

# LAW, open: the passes that take the parked place back
def Back.law(-Mine: Mine()) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> @+x: Me.St -> Right(L.Here.t(h)) -> Lj.In(h) -> Backs(h, zs, Mine, x) -> Goes(h, zs, Mine, x)

# LAW, open: the turn in which a helper takes what it waited for
def Resume.law(-Mine: Mine()) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> @+x: Me.St -> Right(L.Here.t(h)) -> Lj.In(h) -> Resumes(h, zs, Mine, x) -> Goes(h, zs, Mine, x)

def Started(+h: L.Here, +zs: Zo.Zones(), -Asks: Keep()) -> Type:
  Sigma<&2, &1, Me.St, x => Gc.And(Lj.Began(h, x), Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs)) & Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Within(j, L.Here.n(h), x, y, zs) & (L.Decides(h, y) & Asks(h)(zs)(y))>>>

# LAW, open: the first code, and the passes that read the board
def Start.law(-Asks: Keep(), -Seen: Known()) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> Lj.In(h) -> Lj.Fits(h) -> M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)) -> Seen(h)(zs) -> L.Before(h, L.Here.bs(h)) -> Started(h, zs, Asks)

def Ending(+h: L.Here, +x: Me.St, +zs: Zo.Zones()) -> Data:
  Zo.Inside(T.Code.touches(L.End(), L.Here.n(h), 0, 0, C.St.vs(x), C.St.bs(x)), zs)

# LAW, open: the last code
def End.law(-Mine: Mine()) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> @+x: Me.St -> Lj.In(h) -> L.Saved(True{}, h, x) -> Mine(Part.over{})(h)(zs)(x) -> L.Rests(h, x) & Ending(h, x, zs)

def Turns(k: Nat, -Mine: Mine()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      (@+q: L.Deed -> Turn.law(Mine, q)) & Turns(p, Mine)

def Laws(k: Nat, -Mine: Mine(), -Asks: Keep(), -Seen: Known()) -> Type:
  Start.law(Asks, Seen) & End.law(Mine) & (@+q: L.Way -> Decide.law(Mine, Asks, q)) & Back.law(Mine) & Resume.law(Mine) & Turns(1n+k, Mine)

# The loop
# --------

# the loop ended at y, where the lane is done, with all passes in zs. Or it needs more passes, and each one so far had a meaning
def Ended(+k: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Gc.And(Gc.And({Lj.Loop(k, L.Here.n(h), x) == Some{y} : Mst()}, L.Stopped(L.Here.n(h), y)), Hp.Ex(Nat, i => Within(i, L.Here.n(h), x, y, zs))) & (L.Saved(True{}, h, y) & Mine(Part.over{})(h)(zs)(y))>

def Out(+k: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Either<&1, &1, Ended(k, h, zs, Mine, x), Gc.And(Lj.Fine(k, L.Here.n(h), x), {Lj.Loop(k, L.Here.n(h), x) == None{} : Mst()})>

def Next(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Either<&1, &1, Over(h, zs, Mine, x), Goes(h, zs, Mine, x)>

def next.at(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, turn: @+q: L.Deed -> Turn.law(Mine, q), right: Right(L.Here.t(h)), +i: Lj.In(h), g: Goal(h, zs, Mine, x)) -> Next(h, zs, Mine, x):
  match g:
    case Inl{w}:
      Inr{turn(L.Deed.of(L.Here.n(h), x))(h)(zs)(x)(right)(i)({==})(w)}
    case Inr{o}:
      Inl{o}

def next(j: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, +y: Me.St, +ps: Within(j, L.Here.n(h), x, y, zs), turn: @+q: L.Deed -> Turn.law(Mine, q), right: Right(L.Here.t(h)), +i: Lj.In(h), g: Goal(h, zs, Mine, y)) -> Next(h, zs, Mine, x):
  match j ps:
    case 0n +e:
      next.at(h, zs, Mine, x, turn, right, i, (%Equal.sym(Me.St, x, y, e) : Goal(h, zs, Mine, _); g))
    case 1n++j +ps:
      Inr{(j, (y, (ps, g)))}

def out.more(+p: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, +z: Me.St, +t: Tt.Touches(L.Here.n(h), x, zs), +g: L.Pass(L.Here.n(h), x, z), o: Out(p, h, zs, Mine, z)) -> Out(1n+p, h, zs, Mine, x):
  match o:
    case Inl{Tuple{+y, Tuple{Tuple{Tuple{+e, +s}, Tuple{+i, +w}}, r}}}:
      Inl{(y, (((Equal.trans(Mst(), Lj.Loop(1n+p, L.Here.n(h), x), Lj.Loop(p, L.Here.n(h), z), Some{y}, Lj.loop.more(p, L.Here.n(h), x, z, g), e), s), (1n+i, (z, ((t, g), w)))), r))}
    case Inr{Tuple{+f, +e}}:
      Inr{(Lj.fine.more(p, L.Here.n(h), x, z, g, f), Equal.trans(Mst(), Lj.Loop(1n+p, L.Here.n(h), x), Lj.Loop(p, L.Here.n(h), z), None{}, Lj.loop.more(p, L.Here.n(h), x, z, g), e))}

def over(+k: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, o: Over(h, zs, Mine, x)) -> Out(k, h, zs, Mine, x):
  ((+s, r), m) = o
  Inl{(x, (((Lj.loop.ends(k, L.Here.n(h), x, s), s), (0n, {==})), (r, m)))}

def walk(k: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, turns: Turns(k, Mine), rights: Rights(k, L.Here.t(h)), +i: Lj.In(h), o: Next(h, zs, Mine, x)) -> Out(k, h, zs, Mine, x):
  match k turns rights o:
    case 0n _ _ Inl{a}:
      over(0n, h, zs, Mine, x, a)
    case 1n++p _ _ Inl{a}:
      over(1n+p, h, zs, Mine, x, a)
    case 0n _ _ Inr{Tuple{_, Tuple{_, Tuple{Tuple{+z, Tuple{Tuple{_, +g}, _}}, _}}}}:
      Inr{Lj.loop.none(L.Here.n(h), x, z, g)}
    case 1n++p Tuple{one, laws} Tuple{right, rights} Inr{Tuple{+j, Tuple{+y, Tuple{Tuple{+z, Tuple{Tuple{+t, +g}, +ps}}, goal}}}}:
      out.more(p, h, zs, Mine, x, z, t, g, walk(p, h, zs, Mine, z, laws, rights, i, next(j, h, zs, Mine, z, y, ps, one, right, i, goal)))

def ended(+k: Nat, +h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, ends: Lj.Fine(k, L.Here.n(h), x) -> S.Yes(Maybe.is_some(&2, Me.St, Lj.Loop(k, L.Here.n(h), x))), o: Out(k, h, zs, Mine, x)) -> Ended(k, h, zs, Mine, x):
  match o:
    case Inl{r}:
      r
    case Inr{Tuple{+f, +e}}:
      K.ff(Ended(k, h, zs, Mine, x), (%e : S.Yes(Maybe.is_some(&2, Me.St, _)); ends(f)))

# What the loop touches
# ---------------------

# from the passes one after the other to those of the loop
def each.pass(+k: Nat, +n: U32, +zs: Zo.Zones(), x: Me.St, z: Me.St, +t: Tt.Touches(n, x, zs), h: L.Pass(n, x, z), r: Un.Each(k, Pa.Pass(), n, C.St.vs(z), C.St.bs(z), zs)) -> Un.Each(1n+k, Pa.Pass(), n, C.St.vs(x), C.St.bs(x), zs):
  match x z t h r:
    case Me.St{+vs, +bs} Me.St{+ws, +ds} t Tuple{Tuple{+a, Tuple{+e, +ne}}, +q} r:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{a}, e) : Un.On(_, K.P2(Zo.Inside(T.Code.touches(Pa.Pass(), n, 0, 0, vs, bs), zs), Un.Then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), us => cs => Un.Each(k, Pa.Pass(), n, us, cs, zs))))
      %Equal.sym(Bool, U32.is_ne(a, 0), True{}, ne) : Un.If(_, K.P2(Zo.Inside(T.Code.touches(Pa.Pass(), n, 0, 0, vs, bs), zs), Un.Then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), us => cs => Un.Each(k, Pa.Pass(), n, us, cs, zs))))
      (t, (%Equal.sym(Mst(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), Some{Me.St{ws, ds}}, q) : Un.Then(_, us => cs => Un.Each(k, Pa.Pass(), n, us, cs, zs)); r))

def each.stop(k: Nat, +n: U32, +zs: Zo.Zones(), x: Me.St, h: L.Stopped(n, x)) -> Un.Each(k, Pa.Pass(), n, C.St.vs(x), C.St.bs(x), zs):
  match k x h:
    case 0n _ _:
      Unit{}
    case 1n++p Me.St{+vs, +bs} +e:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Run(), 0), Some{0}, e) : Un.On(_, K.P2(Zo.Inside(T.Code.touches(Pa.Pass(), n, 0, 0, vs, bs), zs), Un.Then(Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs), us => cs => Un.Each(p, Pa.Pass(), n, us, cs, zs))))
      Unit{}

# LEMMA
def each(i: Nat, +k: Nat, +n: U32, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, w: Within(i, n, x, y, zs), +s: L.Stopped(n, y)) -> Un.Each(k, Pa.Pass(), n, C.St.vs(x), C.St.bs(x), zs):
  match i k w:
    case _ 0n _:
      Unit{}
    case 0n +k +e:
      %Equal.sym(Me.St, x, y, e) : Un.Each(k, Pa.Pass(), n, C.St.vs(_), C.St.bs(_), zs)
      each.stop(k, n, zs, y, s)
    case 1n++j 1n++p Tuple{+z, Tuple{Tuple{+t, g}, +ws}}:
      each.pass(p, n, zs, x, z, t, g, each(j, p, n, zs, z, y, ws, s))

# The whole lane
# --------------

def Whole(+h: L.Here, +zs: Zo.Zones()) -> Type:
  Lj.Whole(h) & Zo.Inside(T.Touched(G.Group.shader(), M.Vars(L.Here.d(h)), M.Disp.k(L.Here.d(h)), L.Here.n(h), L.Here.bs(h)), zs)

# the first code goes to x, the loop to y
def parts(x: Me.St, y: Me.St, +k: Nat, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +zs: Zo.Zones(), +e1: {Me.Code.run(Pa.Start(), n, 0, 0, vs, m) == Some{x} : Mst()}, +e2: {Lj.Loop(k, n, x) == Some{y} : Mst()}, a: Zo.Inside(T.Code.touches(Pa.Start(), n, 0, 0, vs, m), zs),
  b: Un.Each(k, Pa.Pass(), n, C.St.vs(x), C.St.bs(x), zs), c: Zo.Inside(T.Code.touches(L.End(), n, 0, 0, C.St.vs(y), C.St.bs(y)), zs)) -> Un.Parts(Pa.Start(), Pa.Pass(), L.End(), vs, k, n, m, zs):
  match x y e1 e2 a b c:
    case Me.St{+us, +cs} Me.St{+ws, +ds} +e1 +e2 a b c:
      (a, ((%Equal.sym(Mst(), Me.Code.run(Pa.Start(), n, 0, 0, vs, m), Some{Me.St{us, cs}}, e1) : Un.Then(_, ws => bs => Un.Each(k, Pa.Pass(), n, ws, bs, zs)); b),
        (%Equal.sym(Mst(), Me.Code.run(Pa.Start(), n, 0, 0, vs, m), Some{Me.St{us, cs}}, e1) : Un.Then(Me.St.then(_, ws => bs => Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, ws, bs)), ws => bs => Zo.Inside(T.Code.touches(L.End(), n, 0, 0, ws, bs), zs));
          %Equal.sym(Mst(), Lo.Loop.run(k, Pa.Test(), Pa.Pass(), n, us, cs), Some{Me.St{ws, ds}}, e2) : Un.Then(_, ws => bs => Zo.Inside(T.Code.touches(L.End(), n, 0, 0, ws, bs), zs)); c)))

def rests(+h: L.Here, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, +i: Nat, +e: Lj.Began(h, x), a: Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), +e2: {Lj.Loop(M.Disp.k(L.Here.d(h)), L.Here.n(h), x) == Some{y} : Mst()}, +s: L.Stopped(L.Here.n(h), y),
  w: Within(i, L.Here.n(h), x, y, zs), r: L.Rests(h, y) & Ending(h, y, zs)) -> Whole(h, zs):
  (st, c) = r
  +k = M.Disp.k(L.Here.d(h))
  +n = L.Here.n(h)
  (Lj.rested(h, x, y, e, e2, st), Un.lane(M.Vars(L.Here.d(h)), k, n, L.Here.bs(h), zs, parts(x, y, k, n, M.Vars(L.Here.d(h)), L.Here.bs(h), zs, e, e2, a, each(i, k, n, zs, x, y, w, s), c)))

def after(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, end: End.law(Mine), +i: Lj.In(h), +e: Lj.Began(h, x), a: Zo.Inside(T.Code.touches(Pa.Start(), L.Here.n(h), 0, 0, M.Vars(L.Here.d(h)), L.Here.bs(h)), zs), o: Ended(M.Disp.k(L.Here.d(h)), h, zs, Mine, x)) -> Whole(h, zs):
  (+y, (((+e2, +s), (+j, w)), (r, m))) = o
  rests(h, zs, x, y, j, e, a, e2, s, w, end(h)(zs)(y)(i)(r)(m))

# Before the turns
# ----------------

def append(a: Nat, +b: Nat, +n: U32, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, +z: Me.St, p: Within(a, n, x, y, zs), +q: Within(b, n, y, z, zs)) -> Within(Nat.add(a, b), n, x, z, zs):
  match a p:
    case 0n +e:
      %Equal.sym(Me.St, x, y, e) : Within(b, n, _, z, zs)
      q
    case 1n++a Tuple{+u, Tuple{g, p}}:
      (u, (g, append(a, b, n, zs, u, y, z, p, q)))

# the lane is at x, and works on from some later state, or it is done there
def Then(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St) -> Type:
  Sigma<&2, &1, Nat, j => Sigma<&2, &1, Me.St, y => Within(j, L.Here.n(h), x, y, zs) & Goal(h, zs, Mine, y)>>

def went(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +j: Nat, +x: Me.St, +y: Me.St, +ps: Within(j, L.Here.n(h), x, y, zs), g: Goes(h, zs, Mine, y)) -> Then(h, zs, Mine, x):
  (+i, (+z, (+qs, goal))) = g
  (Nat.add(j, 1n+i), (z, (append(j, 1n+i, L.Here.n(h), zs, x, y, z, ps, qs), goal)))

def decided(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +j: Nat, +x: Me.St, +y: Me.St, +ps: Within(j, L.Here.n(h), x, y, zs), back: Back.law(Mine), resume: Resume.law(Mine), right: Right(L.Here.t(h)), +i: Lj.In(h),
  g: Sigma<&2, &1, Me.St, z => Within(1n, L.Here.n(h), y, z, zs) & Either<&1, &1, Goal(h, zs, Mine, z), Either<&1, &1, Backs(h, zs, Mine, z), Resumes(h, zs, Mine, z)>>>) -> Then(h, zs, Mine, x):
  match g:
    case Tuple{+z, Tuple{+p, Inl{goal}}}:
      (Nat.add(j, 1n), (z, (append(j, 1n, L.Here.n(h), zs, x, y, z, ps, p), goal)))
    case Tuple{+z, Tuple{+p, Inr{Inl{b}}}}:
      went(h, zs, Mine, Nat.add(j, 1n), x, z, append(j, 1n, L.Here.n(h), zs, x, y, z, ps, p), back(h)(zs)(z)(right)(i)(b))
    case Tuple{+z, Tuple{+p, Inr{Inr{b}}}}:
      went(h, zs, Mine, Nat.add(j, 1n), x, z, append(j, 1n, L.Here.n(h), zs, x, y, z, ps, p), resume(h)(zs)(z)(right)(i)(b))

def begins(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), +x: Me.St, turn: @+q: L.Deed -> Turn.law(Mine, q), right: Right(L.Here.t(h)), +i: Lj.In(h), g: Then(h, zs, Mine, x)) -> Next(h, zs, Mine, x):
  (+j, (+y, (+ps, goal))) = g
  next(j, h, zs, Mine, x, y, ps, turn, right, i, goal)

def from.start(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), -Asks: Keep(), end: End.law(Mine), decide: @+q: L.Way -> Decide.law(Mine, Asks, q), back: Back.law(Mine), resume: Resume.law(Mine), turns: Turns(1n+M.Disp.k(L.Here.d(h)), Mine), rights: Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)), +i: Lj.In(h), +f: Lj.Fits(h), o: Started(h, zs, Asks)) ->
  Whole(h, zs):
  match turns rights o:
    case Tuple{one, laws} Tuple{r1, Tuple{r2, Tuple{r3, rights}}} Tuple{+x, Tuple{Tuple{+e, a}, Tuple{+j, Tuple{+y, Tuple{+ps, g}}}}}:
      after(h, zs, Mine, x, end, i, e, a, ended(M.Disp.k(L.Here.d(h)), h, zs, Mine, x, +g => Lj.fits.ends(L.Here.t(h), L.Here.d(h), L.Here.l(h), L.Here.bs(h), x, f, e, g),
        walk(M.Disp.k(L.Here.d(h)), h, zs, Mine, x, laws, rights, i, begins(h, zs, Mine, x, one, r3, i, decided(h, zs, Mine, j, x, y, ps, back, resume, r2, i, decide(L.Way.of(h, y))(h)(zs)(y)(r1)(i)({==})(g))))))

# LAW. One lane: it ends with the state behind it, and all that it touched is in zs
def One.law(-Seen: Known()) -> Type:
  @+h: L.Here -> @+zs: Zo.Zones() -> Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)) -> Lj.In(h) -> Lj.Fits(h) -> M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)) -> Seen(h)(zs) -> L.Before(h, L.Here.bs(h)) -> Whole(h, zs)

def lane.at(+h: L.Here, +zs: Zo.Zones(), -Mine: Mine(), -Asks: Keep(), -Seen: Known(), laws: Laws(M.Disp.k(L.Here.d(h)), Mine, Asks, Seen), rights: Rights(3n+M.Disp.k(L.Here.d(h)), L.Here.t(h)), +i: Lj.In(h), +f: Lj.Fits(h), +y: M.Ready(L.Here.l(h), L.Here.two(h), L.Here.bs(h)), seen: Seen(h)(zs), mid: L.Before(h, L.Here.bs(h))) -> Whole(h, zs):
  (start, (end, (decide, (back, (resume, turns))))) = laws
  from.start(h, zs, Mine, Asks, end, decide, back, resume, turns, rights, i, f, start(h)(zs)(i)(f)(y)(seen)(mid))

def lane(-Mine: Mine(), -Asks: Keep(), -Seen: Known(), laws: @+k: Nat -> Laws(k, Mine, Asks, Seen)) -> One.law(Seen):
  +h => +zs => rights => +i => +f => +y => seen => mid => lane.at(h, zs, Mine, Asks, Seen, laws(M.Disp.k(L.Here.d(h))), rights, i, f, y, seen, mid)

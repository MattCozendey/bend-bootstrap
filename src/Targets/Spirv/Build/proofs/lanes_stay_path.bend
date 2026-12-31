# A lane stays in some zones, from one working state to the next
# ==============================================================
#
# The laws of ./lanes_lane.bend go from a state in which the lane works to the next one, or to one in which it is done, in one pass or more. Here each of these passes also stays in the zones zs (Within). LEMMA lane: from such a law, and one
# on the first code and one on the last, the whole lane stays in zs (../../Machine/proofs/lane_passes.bend). W: the lane works, E: it is done.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/lane_union.bend as Un
import ../../Machine/proofs/lane_passes.bend as Lp
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_lane.bend as L

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Fact() -> Type:
  Me.St -> Type

# as L.Passes, and each pass stays in zs
def Within(j: Nat, +n: U32, +x: Me.St, +y: Me.St, +zs: Zo.Zones()) -> Data:
  match j:
    case 0n:
      {x == y : Me.St}
    case 1n+i:
      Hp.Ex(Me.St, z => Gc.And(Gc.And(Tt.Touches(n, x, zs), L.Pass(n, x, z)), Within(i, n, z, y, zs)))

def Goal(-W: Fact(), -E: Fact(), +y: Me.St) -> Type:
  Either<&1, &1, W(y), E(y)>

def Way(+j: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St) -> Type:
  Sigma<&2, &1, Me.St, y => Within(j, n, x, y, zs) & Goal(W, E, y)>

# one pass or more
def Step.law(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones()) -> Type:
  @+x: Me.St -> W(x) -> Sigma<&2, &1, Nat, j => Way(1n+j, W, E, n, zs, x)>

# a lane that is done does not run
def Done.law(-E: Fact()) -> Type:
  @+x: Me.St -> E(x) -> {Me.At(U32, C.St.vs(x), Ma.Run(), 0) == Some{0} : Mu()}

# one that works does
def Runs.law(-W: Fact()) -> Type:
  @+x: Me.St -> W(x) -> {Me.At(U32, C.St.vs(x), Ma.Run(), 0) == Some{1} : Mu()}

def End.law(-E: Fact(), +n: U32, +zs: Zo.Zones()) -> Type:
  @+x: Me.St -> E(x) -> Zo.Inside(T.Code.touches(Un.End(), n, 0, 0, C.St.vs(x), C.St.bs(x)), zs)

# somewhere on the way from one state to the next
def On(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones()) -> Lp.Fact():
  vs => m => Sigma<&2, &1, Nat, j => Way(j, W, E, n, zs, Me.St{vs, m})>

def Uses(k: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      (Step.law(W, E, n, zs) & Done.law(E)) & Uses(p, W, E, n, zs)

# One pass
# --------

def Passed(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St) -> Type:
  Zo.Inside(Tt.Of(n, x), zs) & Lp.Ends(L.Run(G.Group.slice(G.Group.pass()), n, x), On(W, E, n, zs))

def there(z: Me.St, +i: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), h: Way(i, W, E, n, zs, z)) -> Lp.Ends(Some{z}, On(W, E, n, zs)):
  match z:
    case Me.St{+ws, +ds}:
      (i, h)

def first.of(+i: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, +y: Me.St, w: Within(1n+i, n, x, y, zs), g: Goal(W, E, y)) -> Passed(W, E, n, zs, x):
  (+z, ((t, (_, +e)), rest)) = w
  (t, (%Equal.sym(Mst(), L.Run(G.Group.slice(G.Group.pass()), n, x), Some{z}, e) : Lp.Ends(_, On(W, E, n, zs)); there(z, i, W, E, n, zs, (y, (rest, g)))))

def first(+i: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, h: Way(1n+i, W, E, n, zs, x)) -> Passed(W, E, n, zs, x):
  (+y, (w, g)) = h
  first.of(i, W, E, n, zs, x, y, w, g)

def next(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, h: Sigma<&2, &1, Nat, j => Way(1n+j, W, E, n, zs, x)>) -> Passed(W, E, n, zs, x):
  (+j, w) = h
  first(j, W, E, n, zs, x, w)

# the lane runs, so it is not done
def runs.no(-G: Type, +vs: Lp.Vs(), g: Lp.Goes(vs), e: {Me.At(U32, vs, Ma.Run(), 0) == Some{0} : Mu()}) -> G:
  (+y, (+a, +ne)) = g
  +q : {y == 0 : U32} = K.some.inj(U32, y, 0, Equal.trans(Mu(), Some{y}, Me.At(U32, vs, Ma.Run(), 0), Some{0}, Equal.sym(Mu(), Me.At(U32, vs, Ma.Run(), 0), Some{y}, a), e))
  K.ff(G, (%q : {U32.is_ne(_, 0) == True{} : Bool}; ne))

def goal(+x: Me.St, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +r: Lp.Goes(C.St.vs(x)), step: Step.law(W, E, n, zs), done: Done.law(E), g: Goal(W, E, x)) -> Passed(W, E, n, zs, x):
  match g:
    case Inl{w}:
      next(W, E, n, zs, x, step(x)(w))
    case Inr{e}:
      runs.no(Passed(W, E, n, zs, x), C.St.vs(x), r, done(x)(e))

def pass.of(j: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, +r: Lp.Goes(C.St.vs(x)), step: Step.law(W, E, n, zs), done: Done.law(E), h: Way(j, W, E, n, zs, x)) -> Passed(W, E, n, zs, x):
  match j h:
    case 0n Tuple{+y, Tuple{+e, g}}:
      goal(x, W, E, n, zs, r, step, done, (%Equal.sym(Me.St, x, y, e) : Goal(W, E, _); g))
    case 1n++i h:
      first(i, W, E, n, zs, x, h)

def pass.at(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, +r: Lp.Goes(C.St.vs(x)), step: Step.law(W, E, n, zs), done: Done.law(E), h: Sigma<&2, &1, Nat, j => Way(j, W, E, n, zs, x)>) -> Passed(W, E, n, zs, x):
  (+j, w) = h
  pass.of(j, W, E, n, zs, x, r, step, done, w)

def pass(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), step: Step.law(W, E, n, zs), done: Done.law(E)) -> Lp.Pass.law(On(W, E, n, zs), G.Group.slice(G.Group.pass()), n, zs):
  +vs => +m => +r => h => pass.at(W, E, n, zs, Me.St{vs, m}, r, step, done, h)

def passes(k: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), uses: Uses(k, W, E, n, zs)) -> Lp.Uses(k, On(W, E, n, zs), G.Group.slice(G.Group.pass()), n, zs):
  match k uses:
    case 0n _:
      Unit{}
    case 1n++p Tuple{Tuple{step, done}, more}:
      (pass(W, E, n, zs, step, done), passes(p, W, E, n, zs, more))

# The end
# -------

def Last(+n: U32, +zs: Zo.Zones(), +x: Me.St) -> Data:
  Zo.Inside(T.Code.touches(Un.End(), n, 0, 0, C.St.vs(x), C.St.bs(x)), zs)

def stop.goal(+x: Me.St, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +s: {Me.At(U32, C.St.vs(x), Ma.Run(), 0) == Some{0} : Mu()}, runs: Runs.law(W), end: End.law(E, n, zs), g: Goal(W, E, x)) -> Last(n, zs, x):
  match g:
    case Inl{w}:
      runs.no(Last(n, zs, x), C.St.vs(x), (1, (runs(x)(w), {==})), s)
    case Inr{e}:
      end(x)(e)

def tested(+n: U32, +x: Me.St, +z: Me.St, h: L.Pass(n, x, z)) -> Lp.Goes(C.St.vs(x)):
  ((+a, (e, ne)), _) = h
  (a, (e, ne))

def stop.of(j: Nat, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, +s: {Me.At(U32, C.St.vs(x), Ma.Run(), 0) == Some{0} : Mu()}, runs: Runs.law(W), end: End.law(E, n, zs), h: Way(j, W, E, n, zs, x)) -> Last(n, zs, x):
  match j h:
    case 0n Tuple{+y, Tuple{+e, g}}:
      stop.goal(x, W, E, n, zs, s, runs, end, (%Equal.sym(Me.St, x, y, e) : Goal(W, E, _); g))
    case 1n+_ Tuple{_, Tuple{Tuple{+z, Tuple{Tuple{_, p}, _}}, _}}:
      runs.no(Last(n, zs, x), C.St.vs(x), tested(n, x, z, p), s)

def stop.at(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), +x: Me.St, runs: Runs.law(W), end: End.law(E, n, zs), h: {Me.At(U32, C.St.vs(x), Ma.Run(), 0) == Some{0} : Mu()} & Sigma<&2, &1, Nat, j => Way(j, W, E, n, zs, x)>) -> Last(n, zs, x):
  (+s, (+j, w)) = h
  stop.of(j, W, E, n, zs, x, s, runs, end, w)

def last(-W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), runs: Runs.law(W), end: End.law(E, n, zs)) -> Lp.Last.law(On(W, E, n, zs), n, zs):
  +vs => +m => h => stop.at(W, E, n, zs, Me.St{vs, m}, runs, end, h)

# The lane
# --------

# the first code stays in zs, and from there the lane is on its way to a working state
def First(-W: Fact(), -E: Fact(), +n: U32, +vs: Lp.Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  Sigma<&2, &1, Me.St, x => Gc.And({Me.Code.run(Un.Begin(), n, 0, 0, vs, m) == Some{x} : Mst()}, Zo.Inside(T.Code.touches(Un.Begin(), n, 0, 0, vs, m), zs)) & Sigma<&2, &1, Nat, j => Way(j, W, E, n, zs, x)>>

def begin(x: Me.St, -W: Fact(), -E: Fact(), +n: U32, +zs: Zo.Zones(), h: Sigma<&2, &1, Nat, j => Way(j, W, E, n, zs, x)>) -> Lp.Ends(Some{x}, On(W, E, n, zs)):
  match x:
    case Me.St{+ws, +ds}:
      h

def firsts(-W: Fact(), -E: Fact(), +n: U32, +vs: Lp.Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), h: First(W, E, n, vs, m, zs)) -> Lp.First.law(On(W, E, n, zs), n, vs, m, zs):
  (+x, ((+e, i), w)) = h
  (i, (%Equal.sym(Mst(), Me.Code.run(Un.Begin(), n, 0, 0, vs, m), Some{x}, e) : Lp.Ends(_, On(W, E, n, zs)); begin(x, W, E, n, zs, w)))

# LEMMA. k: the most passes
def lane(-W: Fact(), -E: Fact(), +n: U32, +vs: Lp.Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), +k: Nat, start: First(W, E, n, vs, m, zs), uses: Uses(k, W, E, n, zs), runs: Runs.law(W), end: End.law(E, n, zs)) -> Zo.Inside(T.Touched(G.Group.shader(), vs, k, n, m), zs):
  Lp.lane(On(W, E, n, zs), vs, k, n, m, zs, firsts(W, E, n, vs, m, zs, start), passes(k, W, E, n, zs, uses), last(W, E, n, zs, runs, end))

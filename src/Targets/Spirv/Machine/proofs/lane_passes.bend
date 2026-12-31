# A lane stays in some zones, pass by pass
# ========================================
#
# ./lane_union.bend asks for each pass from where the one before it ended. Here that place is known only by a fact J, which a pass keeps: what the owner of a kind of pass proves. LEMMA lane: when the first code stays in the zones zs and
# leaves J, a pass from J stays in zs and leaves J, and the last code from J, when the lane has stopped, stays in zs, then the whole lane does. J is a Type, so a law is taken once for each pass (Uses).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./zones.bend as Zo
import ./lane_union.bend as Un

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Fact() -> Type:
  Vs() -> Mm.Buffers -> Type

# J of the state that the run leaves, when it ends
def Ends(m: Mst(), J: Fact()) -> Type:
  match m:
    case Some{Me.St{+ws, +bs}}:
      J(ws)(bs)
    case None{}:
      Unit

# the lane still runs
def Goes(+vs: Vs()) -> Data:
  Sigma<&2, &2, U32, y => K.P2({Me.At(U32, vs, Ma.Run(), 0) == Some{y} : Mu()}, {U32.is_ne(y, 0) == True{} : Bool})>

# the lane has stopped, and J holds
def Stops(-J: Fact()) -> Fact():
  vs => m => {Me.At(U32, vs, Ma.Run(), 0) == Some{0} : Mu()} & J(vs)(m)

# the law of a pass b of the lane n
def Pass.law(-J: Fact(), +b: Sh.Code, +n: U32, +zs: Zo.Zones()) -> Type:
  @+vs: Vs() -> @+m: Mm.Buffers -> Goes(vs) -> J(vs)(m) -> Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs) & Ends(Me.Code.run(b, n, 0, 0, vs, m), J)

def Uses(k: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +zs: Zo.Zones()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Pass.law(J, b, n, zs) & Uses(p, J, b, n, zs)

# The loop
# --------

def not.not(b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Walked(+k: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  Un.Each(k, b, n, vs, m, zs) & Ends(Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, vs, m), Stops(J))

# as Walked with 1 + p passes, where the lane runs on when q is not 0, and its pass gives r
def Step(+q: Mu(), +r: Mst(), +p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  Un.On(q, K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Un.Then(r, ws => bs => Un.Each(p, b, n, ws, bs, zs)))) &
    Ends(Maybe.bind(&2, U32, Me.St, q, x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(r, ws => ds => Lo.Loop.run(p, Ma.V(Ma.Run()), b, n, ws, ds)), Some{Me.St{vs, m}})), Stops(J))

def Rest(+p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +zs: Zo.Zones()) -> Type:
  @+ws: Vs() -> @+ds: Mm.Buffers -> J(ws)(ds) -> Walked(p, J, b, n, ws, ds, zs)

def zero(+y: U32, h: {U32.is_ne(y, 0) == False{} : Bool}) -> {y == 0 : U32}:
  Q.eq.of(y, 0, Equal.trans(Bool, U32.is_eq(y, 0), Bool.not(U32.is_ne(y, 0)), True{}, Equal.sym(Bool, Bool.not(Bool.not(U32.is_eq(y, 0))), U32.is_eq(y, 0), not.not(U32.is_eq(y, 0))), (%Equal.sym(Bool, U32.is_ne(y, 0), False{}, h) : {Bool.not(_) == True{} : Bool}; {==})))

def stopped(+y: U32, -J: Fact(), +vs: Vs(), +m: Mm.Buffers, +a: {Me.At(U32, vs, Ma.Run(), 0) == Some{y} : Mu()}, +e: {U32.is_ne(y, 0) == False{} : Bool}, j: J(vs)(m)) -> Stops(J)(vs)(m):
  ((%zero(y, e) : {Me.At(U32, vs, Ma.Run(), 0) == Some{_} : Mu()}; a), j)

def stop.if(c: Bool, +y: U32, -J: Fact(), +vs: Vs(), +m: Mm.Buffers, +a: {Me.At(U32, vs, Ma.Run(), 0) == Some{y} : Mu()}, +e: {U32.is_ne(y, 0) == c : Bool}, j: J(vs)(m)) -> Ends(Bool.pick(Mst(), c, None{}, Some{Me.St{vs, m}}), Stops(J)):
  match c:
    case True{}:
      Unit{}
    case False{}:
      stopped(y, J, vs, m, a, e, j)

def stop(q: Mu(), -J: Fact(), +vs: Vs(), +m: Mm.Buffers, +a: {Me.At(U32, vs, Ma.Run(), 0) == q : Mu()}, j: J(vs)(m)) -> Ends(Maybe.bind(&2, U32, Me.St, q, x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}})), Stops(J)):
  match q:
    case None{}:
      Unit{}
    case Some{+y}:
      stop.if(U32.is_ne(y, 0), y, J, vs, m, a, {==}, j)

# the pass is done
def After(+r: Mst(), +p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Un.Then(r, ws => bs => Un.Each(p, b, n, ws, bs, zs))) & Ends(Me.St.then(r, ws => ds => Lo.Loop.run(p, Ma.V(Ma.Run()), b, n, ws, ds)), Stops(J))

def joined(+p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), +ws: Vs(), +ds: Mm.Buffers, i: Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), h: Walked(p, J, b, n, ws, ds, zs)) -> After(Some{Me.St{ws, ds}}, p, J, b, n, vs, m, zs):
  (e, x) = h
  ((i, e), x)

def after(r: Mst(), +p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), i: Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), e: Ends(r, J), go: Rest(p, J, b, n, zs)) -> After(r, p, J, b, n, vs, m, zs):
  match r e:
    case None{} _:
      ((i, Unit{}), Unit{})
    case Some{Me.St{+ws, +ds}} j:
      joined(p, J, b, n, vs, m, zs, ws, ds, i, go(ws)(ds)(j))

def one(+p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), h: Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs) & Ends(Me.Code.run(b, n, 0, 0, vs, m), J), go: Rest(p, J, b, n, zs)) -> After(Me.Code.run(b, n, 0, 0, vs, m), p, J, b, n, vs, m, zs):
  (i, e) = h
  after(Me.Code.run(b, n, 0, 0, vs, m), p, J, b, n, vs, m, zs, i, e, go)

def step.if(c: Bool, +y: U32, +p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), +e: {U32.is_ne(y, 0) == c : Bool}, +a: {Me.At(U32, vs, Ma.Run(), 0) == Some{y} : Mu()}, rule: Pass.law(J, b, n, zs), j: J(vs)(m), go: Rest(p, J, b, n, zs)) ->
  Un.If(c, K.P2(Zo.Inside(T.Code.touches(b, n, 0, 0, vs, m), zs), Un.Then(Me.Code.run(b, n, 0, 0, vs, m), ws => bs => Un.Each(p, b, n, ws, bs, zs)))) &
    Ends(Bool.pick(Mst(), c, Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, Ma.V(Ma.Run()), b, n, ws, ds)), Some{Me.St{vs, m}}), Stops(J)):
  match c:
    case True{}:
      one(p, J, b, n, vs, m, zs, rule(vs)(m)((y, (a, e)))(j), go)
    case False{}:
      (Unit{}, stopped(y, J, vs, m, a, e, j))

def step(q: Mu(), +p: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), +a: {Me.At(U32, vs, Ma.Run(), 0) == q : Mu()}, rule: Pass.law(J, b, n, zs), j: J(vs)(m), go: Rest(p, J, b, n, zs)) -> Step(q, Me.Code.run(b, n, 0, 0, vs, m), p, J, b, n, vs, m, zs):
  match q:
    case None{}:
      (Unit{}, Unit{})
    case Some{+y}:
      step.if(U32.is_ne(y, 0), y, p, J, b, n, vs, m, zs, {==}, a, rule, j, go)

# LEMMA
def walk(k: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones(), uses: Uses(k, J, b, n, zs), j: J(vs)(m)) -> Walked(k, J, b, n, vs, m, zs):
  match k uses:
    case 0n _:
      (Unit{}, stop(Me.At(U32, vs, Ma.Run(), 0), J, vs, m, {==}, j))
    case 1n++p Tuple{rule, more}:
      step(Me.At(U32, vs, Ma.Run(), 0), p, J, b, n, vs, m, zs, {==}, rule, j, +ws => +ds => i => walk(p, J, b, n, ws, ds, zs, more, i))

# The lane
# --------

def First.law(-J: Fact(), +n: U32, +vs: Vs(), +m: Mm.Buffers, +zs: Zo.Zones()) -> Type:
  Zo.Inside(T.Code.touches(Un.Begin(), n, 0, 0, vs, m), zs) & Ends(Me.Code.run(Un.Begin(), n, 0, 0, vs, m), J)

def Last.law(-J: Fact(), +n: U32, +zs: Zo.Zones()) -> Type:
  @+vs: Vs() -> @+m: Mm.Buffers -> Stops(J)(vs)(m) -> Zo.Inside(T.Code.touches(Un.End(), n, 0, 0, vs, m), zs)

def last(r: Mst(), -J: Fact(), +n: U32, +zs: Zo.Zones(), rule: Last.law(J, n, zs), e: Ends(r, Stops(J))) -> Un.Then(r, ws => bs => Zo.Inside(T.Code.touches(Un.End(), n, 0, 0, ws, bs), zs)):
  match r e:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +ds}} j:
      rule(ws)(ds)(j)

# the loop and the last code, from where the first code ended
def Behind(+r: Mst(), +k: Nat, +b: Sh.Code, +n: U32, +zs: Zo.Zones()) -> Data:
  K.P2(Un.Then(r, ws => bs => Un.Each(k, b, n, ws, bs, zs)), Un.Then(Me.St.then(r, ws => bs => Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, bs)), ws => bs => Zo.Inside(T.Code.touches(Un.End(), n, 0, 0, ws, bs), zs)))

def behind.of(+k: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +zs: Zo.Zones(), +ws: Vs(), +ds: Mm.Buffers, rule: Last.law(J, n, zs), h: Walked(k, J, b, n, ws, ds, zs)) -> Behind(Some{Me.St{ws, ds}}, k, b, n, zs):
  (e, x) = h
  (e, last(Lo.Loop.run(k, Ma.V(Ma.Run()), b, n, ws, ds), J, n, zs, rule, x))

def behind(r: Mst(), +k: Nat, -J: Fact(), +b: Sh.Code, +n: U32, +zs: Zo.Zones(), uses: Uses(k, J, b, n, zs), rule: Last.law(J, n, zs), e: Ends(r, J)) -> Behind(r, k, b, n, zs):
  match r e:
    case None{} _:
      (Unit{}, Unit{})
    case Some{Me.St{+ws, +ds}} j:
      behind.of(k, J, b, n, zs, ws, ds, rule, walk(k, J, b, n, ws, ds, zs, uses, j))

# LEMMA
def lane(-J: Fact(), +vs: Vs(), +k: Nat, +n: U32, +m: Mm.Buffers, +zs: Zo.Zones(), first: First.law(J, n, vs, m, zs), uses: Uses(k, J, G.Group.slice(G.Group.pass()), n, zs), rule: Last.law(J, n, zs)) -> Zo.Inside(T.Touched(G.Group.shader(), vs, k, n, m), zs):
  (i, e) = first
  Un.lane(vs, k, n, m, zs, (i, behind(Me.Code.run(Un.Begin(), n, 0, 0, vs, m), k, J, G.Group.slice(G.Group.pass()), n, zs, uses, rule, e)))

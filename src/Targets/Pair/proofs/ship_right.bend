# The pair that ships
# ===================
#
# ../right.bend speaks of the steps of the coordinator. The program that ships has a module in their place (src/coordinator.bend). LEMMA shipped: when
# the pair of right.bend is right, so is the pair with the module, for each module that says what the steps say (Same).
#
# The module has a fuel of its own, one for each driver, and not one for all drivers of a size as in Right of ../../shared/target.bend. This is accepted: its
# inputs are what the machines answer, so the proof has no one fuel for all of them. The law says what a run is without enough: Short. Then the run is not done, and
# no answer is wrong. For the module of our builder, Same holds up to 4,294,967,295 inputs of the coordinator (Few of coord_same.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Spirv/spec.bend as Ss
import ../../Spirv/Model/impl.bend as S
import ../Model/impl.bend as F0
import ../Model/follows.bend as F
import ../Model/module.bend as Mo
import ../Model/shipped.bend as Sh
import ../Model/target.bend as Tg
import ../Model/proofs/pack.bend as Pk
import ../instances.bend as I
import ../right.bend as R

def Bs() -> Data:
  List<&2, T.Bytes()>

# The two runs
# ------------

# the driver of the model, for the coordinator that stops after n inputs
def Drive(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, a: T.Bytes(), b: T.Bytes(), d: R.Driver<H>) -> Tg.Driver:
  match d:
    case R.Driver{o, m, h, vs, n}: Tg.Driver{o, R.roles(I.X.wasm{f, Wh.Wasm.resident(a, m)}, machine(f)(b)(h)), vs, n}

# d, but its coordinator stops after n inputs
def Stops(~H: Data, d: R.Driver<H>, n: Nat) -> R.Driver<H>:
  match d:
    case R.Driver{o, m, h, vs, _}: R.Driver{o, m, h, vs, n}

def Run(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> Oc.Outcome:
  R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d)

# the pair with the module mo
def Ship(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +mo: Mo.Module, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> Oc.Outcome:
  Tg.ship(f, mo, w, i, rs, Drive(~H, ~machine, f, a, b, d))

# how the module stops in this run
def Stop(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +mo: Mo.Module, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> Oc.Outcome:
  Tg.stop(f, mo, w, i, rs, Drive(~H, ~machine, f, a, b, d))

def After(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +mo: Mo.Module, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> R.Driver<H>:
  Stops(~H, d, Tg.count(f, mo, w, i, rs, Drive(~H, ~machine, f, a, b, d)))

# the module v with the fuel g on the engine e says what the steps say to the inputs that it answers
def Same(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> Type:
  @+x: T.Bytes() -> @+xs: Bs() -> {Tg.answered(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d)) == Con{x, xs} : Bs()} ->
    {Sh.steps(Con{x, xs}) == Sh.words(W.Wasm.run_session(g, v, x, xs, e)) : List<&2, F.Said>}

# the module had too little fuel, and the run is not done
def Short(+ship: Oc.Outcome, +stop: Oc.Outcome) -> Data:
  K.P2({ship == Oc.Outcome.not_done{} : Oc.Outcome}, {stop == Oc.Outcome.not_done{} : Oc.Outcome})

def run.at(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>) -> {Run(~H, ~machine, f, w, a, b, i, rs, d) == R.run.of(~H, ~machine, f, w, Some{F0.Modules{a, b}}, i, rs, d) : Oc.Outcome}:
  +ms = {F0.Bytes.pack(a, b) : T.Bytes()}
  %Equal.sym(Maybe<&2, F0.Modules>, F0.Bytes.unpack(F0.Bytes.pack(w, ms)), Some{F0.Modules{w, ms}}, Pk.unpack_after_pack(w, ms)) : {R.run.in(~H, ~machine, f, _, i, rs, d) == R.run.of(~H, ~machine, f, w, Some{F0.Modules{a, b}}, i, rs, d) : Oc.Outcome}
  %Equal.sym(Maybe<&2, F0.Modules>, F0.Bytes.unpack(ms), Some{F0.Modules{a, b}}, Pk.unpack_after_pack(a, b)) : {R.run.of(~H, ~machine, f, w, _, i, rs, d) == R.run.of(~H, ~machine, f, w, Some{F0.Modules{a, b}}, i, rs, d) : Oc.Outcome}
  {==}

def of.at(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), d: R.Driver<H>, +n: Nat) -> {R.run.of(~H, ~machine, f, w, Some{F0.Modules{a, b}}, i, rs, Stops(~H, d, n)) == Tg.run(f, w, i, rs, Tg.Driver.stops(Drive(~H, ~machine, f, a, b, d), n)) : Oc.Outcome}:
  match d:
    case R.Driver{_, _, _, _, _}: {==}

def run.stops(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>, +n: Nat) -> {Tg.run(f, w, i, rs, Tg.Driver.stops(Drive(~H, ~machine, f, a, b, d), n)) == Run(~H, ~machine, f, w, a, b, i, rs, Stops(~H, d, n)) : Oc.Outcome}:
  Equal.sym(Oc.Outcome, Run(~H, ~machine, f, w, a, b, i, rs, Stops(~H, d, n)), Tg.run(f, w, i, rs, Tg.Driver.stops(Drive(~H, ~machine, f, a, b, d), n)),
    Equal.trans(Oc.Outcome, Run(~H, ~machine, f, w, a, b, i, rs, Stops(~H, d, n)), R.run.of(~H, ~machine, f, w, Some{F0.Modules{a, b}}, i, rs, Stops(~H, d, n)), Tg.run(f, w, i, rs, Tg.Driver.stops(Drive(~H, ~machine, f, a, b, d), n)),
      run.at(~H, ~machine, f, w, a, b, i, rs, Stops(~H, d, n)), of.at(~H, ~machine, f, w, a, b, i, rs, d, n)))

def Alike(+ship: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome) -> Data:
  Either<&2, &2, {ship == run : Oc.Outcome}, Short(ship, stop)>

def alike.of(+ship: Oc.Outcome, +x: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome, +e: {x == run : Oc.Outcome}, h: Either<{ship == x : Oc.Outcome}, Pair({ship == Oc.Outcome.not_done{} : Oc.Outcome}, {stop == Oc.Outcome.not_done{} : Oc.Outcome})>) -> Alike(ship, run, stop):
  match h:
    case Inl{g}: Inl{Equal.trans(Oc.Outcome, ship, x, run, g, e)}
    case Inr{Tuple{g, k}}: Inr{(g, k)}

# LEMMA: the run with the module is one of right.bend, or the module had too little fuel
def alike(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>, same: Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d)) ->
  Alike(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)):
  alike.of(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Tg.run(f, w, i, rs, Tg.Driver.stops(Drive(~H, ~machine, f, a, b, d), Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d)))), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d),
    run.stops(~H, ~machine, f, w, a, b, i, rs, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d))),
    Tg.the_pair_that_ships_is_a_pair(f, w, i, rs, Drive(~H, ~machine, f, a, b, d), g, v, e, same))

def stops.size(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, d: R.Driver<H>, +n: Nat) -> {R.Driver.size(~H, ~Z, ~size, Stops(~H, d, n)) == R.Driver.size(~H, ~Z, ~size, d) : R.Size<Z>}:
  match d:
    case R.Driver{_, _, _, _, _}: {==}

def stops.open(~H: Data, d: R.Driver<H>, +n: Nat) -> {R.Driver.is_open(~H, Stops(~H, d, n)) == R.Driver.is_open(~H, d) : Bool}:
  match d:
    case R.Driver{_, _, _, _, _}: {==}

# The four laws of the pair that ships
# ------------------------------------

def Gives(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace) -> Type:
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# 1 a trace that it gives is the one of Eval
def NoWrongTrace(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: R.Driver<H> -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) -> @+tr: Sn.Session.Trace ->
    {Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome} -> Gives(p, i, rs, tr)

# 2 when Eval gives a trace, it gives this one or comes to a limit of the ordinary program, or the module had too little fuel
def NoOtherFailure(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: R.Size<Z> -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<Short(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)),
      Either<{Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)) == True{} : Bool}>>>

# 3 with an open engine and enough memory for the ordinary program it gives this trace, or the module had too little fuel. The coordinator can stop for any
# other reason
def EnoughMemory(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: R.Size<Z> -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  {R.Size.is_enough(~Z, p, i, rs, ns, s) == True{} : Bool} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> {R.Driver.is_open(~H, d) == True{} : Bool} -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<Short(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)),
      {Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>

# 4 it never comes to what the models do not cover
def InSubset(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: R.Driver<H> -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) ->
    {Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) != Oc.Outcome.unsupported{} : Oc.Outcome}

def Shipped(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  NoWrongTrace(~H, ~machine, w, a, b, p) & NoOtherFailure(~H, ~Z, ~size, ~machine, w, a, b, p) & EnoughMemory(~H, ~Z, ~size, ~machine, w, a, b, p) & InSubset(~H, ~machine, w, a, b)

# The proof
# ---------

def is_trace(o: Oc.Outcome) -> Bool:
  Sh.is_trace(o)

def not_done.no(-G: Type, tr: Sn.Session.Trace, +x: Oc.Outcome, +e: {x == Oc.Outcome.not_done{} : Oc.Outcome}, +h: {x == T.Outcome.of(tr) : Oc.Outcome}) -> G:
  match tr:
    case Sn.Session.Trace.halt{+qs, +bs}: K.ff(G, Equal.cong(Oc.Outcome, Bool, o => is_trace(o), Oc.Outcome.not_done{}, Oc.Outcome.halt{qs, bs}, K.sym_trans(Oc.Outcome, x, Oc.Outcome.not_done{}, Oc.Outcome.halt{qs, bs}, e, h)))
    case Sn.Session.Trace.yield{+qs}: K.ff(G, Equal.cong(Oc.Outcome, Bool, o => is_trace(o), Oc.Outcome.not_done{}, Oc.Outcome.yield{qs}, K.sym_trans(Oc.Outcome, x, Oc.Outcome.not_done{}, Oc.Outcome.yield{qs}, e, h)))

def one(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +ship: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome, x: Alike(ship, run, stop), +h: {ship == T.Outcome.of(tr) : Oc.Outcome}, right: {run == T.Outcome.of(tr) : Oc.Outcome} -> Gives(p, i, rs, tr)) -> Gives(p, i, rs, tr):
  match x:
    case Inl{e}: right(K.sym_trans(Oc.Outcome, ship, run, T.Outcome.of(tr), e, h))
    case Inr{Tuple{e, _}}: not_done.no(Gives(p, i, rs, tr), tr, ship, e, h)

def two(+tr: Sn.Session.Trace, +ship: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome, x: Alike(ship, run, stop), right: Either<{run == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(run) == True{} : Bool}>) ->
  Either<Short(ship, stop), Either<{ship == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(ship) == True{} : Bool}>>:
  match x right:
    case Inr{y} _: Inl{y}
    case Inl{e} Inl{h}: Inr{Inl{Equal.trans(Oc.Outcome, ship, run, T.Outcome.of(tr), e, h)}}
    case Inl{e} Inr{h}: Inr{Inr{(%Equal.sym(Oc.Outcome, ship, run, e) : {Ws.Outcome.is_limit(_) == True{} : Bool}; h)}}

def three(+tr: Sn.Session.Trace, +ship: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome, x: Alike(ship, run, stop), right: {run == T.Outcome.of(tr) : Oc.Outcome}) -> Either<Short(ship, stop), {ship == T.Outcome.of(tr) : Oc.Outcome}>:
  match x:
    case Inr{y}: Inl{y}
    case Inl{e}: Inr{Equal.trans(Oc.Outcome, ship, run, T.Outcome.of(tr), e, right)}

def is_far(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.unsupported{}: True{}
    case _: False{}

def four(+ship: Oc.Outcome, +run: Oc.Outcome, +stop: Oc.Outcome, x: Alike(ship, run, stop), +h: {ship == Oc.Outcome.unsupported{} : Oc.Outcome}, right: {run == Oc.Outcome.unsupported{} : Oc.Outcome} -> Empty) -> Empty:
  match x:
    case Inl{e}: right(K.sym_trans(Oc.Outcome, ship, run, Oc.Outcome.unsupported{}, e, h))
    case Inr{Tuple{e, _}}: K.ff(Empty, Equal.cong(Oc.Outcome, Bool, o => is_far(o), Oc.Outcome.not_done{}, Oc.Outcome.unsupported{}, K.sym_trans(Oc.Outcome, ship, Oc.Outcome.not_done{}, Oc.Outcome.unsupported{}, e, h)))

def law.one(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: T.NoWrongTrace(R.Driver<H>, f => i => rs => d => R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d), p)) -> NoWrongTrace(~H, ~machine, w, a, b, p):
  +f => +g => +v => +e => +i => +rs => +d => same => +tr => +x => one(p, i, rs, tr, Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), alike(~H, ~machine, f, g, v, e, w, a, b, i, rs, d, same), x, h(f)(i)(rs)(After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d))(tr))

def law.two.of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: R.Size<Z>, h: Sigma<Nat, f => @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Either<{Run(~H, ~machine, f, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Run(~H, ~machine, f, w, a, b, i, rs, d)) == True{} : Bool}>>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<Short(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)),
      Either<{Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)) == True{} : Bool}>>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +ed => same => two(tr, Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), alike(~H, ~machine, f, g, v, e, w, a, b, i, rs, d, same), r(After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d))(Equal.trans(R.Size<Z>, R.Driver.size(~H, ~Z, ~size, Stops(~H, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d)))), R.Driver.size(~H, ~Z, ~size, d), s, stops.size(~H, ~Z, ~size, ~machine, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d))), ed))))

def law.two(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: T.NoOtherFailure(R.Driver<H>, R.Size<Z>, d => R.Driver.size(~H, ~Z, ~size, d), o => Ws.Outcome.is_limit(o), f => i => rs => d => R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d), p)) -> NoOtherFailure(~H, ~Z, ~size, ~machine, w, a, b, p):
  +i => +rs => +ns => +tr => +s => g => law.two.of(~H, ~Z, ~size, ~machine, w, a, b, i, rs, tr, s, h(i)(rs)(ns)(tr)(s)(g))

def law.three.of(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: R.Size<Z>, h: Sigma<Nat, f => @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> {R.Driver.is_open(~H, d) == True{} : Bool} -> {Run(~H, ~machine, f, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: R.Driver<H> -> {R.Driver.size(~H, ~Z, ~size, d) == s : R.Size<Z>} -> {R.Driver.is_open(~H, d) == True{} : Bool} -> Same(~H, ~machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<Short(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)),
      {Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +ed => +od => same => three(tr, Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), alike(~H, ~machine, f, g, v, e, w, a, b, i, rs, d, same), r(After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d))(Equal.trans(R.Size<Z>, R.Driver.size(~H, ~Z, ~size, Stops(~H, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d)))), R.Driver.size(~H, ~Z, ~size, d), s, stops.size(~H, ~Z, ~size, ~machine, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d))), ed))(
    Equal.trans(Bool, R.Driver.is_open(~H, Stops(~H, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d)))), R.Driver.is_open(~H, d), True{}, stops.open(~H, d, Tg.count(f, Mo.Module.new{g, v, e}, w, i, rs, Drive(~H, ~machine, f, a, b, d))), od))))

def law.three(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: T.EnoughMemory(R.Driver<H>, R.Size<Z>, d => R.Driver.size(~H, ~Z, ~size, d), d => R.Driver.is_open(~H, d), q => i => rs => ns => s => R.Size.is_enough(~Z, q, i, rs, ns, s), f => i => rs => d => R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d), p)) -> EnoughMemory(~H, ~Z, ~size, ~machine, w, a, b, p):
  +i => +rs => +ns => +tr => +s => g => m => law.three.of(~H, ~Z, ~size, ~machine, w, a, b, i, rs, tr, s, h(i)(rs)(ns)(tr)(s)(g)(m))

def law.four(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), h: T.InSubset(R.Driver<H>, f => i => rs => d => R.run(~H, ~machine, f, R.Pair.pack(w, a, b), i, rs, d))) -> InSubset(~H, ~machine, w, a, b):
  +f => +g => +v => +e => +i => +rs => +d => same => +x => four(Ship(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), Run(~H, ~machine, f, w, a, b, i, rs, After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)), Stop(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d), alike(~H, ~machine, f, g, v, e, w, a, b, i, rs, d, same), x, h(f)(i)(rs)(After(~H, ~machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)))

# LEMMA
def shipped(~H: Data, ~Z: Data, ~size: H -> Z, ~machine: Nat -> T.Bytes() -> H -> I.X, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: R.Right(~H, ~Z, ~size, ~machine, R.Pair.pack(w, a, b), p)) -> Shipped(~H, ~Z, ~size, ~machine, w, a, b, p):
  (x, h1) = h
  (y, h2) = h1
  (z, u) = h2
  (law.one(~H, ~Z, ~size, ~machine, w, a, b, p, x), (law.two(~H, ~Z, ~size, ~machine, w, a, b, p, y), (law.three(~H, ~Z, ~size, ~machine, w, a, b, p, z), law.four(~H, ~Z, ~size, ~machine, w, a, b, u))))

# LAWS of the two pairs
def wasm(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: R.Right(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, R.Pair.pack(w, a, b), p)) -> Shipped(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, w, a, b, p):
  shipped(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, w, a, b, p, h)

def spirv(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: R.Right(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, R.Pair.pack(w, a, b), p)) -> Shipped(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, w, a, b, p):
  shipped(~S.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, w, a, b, p, h)

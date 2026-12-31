# What trusted_pair (src/Solver/Pair.lean) takes from this book
# ==============================================================
#
# The four laws of the pair that ships and the lemma on its fuel, in the form that Lean needs: each def that they name is one def of this file and no copy of a
# template, and what they ask of the module of the coordinator is one equation about one run (Says of said.bend). LEMMA ships: they hold for each pair that
# src/pair.bend makes, with the ordinary module of the book. PREMISES of it: the two statements of ../right.bend.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/wire.bend as Wi
import ../../../Session/impl.bend as Sn
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Build/impl.bend as Bd
import ../../../pair.bend as Pr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/impl.bend as Co
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Build/impl.bend as Bui
import ../../Spirv/spec.bend as Ss
import ../../Spirv/Model/impl.bend as Ss0
import ../Model/module.bend as Mo
import ../Model/target.bend as Tg
import ../Model/shipped.bend as Sh
import ../make.bend as Mk
import ../instances.bend as I
import ../right.bend as R
import ./right_top.bend as To
import ./ship_right.bend as S
import ./coord_same.bend as C
import ./said.bend as D
import ./right_join.bend as Rj

def Bs() -> Data:
  List<&2, T.Bytes()>

def short.pair(-Y: Type, +ship: Oc.Outcome, +stop: Oc.Outcome, h: Either<S.Short(ship, stop), Y>) -> Either<Pair({ship == Oc.Outcome.not_done{} : Oc.Outcome}, {stop == Oc.Outcome.not_done{} : Oc.Outcome}), Y>:
  match h:
    case Inl{Tuple{+x, +y}}: Inl{(x, y)}
    case Inr{y}: Inr{y}

def loud(+o: Oc.Outcome, +h: {Sh.is_done(o) == True{} : Bool}, +e: {o == Oc.Outcome.not_done{} : Oc.Outcome}) -> Empty:
  K.ff(Empty, (%e : {Sh.is_done(_) == True{} : Bool}; h))

# The pair with a helper on WASM
# ----------------------------------

def Wasm.Driver() -> Data:
  R.Driver<W.Wasm.Engine>

def Wasm.Size() -> Data:
  R.Size<Word(64n)>

def Wasm.size(d: Wasm.Driver()) -> Wasm.Size():
  R.Driver.size(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, d)

def Wasm.is_open(d: Wasm.Driver()) -> Bool:
  R.Driver.is_open(~W.Wasm.Engine, d)

def Wasm.is_enough(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +ns: List<&2, Nat>, s: Wasm.Size()) -> Bool:
  R.Size.is_enough(~Word(64n), p, i, rs, ns, s)

# the run of the pair w, a, b with the module v of the coordinator, which has the fuel g and the engine e
def Wasm.ship(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver()) -> Oc.Outcome:
  S.Ship(~W.Wasm.Engine, ~R.Wasm.machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)

# how that module stops
def Wasm.stop(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver()) -> Oc.Outcome:
  S.Stop(~W.Wasm.Engine, ~R.Wasm.machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)

# the inputs that it answers
def Wasm.answered(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver()) -> Bs():
  Tg.answered(f, Mo.Module.new{g, v, e}, w, i, rs, S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d))

# and those that it has to answer when it never stops
def Wasm.heard(+f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver()) -> Bs():
  D.Heard(~W.Wasm.Engine, ~R.Wasm.machine, f, w, a, b, i, rs, d)

def Wasm.One(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: Wasm.Driver() -> @+tr: Sn.Session.Trace ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    @+out: {Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def Wasm.Two(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: Wasm.Size() -> @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> @+size: {Wasm.size(d) == s : Wasm.Size()} ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      Either<{Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Wasm.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>

def Wasm.Three(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: Wasm.Size() -> @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  @+memory: {Wasm.is_enough(p, i, rs, ns, s) == True{} : Bool} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> @+size: {Wasm.size(d) == s : Wasm.Size()} -> @+open: {Wasm.is_open(d) == True{} : Bool} ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      {Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>

def Wasm.Four(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: Wasm.Driver() ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    @+out: {Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.unsupported{} : Oc.Outcome} -> Empty

def Wasm.Ships(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  Wasm.One(w, a, b, p) & Wasm.Two(w, a, b, p) & Wasm.Three(w, a, b, p) & Wasm.Four(w, a, b)

def Wasm.same(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver(),
  +few: D.Few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)), says: D.Says(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d))) -> S.Same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, v, e, w, a, b, i, rs, d):
  D.same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, v, e, w, a, b, i, rs, d, few, says)

def Wasm.two.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: Wasm.Size(),
  h: Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> {Wasm.size(d) == s : Wasm.Size()} -> S.Same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<S.Short(Wasm.ship(f, g, v, e, w, a, b, i, rs, d), Wasm.stop(f, g, v, e, w, a, b, i, rs, d)),
      Either<{Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Wasm.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> @+size: {Wasm.size(d) == s : Wasm.Size()} ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      Either<{Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Wasm.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +size => +few => +says => short.pair(Either<{Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Wasm.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>,
    Wasm.ship(f, g, v, e, w, a, b, i, rs, d), Wasm.stop(f, g, v, e, w, a, b, i, rs, d), r(g)(v)(e)(d)(size)(Wasm.same(f, g, v, e, w, a, b, i, rs, d, few, says))))

def Wasm.three.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: Wasm.Size(),
  h: Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> {Wasm.size(d) == s : Wasm.Size()} -> {Wasm.is_open(d) == True{} : Bool} -> S.Same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<S.Short(Wasm.ship(f, g, v, e, w, a, b, i, rs, d), Wasm.stop(f, g, v, e, w, a, b, i, rs, d)), {Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Wasm.Driver() -> @+size: {Wasm.size(d) == s : Wasm.Size()} -> @+open: {Wasm.is_open(d) == True{} : Bool} ->
    @+few: {D.are_few(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Wasm.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      {Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +size => +open => +few => +says => short.pair({Wasm.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome},
    Wasm.ship(f, g, v, e, w, a, b, i, rs, d), Wasm.stop(f, g, v, e, w, a, b, i, rs, d), r(g)(v)(e)(d)(size)(open)(Wasm.same(f, g, v, e, w, a, b, i, rs, d, few, says))))

def Wasm.ships(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: S.Shipped(~W.Wasm.Engine, ~Word(64n), ~Ws.Engine.pages, ~R.Wasm.machine, w, a, b, p)) -> Wasm.Ships(w, a, b, p):
  (x, h1) = h
  (y, h2) = h1
  (z, u) = h2
  (+f => +g => +v => +e => +i => +rs => +d => +tr => +few => +says => +out => x(f)(g)(v)(e)(i)(rs)(d)(Wasm.same(f, g, v, e, w, a, b, i, rs, d, few, says))(tr)(out),
    (+i => +rs => +ns => +tr => +s => +gives => Wasm.two.of(w, a, b, i, rs, tr, s, y(i)(rs)(ns)(tr)(s)(gives)),
      (+i => +rs => +ns => +tr => +s => +gives => +memory => Wasm.three.of(w, a, b, i, rs, tr, s, z(i)(rs)(ns)(tr)(s)(gives)(memory)),
        +f => +g => +v => +e => +i => +rs => +d => +few => +says => +out => u(f)(g)(v)(e)(i)(rs)(d)(Wasm.same(f, g, v, e, w, a, b, i, rs, d, few, says))(out))))

def Wasm.enough.of(+v: T.Bytes(), +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver(), +z: Word(64n), h: C.Quiet(f, v, w, i, rs, S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d), z)) ->
  Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>:
  (+g, r) = h
  (g, +e => +pages => +stops => loud(Wasm.stop(f, g, v, e, w, a, b, i, rs, d), r(e)(pages), stops))

# LEMMA: v is the module that our builder makes of the book q of the coordinator. When q gives a trace for the inputs of a run, there is a fuel with which v does
# not stop for want of it, for all engines with z pages
def Wasm.enough(+m: Nat, +q: T.Bytes(), +v: T.Bytes(), +made: {Bui.Bytes.build(m, q) == v : T.Bytes()}, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Wasm.Driver(), +z: Word(64n),
  +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {D.Book.gives(q, Wasm.heard(f, w, a, b, i, rs, d), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Wasm.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>:
  %made : Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Wasm.stop(f, g, _, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>
  Wasm.enough.of(To.Module(m, q), f, w, a, b, i, rs, d, z, D.quiet(~W.Wasm.Engine, ~R.Wasm.machine, m, q, f, w, a, b, i, rs, d, z, ns, tr, gives))

# The pair with a helper on SPIR-V
# ------------------------------------

def Spirv.Driver() -> Data:
  R.Driver<Ss0.Spirv.Driver>

def Spirv.Size() -> Data:
  R.Size<Ss.Size>

def Spirv.size(d: Spirv.Driver()) -> Spirv.Size():
  R.Driver.size(~Ss0.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, d)

def Spirv.is_open(d: Spirv.Driver()) -> Bool:
  R.Driver.is_open(~Ss0.Spirv.Driver, d)

def Spirv.is_enough(+p: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +ns: List<&2, Nat>, s: Spirv.Size()) -> Bool:
  R.Size.is_enough(~Ss.Size, p, i, rs, ns, s)

# the run of the pair w, a, b with the module v of the coordinator, which has the fuel g and the engine e
def Spirv.ship(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver()) -> Oc.Outcome:
  S.Ship(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)

# how that module stops
def Spirv.stop(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver()) -> Oc.Outcome:
  S.Stop(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, Mo.Module.new{g, v, e}, w, a, b, i, rs, d)

# the inputs that it answers
def Spirv.answered(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver()) -> Bs():
  Tg.answered(f, Mo.Module.new{g, v, e}, w, i, rs, S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d))

# and those that it has to answer when it never stops
def Spirv.heard(+f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver()) -> Bs():
  D.Heard(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, w, a, b, i, rs, d)

def Spirv.One(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: Spirv.Driver() -> @+tr: Sn.Session.Trace ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    @+out: {Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def Spirv.Two(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: Spirv.Size() -> @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> @+size: {Spirv.size(d) == s : Spirv.Size()} ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      Either<{Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Spirv.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>

def Spirv.Three(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  @+i: T.Bytes() -> @+rs: Bs() -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+s: Spirv.Size() -> @+gives: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  @+memory: {Spirv.is_enough(p, i, rs, ns, s) == True{} : Bool} ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> @+size: {Spirv.size(d) == s : Spirv.Size()} -> @+open: {Spirv.is_open(d) == True{} : Bool} ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      {Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>

def Spirv.Four(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes()) -> Type:
  @+f: Nat -> @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+i: T.Bytes() -> @+rs: Bs() -> @+d: Spirv.Driver() ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    @+out: {Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.unsupported{} : Oc.Outcome} -> Empty

def Spirv.Ships(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes()) -> Type:
  Spirv.One(w, a, b, p) & Spirv.Two(w, a, b, p) & Spirv.Three(w, a, b, p) & Spirv.Four(w, a, b)

def Spirv.same(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver(),
  +few: D.Few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)), says: D.Says(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d))) -> S.Same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, v, e, w, a, b, i, rs, d):
  D.same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, v, e, w, a, b, i, rs, d, few, says)

def Spirv.two.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: Spirv.Size(),
  h: Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> {Spirv.size(d) == s : Spirv.Size()} -> S.Same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<S.Short(Spirv.ship(f, g, v, e, w, a, b, i, rs, d), Spirv.stop(f, g, v, e, w, a, b, i, rs, d)),
      Either<{Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Spirv.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> @+size: {Spirv.size(d) == s : Spirv.Size()} ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      Either<{Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Spirv.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +size => +few => +says => short.pair(Either<{Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(Spirv.ship(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool}>,
    Spirv.ship(f, g, v, e, w, a, b, i, rs, d), Spirv.stop(f, g, v, e, w, a, b, i, rs, d), r(g)(v)(e)(d)(size)(Spirv.same(f, g, v, e, w, a, b, i, rs, d, few, says))))

def Spirv.three.of(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +tr: Sn.Session.Trace, +s: Spirv.Size(),
  h: Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> {Spirv.size(d) == s : Spirv.Size()} -> {Spirv.is_open(d) == True{} : Bool} -> S.Same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, v, e, w, a, b, i, rs, d) ->
    Either<S.Short(Spirv.ship(f, g, v, e, w, a, b, i, rs, d), Spirv.stop(f, g, v, e, w, a, b, i, rs, d)), {Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>) ->
  Sigma<Nat, f => @+g: Nat -> @+v: T.Bytes() -> @+e: W.Wasm.Engine -> @+d: Spirv.Driver() -> @+size: {Spirv.size(d) == s : Spirv.Size()} -> @+open: {Spirv.is_open(d) == True{} : Bool} ->
    @+few: {D.are_few(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == True{} : Bool} ->
    @+says: {D.Main.said(Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) == D.Module.said(g, v, e, Spirv.answered(f, g, v, e, w, a, b, i, rs, d)) : D.Said()} ->
    Either<Pair({Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}, {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome}),
      {Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>>:
  (+f, r) = h
  (f, +g => +v => +e => +d => +size => +open => +few => +says => short.pair({Spirv.ship(f, g, v, e, w, a, b, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome},
    Spirv.ship(f, g, v, e, w, a, b, i, rs, d), Spirv.stop(f, g, v, e, w, a, b, i, rs, d), r(g)(v)(e)(d)(size)(open)(Spirv.same(f, g, v, e, w, a, b, i, rs, d, few, says))))

def Spirv.ships(+w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +p: T.Bytes(), h: S.Shipped(~Ss0.Spirv.Driver, ~Ss.Size, ~Ss.Size.of, ~R.Spirv.machine, w, a, b, p)) -> Spirv.Ships(w, a, b, p):
  (x, h1) = h
  (y, h2) = h1
  (z, u) = h2
  (+f => +g => +v => +e => +i => +rs => +d => +tr => +few => +says => +out => x(f)(g)(v)(e)(i)(rs)(d)(Spirv.same(f, g, v, e, w, a, b, i, rs, d, few, says))(tr)(out),
    (+i => +rs => +ns => +tr => +s => +gives => Spirv.two.of(w, a, b, i, rs, tr, s, y(i)(rs)(ns)(tr)(s)(gives)),
      (+i => +rs => +ns => +tr => +s => +gives => +memory => Spirv.three.of(w, a, b, i, rs, tr, s, z(i)(rs)(ns)(tr)(s)(gives)(memory)),
        +f => +g => +v => +e => +i => +rs => +d => +few => +says => +out => u(f)(g)(v)(e)(i)(rs)(d)(Spirv.same(f, g, v, e, w, a, b, i, rs, d, few, says))(out))))

def Spirv.enough.of(+v: T.Bytes(), +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver(), +z: Word(64n), h: C.Quiet(f, v, w, i, rs, S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d), z)) ->
  Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>:
  (+g, r) = h
  (g, +e => +pages => +stops => loud(Spirv.stop(f, g, v, e, w, a, b, i, rs, d), r(e)(pages), stops))

# LEMMA: v is the module that our builder makes of the book q of the coordinator. When q gives a trace for the inputs of a run, there is a fuel with which v does
# not stop for want of it, for all engines with z pages
def Spirv.enough(+m: Nat, +q: T.Bytes(), +v: T.Bytes(), +made: {Bui.Bytes.build(m, q) == v : T.Bytes()}, +f: Nat, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Spirv.Driver(), +z: Word(64n),
  +ns: List<&2, Nat>, +tr: Sn.Session.Trace, +gives: {D.Book.gives(q, Spirv.heard(f, w, a, b, i, rs, d), ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) ->
  Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Spirv.stop(f, g, v, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>:
  %made : Sigma<Nat, g => @+e: W.Wasm.Engine -> @+pages: {Ws.Engine.pages(e) == z : Word(64n)} -> @+stops: {Spirv.stop(f, g, _, e, w, a, b, i, rs, d) == Oc.Outcome.not_done{} : Oc.Outcome} -> Empty>
  Spirv.enough.of(To.Module(m, q), f, w, a, b, i, rs, d, z, D.quiet(~Ss0.Spirv.Driver, ~R.Spirv.machine, m, q, f, w, a, b, i, rs, d, z, ns, tr, gives))

# The pairs that src/pair.bend makes
# ----------------------------------

# the bytes o are those of the pair of the book p: main, its helper on WASM and its helper on SPIR-V, each after its size, and both pairs ship with the ordinary
# module w. Or there are none
def Pairs(+p: T.Bytes(), +w: T.Bytes(), +o: T.Bytes()) -> Type:
  Either<{o == Nil{} : T.Bytes()}, Sigma<T.Bytes(), a => Sigma<T.Bytes(), b => Sigma<T.Bytes(), c =>
    {o == Pr.Part.write(a, Pr.Part.write(b, Pr.Part.write(c, Nil{}))) : T.Bytes()} & Wasm.Ships(w, a, b, p) & Spirv.Ships(w, a, c, p)>>>>

def pairs.of(+p: T.Bytes(), +m: Nat, +ds: List<&2, Bk.Def>, +read: {Bk.Book.read(p) == Some{ds} : Maybe<List<&2, Bk.Def>>}, +few: {Bd.Bytes.are_few(p, 0) == True{} : Bool},
  x: Maybe<&2, T.Bytes()>, y: Maybe<&2, T.Bytes()>, z: Maybe<&2, T.Bytes()>, +main: {Mk.Wasm.main(Mk.Book.prog(Co.Compiler.fuel(), ds)) == x : Maybe<&2, T.Bytes()>},
  +here: {Mk.Wasm.helper(Mk.Book.prog(Co.Compiler.fuel(), ds)) == y : Maybe<&2, T.Bytes()>}, +there: {Mk.Spirv.helper(Mk.Book.prog(Co.Compiler.fuel(), ds)) == z : Maybe<&2, T.Bytes()>},
  wasm: R.Wasm.is_right(), spirv: R.Spirv.is_right()) -> Pairs(p, Bui.Bytes.build(m, p), Pr.Files.write(x, y, z)):
  match x y z:
    case Some{+a} Some{+b} Some{+c}:
      Inr{(a, (b, (c, ({==}, (Wasm.ships(Bui.Bytes.build(m, p), a, b, p, S.wasm(Bui.Bytes.build(m, p), a, b, p, wasm(Co.Compiler.fuel())(p)(ds)(read)(few)(m)(a)(b)(main)(here))),
        Spirv.ships(Bui.Bytes.build(m, p), a, c, p, S.spirv(Bui.Bytes.build(m, p), a, c, p, spirv(Co.Compiler.fuel())(p)(ds)(read)(few)(m)(a)(c)(main)(there))))))))}
    case None{} _ _: Inl{{==}}
    case Some{_} None{} _: Inl{{==}}
    case Some{_} Some{_} None{}: Inl{{==}}

def pairs.at(+p: T.Bytes(), +m: Nat, few: Bool, r: Maybe<List<&2, Bk.Def>>, +e: {Bd.Bytes.are_few(p, 0) == few : Bool}, +read: {Bk.Book.read(p) == r : Maybe<List<&2, Bk.Def>>},
  wasm: R.Wasm.is_right(), spirv: R.Spirv.is_right()) -> Pairs(p, Bui.Bytes.build(m, p), Pr.Book.files(few, r)):
  match few r:
    case True{} Some{+ds}: pairs.of(p, m, ds, read, e, Mk.Wasm.main(Mk.Book.prog(Co.Compiler.fuel(), ds)), Mk.Wasm.helper(Mk.Book.prog(Co.Compiler.fuel(), ds)), Mk.Spirv.helper(Mk.Book.prog(Co.Compiler.fuel(), ds)), {==}, {==}, {==}, wasm, spirv)
    case True{} None{}: Inl{{==}}
    case False{} _: Inl{{==}}

# LEMMA
def pairs(+p: T.Bytes(), +m: Nat, +w: T.Bytes(), +made: {Bui.Bytes.build(m, p) == w : T.Bytes()}, wasm: R.Wasm.is_right(), spirv: R.Spirv.is_right()) -> Pairs(p, w, Pr.main(p)):
  %made : Pairs(p, _, Pr.main(p))
  pairs.at(p, m, Bd.Bytes.are_few(p, 0), Bk.Book.read(p), {==}, {==}, wasm, spirv)

# LAW: the pair of each book. Lean asks for it by this name and type (../../../Solver/Pair.lean)
def pairs_are_right(+p: T.Bytes(), +m: Nat, +w: T.Bytes(), +made: {Bui.Bytes.build(m, p) == w : T.Bytes()}) -> Pairs(p, w, Pr.main(p)):
  pairs(p, m, w, made, Rj.wasm(), Rj.spirv())

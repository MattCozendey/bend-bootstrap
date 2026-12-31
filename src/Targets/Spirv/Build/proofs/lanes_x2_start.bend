# X2: the start of a run, and the four laws
# =========================================
#
# From Sv.Spirv.run of a driver to the join (lanes_x2_join.bend). LAW safe, ends, fits: the premises of lanes_four.bend, and with them Sp.Right for the bytes of a program with lanes: right.
# Premises: what the compiler made (Made.fine, and that the bytes decode to it), the first module at its start (First.start.law), the lengths of the inputs (Fit.law), and the laws of the tracks as often as one wants (Laws).

import Base
import ../../../../Book/impl.bend as Bk
import ../../../../Session/impl.bend as Se3
import ../../../../Compiler/Build/program.bend as Pr
import ../../../../Compiler/Naive/turns.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Drive/proofs/run_steps.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/settle.bend as Se
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

import ../../spec.bend as Sp
import ../../tuning.bend as Tune
import ../../Model/proofs/pages.bend as Pg
import ./lanes_four.bend as R
import ./lanes_x2_ends.bend as En
import ./lanes_x2_session.bend as Sn
import ./lanes_x2_join.bend as J

# How many dispatches, when the run has a trace
# ---------------------------------------------

def Turn.is_over(y: Fs.Turn) -> Bool:
  match y:
    case Fs.Turn.halt{_}:
      True{}
    case Fs.Turn.ask{_, _}:
      True{}
    case _:
      False{}

def Done.of(+s: Fl.Step, +y: Fs.Turn) -> Data:
  Hp.Ex(Fl.Val, v => Gc.And({s == Fl.Step.done{v} : Fl.Step}, {Fs.Val.turn(v) == y : Fs.Turn}))

# a turn that ends has a value
def done.of(s: Fl.Step, +y: Fs.Turn, +e: {Fs.Step.turn(s) == y : Fs.Turn}, +o: {Turn.is_over(y) == True{} : Bool}) -> Done.of(s, y):
  match s:
    case Fl.Step.done{+v}:
      Tuple{v, Tuple{{==}, e}}
    case Fl.Step.next{+t}:
      K.ff(Done.of(Fl.Step.next{t}, y), (%Equal.sym(Fs.Turn, Fs.Turn.more{}, y, e) : {Turn.is_over(_) == True{} : Bool}; o))
    case Fl.Step.stuck{}:
      K.ff(Done.of(Fl.Step.stuck{}, y), (%Equal.sym(Fs.Turn, Fs.Turn.none{}, y, e) : {Turn.is_over(_) == True{} : Bool}; o))
    case Fl.Step.wrong{}:
      K.ff(Done.of(Fl.Step.wrong{}, y), (%Equal.sym(Fs.Turn, Fs.Turn.wrong{}, y, e) : {Turn.is_over(_) == True{} : Bool}; o))

# the end of a run, with p steps for each turn
def Traced(+z: X.Fixed, +p: Nat, +tr: Se3.Session.Trace) -> Data:
  {Fs.Flow.run.of(p, X.Fixed.blocks(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))) == Nu.Trace.end(tr) : Nt.End}

def Some.rest(+us: X.Bs(), +z: X.Fixed, +s: Fl.Step) -> Data:
  Hp.Ex(Nat, r => X.Rest(us, z, s, r))

def rest.nil(+z: X.Fixed, +s: Fl.Step, +p: Nat, +y: Fs.Turn, h: Done.of(Fl.State.run(p, X.Fixed.blocks(z), s), y)) -> Some.rest(Nil{}, z, s):
  match h:
    case Tuple{+v, Tuple{+e, _}}:
      +c = {X.Cap(X.Fixed.size(z), p) : Nat}
      +r = {Nat.add(c, Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Nil{}), 0n)) : Nat}
      Tuple{r, Tuple{p, Tuple{v, Tuple{c, Tuple{0n, Tuple{e, Tuple{{==}, Tuple{K.le.refl(r), Unit{}}}}}}}}}

def rest.halt(+us: X.Bs(), +x: T.Bytes(), +z: X.Fixed, +s: Fl.Step, +p: Nat, +a: T.Bytes(), h: Done.of(Fl.State.run(p, X.Fixed.blocks(z), s), Fs.Turn.halt{a})) -> Some.rest(Con{x, us}, z, s):
  match h:
    case Tuple{+v, Tuple{+e, +ev}}:
      +c = {X.Cap(X.Fixed.size(z), p) : Nat}
      +r = {Nat.add(c, Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Con{x, us}), 0n)) : Nat}
      Tuple{r, Tuple{p, Tuple{v, Tuple{c, Tuple{0n, Tuple{e, Tuple{{==}, Tuple{K.le.refl(r), (%Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.halt{a}, ev) : X.Rest.next(_, x, 0n, s2 => m2 => X.Rest(us, z, s2, m2)); Unit{})}}}}}}}}

def rest.ask(+us: X.Bs(), +x: T.Bytes(), +z: X.Fixed, +s: Fl.Step, +p: Nat, +a: T.Bytes(), +f: Fl.Val, h: Done.of(Fl.State.run(p, X.Fixed.blocks(z), s), Fs.Turn.ask{a, f}), g: Some.rest(us, z, X.Start(Some{f}, x))) -> Some.rest(Con{x, us}, z, s):
  match h g:
    case Tuple{+v, Tuple{+e, +ev}} Tuple{+m, +q}:
      +c = {X.Cap(X.Fixed.size(z), p) : Nat}
      +r = {Nat.add(c, Nat.add(X.Done.steps(X.Fixed.size(z), s, v, Con{x, us}), m)) : Nat}
      Tuple{r, Tuple{p, Tuple{v, Tuple{c, Tuple{m, Tuple{e, Tuple{{==}, Tuple{K.le.refl(r), (%Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{a, f}, ev) : X.Rest.next(_, x, m, s2 => m2 => X.Rest(us, z, s2, m2)); q)}}}}}}}}

def Next.at(+z: X.Fixed, +t: Nat, +x: T.Bytes(), +rest: X.Bs()) -> Type:
  @+asked2: X.Bs() -> @+k2: F.Fn() -> @+n2: Nat -> F.At(1n+t, n2, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), rest, asked2, k2, x) -> Some.rest(rest, z, X.Start(k2, x))

def rest.last(+z: X.Fixed, +p: Nat, +tr: Se3.Session.Trace, +t: Nat, +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), h: Gc.And(F.At(t, p, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), Nil{}, asked, k, j), F.Fits(F.Turn(p, X.Fixed.blocks(z), k, j), Nil{}, asked, tr))) -> Some.rest(Nil{}, z, X.Start(k, j)):
  match h:
    case Tuple{_, Inl{Tuple{+a, Tuple{+e, _}}}}:
      rest.nil(z, X.Start(k, j), p, Fs.Turn.halt{a}, done.of(Fl.State.run(p, X.Fixed.blocks(z), X.Start(k, j)), Fs.Turn.halt{a}, e, {==}))
    case Tuple{_, Inr{Tuple{+a, Tuple{+f, Tuple{+e, _}}}}}:
      rest.nil(z, X.Start(k, j), p, Fs.Turn.ask{a, f}, done.of(Fl.State.run(p, X.Fixed.blocks(z), X.Start(k, j)), Fs.Turn.ask{a, f}, e, {==}))

def rest.more(+z: X.Fixed, +p: Nat, +tr: Se3.Session.Trace, +x: T.Bytes(), +rest: X.Bs(), +t: Nat, +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), h: Gc.And(F.At(t, p, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), Con{x, rest}, asked, k, j), F.Fits(F.Turn(p, X.Fixed.blocks(z), k, j), Con{x, rest}, asked, tr)), ih: Next.at(z, t, x, rest)) -> Some.rest(Con{x, rest}, z, X.Start(k, j)):
  match h:
    case Tuple{_, Inl{Tuple{+a, Tuple{+e, _}}}}:
      rest.halt(rest, x, z, X.Start(k, j), p, a, done.of(Fl.State.run(p, X.Fixed.blocks(z), X.Start(k, j)), Fs.Turn.halt{a}, e, {==}))
    case Tuple{+at, Inr{Tuple{+a, Tuple{+f, Tuple{+e, _}}}}}:
      rest.ask(rest, x, z, X.Start(k, j), p, a, f, done.of(Fl.State.run(p, X.Fixed.blocks(z), X.Start(k, j)), Fs.Turn.ask{a, f}, e, {==}), ih(F.app(asked, [a]))(Some{f})(Nat.add(p, p))(Sn.after(t, p, p, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), x, rest, asked, k, j, a, f, e, at)))

# LEMMA: from the turn at hand on
def rest.of(us: X.Bs(), +z: X.Fixed, +p: Nat, +tr: Se3.Session.Trace, +e: Traced(z, p, tr), +t: Nat, +n: Nat, +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +at: F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, j)) -> Some.rest(us, z, X.Start(k, j)):
  match us:
    case Nil{}:
      rest.last(z, p, tr, t, asked, k, j, F.back(p, X.Fixed.blocks(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), tr, e, t, n, Nil{}, asked, k, j, at))
    case Con{+x, +rest}:
      rest.more(z, p, tr, x, rest, t, asked, k, j, F.back(p, X.Fixed.blocks(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), tr, e, t, n, Con{x, rest}, asked, k, j, at), +asked2 => +k2 => +n2 => a2 => rest.of(rest, z, p, tr, e, 1n+t, n2, asked2, k2, x, a2))

# The first module at the start
# -----------------------------

# STAND-IN, lanesorder: the steps of the first module before the module of many lanes begins, or the time between two turns
def First.steps(+m: X.Size) -> Nat:
  0n

# STAND-IN, lanesorder: how many dispatches a run takes that stays in the first module, when each turn ends in p steps of Flow
def Alone.steps(+m: X.Size, +i: T.Bytes(), +rs: X.Bs(), +p: Nat) -> Nat:
  0n

def Alone(c: Maybe<&2, Nat>, +z: X.Fixed) -> Data:
  match c:
    case None{}:
      Unit
    case Some{+a}:
      Hp.Ex(Nat, p => Hp.Ex(Se3.Session.Trace, tr => Gc.And(Traced(z, p, tr), {a == Alone.steps(X.Fixed.size(z), X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), p) : Nat})))

# LAW, lanesorder: the first buffers, with a round of 1 + n turns
def First.start.law() -> Type:
  @+z: X.Fixed -> @+c: Maybe<&2, Nat> -> @+n: Nat -> X.Fixed.fine(z) -> Alone(c, z) ->
    X.First(True{}, First.steps(X.Fixed.size(z)), c, X.Fixed.driver(z), Br.Says.wants{}, z, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, On.Fresh(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), n)) &
      S.Control.is(Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), n)), 1, 0)

# LAW, codec: with the memory of the law each input has fewer than 2^32 bytes
def Fit.law() -> Type:
  @+z: X.Fixed -> X.Fixed.fine(z) -> X.Free.fit(X.Run.free(X.Fixed.run(z)), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))})

def Pos.first(+z: X.Fixed, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>) -> X.Pos:
  X.Pos{X.Place.first{Br.Says.wants{}, First.steps(X.Fixed.size(z)), c}, 0n, 0n, X.Run.rs(X.Fixed.run(z)), Nil{}, None{}, X.Run.i(X.Fixed.run(z)), X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Nil{}, False{}, 0, 1n, left}

def Counted(left: Maybe<&2, Nat>, +c: Maybe<&2, Nat>, +z: X.Fixed) -> Data:
  X.Counts(left, X.Place.first{Br.Says.wants{}, First.steps(X.Fixed.size(z)), c}, z, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))})

def First.x(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows()) -> Sv.Spirv.Next:
  Sv.Spirv.dispatch(X.Fixed.host(z), Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), order, ts, gs, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, Nil{})

def inv.of(+z: X.Fixed, +c: Maybe<&2, Nat>, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +fine: X.Fixed.fine(z), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fit: X.Free.fit(X.Run.free(X.Fixed.run(z)), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}), +cn: Counted(left, c, z),
  h: X.First(True{}, First.steps(X.Fixed.size(z)), c, X.Fixed.driver(z), Br.Says.wants{}, z, X.Start(None{}, X.Run.i(X.Fixed.run(z))), Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, On.Fresh(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), Sv.Spirv.turn(ts))) &
      S.Control.is(Mm.Buffers.settle(On.Fresh(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), Sv.Spirv.turn(ts))), 1, 0)) -> X.Inv(z, X.Fixed.host(z), X.Fixed.b(z), Pos.first(z, c, left), First.x(z, order, ts, gs)):
  match h:
    case Tuple{st, +ct}:
      Tuple{Tuple{{==}, {==}}, Tuple{order, Tuple{ts, Tuple{gs, Tuple{Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), Tuple{Tuple{st, Tuple{Inl{Tuple{{==}, Tuple{{==}, {==}}}}, Tuple{Tuple{fine, fit}, Tuple{Tuple{Tuple{{==}, {==}}, ct}, cn}}}}, Tuple{{==}, gr}}}}}}}

# the numbers of a run with a trace
def counted(+z: X.Fixed, +c: Nat, h: Some.rest(X.Run.rs(X.Fixed.run(z)), z, X.Start(None{}, X.Run.i(X.Fixed.run(z))))) -> Hp.Ex(Nat, n => Counted(Some{n}, Some{c}, z)):
  match h:
    case Tuple{+r, +q}:
      +k = {First.steps(X.Fixed.size(z)) : Nat}
      Tuple{Nat.add(k, Nat.add(c, r)), Tuple{Tuple{r, Tuple{K.le.mono(k, r, Nat.add(c, r), K.le.right(c, r)), q}}, Tuple{c, Tuple{{==}, K.le.mono(k, c, Nat.add(c, r), K.le.add(c, r))}}}}

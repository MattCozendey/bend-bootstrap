# X2: the host after a dispatch between two turns
# ==============================================
#
# host: X.Host.law of lanes_x2.bend in the place boots, from Boots.host.law and Module.law of lanes_x2_laws.bend. The host takes a request or a result, gives an input, a response or pages, or the run ends as Flow does.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U321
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

import ./lanes_x2_ends.bend as En
import ./lanes_x2_session.bend as Sn
import ./lanes_x2_host.bend as Ho

def Place(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>) -> X.Pos:
  X.Pos{X.Place.boots{o, i}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}

# the status is this one
def status(+u: U32, +q: Nat, +e: {U32.to_nat(u) == q : Nat}) -> {U32.from_nat(q) == u : U32}:
  %e : {U32.from_nat(_) == u : U32}
  U321.back(u)

# Numbers
# -------

def counts.less(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +o: Br.Says, +i: Nat, +j: Nat, +h: Lo.Le(j, i), c: X.Counts(left, X.Place.boots{o, i}, z, s, xs)) -> X.Counts(left, X.Place.boots{o, j}, z, s, xs):
  match left c:
    case None{} _:
      Unit{}
    case Some{+n} Tuple{+r, Tuple{+le, +g}}:
      Tuple{r, Tuple{K.le.trans(Nat.add(j, r), Nat.add(i, r), n, (%K.add.comm(r, j) : Lo.Le(_, Nat.add(i, r)); %K.add.comm(r, i) : Lo.Le(Nat.add(r, j), _); K.le.mono(r, j, i, h)), le), g}}

# the host has the request now
def rest.asked(xs: X.Bs(), +z: X.Fixed, +s: Fl.Step, +s0: Fl.Step, +a: T.Bytes(), +f: Fl.Val, +r: Nat, +es: {s == Br.Start.next(Fs.Turn.ask{a, f}, xs, s0) : Fl.Step}, h: X.Rest.boots(Br.Says.gives{Fs.Turn.ask{a, f}}, xs, z, s, r)) -> X.Rest.boots(Br.Says.wants{}, xs, z, s, r):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+i, +us}:
      %Equal.sym(Fl.Step, s, X.Start(Some{f}, i), es) : X.Rest(us, z, _, r)
      h

def counts.asked(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +s0: Fl.Step, +xs: X.Bs(), +a: T.Bytes(), +f: Fl.Val, +i: Nat, +es: {s == Br.Start.next(Fs.Turn.ask{a, f}, xs, s0) : Fl.Step}, c: X.Counts(left, X.Place.boots{Br.Says.gives{Fs.Turn.ask{a, f}}, i}, z, s, xs)) -> X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, xs):
  match left c:
    case None{} _:
      Unit{}
    case Some{+n} Tuple{+r, Tuple{+le, +g}}:
      Tuple{r, Tuple{le, rest.asked(xs, z, s, s0, a, f, r, es, g)}}

# the program has the first one of xs now
def counts.taken(left: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +x: T.Bytes(), +xs: X.Bs(), +i: Nat, c: X.Counts(left, X.Place.boots{Br.Says.wants{}, i}, z, s, Con{x, xs})) -> X.Counts(left, X.Place.boots{Br.Says.has{}, i}, z, s, xs):
  match left c:
    case None{} _:
      Unit{}
    case Some{+n} Tuple{+r, Tuple{+le, +g}}:
      Tuple{r, Tuple{le, g}}

# The next dispatch
# -----------------

def held(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +b: Mm.Buffers, +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs), bo: Br.Boots(True{}, i, X.Fixed.driver(z), o, X.Turn.of(z, s, X.Bank(odd), e, w0), xs, b), +kp: L.Kept(z, Mm.Buffers.settle(b))) ->
  X.Held(True{}, z, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, i, left), b):
  match kp:
    case Tuple{+sz, +ct}:
      Tuple{Tuple{bo, sz}, Tuple{wh, Tuple{fine, Tuple{Tuple{fw, ct}, cn}}}}

# the host goes on with the buffers b, from the place w, and this is what is left to say of the place after it
def goes(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +o: Br.Says, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +b: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +wh: X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs), +cn: X.Counts(left, X.Place.boots{o, i}, z, s, xs),
  h: Sigma<Nat, j2 => Lo.Le(j2, i) & Br.Boots(True{}, j2, X.Fixed.driver(z), o, X.Turn.of(z, s, X.Bank(odd), e, w0), xs, On.Fresh(b, Sv.Spirv.turn(ts))) & L.Kept(z, Mm.Buffers.settle(On.Fresh(b, Sv.Spirv.turn(ts))))>) -> X.Hosted(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), b, order, ts, gs, xs, qs)):
  match h:
    case Tuple{+j2, Tuple{+le, Tuple{bo, +kp}}}:
      Ho.on(module, z, w, Place(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, j2, left), order, ts, gs, b, fine, gr, el, kp, held(z, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, o, j2, left, On.Fresh(b, Sv.Spirv.turn(ts)), wh, fine, fw, counts.less(left, z, s, xs, o, i, j2, le, cn), bo, kp))

# The input
# ---------

def Bytes.head(xs: X.Bs(), a: T.Bytes()) -> T.Bytes():
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      a

def Bytes.tail(xs: X.Bs()) -> X.Bs():
  match xs:
    case Con{_, rest}:
      rest
    case Nil{}:
      Nil{}

# a turn begins: where the session is then
def Begins(+z: X.Fixed, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs()) -> Data:
  Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), us => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j => X.Goes.where(z, t, n, us, asked, k, j, s, xs, qs)))))))

# x starts a turn
def Input(+z: X.Fixed, +x: T.Bytes()) -> Data:
  Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), us => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => F.At(t, n, X.Fixed.blocks(z), None{}, X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z)), us, asked, k, x))))))

def input(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +x: T.Bytes(), +rest: X.Bs(), +qs: X.Bs(), h: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Con{x, rest}, qs)) -> Input(z, x):
  match h:
    case Inl{Tuple{+ex, _}}:
      Tuple{0n, Tuple{0n, Tuple{X.Run.rs(X.Fixed.run(z)), Tuple{Nil{}, Tuple{None{}, Tuple{{==}, Tuple{Equal.sym(T.Bytes(), x, X.Run.i(X.Fixed.run(z)), Equal.cong(X.Bs(), T.Bytes(), y => Bytes.head(y, x), Con{x, rest}, Con{X.Run.i(X.Fixed.run(z)), X.Run.rs(X.Fixed.run(z))}, ex)), {==}}}}}}}}
    case Inr{Tuple{+a, Tuple{+f, Tuple{+ps, Tuple{Tuple{+at, Tuple{+m, +em}}, Tuple{_, Tuple{+ex, _}}}}}}}:
      +i0 = {X.Run.i(X.Fixed.run(z)) : T.Bytes()}
      +rs0 = {X.Run.rs(X.Fixed.run(z)) : X.Bs()}
      +eu = {Equal.sym(X.Bs(), Con{x, rest}, us, ex) : {us == Con{x, rest} : X.Bs()}}
      Tuple{1n+t, Tuple{Nat.add(n, m), Tuple{rest, Tuple{F.app(asked, [a]), Tuple{Some{f}, Sn.after(t, n, m, X.Fixed.blocks(z), None{}, i0, rs0, x, rest, asked, k, j, a, f, em, (%eu : F.At(t, n, X.Fixed.blocks(z), None{}, i0, rs0, _, asked, k, j); at))}}}}}

def begins(+z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +x: T.Bytes(), +rest: X.Bs(), +qs: X.Bs(), h: X.Says.where(Br.Says.wants{}, z, t, n, us, asked, k, j, s, Con{x, rest}, qs)) -> Begins(z, s, rest, qs):
  match h:
    case Inl{Tuple{+ex, Tuple{+eq, +es}}}:
      +i0 = {X.Run.i(X.Fixed.run(z)) : T.Bytes()}
      +rs0 = {X.Run.rs(X.Fixed.run(z)) : X.Bs()}
      Tuple{0n, Tuple{0n, Tuple{rs0, Tuple{Nil{}, Tuple{None{}, Tuple{i0, Tuple{Tuple{{==}, Tuple{{==}, {==}}}, Tuple{es, Tuple{Equal.cong(X.Bs(), X.Bs(), y => Bytes.tail(y), Con{x, rest}, Con{i0, rs0}, ex), (%Equal.sym(X.Bs(), qs, Nil{}, eq) : X.Said.qs(Nil{}, _); {==})}}}}}}}}}
    case Inr{Tuple{+a, Tuple{+f, Tuple{+ps, Tuple{Tuple{+at, Tuple{+m, +em}}, Tuple{+es, Tuple{+ex, Tuple{+eq, +ep}}}}}}}}:
      +i0 = {X.Run.i(X.Fixed.run(z)) : T.Bytes()}
      +rs0 = {X.Run.rs(X.Fixed.run(z)) : X.Bs()}
      +eu = {Equal.sym(X.Bs(), Con{x, rest}, us, ex) : {us == Con{x, rest} : X.Bs()}}
      Tuple{1n+t, Tuple{Nat.add(n, m), Tuple{rest, Tuple{F.app(asked, [a]), Tuple{Some{f}, Tuple{x, Tuple{Sn.after(t, n, m, X.Fixed.blocks(z), None{}, i0, rs0, x, rest, asked, k, j, a, f, em, (%eu : F.At(t, n, X.Fixed.blocks(z), None{}, i0, rs0, _, asked, k, j); at)),
        Tuple{(%eu : {s == Br.Start.next(Fs.Turn.ask{a, f}, _, X.Start(k, j)) : Fl.Step}; es), Tuple{{==}, (%Equal.sym(X.Bs(), qs, Con{a, ps}, eq) : X.Said.qs(F.app(asked, [a]), _); En.rev.con(a, ps, asked, ep))}}}}}}}}}

# an input that does not fit: the driver has limits
def fit.no(+b: Bool, +free: Bool, h: Gc.Alt({free == False{} : Bool}, {b == True{} : Bool}), +e: {b == False{} : Bool}) -> {free == False{} : Bool}:
  match h:
    case Inl{f}:
      f
    case Inr{+g}:
      K.ft({free == False{} : Bool}, Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, g), e))

def fit.not(law0: L.Fit.law(), +z: X.Fixed, +s: Fl.Step, +x: T.Bytes(), +rest: X.Bs(), +qs: X.Bs(), +fine: X.Fixed.fine(z), h: Input(z, x), +e: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == False{} : Bool}) -> {X.Run.free(X.Fixed.run(z)) == False{} : Bool}:
  match h:
    case Tuple{+t, Tuple{+n, Tuple{+us, Tuple{+asked, Tuple{+k, +at}}}}}:
      fit.no(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), X.Run.free(X.Fixed.run(z)), law0(z)(t)(n)(us)(asked)(k)(x)(fine)(at), e)

def begun(module: L.Module.law(), +z: X.Fixed, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +i: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +b: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +fine: X.Fixed.fine(z), +fw: Gc.And(L.Epoch.few(e), X.Lanes.fine(w0)), +cn: X.Counts(left, X.Place.boots{Br.Says.has{}, i}, z, s, xs), +bg: Begins(z, s, xs, qs),
  h: Sigma<Nat, j2 => Lo.Le(j2, i) & Br.Boots(True{}, j2, X.Fixed.driver(z), Br.Says.has{}, X.Turn.of(z, s, X.Bank(odd), e, w0), xs, On.Fresh(b, Sv.Spirv.turn(ts))) & L.Kept(z, Mm.Buffers.settle(On.Fresh(b, Sv.Spirv.turn(ts))))>) -> X.Hosted(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), b, order, ts, gs, xs, qs)):
  match bg:
    case Tuple{+t1, Tuple{+n1, Tuple{+us1, Tuple{+asked1, Tuple{+k1, Tuple{+j1, +wh}}}}}}:
      goes(module, z, t1, n1, us1, asked1, k1, j1, s, xs, qs, odd, e, w0, Br.Says.has{}, i, left, w, el, order, ts, gs, b, gr, fine, fw, wh, cn, h)

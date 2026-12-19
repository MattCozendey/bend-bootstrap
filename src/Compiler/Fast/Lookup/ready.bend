import Base
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_steps.bend as S
import ./raw.bend as U
import ../../need_big.bend as J
import ../Retrieval/spec.bend as R
import ../Hash/entry.bend as E
import ./proof.bend as L
import ./probe.bend as P
import ./scan.bend as X

import ../Native/impl.bend as N
import ../Hash/state.bend as H
import ../Build/spec.bend as T
import ./fuel.bend as F
import ./machine.bend as G

def mode(im: R.Epoch) -> Bool:
  match im:
    case R.Epoch{_, full, _, _, _, _, _}: full

def pages(im: R.Epoch) -> U32:
  match im:
    case R.Epoch{_, _, pg, _, _, _, _}: pg

def start(route: E.Route, +im: R.Epoch, key: List<&2, Word(8n)>) -> U32:
  P.directory(route, im, key, pages(im))

def geometry(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, w: Nat) -> Data:
  S.P2({mode(im) == E.full(route) : Bool}, S.P2(L.room(im, key, w), P.layout(route, im, key, pages(im))))

# The status test observes only whether the probe produced a usable
# answer, never which ID was returned. Zero is a usable miss.
def success(out: Maybe<&2, U32>) -> Bool:
  match out:
    case None{}: False{}
    case Some{_}: True{}

def usable(im: R.Epoch, key: List<&2, Word(8n)>) -> Data:
  {success(R.outcome(R.probe(im, key))) == True{} : Bool}

def tested(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, w: Nat) -> Data:
  S.P2(geometry(route, im, key, w), usable(im, key))

def status(+im: R.Epoch, +key: List<&2, Word(8n)>, +a: U32, ok: usable(im, key),
  h: P.verdict(im, key, a)) -> P.accepted(im, key, a):
  match h:
    case Inl{pending}:
      Empty.absurd(P.accepted(im, key, a),
        J.false_ne_true((%pending : {success(R.outcome(_)) == True{} : Bool}; ok)))
    case Inr{choice}:
      match choice:
        case Inl{refusal}:
          (_, none) = refusal
          Empty.absurd(P.accepted(im, key, a), J.false_ne_true((%none : {success(_) == True{} : Bool}; ok)))
        case Inr{accepted}: accepted

def raw(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +id: U32, +ticks: Nat,
  same: {mode(im) == E.full(route) : Bool},
  done: {U.run(ticks, P.enter(route, im, key, pages(im))) == T.done(pages(im), id, L.temp(im, key)) : S.MStep}) ->
  F.answer(R.probe(im, key), id, T.mem(pages(im), L.temp(im, key))):
  match im:
    case R.Epoch{+d, +full, +pg, +s, +fuel, +m, +arena}:
      +v = W.Wasm.write.bytes(key, s, m)
      +fs : List<&2, W.Wasm.Frame> = [W.Wasm.Frame{N.lookup(full, d), [], 1n, [],
        [s, X.length(key), 0, 0, 0, 0, 0, 0, 0, 0]}]
      F.dich(ticks, fuel, fs, T.mem(pg, v), id, T.mem(pg, v),
        (%Equal.sym(Bool, full, E.full(route), same) :
         {U.run(ticks, H.enter(_, d, pg, v, s, X.length(key))) == T.done(pg, id, v) : S.MStep}; done))

def verify(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +same: {mode(im) == E.full(route) : Bool}, fit: L.room(im, key, w), +a: U32,
  h: X.result(32n, im, key, pages(im), a, P.enter(route, im, key, pages(im)))) -> P.verdict(im, key, a):
  (+id, (path, (+ticks, done))) = h
  P.classify(im, key, a, w, hw, fit, id, T.mem(pages(im), L.temp(im, key)), path,
    raw(route, im, key, id, ticks, same, done))

def decide(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  same: {mode(im) == E.full(route) : Bool}, +fit: L.room(im, key, w), shape: P.layout(route, im, key, pages(im))) ->
  P.verdict(im, key, P.directory(route, im, key, pages(im))):
  verify(route, im, key, w, hw, same, fit, P.directory(route, im, key, pages(im)),
    P.execute(route, im, key, pages(im), w, hw, fit, shape))

def test(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: geometry(route, im, key, w)) -> P.verdict(im, key, start(route, im, key)):
  (same, (+fit, shape)) = h
  +eq : {P.directory(route, im, key, pages(im)) == start(route, im, key) : U32} = {==}
  %eq : P.verdict(im, key, _)
  decide(route, im, key, w, hw, same, fit, shape)

def read(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: tested(route, im, key, w)) -> P.accepted(im, key, start(route, im, key)):
  (shape, ok) = h
  status(im, key, start(route, im, key), ok, test(route, im, key, w, hw, shape))

def prepared(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: tested(route, im, key, w)) -> R.prepared(im, key):
  U.snd({L.exact(32n, im, key, start(route, im, key)) == Some{R.slot(im, key)} : Maybe<&2, U32>},
    R.prepared(im, key), read(route, im, key, w, hw, h))

def nonzero(+r: Maybe<&2, U32>, nz: {U32.is_zero(R.handle(r)) == False{} : Bool}) ->
  {success(r) == True{} : Bool}:
  match r:
    case None{}: Empty.absurd({False{} == True{} : Bool}, J.true_ne_false(nz))
    case Some{_}: {==}

def found(+im: R.Epoch, +key: List<&2, Word(8n)>, nz: {U32.is_zero(R.slot(im, key)) == False{} : Bool},
  h: R.prepared(im, key)) -> R.issued(im, key):
  (_, branch) = h
  match branch:
    case Inl{miss}:
      Empty.absurd(R.issued(im, key), J.true_ne_false((%miss : {U32.is_zero(_) == False{} : Bool}; nz)))
    case Inr{spelling}: (nz, spelling)

def issued(+route: E.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  h: geometry(route, im, key, w), +nz: {U32.is_zero(R.slot(im, key)) == False{} : Bool}) -> R.issued(im, key):
  found(im, key, nz, prepared(route, im, key, w, hw, (h, nonzero(R.outcome(R.probe(im, key)), nz))))



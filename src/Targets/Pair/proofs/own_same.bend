# The coordinator that ships runs as low
# ======================================
#
# LEMMA same: the run of St.step that stops with o before an input is a run of low that stops too, maybe one input before, or it
# has no round left. In the last case low has no end one round before. The host has the handle 0 (own_kept.bend).

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/follows.bend as F
import ../low.bend as Lo
import ../steps.bend as St
import ../top.bend as To
import ./low_halts.bend as Ha
import ./own_held.bend as Hd
import ./own_keeps.bend as Ke
import ./own_kept.bend as Kt
import ./own_law.bend as La

# the runs from a turn on: of the steps and of low, where both may stop, and of low that does not stop
def ships(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +t: H.Pulse<F.Cut<St.State>>) -> Oc.Outcome:
  Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~F.Cut<St.State>, ~(k => x => F.Cut.next(~St.State, ~St.step, k, x)), g, p, h, t)

def cut(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +t: H.Pulse<F.Cut<Lo.Low<To.Top>>>) -> Oc.Outcome:
  Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~F.Cut<Lo.Low<To.Top>>, ~(k => a => F.Cut.next(~Lo.Low<To.Top>, ~Lo.Low.step(~To.Top, ~To.Top.next), k, a)), g, p, h, t)

def whole(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +t: H.Pulse<Lo.Low<To.Top>>) -> Oc.Outcome:
  Raw.Raw.loop(~X, ~drive, ~read, ~replay, ~Lo.Low<To.Top>, ~Lo.Low.step(~To.Top, ~To.Top.next), g, p, h, t)

type Res<-F: Data, -Q: Data, -P: @-n: Nat -> Data> is Data:
  Res.same{n: Nat, e: P(n)}
  Res.fell{e: F}
  Res.quit{e: Q}

# low has no end one round before
def Late(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +t: H.Pulse<Lo.Low<To.Top>>) -> Data:
  match g:
    case 0n: Unit
    case 1n+k: {whole(~X, ~drive, ~read, ~replay, k, p, h, t) == Oc.Outcome.not_done{} : Oc.Outcome}

# x against the runs of low from its turn t on
def PRes(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +t: H.Pulse<Lo.Low<To.Top>>, +x: Oc.Outcome) -> Data:
  Res<{x == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}, K.P2({x == Oc.Outcome.not_done{} : Oc.Outcome}, Late(~X, ~drive, ~read, ~replay, g, p, h, t)), n => {x == cut(~X, ~drive, ~read, ~replay, g, p, h, F.Cut.after(~Lo.Low<To.Top>, n, Oc.Outcome.out_of_memory{}, t)) : Oc.Outcome}>

# the same from its state s with the input a
def SRes(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +s: Lo.Low<To.Top>, +a: T.Bytes(), +x: Oc.Outcome) -> Data:
  Res<Empty, K.P2({x == Oc.Outcome.not_done{} : Oc.Outcome}, Late(~X, ~drive, ~read, ~replay, g, p, h, Lo.Low.step(~To.Top, ~To.Top.next, s, a))), n => {x == cut(~X, ~drive, ~read, ~replay, g, p, h, F.Cut.next(~Lo.Low<To.Top>, ~Lo.Low.step(~To.Top, ~To.Top.next), F.Cut{n, Oc.Outcome.out_of_memory{}, s}, a)) : Oc.Outcome}>

# after the operations of a request, which give the host w
def LateT(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, k: Nat, +p: Raw.Raw.Plan<X>, +w: Maybe<&2, Raw.Raw.Host<X>>, +s: Lo.Low<To.Top>) -> Data:
  match k:
    case 0n: Unit
    case 1n+j: {Raw.Raw.turn(~X, w, v => a => whole(~X, ~drive, ~read, ~replay, j, p, v, Lo.Low.step(~To.Top, ~To.Top.next, s, a))) == Oc.Outcome.not_done{} : Oc.Outcome}

def TRes(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, +w: Maybe<&2, Raw.Raw.Host<X>>, +s: Lo.Low<To.Top>, +x: Oc.Outcome) -> Data:
  Res<Empty, K.P2({x == Oc.Outcome.not_done{} : Oc.Outcome}, LateT(~X, ~drive, ~read, ~replay, k, p, w, s)), n => {x == Raw.Raw.turn(~X, w, v => a => cut(~X, ~drive, ~read, ~replay, k, p, v, F.Cut.next(~Lo.Low<To.Top>, ~Lo.Low.step(~To.Top, ~To.Top.next), F.Cut{n, Oc.Outcome.out_of_memory{}, s}, a))) : Oc.Outcome}>

# The ends
# --------

def stop.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +c: F.Cut<St.State>, o: Oc.Outcome, stops: {La.is_stop(o) == True{} : Bool}) ->
  {ships(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{c, o}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}:
  match g o:
    case 0n Oc.Outcome.halt{+q, +bs}: K.ff({ships(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{c, Oc.Outcome.halt{q, bs}}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}, stops)
    case 0n Oc.Outcome.not_done{}: K.ff({ships(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{c, Oc.Outcome.not_done{}}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}, stops)
    case 0n Oc.Outcome.yield{_}: {==}
    case 0n Oc.Outcome.out_of_memory{}: {==}
    case 0n Oc.Outcome.out_of_stack{}: {==}
    case 0n Oc.Outcome.refused{}: {==}
    case 0n Oc.Outcome.no_result{}: {==}
    case 0n Oc.Outcome.unsupported{}: {==}
    case 0n Oc.Outcome.trap{}: {==}
    case 1n+(+k) Oc.Outcome.halt{+q, +bs}: K.ff({ships(~X, ~drive, ~read, ~replay, 1n+k, p, h, H.Pulse.end{c, Oc.Outcome.halt{q, bs}}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}, stops)
    case 1n+(+k) Oc.Outcome.not_done{}: K.ff({ships(~X, ~drive, ~read, ~replay, 1n+k, p, h, H.Pulse.end{c, Oc.Outcome.not_done{}}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}, stops)
    case 1n+_ Oc.Outcome.yield{_}: {==}
    case 1n+_ Oc.Outcome.out_of_memory{}: {==}
    case 1n+_ Oc.Outcome.out_of_stack{}: {==}
    case 1n+_ Oc.Outcome.refused{}: {==}
    case 1n+_ Oc.Outcome.no_result{}: {==}
    case 1n+_ Oc.Outcome.unsupported{}: {==}
    case 1n+_ Oc.Outcome.trap{}: {==}

def low.stop.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +c: F.Cut<Lo.Low<To.Top>>) -> {cut(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{c, Oc.Outcome.out_of_memory{}}) == Raw.Raw.fall(~X, h, p, replay) : Oc.Outcome}:
  match g:
    case 0n: {==}
    case 1n+_: {==}

def halt.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +c: F.Cut<St.State>, +q: List<&2, T.Bytes()>, +bs: T.Bytes()) ->
  {ships(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{c, Oc.Outcome.halt{q, bs}}) == Raw.Raw.end(~X, h, Raw.Raw.read(bs)) : Oc.Outcome}:
  match g:
    case 0n: {==}
    case 1n+_: {==}

# after the last message of low, the steps send an empty request, and then give the result
def ended(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, m: Nat, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, +s: Lo.Low<To.Top>, +q: List<&2, T.Bytes()>, +bs: T.Bytes()) ->
  PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.halt{q, bs}}, ships(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.ends{bs}}, Nil{}))):
  match m:
    case 0n: Res.fell{stop.is(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut{0n, o, St.State.ends{bs}}, o, stops)}
    case 1n+(+j): Res.same{0n, halt.is(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut{j, o, St.State.ends{Nil{}}}, Nil{}, bs)}

# A request
# ---------

def late.turn(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, k: Nat, +p: Raw.Raw.Plan<X>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +out: List<&2, Nat>, +s: Lo.Low<To.Top>, e: Late(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, Lo.Low.step(~To.Top, ~To.Top.next, s, Raw.Raw.write(out)))) ->
  LateT(~X, ~drive, ~read, ~replay, k, p, Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, out}}, s):
  match k:
    case 0n: Unit{}
    case 1n+_: e

def step.turn(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +out: List<&2, Nat>, +s: Lo.Low<To.Top>, +x: Oc.Outcome, r: SRes(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, Raw.Raw.write(out), x)) ->
  TRes(~X, ~drive, ~read, ~replay, k, p, Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, out}}, s, x):
  match r:
    case Res.same{+n, +e}: Res.same{n, e}
    case Res.fell{+e}: Empty.absurd(TRes(~X, ~drive, ~read, ~replay, k, p, Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, out}}, s, x), e)
    case Res.quit{Tuple{+e, +l}}: Res.quit{(e, late.turn(~X, ~drive, ~read, ~replay, k, p, ss, hm, top, i, qs, vs, out, s, l))}

def turn.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, w: Maybe<&2, Raw.Raw.Host<X>>, +m: Nat, +o: Oc.Outcome, +s: Lo.Low<To.Top>, held: Hd.Holds(X, w), keep: Ke.KeepS(To.Top, s), ih: @+m: Nat -> @+ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>> -> @+hm: Tr.Tree<Maybe<&2, T.Bytes()>> -> @+top: Nat -> @+i: T.Bytes() -> @+qs: List<&2, T.Bytes()> -> @+vs: List<&2, Raw.Raw.Seen> -> @+s: Lo.Low<To.Top> -> @+a: T.Bytes() -> Hd.Held(X, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}) -> Ke.KeepS(To.Top, s) -> SRes(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a)))) ->
  TRes(~X, ~drive, ~read, ~replay, k, p, w, s, Raw.Raw.turn(~X, w, v => a => ships(~X, ~drive, ~read, ~replay, k, p, v, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a)))):
  match w:
    case None{}: Res.same{0n, {==}}
    case Some{Raw.Raw.Host{+ss, +hm, +top, +i, +qs, +vs, +out}}:
      step.turn(~X, ~drive, ~read, ~replay, k, p, ss, hm, top, i, qs, vs, out, s, ships(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, Raw.Raw.write(out))), ih(m)(ss)(hm)(top)(i)(qs)(vs)(s)(Raw.Raw.write(out))(held)(keep))

def late.reply(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, k: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +s: Lo.Low<To.Top>, +q: T.Bytes(), e: LateT(~X, ~drive, ~read, ~replay, k, p, Kt.msg(~X, ~drive, ~read, ~replay, p, h, q), s)) -> {whole(~X, ~drive, ~read, ~replay, k, p, h, H.Pulse.reply{s, q}) == Oc.Outcome.not_done{} : Oc.Outcome}:
  match k:
    case 0n: {==}
    case 1n+_: e

def turn.reply(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +s: Lo.Low<To.Top>, +q: T.Bytes(), +x: Oc.Outcome, r: TRes(~X, ~drive, ~read, ~replay, k, p, Kt.msg(~X, ~drive, ~read, ~replay, p, h, q), s, x)) -> PRes(~X, ~drive, ~read, ~replay, 1n+k, p, h, H.Pulse.reply{s, q}, x):
  match r:
    case Res.same{+n, +e}: Res.same{n, e}
    case Res.fell{+e}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, h, H.Pulse.reply{s, q}, x), e)
    case Res.quit{Tuple{+e, +l}}: Res.quit{(e, late.reply(~X, ~drive, ~read, ~replay, k, p, h, s, q, l))}

# the operation that changes nothing
def nothing.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, held: Hd.Held(X, h)) -> {Kt.msg(~X, ~drive, ~read, ~replay, p, h, St.nothing()) == Some{h} : Maybe<&2, Raw.Raw.Host<X>>}:
  Hd.part.still(~X, ~drive, ~read, ~replay, p, h, held)

# The turn t of low
# -----------------

def zero.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +m: Nat, +o: Oc.Outcome, t: H.Pulse<Lo.Low<To.Top>>, halts: Ha.Halts(To.Top, t)) -> PRes(~X, ~drive, ~read, ~replay, 0n, p, h, t, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(t)))):
  match t:
    case H.Pulse.reply{_, Nil{}}: Res.quit{({==}, Unit{})}
    case H.Pulse.reply{_, Con{_, _}}: Res.quit{({==}, Unit{})}
    case H.Pulse.end{_, Oc.Outcome.halt{_, _}}: Res.quit{({==}, Unit{})}
    case H.Pulse.end{+s, Oc.Outcome.yield{+z}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.yield{z}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.yield{z}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.out_of_memory{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.out_of_memory{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.out_of_memory{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.out_of_stack{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.out_of_stack{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.out_of_stack{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.refused{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.refused{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.refused{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.no_result{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.no_result{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.no_result{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.unsupported{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.unsupported{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.unsupported{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.trap{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.trap{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.trap{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.not_done{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 0n, p, h, H.Pulse.end{s, Oc.Outcome.not_done{}}, ships(~X, ~drive, ~read, ~replay, 0n, p, h, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.not_done{}})))), halts)

def pulse.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +k: Nat, +p: Raw.Raw.Plan<X>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +m: Nat, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, t: H.Pulse<Lo.Low<To.Top>>, halts: Ha.Halts(To.Top, t), +held: Hd.Held(X, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}), +keep: Ke.KeepP(To.Top, t), ih: @+m: Nat -> @+ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>> -> @+hm: Tr.Tree<Maybe<&2, T.Bytes()>> -> @+top: Nat -> @+i: T.Bytes() -> @+qs: List<&2, T.Bytes()> -> @+vs: List<&2, Raw.Raw.Seen> -> @+s: Lo.Low<To.Top> -> @+a: T.Bytes() -> Hd.Held(X, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}) -> Ke.KeepS(To.Top, s) -> SRes(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a)))) ->
  PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, t, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(t)))):
  match t:
    case H.Pulse.reply{+s, Con{+y, +ys}}:
      +ks = K.p2.fst(Ke.KeepS(To.Top, s), Ke.Asks(Con{y, ys}), keep)
      +kq = K.p2.snd(Ke.KeepS(To.Top, s), Ke.Asks(Con{y, ys}), keep)
      turn.reply(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, Con{y, ys}, Raw.Raw.turn(~X, Kt.msg(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, Con{y, ys}), v => a => ships(~X, ~drive, ~read, ~replay, k, p, v, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a))),
        turn.is(~X, ~drive, ~read, ~replay, k, p, Kt.msg(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, Con{y, ys}), m, o, s, Kt.msg.holds(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, Con{y, ys}, kq, held), ks, ih))
    case H.Pulse.reply{+s, Nil{}}:
      +ks = K.p2.fst(Ke.KeepS(To.Top, s), Ke.Asks(Nil{}), keep)
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Kt.msg(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, St.nothing()), Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}}, nothing.is(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, held)) : PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.reply{s, Nil{}}, Raw.Raw.turn(~X, _, v => a => ships(~X, ~drive, ~read, ~replay, k, p, v, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a))))
      turn.reply(~X, ~drive, ~read, ~replay, k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, Nil{}, Raw.Raw.turn(~X, Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}}, v => a => ships(~X, ~drive, ~read, ~replay, k, p, v, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a))), turn.is(~X, ~drive, ~read, ~replay, k, p, Some{Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}}, m, o, s, held, ks, ih))
    case H.Pulse.end{+s, Oc.Outcome.halt{+q, +bs}}: ended(~X, ~drive, ~read, ~replay, k, p, ss, hm, top, i, qs, vs, m, o, stops, s, q, bs)
    case H.Pulse.end{+s, Oc.Outcome.yield{+z}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.yield{z}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.yield{z}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.out_of_memory{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.out_of_memory{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.out_of_memory{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.out_of_stack{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.out_of_stack{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.out_of_stack{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.refused{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.refused{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.refused{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.no_result{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.no_result{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.no_result{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.unsupported{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.unsupported{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.unsupported{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.trap{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.trap{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.trap{}})))), halts)
    case H.Pulse.end{+s, Oc.Outcome.not_done{}}: Empty.absurd(PRes(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, H.Pulse.end{s, Oc.Outcome.not_done{}}, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, m, o, St.told(H.Pulse.end{s, Oc.Outcome.not_done{}})))), halts)

# A state of low and its input
# ----------------------------

def pulse.step(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +s: Lo.Low<To.Top>, +a: T.Bytes(), +x: Oc.Outcome, r: PRes(~X, ~drive, ~read, ~replay, g, p, h, Lo.Low.step(~To.Top, ~To.Top.next, s, a), x)) -> SRes(~X, ~drive, ~read, ~replay, g, p, h, s, a, x):
  match r:
    case Res.same{+n, +e}: Res.same{1n+n, e}
    case Res.fell{+e}:
      Res.same{0n, Equal.trans(Oc.Outcome, x, Raw.Raw.fall(~X, h, p, replay), cut(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{F.Cut{0n, Oc.Outcome.out_of_memory{}, s}, Oc.Outcome.out_of_memory{}}), e,
        Equal.sym(Oc.Outcome, cut(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{F.Cut{0n, Oc.Outcome.out_of_memory{}, s}, Oc.Outcome.out_of_memory{}}), Raw.Raw.fall(~X, h, p, replay), low.stop.is(~X, ~drive, ~read, ~replay, g, p, h, F.Cut{0n, Oc.Outcome.out_of_memory{}, s})))}
    case Res.quit{+e}: Res.quit{e}

def now.is(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +g: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, +s: Lo.Low<To.Top>, +a: T.Bytes()) -> SRes(~X, ~drive, ~read, ~replay, g, p, h, s, a, ships(~X, ~drive, ~read, ~replay, g, p, h, F.Cut.next(~St.State, ~St.step, F.Cut{0n, o, St.State.runs{s}}, a))):
  Res.same{0n, Equal.trans(Oc.Outcome, ships(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{F.Cut{0n, o, St.State.runs{s}}, o}), Raw.Raw.fall(~X, h, p, replay), cut(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{F.Cut{0n, Oc.Outcome.out_of_memory{}, s}, Oc.Outcome.out_of_memory{}}),
    stop.is(~X, ~drive, ~read, ~replay, g, p, h, F.Cut{0n, o, St.State.runs{s}}, o, stops),
    Equal.sym(Oc.Outcome, cut(~X, ~drive, ~read, ~replay, g, p, h, H.Pulse.end{F.Cut{0n, Oc.Outcome.out_of_memory{}, s}, Oc.Outcome.out_of_memory{}}), Raw.Raw.fall(~X, h, p, replay), low.stop.is(~X, ~drive, ~read, ~replay, g, p, h, F.Cut{0n, Oc.Outcome.out_of_memory{}, s})))}

# LEMMA
def same(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, g: Nat, +p: Raw.Raw.Plan<X>, m: Nat, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +s: Lo.Low<To.Top>, +a: T.Bytes(), +held: Hd.Held(X, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}), +keep: Ke.KeepS(To.Top, s)) -> SRes(~X, ~drive, ~read, ~replay, g, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~X, ~drive, ~read, ~replay, g, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a))):
  match g m:
    case 0n 0n: now.is(~X, ~drive, ~read, ~replay, 0n, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, o, stops, s, a)
    case 1n+(+k) 0n: now.is(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, o, stops, s, a)
    case 0n 1n+(+j):
      pulse.step(~X, ~drive, ~read, ~replay, 0n, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~X, ~drive, ~read, ~replay, 0n, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, j, o, St.told(Lo.Low.step(~To.Top, ~To.Top.next, s, a)))), zero.is(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, j, o, Lo.Low.step(~To.Top, ~To.Top.next, s, a), Ha.step.halts(~To.Top, ~To.Top.next, s, a)))
    case 1n+(+k) 1n+(+j):
      pulse.step(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~X, ~drive, ~read, ~replay, 1n+k, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.after(~St.State, j, o, St.told(Lo.Low.step(~To.Top, ~To.Top.next, s, a)))),
        pulse.is(~X, ~drive, ~read, ~replay, k, p, ss, hm, top, i, qs, vs, j, o, stops, Lo.Low.step(~To.Top, ~To.Top.next, s, a), Ha.step.halts(~To.Top, ~To.Top.next, s, a), held, Ke.step.keeps(~To.Top, ~To.Top.next, s, a, keep),
          +m => +ss => +hm => +top => +i => +qs => +vs => +s => +a => +held => +keep => same(~X, ~drive, ~read, ~replay, k, p, m, o, stops, ss, hm, top, i, qs, vs, s, a, held, keep)))

# A use with a small machine, since a template that nothing uses is not checked
# -----------------------------------------------------------------------------

def small.same(+g: Nat, +p: Raw.Raw.Plan<Unit>, +m: Nat, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<Unit>>>, +hm: Tr.Tree<Maybe<&2, T.Bytes()>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +s: Lo.Low<To.Top>, +a: T.Bytes(), +held: Hd.Held(Unit, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}), +keep: Ke.KeepS(To.Top, s)) ->
  SRes(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, g, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, s, a, ships(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, g, p, Raw.Raw.Host{ss, hm, top, i, qs, vs, Nil{}}, F.Cut.next(~St.State, ~St.step, F.Cut{m, o, St.State.runs{s}}, a))):
  same(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, g, p, m, o, stops, ss, hm, top, i, qs, vs, s, a, held, keep)

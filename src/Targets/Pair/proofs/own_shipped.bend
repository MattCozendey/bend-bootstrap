# The coordinator that ships gives the end of the loop, or of the ordinary program
# ================================================================================
#
# FACT ships: the law Ships of own_law.bend. No premise about a machine or a link stays.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../Model/raw_fall.bend as Rf
import ../Model/follows.bend as F
import ../Model/shipped.bend as Sh
import ../instances.bend as I
import ../low.bend as Lo
import ../steps.bend as St
import ../top.bend as To
import ./own_bridge.bend as Br
import ./own_fallen.bend as Fa
import ./own_kept.bend as Kt
import ./own_keeps.bend as Ke
import ./own_law.bend as La
import ./own_links.bend as Re
import ./own_loop.bend as Ol
import ./own_same.bend as Sa

def raw(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Ol.by_raw(~To.Top, ~To.Top.next, g, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs)

# from the first input on, with the drive of raw_loop.bend
def begun(+g: Nat, +n: Nat, +o: Oc.Outcome, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Sa.ships(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, g, Raw.Raw.Plan{roles, x, i, rs}, Kt.first(I.X, i, vs), F.Cut.next(~St.State, ~St.step, F.Cut{n, o, St.State.runs{Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links())}}, Raw.Raw.write([Raw.Raw.size(i)])))

def begun.is(+g: Nat, +n: Nat, +o: Oc.Outcome, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> {Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs) == begun(g, n, o, roles, x, i, rs, vs) : Oc.Outcome}:
  Br.loop.same(~F.Cut<St.State>, ~(k => x => F.Cut.next(~St.State, ~St.step, k, x)), g, Raw.Raw.Plan{roles, x, i, rs}, Kt.first(I.X, i, vs), F.Cut.next(~St.State, ~St.step, F.Cut{n, o, St.start()}, Raw.Raw.write([Raw.Raw.size(i)])))

# whole: as low that does not stop. falls: the ordinary program. late: no round is left, and low had no end one round before
type Mid<-A: Data, -C: Data, -B: @-e: Nat -> Data> is Data:
  Mid.whole{e: A}
  Mid.falls{f: Nat, e: B(f)}
  Mid.late{e: C}

def Middle(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome) -> Data:
  Mid<{a == raw(g, roles, x, i, rs, vs) : Oc.Outcome}, K.P2({a == Oc.Outcome.not_done{} : Oc.Outcome}, Sa.Late(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, g, Raw.Raw.Plan{roles, x, i, rs}, Kt.first(I.X, i, vs), Lo.Low.step(~To.Top, ~To.Top.next, Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links()), Raw.Raw.write([Raw.Raw.size(i)])))),
    f => {a == La.ordinary(f, roles, x, i, rs, vs) : Oc.Outcome}>

def fallen.mid(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, +b: Oc.Outcome, +e: {a == b : Oc.Outcome}, r: Fa.Fallen(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, g, roles, x, i, rs, Re.links(), vs, To.Top.start(St.cap(), St.slots()), b)) -> Middle(g, roles, x, i, rs, vs, a):
  match r:
    case Inl{+k}: Mid.whole{Equal.trans(Oc.Outcome, a, b, raw(g, roles, x, i, rs, vs), e, k)}
    case Inr{Tuple{+f, +k}}: Mid.falls{f, Equal.trans(Oc.Outcome, a, b, La.ordinary(f, roles, x, i, rs, vs), e, k)}

def same.mid(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, +b: Oc.Outcome, +e: {a == b : Oc.Outcome}, r: Sa.SRes(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, g, Raw.Raw.Plan{roles, x, i, rs}, Kt.first(I.X, i, vs), Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links()), Raw.Raw.write([Raw.Raw.size(i)]), b)) -> Middle(g, roles, x, i, rs, vs, a):
  match r:
    case Sa.Res.same{+k, +q}:
      fallen.mid(g, roles, x, i, rs, vs, a, Ol.by_cut(~To.Top, ~To.Top.next, g, k, Oc.Outcome.out_of_memory{}, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs), Equal.trans(Oc.Outcome, a, b, Ol.by_cut(~To.Top, ~To.Top.next, g, k, Oc.Outcome.out_of_memory{}, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs), e, q),
        Fa.run.fell(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, ~Re.is_free(), roles, x, i, rs, Re.links(), vs, To.Top.start(St.cap(), St.slots()), Re.copies(), k, Oc.Outcome.out_of_memory{}, {==}, g))
    case Sa.Res.fell{+q}: Empty.absurd(Middle(g, roles, x, i, rs, vs, a), q)
    case Sa.Res.quit{Tuple{+q, +l}}: Mid.late{(Equal.trans(Oc.Outcome, a, b, Oc.Outcome.not_done{}, e, q), l)}

def middle(+g: Nat, +n: Nat, +o: Oc.Outcome, +stops: {La.is_stop(o) == True{} : Bool}, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Middle(g, roles, x, i, rs, vs, Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs)):
  same.mid(g, roles, x, i, rs, vs, Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs), begun(g, n, o, roles, x, i, rs, vs), begun.is(g, n, o, roles, x, i, rs, vs),
    Sa.same(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, g, Raw.Raw.Plan{roles, x, i, rs}, n, o, stops, Tr.Tree.none{}, Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 1n, Nil{}, Nil{}, vs, Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links()), Raw.Raw.write([Raw.Raw.size(i)]), Kt.first.held(I.X, i, vs), Ke.start.keeps(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links())))

# The two halves
# --------------

def fst(-A: Type, -B: Type, p: (A & B)) -> A:
  match p:
    case Tuple{a, _}: a

def snd(-A: Type, -B: Type, p: (A & B)) -> B:
  match p:
    case Tuple{_, b}: b

def Enough(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Type:
  @+f: Nat -> @+g: Nat -> {Nat.is_le(Nat.add(f, f), g) == True{} : Bool} -> {Rl.is_done(La.loop(f, roles, x, i, rs, vs)) == True{} : Bool} -> {raw(g, roles, x, i, rs, vs) == La.loop(f, roles, x, i, rs, vs) : Oc.Outcome}

def Always(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Type:
  @+g: Nat -> Sigma<Nat, f => {raw(g, roles, x, i, rs, vs) == La.loop(f, roles, x, i, rs, vs) : Oc.Outcome}>

def enough(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Enough(roles, x, i, rs, vs):
  fst(Enough(roles, x, i, rs, vs), Always(roles, x, i, rs, vs), Ol.is_loop(~To.Top, ~To.Top.next, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs))

def always(+roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Always(roles, x, i, rs, vs):
  snd(Enough(roles, x, i, rs, vs), Always(roles, x, i, rs, vs), Ol.is_loop(~To.Top, ~To.Top.next, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs))

def One(+a: Oc.Outcome, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Type:
  Sigma<Nat, f => Either<{a == La.loop(f, roles, x, i, rs, vs) : Oc.Outcome}, {a == La.ordinary(f, roles, x, i, rs, vs) : Oc.Outcome}>>

def one.whole(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, +e: {a == raw(g, roles, x, i, rs, vs) : Oc.Outcome}, r: Sigma<Nat, f => {raw(g, roles, x, i, rs, vs) == La.loop(f, roles, x, i, rs, vs) : Oc.Outcome}>) -> One(a, roles, x, i, rs, vs):
  match r:
    case Tuple{+f, +k}: (f, Inl{Equal.trans(Oc.Outcome, a, raw(g, roles, x, i, rs, vs), La.loop(f, roles, x, i, rs, vs), e, k)})

def one(+g: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, m: Middle(g, roles, x, i, rs, vs, a)) -> One(a, roles, x, i, rs, vs):
  match m:
    case Mid.whole{+e}: one.whole(g, roles, x, i, rs, vs, a, e, always(roles, x, i, rs, vs)(g))
    case Mid.falls{+f, +e}: (f, Inr{e})
    case Mid.late{Tuple{+e, _}}: (0n, Inl{e})

def Two(+f: Nat, +a: Oc.Outcome, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Type:
  Either<{a == La.loop(f, roles, x, i, rs, vs) : Oc.Outcome}, Sigma<Nat, e => {a == La.ordinary(e, roles, x, i, rs, vs) : Oc.Outcome}>>

# low had an end one round before, so the steps have a round left
def not_late(g: Nat, +f: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, le: {Nat.is_le(1n+Nat.add(f, f), g) == True{} : Bool}, +done: {Rl.is_done(La.loop(f, roles, x, i, rs, vs)) == True{} : Bool},
  l: Sa.Late(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, g, Raw.Raw.Plan{roles, x, i, rs}, Kt.first(I.X, i, vs), Lo.Low.step(~To.Top, ~To.Top.next, Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links()), Raw.Raw.write([Raw.Raw.size(i)])))) -> Two(f, a, roles, x, i, rs, vs):
  match g:
    case 0n: K.ff(Two(f, a, roles, x, i, rs, vs), le)
    case 1n+(+k):
      K.ff(Two(f, a, roles, x, i, rs, vs), (%Equal.trans(Oc.Outcome, La.loop(f, roles, x, i, rs, vs), raw(k, roles, x, i, rs, vs), Oc.Outcome.not_done{}, Equal.sym(Oc.Outcome, raw(k, roles, x, i, rs, vs), La.loop(f, roles, x, i, rs, vs), enough(roles, x, i, rs, vs)(f)(k)(le)(done)), l) : {Rl.is_done(_) == True{} : Bool}; done))

def two(+g: Nat, +f: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +a: Oc.Outcome, +le: {Nat.is_le(1n+Nat.add(f, f), g) == True{} : Bool}, +done: {Rl.is_done(La.loop(f, roles, x, i, rs, vs)) == True{} : Bool}, m: Middle(g, roles, x, i, rs, vs, a)) -> Two(f, a, roles, x, i, rs, vs):
  match m:
    case Mid.whole{+e}:
      Inl{Equal.trans(Oc.Outcome, a, raw(g, roles, x, i, rs, vs), La.loop(f, roles, x, i, rs, vs), e,
        enough(roles, x, i, rs, vs)(f)(g)(K.le.trans(Nat.add(f, f), 1n+Nat.add(f, f), g, K.le.succ(Nat.add(f, f), Nat.add(f, f), K.le.refl(Nat.add(f, f))), le))(done))}
    case Mid.falls{+e, +k}: Inr{(e, k)}
    case Mid.late{Tuple{_, +l}}: not_late(g, f, roles, x, i, rs, vs, a, le, done, l)

# FACT
def ships() -> La.Ships():
  +roles => +x => +i => +rs => +vs => +n => +o => +stops => +g =>
    (one(g, roles, x, i, rs, vs, Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs), middle(g, n, o, stops, roles, x, i, rs, vs)), +f => le => done => two(g, f, roles, x, i, rs, vs, Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs), le, done, middle(g, n, o, stops, roles, x, i, rs, vs)))

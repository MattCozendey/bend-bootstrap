# The work of a lane fails: the law of this kind of turn
# ======================================================
#
# L.Turn.law of ./lanes_lane.bend for the kind fails, from what is still open, each part by its name. That the turn has an end and that the loop stops is ./lanes_turn_fails.bend; what the turn has written is
# ./lanes_fail_writes.bend.
#
# PREMISES, each a law of its own, with what gives it:
#   Place.law     where the lane is: at the end of a collection, or Placed. The variables come from the entries of its task and the frames of its call
#   Quits.law     the lane gives its work back, and the state is whole without this task                                     ./lanes_quits_state.bend of wip/engine
#   Settles.law   the same behind a collection that left too little room: that turn has moved the cells of the lane as well

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_saved_places.bend as Pl
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_turn_fails.bend as Tf
import ./lanes_fail_writes.bend as Fw
import ./lanes_fail_lent.bend as Fl

def End() -> Data:
  Maybe<&2, Me.St>

# where the slice of the lane and its links begin
def Amb(+x: Me.St) -> Fw.Amb:
  Fw.Amb{C.St.vs(x), C.St.bs(x), T.D(C.St.vs(x), G.Base()), T.D(C.St.vs(x), G.Rel())}

# WHAT THE TURN DID: Fail is 1; from x to y it wrote no more than the link 87, and Rel, Base, Fc, Ready, Bank, Me and Aside are as before
def Wrote(+x: Me.St, +y: Me.St) -> Data:
  Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), 1), Fw.Clean(Amb(x), C.St.vs(y), C.St.bs(y)))

# the pass from x to y ends with Fail
def Fails(+h: L.Here, +x: Me.St, +y: Me.St) -> Data:
  Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : End()}, Hp.Ex(U32, f => Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool})))

# xs: the variables behind the head of the turn, which has loaded the instruction
def Headed(+h: L.Here, +x: Me.St, +m: Me.St) -> Data:
  {Me.Code.run(Fw.Head(), L.Here.n(h), 0, 0, C.St.vs(x), C.St.bs(x)) == Some{m} : End()}

# the instruction is the goto behind a collection: its first word is 1920
def Collected(+xs: List<&2, U32>) -> Data:
  Hp.Ex(U32, c => Hp.Ex(U32, y => Gc.And(S.Vars.has(xs, Ma.Code(), c), Gc.And(S.Vars.has(xs, Ma.XHi(), y), {(U32.is_eq(c, Fw.Goto()) && U32.is_eq(y, 1920)) == True{} : Bool}))))

# the lane works for an offer: its number or its parked place is not 0
def Lent(+xs: List<&2, U32>) -> Data:
  Hp.Ex(U32, m => Hp.Ex(U32, a => Gc.And(S.Vars.has(xs, G.Me(), m), Gc.And(S.Vars.has(xs, G.Aside(), a), {U32.is_ne(U32.or(m, a), 0) == True{} : Bool}))))

# where the lane is: nothing before the end of the turn writes more (Calm), and it works for an offer, or for nobody and then its last entry is not its own work
def Placed(+xs: List<&2, U32>) -> Data:
  Gc.And(Fw.Calm(xs), Gc.Alt(Lent(xs), Fl.Free(xs)))

# LAW, open. It gives the state back, as a state can be used once
def Place.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+m: Me.St -> Headed(h, x, m) -> Gc.Alt(Collected(C.St.vs(m)), Placed(C.St.vs(m))) & (M.Right(L.Here.t(h)) & L.Works(h, x))

# LAW, open
def Quits.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+y: Me.St -> Fails(h, x, y) -> Wrote(x, y) -> Lent(C.St.vs(x)) -> L.Saved(True{}, h, y)

# LAW, open
def Settles.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+y: Me.St -> Fails(h, x, y) -> @+m: Me.St -> Headed(h, x, m) -> Collected(C.St.vs(m)) -> L.Saved(True{}, h, y)

# What the turn wrote
# -------------------

def rests(+vs: List<&2, U32>, +r: Le.Room(vs), +f: S.Vars.has(vs, G.Fail(), 0), +g: S.Vars.has(vs, G.Goes(), 0), +a: S.Vars.has(vs, G.Again(), 0)) -> Fw.Rests(vs):
  (f, (a, (g, (Le.there(vs, G.Taken(), r, {==}), (Le.there(vs, Ma.Many.var(), r, {==}), (Le.there(vs, G.Join(), r, {==}), (Le.there(vs, G.Me(), r, {==}), (Le.there(vs, G.Aside(), r, {==}), (Le.there(vs, Ma.Code(), r, {==}), Unit{})))))))))

def places(+x: Me.St, +r: Le.Room(C.St.vs(x))) -> Gc.And(S.Vars.has(C.St.vs(x), G.Rel(), T.D(C.St.vs(x), G.Rel())), S.Vars.has(C.St.vs(x), G.Base(), T.D(C.St.vs(x), G.Base()))):
  (T.held(C.St.vs(x), G.Rel(), r, {==}), T.held(C.St.vs(x), G.Base(), r, {==}))

def no.fail(+y: Me.St, h: Hp.Ex(U32, f => Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool})), z: S.Vars.has(C.St.vs(y), G.Fail(), 0)) -> Empty:
  match h:
    case Tuple{+f, Tuple{+a, +n}}:
      K.ft(Empty, (%n : {True{} == _ : Bool}; %Equal.sym(U32, f, 0, K.some.inj(U32, f, 0, Equal.trans(Maybe<&2, U32>, Some{f}, Me.At(U32, C.St.vs(y), G.Fail(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(y), G.Fail(), 0), Some{f}, a), z))) : {True{} == U32.is_eq(_, 0) : Bool}; {==}))

def clean(+x: Me.St, +y: Me.St, h: Fw.Fine(Amb(x), y), f: Hp.Ex(U32, f => Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))) -> Wrote(x, y):
  match h:
    case Inl{z}:
      Empty.absurd(Wrote(x, y), no.fail(y, f, z))
    case Inr{c}:
      c

# LEMMA
def wrote(+h: L.Here, +x: Me.St, +y: Me.St, m: Me.St, +r: Le.Room(C.St.vs(x)), +w: Fw.Rests(C.St.vs(x)), +e: Headed(h, x, m), k: Fw.Calm(C.St.vs(m)), s: {Me.Code.run(G.Group.slice(Gt.Group.sw()), L.Here.n(h), 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : End()}, f: Hp.Ex(U32, f => Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))) -> Wrote(x, y):
  match m e k s:
    case Me.St{+xs, +u} +e k s:
      +vs = C.St.vs(x)
      +v = C.St.bs(x)
      +b = T.D(vs, G.Base())
      +rl = T.D(vs, G.Rel())
      clean(x, y, Fw.headed(vs, v, b, rl, L.Here.n(h), xs, u, y, places(x, r), k, s, Fw.head(vs, v, b, rl, L.Here.n(h), xs, u, places(x, r), w, e)), f)

def same(+j: U32, +us: List<&2, U32>, +vs: List<&2, U32>, +x: U32, e: {Me.At(U32, us, j, 0) == Me.At(U32, vs, j, 0) : Maybe<&2, U32>}, h: S.Vars.has(us, j, x)) -> S.Vars.has(vs, j, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, j, 0), Me.At(U32, us, j, 0), Some{x}, Equal.sym(Maybe<&2, U32>, Me.At(U32, us, j, 0), Me.At(U32, vs, j, 0), e), h)

def lent.back(+vs: List<&2, U32>, +xs: List<&2, U32>, s: Fw.Stay(Fw.Kept(), vs, xs), h: Lent(xs)) -> Lent(vs):
  match s h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+m, Tuple{+a, _}}}}}}} Tuple{+x, Tuple{+y, Tuple{+p, Tuple{+q, +n}}}}:
      (x, (y, (same(G.Me(), xs, vs, x, m, p), (same(G.Aside(), xs, vs, y, a, q), n))))

def lent.now(+vs: List<&2, U32>, +v: Mm.Buffers, +b: U32, +rl: U32, +xs: List<&2, U32>, +u: Mm.Buffers, h: Fw.Now(Fw.Amb{vs, v, b, rl}, [Fw.St{True{}, Nil{}, Fw.Ins(Some{0})}], xs, u), l: Lent(xs)) -> Lent(vs):
  match h:
    case Inr{e}:
      Empty.absurd(Lent(vs), e)
    case Inl{Tuple{_, Tuple{Inl{e}, _}}}:
      K.ft(Lent(vs), e)
    case Inl{Tuple{_, Tuple{Inr{Tuple{s, _}}, _}}}:
      lent.back(vs, xs, s, l)

# LEMMA: a lane that fails works for an offer
def lent(+h: L.Here, +x: Me.St, +y: Me.St, m: Me.St, +r: Le.Room(C.St.vs(x)), +w: Fw.Rests(C.St.vs(x)), +e: Headed(h, x, m), +k: Fw.Calm(C.St.vs(m)), q: Gc.Alt(Lent(C.St.vs(m)), Fl.Free(C.St.vs(m))), s: {Me.Code.run(G.Group.slice(Gt.Group.sw()), L.Here.n(h), 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : End()}, f: Hp.Ex(U32, f => Gc.And(S.Vars.has(C.St.vs(y), G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))) -> Lent(C.St.vs(x)):
  match m e k q s:
    case Me.St{+xs, +u} +e k Inl{l} s:
      +vs = C.St.vs(x)
      +v = C.St.bs(x)
      +b = T.D(vs, G.Base())
      +rl = T.D(vs, G.Rel())
      lent.now(vs, v, b, rl, xs, u, Fw.head(vs, v, b, rl, L.Here.n(h), xs, u, places(x, r), w, e), l)
    case Me.St{+xs, +u} +e k Inr{+l} s:
      +vs = C.St.vs(x)
      +v = C.St.bs(x)
      +b = T.D(vs, G.Base())
      +rl = T.D(vs, G.Rel())
      Empty.absurd(Lent(vs), no.fail(y, f, Fl.headed(vs, v, b, rl, L.Here.n(h), xs, u, y, places(x, r), k, l, s, Fw.head(vs, v, b, rl, L.Here.n(h), xs, u, places(x, r), w, e))))

# The kind
# --------

def by.place(quits: Quits.law(), settles: Settles.law(), +h: L.Here, +x: Me.St, +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +y: Me.St, +f: Fails(h, x, y), +m: Me.St, +r: Le.Room(C.St.vs(x)), +w: Fw.Rests(C.St.vs(x)), +e: Headed(h, x, m), +s: {Me.Code.run(G.Group.slice(Gt.Group.sw()), L.Here.n(h), 0, 0, C.St.vs(m), C.St.bs(m)) == Some{y} : End()},
  p: Gc.Alt(Collected(C.St.vs(m)), Placed(C.St.vs(m))) & (M.Right(L.Here.t(h)) & L.Works(h, x))) -> L.Saved(True{}, h, y):
  match f p:
    case +f Tuple{Inl{c}, Tuple{right, works}}:
      settles(h)(x)(right)(le)(works)(y)(f)(m)(e)(c)
    case Tuple{+q, +n} Tuple{Inr{Tuple{+c, o}}, Tuple{right, works}}:
      quits(h)(x)(right)(le)(works)(y)((q, n))(wrote(h, x, y, m, r, w, e, c, s, n))(lent(h, x, y, m, r, w, e, c, o, s, n))

def by.parts(place: Place.law(), quits: Quits.law(), settles: Settles.law(), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), works: L.Works(h, x), +y: Me.St, +f: Fails(h, x, y), +r: Le.Room(C.St.vs(x)), +w: Fw.Rests(C.St.vs(x)), p: Fw.Parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), L.Here.n(h), C.St.vs(x), C.St.bs(x), y)) -> L.Saved(True{}, h, y):
  match p:
    case Tuple{+m, Tuple{+e, +s}}:
      by.place(quits, settles, h, x, le, y, f, m, r, w, e, s, place(h)(x)(right)(le)(works)(m)(e))

def of.works(place: Place.law(), quits: Quits.law(), settles: Settles.law(), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +y: Me.St, +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : End()}, +f: U32, +hf: S.Vars.has(C.St.vs(y), G.Fail(), f), +nz: {U32.is_eq(f, 0) == False{} : Bool}, w: L.Works(h, x)) -> L.Saved(True{}, h, y):
  match w:
    case Tuple{Tuple{+st, Tuple{+r1, Tuple{Tuple{+kn, Tuple{+lo, Tuple{+wa, Tuple{+f0, Tuple{+go, Tuple{+ag, +re}}}}}}, +wt}}}, sv}:
      +vs = C.St.vs(x)
      +n = L.Here.n(h)
      +r = {T.room(vs, Tf.room.known(h, x, kn)) : Le.Room(vs)}
      +run = {Equal.trans(End(), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)), Me.Code.run(Pa.Pass(), n, 0, 0, vs, C.St.bs(x)), Some{y}, Equal.sym(End(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, C.St.bs(x)), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)), Tf.turn(n, vs, C.St.bs(x), st)), e) : {Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, C.St.bs(x)) == Some{y} : End()}}
      by.parts(place, quits, settles, h, x, right, le, ((st, (r1, ((kn, (lo, (wa, (f0, (go, (ag, re)))))), wt))), sv), y, (e, (f, (hf, nz))), r, rests(vs, r, f0, go, ag),
        Fw.parts(Fw.Head(), G.Group.slice(Gt.Group.sw()), n, vs, C.St.bs(x), y, Fw.line(), (%Fw.split() : {Me.Code.run(_, n, 0, 0, vs, C.St.bs(x)) == Some{y} : End()}; run)))

# LEMMA: the state behind the turn
def after(place: Place.law(), quits: Quits.law(), settles: Settles.law()) -> Tf.After.law():
  +h => +x => right => +le => w => +y => +e => +f => +hf => +nz => of.works(place, quits, settles, h, x, right, le, y, e, f, hf, nz, w)

# LAW from the three open ones: Turn.law of the kind fails
def fails(place: Place.law(), quits: Quits.law(), settles: Settles.law()) -> L.Turn.law(L.Deed.fails{}):
  Tf.fails(after(place, quits, settles))

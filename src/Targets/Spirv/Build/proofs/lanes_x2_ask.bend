# X2: the host after a dispatch of the first module
# =================================================
#
# First.host.law of ./lanes_x2_firsts.bend from five parts, each of which is a statement here.
#
#   Answers.law   what the host makes of the buffers: the run ends as the machine with one lane says, or both go on alike, with the module that the word 1 names (lanes_x2_ask_buffers.bend)
#   Steps.law     the program: what it asks for is what the turn gives, and it goes on from the answer (lanes_x2_ask_steps.bend)
#   Says.law      the session: where it is behind the answer (lanes_x2_ask_says.bend)
#   Change.law    the module of many lanes comes next: the first lane is where the other two places begin (lanes_x2_ask_change.bend)
#   Rests.law     the run of the machine alone (LEMMA rest of lanes_x2_rest.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../shared/outcome.bend as Oc
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/wait.bend as Wa
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/one.bend as On
import ../../Machine/proofs/host/may.bend as May
import ./lanes_state.bend as S
import ./lanes_boots.bend as Br
import ./lanes_loop.bend as Lo
import ./lanes_control_zero.bend as Ze
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_host.bend as Ho
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_word.bend as Wo
import ./lanes_x2_firsts.bend as Fi

# What the host does with the buffers
# -----------------------------------

# the buffers of the next dispatch, without marks
def Buf(+bs: Mm.Buffers, +ts: X.Rounds()) -> Mm.Buffers:
  Mm.Buffers.settle(On.Fresh(bs, Sv.Spirv.turn(ts)))

# b1 is the choice after the answer. It may be another one than before: the host has said now whether the other module is ready, and it is only asked when control has the slices
def Choice(+b: Bool, +b1: Bool, +m: Mm.Buffers) -> Data:
  Gc.Alt({b1 == b : Bool}, Gc.Alt({b1 == False{} : Bool}, X.Wide(m)))

# the module of many lanes comes next. w, m: the two controls as the next dispatch finds them
def Alike(+w: Mm.Buffers, +m: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ze.Zeros(w), Ze.Zeros(m)), Gc.And(S.Control.is(w, 1, 1), Hp.Ex(Nat, size => Gc.And(X.Whole.pages(size), Wa.Like(w, m, size, Wa.Asks())))))

# which module comes next. m1: the buffers of the machine with one lane
def Names(+b1: Bool, +ds1: Mm.Buffers, +ts: X.Rounds(), +m1: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And(S.Control.is(Buf(ds1, ts), 1, 0), X.One.like(True{}, b1, Buf(ds1, ts), m1)), Gc.And({b1 == True{} : Bool}, Alike(Buf(ds1, ts), Md.Ready(m1, Sv.Spirv.turn(ts)))))

# the host goes on with ds1. q: what the program asked for
def Begins(+z: X.Fixed, +b: Bool, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +y: Sv.Spirv.Next) -> Data:
  Hp.Ex(X.Asking, q => Hp.Ex(Mm.Buffers, ds1 => Hp.Ex(Mm.Buffers, m1 => Hp.Ex(X.Grows(), gs1 => Hp.Ex(X.Bs(), xs1 => Hp.Ex(X.Bs(), qs1 => Hp.Ex(Bool, b1 =>
    Gc.And({y == Sv.Spirv.dispatch(X.Fixed.host(z), ds1, order, ts, gs1, xs1, qs1) : Sv.Spirv.Next}, Gc.And(Gc.And({Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}),
      Gc.And(Gc.And(X.Grants(X.Run.free(X.Fixed.run(z)), gs1), X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{}))), Gc.And(Choice(b, b1, m), Names(b1, ds1, ts, m1))))))))))))

# the run ends, and that of the machine alone does so in the same way
def Ends(+y: Sv.Spirv.Next, +c: Md.Cfg) -> Data:
  Hp.Ex(Oc.Outcome, o => Gc.And({y == Sv.Spirv.Next.end{o} : Sv.Spirv.Next}, {c == Md.Cfg.end{o} : Md.Cfg}))

def Answered(+z: X.Fixed, +b: Bool, +order: List<&2, Nat>, +ts: X.Rounds(), +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +y: Sv.Spirv.Next, +c: Md.Cfg) -> Data:
  Gc.Alt({c == Md.Cfg.bad{} : Md.Cfg}, Gc.Alt(Ends(y, c), Begins(z, b, order, ts, m, xs, qs, y)))

def Serve(+z: X.Fixed, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs()) -> Sv.Spirv.Next:
  Sv.Spirv.serve(Sv.Spirv.control(ds, 0), X.Fixed.host(z), ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)

def Answers.law() -> Type:
  @+z: X.Fixed -> @+b: Bool -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+ds: Mm.Buffers -> @+m: Mm.Buffers -> @+xs: X.Bs() -> @+qs: X.Bs() -> X.Fixed.fine(z) -> X.Grants(X.Run.free(X.Fixed.run(z)), gs) ->
    X.One.like(False{}, b, Mm.Buffers.settle(Mm.Buffers.settle(ds)), m) -> Answered(z, b, order, ts, m, xs, qs, Serve(z, order, ts, gs, ds, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)))

# The program
# -----------

# what the program has from the host after the answer to q
def After(q: X.Asking, +o: Br.Says, +m: Mm.Buffers, xs: X.Bs()) -> Br.Says:
  match q xs:
    case X.Asking.none{} _:
      o
    case X.Asking.input{} Con{+x, _}:
      Br.Wants(x, Sv.Spirv.control(m, 4))
    case X.Asking.input{} Nil{}:
      o
    case X.Asking.said{} _:
      Br.Says.wants{}
    case X.Asking.pages{_} _:
      o

def Fits(+z: X.Fixed, +q: X.Asking, +o: Br.Says, +s: Fl.Step, +m: Mm.Buffers) -> Data:
  Br.Host.fits(U32.to_nat(X.Asking.status(q)), o, X.Fixed.driver(z), X.Fixed.g(z), s, Br.Host.said(m))

def Steps.law() -> Type:
  @+z: X.Fixed -> @+b: Bool -> @+c: Maybe<&2, Nat> -> @+p: Nat -> @+o: Br.Says -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+m: Mm.Buffers -> @+q: X.Asking -> @+m1: Mm.Buffers -> @+xs1: X.Bs() -> @+qs1: X.Bs() -> X.Fixed.fine(z) -> Pg.Fine(m, X.Fixed.most(z)) -> Ze.Zeros(m) ->
    X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})) -> {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32} -> {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>} ->
      X.Middle(False{}, b, c, p, z, o, s, xs, m) -> Fits(z, q, o, s, m) & (@+n: Nat -> X.Middle(True{}, b, c, p, z, After(q, o, m, xs), s, xs1, Md.Ready(m1, n)))

# The session
# -----------

def Says.at(+z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +left: Maybe<&2, Nat>) -> Data:
  Gc.And(Hp.Ex(Nat, t => Hp.Ex(Nat, n => Hp.Ex(X.Bs(), us => Hp.Ex(X.Bs(), asked => Hp.Ex(F.Fn(), k => Hp.Ex(T.Bytes(), j => X.Says.where(o, z, t, n, us, asked, k, j, s, xs, qs))))))), X.Counts(left, X.Place.first{o, c}, z, s, xs))

def Says.law() -> Type:
  @+z: X.Fixed -> @+c: Maybe<&2, Nat> -> @+o: Br.Says -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+left: Maybe<&2, Nat> -> @+q: X.Asking -> @+m: Mm.Buffers -> @+m1: Mm.Buffers -> @+xs1: X.Bs() -> @+qs1: X.Bs() -> Says.at(z, c, o, s, xs, qs, left) ->
    Fits(z, q, o, s, m) -> {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>} -> Says.at(z, c, After(q, o, m, xs), s, xs1, qs1, left)

# The module of many lanes comes next
# -----------------------------------

# ds: what the last dispatch of this hop leaves. The next one finds On.Fresh, and a place of the first lane asks for just these buffers (X.Heard)
def Change.law() -> Type:
  @+z: X.Fixed -> @+c: Maybe<&2, Nat> -> @+p: Nat -> @+o: Br.Says -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+left: Maybe<&2, Nat> -> @+ds: Mm.Buffers -> @+n: Nat -> @+m: Mm.Buffers -> X.Fixed.fine(z) -> Says.at(z, c, o, s, xs, qs, left) -> X.Coded(z, m) -> Pg.Fine(m, X.Fixed.most(z)) ->
    Alike(Mm.Buffers.settle(On.Fresh(ds, n)), m) -> X.Middle(True{}, True{}, c, p, z, o, s, xs, m) ->
      Sigma<X.Pos, v => Gc.And({X.Pos.left(v) == left : Maybe<&2, Nat>}, Gc.And({X.Pos.xs(v) == xs : X.Bs()}, Gc.And({X.Pos.qs(v) == qs : X.Bs()}, L.Kept(z, Mm.Buffers.settle(On.Fresh(ds, n)))))) & X.Held(True{}, z, v, On.Fresh(ds, n))>

# The machine alone
# -----------------

def Rests.law() -> Type:
  @+said: Bool -> @+c: Maybe<&2, Nat> -> @+n: Nat -> @+hs: X.Hops() -> @+z: X.Fixed -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+m: Mm.Buffers -> X.Fixed.fine(z) -> X.Came(said, c, n, hs, z, xs, qs, m) -> X.Rest.one(said, c, X.Less(X.Way.steps(hs), n), z, xs, qs, m)

# the first module starts
def Starts.law() -> Type:
  @+z: X.Fixed -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+bs: Mm.Buffers -> X.Fixed.fine(z) -> @+b: Bool -> @+m: Mm.Buffers -> X.One.like(True{}, b, Buf(bs, ts), m) -> S.Control.is(Buf(bs, ts), 1, 0) ->
    {Lo.Next.is_go(Sv.Spirv.dispatch(X.Fixed.host(z), bs, order, ts, gs, xs, qs)) == True{} : Bool}

# an answer leaves the code as it is
def Codes.law() -> Type:
  @+z: X.Fixed -> @+q: X.Asking -> @+m: Mm.Buffers -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+m1: Mm.Buffers -> @+xs1: X.Bs() -> @+qs1: X.Bs() -> {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>} -> X.Coded(z, m) -> X.Coded(z, m1)

# The choice
# ----------

def MU() -> Data:
  Maybe<&2, U32>

# the early state has no slices yet
def narrow(+m: Mm.Buffers, -A: Type, z: S.Control.is(m, G.Wait.wide(), 0), h: X.Wide(m)) -> A:
  match h:
    case Tuple{+x, Tuple{+e, +n}}:
      K.ft(A, Equal.trans(Bool, True{}, U32.is_eq(x, 0), False{}, Equal.sym(Bool, U32.is_eq(x, 0), True{}, (%K.some.inj(U32, 0, x, Equal.trans(MU(), Some{0}, Me.Read(m, 0, G.Wait.wide()), Some{x}, Equal.sym(MU(), Me.Read(m, 0, G.Wait.wide()), Some{0}, z), e)) : {U32.is_eq(_, 0) == True{} : Bool}; {==})), n))

def choice.no(+b: Bool, +c: Maybe<&2, Nat>, +p: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Mm.Buffers, h: X.Middle(False{}, b, c, p, z, o, s, xs, m)) -> X.Middle(False{}, False{}, c, p, z, o, s, xs, m):
  match h:
    case Inl{Tuple{+k, Tuple{u, Inl{x}}}}:
      Inl{(k, (u, Inl{x}))}
    case Inl{Tuple{+k, Tuple{u, Inr{Tuple{+x, Tuple{+keep, Tuple{+start, Tuple{Tuple{Tuple{Tuple{w, _}, r}, r2}, e}}}}}}}}:
      Inl{(k, (u, Inr{(x, (keep, (start, ((((w, {==}), r), r2), e))))}))}
    case Inr{Tuple{a, Tuple{x, Tuple{five, Inl{y}}}}}:
      Inr{(a, (x, (five, Inl{y})))}
    case Inr{Tuple{a, Tuple{x, Tuple{five, Inr{Tuple{Tuple{w, _}, y}}}}}}:
      Inr{(a, (x, (five, Inr{((w, {==}), y)})))}

def choice.any(+b: Bool, +b1: Bool, +c: Maybe<&2, Nat>, +p: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Mm.Buffers, +w: X.Wide(m), h: X.Middle(False{}, b, c, p, z, o, s, xs, m)) -> X.Middle(False{}, b1, c, p, z, o, s, xs, m):
  match h:
    case Inl{Tuple{+k, Tuple{u, Inl{x}}}}:
      Inl{(k, (u, Inl{x}))}
    case Inl{Tuple{+k, Tuple{u, Inr{Tuple{+x, Tuple{+keep, Tuple{+start, Tuple{Tuple{Tuple{Tuple{n, _}, r}, r2}, e}}}}}}}}:
      narrow(m, X.Middle(False{}, b1, c, p, z, o, s, xs, m), n, w)
    case Inr{Tuple{a, Tuple{x, Tuple{five, Inl{y}}}}}:
      Inr{(a, (x, (five, Inl{y})))}
    case Inr{Tuple{a, Tuple{x, Tuple{five, Inr{Tuple{Tuple{n, _}, y}}}}}}:
      narrow(m, X.Middle(False{}, b1, c, p, z, o, s, xs, m), n, w)

# LEMMA: the state is there for the choice after the answer too
def choice(+b: Bool, +b1: Bool, +c: Maybe<&2, Nat>, +p: Nat, +z: X.Fixed, +o: Br.Says, +s: Fl.Step, +xs: X.Bs(), +m: Mm.Buffers, ch: Choice(b, b1, m), h: X.Middle(False{}, b, c, p, z, o, s, xs, m)) -> X.Middle(False{}, b1, c, p, z, o, s, xs, m):
  match ch:
    case Inl{e}:
      %Equal.sym(Bool, b1, b, e) : X.Middle(False{}, _, c, p, z, o, s, xs, m)
      h
    case Inr{Inl{e}}:
      %Equal.sym(Bool, b1, False{}, e) : X.Middle(False{}, _, c, p, z, o, s, xs, m)
      choice.no(b, c, p, z, o, s, xs, m, h)
    case Inr{Inr{w}}:
      choice.any(b, b1, c, p, z, o, s, xs, m, w, h)

# All of it
# ---------

def nothing(-A: Type, no: Empty) -> A:
  match no:

def ends(+z: X.Fixed, +w: X.Pos, +y: Sv.Spirv.Next, +c: Md.Cfg, e: Ends(y, c), f: X.One.fine(c, z)) -> X.Hosted.any(z, w, y):
  match e:
    case Tuple{+o, Tuple{+ey, +ec}}:
      Inl{Inl{(o, (ey, (%ec : X.One.fine(_, z); f)))}}

# the first module goes on
def stays(+z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +few: Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +ds: Mm.Buffers,
  +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +b: Bool, +m: Mm.Buffers, +n1: Nat, +hs: X.Hops(), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n1, hs, z, xs, qs, m), sa: Says.at(z, c, o, s, xs, qs, left), +one: S.Control.is(Buf(ds, ts), 1, 0), +lk: X.One.like(True{}, b, Buf(ds, ts), m),
  +go: {Lo.Next.is_go(Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, xs, qs)) == True{} : Bool}, x: @+n: Nat -> X.Middle(True{}, b, c, X.Less(X.Way.steps(hs), n1), z, o, s, xs, Md.Ready(m, n))) -> X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, xs, qs)):
  match sa:
    case Tuple{Tuple{+t, Tuple{+n, Tuple{+us, Tuple{+asked, Tuple{+k, Tuple{+j, +wh}}}}}}, +ct}:
      Inl{Inr{(X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, ((el, go), (order, (ts, (gs, (ds, (((m, (b, (lk, (cd, (n1, (hs, (cm, x))))))), (wh, (fi, ((few, one), ct)))), ({==}, gr))))))))}}

# the other module comes next
def changed(module: L.Module.law(), +z: X.Fixed, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs),
  h: Sigma<X.Pos, v => Gc.And({X.Pos.left(v) == left : Maybe<&2, Nat>}, Gc.And({X.Pos.xs(v) == xs : X.Bs()}, Gc.And({X.Pos.qs(v) == qs : X.Bs()}, L.Kept(z, Mm.Buffers.settle(On.Fresh(ds, Sv.Spirv.turn(ts))))))) & X.Held(True{}, z, v, On.Fresh(ds, Sv.Spirv.turn(ts)))>) -> X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, xs, qs)):
  match h:
    case Tuple{+v, Tuple{Tuple{+ev, Tuple{+ex, Tuple{+eq, +kp}}}, hd}}:
      %ex : X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, _, qs))
      %eq : X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, X.Pos.xs(v), _))
      Inl{Ho.on(module, z, w, v, order, ts, gs, ds, fi, gr, Equal.trans(Maybe<&2, Nat>, X.Pos.left(v), left, X.Pos.left(w), ev, el), kp, hd)}

def hop(+z: X.Fixed, +c: Maybe<&2, Nat>, +n1: Nat, +hs: X.Hops(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +q: X.Asking, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), +es: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +et: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>},
  h: X.Came(False{}, c, n1, hs, z, xs, qs, m)) -> X.Came(True{}, c, n1, Con{X.Hop.host{q, m, xs, qs}, hs}, z, xs1, qs1, m1):
  match h:
    case Tuple{en, way}:
      (en, (way, (gr, (es, et))))

def fine.of(+z: X.Fixed, +c: Maybe<&2, Nat>, +n1: Nat, +hs: X.Hops(), +said: Bool, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, fi: X.Fixed.fine(z), h: X.Came(said, c, n1, hs, z, xs, qs, m)) -> Pg.Fine(m, X.Fixed.most(z)):
  match fi h:
    case Tuple{_, Tuple{+hm, _}} Tuple{_, way}:
      Pg.way(hs, said, z, m, xs, qs, hm, way)

def named(change: Change.law(), starts: Starts.law(), module: L.Module.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +few: Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +xs: X.Bs(), +qs: X.Bs(), +ds: Mm.Buffers,
  +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), +b: Bool, +m: Mm.Buffers, +n1: Nat, +hs: X.Hops(), +cd: X.Coded(z, m), +cm: X.Came(True{}, c, n1, hs, z, xs, qs, m), sa: Says.at(z, c, o, s, xs, qs, left), x: @+n: Nat -> X.Middle(True{}, b, c, X.Less(X.Way.steps(hs), n1), z, o, s, xs, Md.Ready(m, n)), nm: Names(b, ds, ts, m)) ->
  X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds, order, ts, gs, xs, qs)):
  match nm:
    case Inl{Tuple{+one, +lk}}:
      stays(z, c, o, s, odd, e, w0, left, w, el, few, fi, order, ts, gs, xs, qs, ds, gr, b, m, n1, hs, cd, cm, sa, one, lk, starts(z)(order)(ts)(gs)(xs)(qs)(ds)(fi)(b)(m)(lk)(one), x)
    case Inr{Tuple{+eb, al}}:
      +t = Sv.Spirv.turn(ts)
      changed(module, z, left, w, el, fi, order, ts, gs, xs, qs, ds, gr, change(z)(c)(X.Less(X.Way.steps(hs), n1))(o)(s)(xs)(qs)(left)(ds)(t)(Md.Ready(m, t))(fi)(sa)(Wo.coded(z, m, t, cd))(Pg.ready(m, t, X.Fixed.most(z), fine.of(z, c, n1, hs, True{}, xs, qs, m, fi, cm)))(al)((%eb : X.Middle(True{}, _, c, X.Less(X.Way.steps(hs), n1), z, o, s, xs, Md.Ready(m, t)); x(t))))

def goes(change: Change.law(), starts: Starts.law(), codes: Codes.law(), says: Says.law(), module: L.Module.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +few: Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +n1: Nat, +hs: X.Hops(), +cd: X.Coded(z, m), +cm: X.Came(False{}, c, n1, hs, z, xs, qs, m), +sa: Says.at(z, c, o, s, xs, qs, left),
  +q: X.Asking, +ds1: Mm.Buffers, +m1: Mm.Buffers, +gs1: X.Grows(), +xs1: X.Bs(), +qs1: X.Bs(), +b1: Bool, +es: {Sv.Spirv.control(m, 0) == X.Asking.status(q) : U32}, +et: {X.Served(q, m, xs, qs, X.Fixed.most(z)) == Some{X.Told{m1, xs1, qs1}} : Maybe<&2, X.Told>}, +g1: X.Grants(X.Run.free(X.Fixed.run(z)), gs1), +g2: X.Grants(X.Run.free(X.Fixed.run(z)), X.Asking.grows(q, Nil{})), nm: Names(b1, ds1, ts, m1),
  h: Fits(z, q, o, s, m) & (@+n: Nat -> X.Middle(True{}, b1, c, X.Less(X.Way.steps(hs), n1), z, After(q, o, m, xs), s, xs1, Md.Ready(m1, n)))) -> X.Hosted.any(z, w, Sv.Spirv.dispatch(X.Fixed.host(z), ds1, order, ts, gs1, xs1, qs1)):
  match h:
    case Tuple{+ft, x}:
      named(change, starts, module, z, c, After(q, o, m, xs), s, odd, e, w0, left, w, el, few, fi, order, ts, gs1, xs1, qs1, ds1, g1, b1, m1, n1, Con{X.Hop.host{q, m, xs, qs}, hs}, codes(z)(q)(m)(xs)(qs)(m1)(xs1)(qs1)(et)(cd), hop(z, c, n1, hs, xs, qs, m, q, m1, xs1, qs1, g2, es, et, cm),
        says(z)(c)(o)(s)(xs)(qs)(left)(q)(m)(m1)(xs1)(qs1)(sa)(ft)(et), x, nm)

def zeros(+b: Bool, +ds: Mm.Buffers, +m: Mm.Buffers, h: X.One.like(False{}, b, Mm.Buffers.settle(Mm.Buffers.settle(ds)), m)) -> Ze.Zeros(m):
  ((_, z), _) = h
  z

def begun(steps: Steps.law(), change: Change.law(), starts: Starts.law(), codes: Codes.law(), says: Says.law(), module: L.Module.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +few: Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +xs: X.Bs(), +qs: X.Bs(), +b: Bool, +m: Mm.Buffers, +zm: Ze.Zeros(m), +n1: Nat, +hs: X.Hops(), +cd: X.Coded(z, m), +cm: X.Came(False{}, c, n1, hs, z, xs, qs, m), +sa: Says.at(z, c, o, s, xs, qs, left),
  x: X.Middle(False{}, b, c, X.Less(X.Way.steps(hs), n1), z, o, s, xs, m), +y: Sv.Spirv.Next, h: Begins(z, b, order, ts, m, xs, qs, y)) -> X.Hosted.any(z, w, y):
  match h:
    case Tuple{+q, Tuple{+ds1, Tuple{+m1, Tuple{+gs1, Tuple{+xs1, Tuple{+qs1, Tuple{+b1, Tuple{+ey, Tuple{Tuple{+es, +et}, Tuple{Tuple{+g1, +g2}, Tuple{+ch, +nm}}}}}}}}}}}:
      +p = X.Less(X.Way.steps(hs), n1)
      %Equal.sym(Sv.Spirv.Next, y, Sv.Spirv.dispatch(X.Fixed.host(z), ds1, order, ts, gs1, xs1, qs1), ey) : X.Hosted.any(z, w, _)
      goes(change, starts, codes, says, module, z, c, o, s, odd, e, w0, left, w, el, few, fi, order, ts, xs, qs, m, n1, hs, cd, cm, sa, q, ds1, m1, gs1, xs1, qs1, b1, es, et, g1, g2, nm,
        steps(z)(b1)(c)(p)(o)(s)(xs)(qs)(m)(q)(m1)(xs1)(qs1)(fi)(fine.of(z, c, n1, hs, False{}, xs, qs, m, fi, cm))(zm)(g2)(es)(et)(choice(b, b1, c, p, z, o, s, xs, m, ch, x)))

def answered(steps: Steps.law(), change: Change.law(), starts: Starts.law(), codes: Codes.law(), says: Says.law(), module: L.Module.law(), +z: X.Fixed, +c: Maybe<&2, Nat>, +o: Br.Says, +s: Fl.Step, +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +w: X.Pos, +el: {left == X.Pos.left(w) : Maybe<&2, Nat>}, +few: Gc.And(S.Yes(U32.is_lt(U32.inc(e), 4294967294)), X.Lanes.fine(w0)), +fi: X.Fixed.fine(z), +order: List<&2, Nat>, +ts: X.Rounds(), +xs: X.Bs(), +qs: X.Bs(), +b: Bool, +m: Mm.Buffers, +zm: Ze.Zeros(m), +n1: Nat, +hs: X.Hops(), +cd: X.Coded(z, m), +cm: X.Came(False{}, c, n1, hs, z, xs, qs, m), +sa: Says.at(z, c, o, s, xs, qs, left),
  x: X.Middle(False{}, b, c, X.Less(X.Way.steps(hs), n1), z, o, s, xs, m), +y: Sv.Spirv.Next, +r: Md.Cfg, h: Answered(z, b, order, ts, m, xs, qs, y, r), f: X.One.fine(r, z)) -> X.Hosted.any(z, w, y):
  match h:
    case Inl{+bad}:
      nothing(X.Hosted.any(z, w, y), (%bad : X.One.fine(_, z); f))
    case Inr{Inl{en}}:
      ends(z, w, y, r, en, f)
    case Inr{Inr{be}}:
      begun(steps, change, starts, codes, says, module, z, c, o, s, odd, e, w0, left, w, el, few, fi, order, ts, xs, qs, b, m, zm, n1, hs, cd, cm, sa, x, y, be)

def first.of(+z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +x: Md.Cfg, h: (@+f: Nat -> X.One.fine(Md.Steps(f, x, X.Fixed.most(z)), z)) & X.One.stops(c, p, x, X.Fixed.most(z)) & (@+f: Nat -> {May.Steps.may(f, x, X.Fixed.most(z)) == True{} : Bool})) -> X.One.fine(x, z):
  match h:
    case Tuple{f, _}:
      f(0n)

def never(+z: X.Fixed, +c: Maybe<&2, Nat>, +p: Nat, +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +ts: X.Rounds(), +gs: X.Grows(), +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs), r: X.Rest.one(False{}, c, p, z, xs, qs, m)) -> X.One.fine(X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)), z):
  first.of(z, c, p, X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)), r(ts)(gs)(gr))

# LAW
def host.of(answers: Answers.law(), steps: Steps.law(), says: Says.law(), change: Change.law(), rests: Rests.law(), starts: Starts.law(), codes: Codes.law(), module: L.Module.law(), +z: X.Fixed, +o: Br.Says, +c: Maybe<&2, Nat>, +t: Nat, +n: Nat, +us: X.Bs(), +asked: X.Bs(), +k: F.Fn(), +j: T.Bytes(), +s: Fl.Step, +xs: X.Bs(), +qs: X.Bs(), +odd: Bool, +e: U32, +w0: Nat, +left: Maybe<&2, Nat>, +order: List<&2, Nat>, +ts: X.Rounds(), +gs: X.Grows(), +ds: Mm.Buffers, +gr: X.Grants(X.Run.free(X.Fixed.run(z)), gs),
  h: X.Held(False{}, z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, Mm.Buffers.settle(ds))) -> X.Hosted.any(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, Serve(z, order, ts, gs, ds, xs, qs)):
  match h:
    case Tuple{Tuple{+m, Tuple{+b, Tuple{+lk, Tuple{+cd, Tuple{+n1, Tuple{+hs, Tuple{+cm, x}}}}}}}, Tuple{+wh, Tuple{+fi, Tuple{Tuple{+few, _}, +ct}}}}:
      +p = X.Less(X.Way.steps(hs), n1)
      answered(steps, change, starts, codes, says, module, z, c, o, s, odd, e, w0, left, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, {==}, few, fi, order, ts, xs, qs, b, m, zeros(b, ds, m, lk), n1, hs, cd, cm, ((t, (n, (us, (asked, (k, (j, wh)))))), ct), x(0n),
        Serve(z, order, ts, gs, ds, xs, qs), X.One.next(False{}, m, Md.Rest{ts, gs, xs, qs}, X.Fixed.most(z)), answers(z)(b)(order)(ts)(gs)(ds)(m)(xs)(qs)(fi)(gr)(lk), never(z, c, p, xs, qs, m, ts, gs, gr, rests(False{})(c)(n1)(hs)(z)(xs)(qs)(m)(fi)(cm)))

def host(answers: Answers.law(), steps: Steps.law(), says: Says.law(), change: Change.law(), rests: Rests.law(), starts: Starts.law(), codes: Codes.law(), module: L.Module.law()) -> Fi.First.host.law():
  +z => +o => +c => +t => +n => +us => +asked => +k => +j => +s => +xs => +qs => +odd => +e => +w0 => +left => +order => +ts => +gs => +ds => +gr => h => host.of(answers, steps, says, change, rests, starts, codes, module, z, o, c, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left, order, ts, gs, ds, gr, h)

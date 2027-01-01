import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_after_at.bend as At
import ./lanes_lane.bend as La
import ./lanes_left_again.bend as Lg
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_went.bend as We

# A lane that left decides
# ========================
#
# Decide.law(Way.leaves{}) of ./lanes_lane.bend, from two premises on the state: what the lane reads (Reads.law), and that the state is right after the pass (After.law). The runs are ./lanes_left_waits.bend, ./lanes_left_pass.bend and
# ./lanes_left_again.bend.

def Xs() -> Data:
  List<&2, U32>

# The premises
# ------------

# the words, for each outcome: there is no result; or there is, or never will be, and nobody needs its own work; or it has turns
type Reads is Data:
  Reads.waits{i: Lp.Words}
  Reads.rests{i: Lp.Words}
  Reads.works{i: Lp.Words, j: Lg.Tops}

def Lane(i: Lp.Words) -> Nat:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      l

def Reads.right(r: Reads, +l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match r:
    case Reads.waits{+i}:
      Gc.And({Lane(i) == l : Nat}, Lw.Found(i, vs, bs))
    case Reads.rests{+i}:
      Gc.And({Lane(i) == l : Nat}, Lp.Found(i, vs, bs))
    case Reads.works{+i, +j}:
      Gc.And({Lane(i) == l : Nat}, Lg.Found(i, j, vs, bs))

# the part of Decides that is data
def Seen(+h: La.Here, +x: Me.St) -> Data:
  Gc.And(Gc.And(Gc.And(La.Var(x, G.Stage(), 9), Gc.And(La.Var(x, Ma.Run(), 1), La.Fresh(h, x))), Gc.And(La.Known(h, x), Gc.And(La.Loaded(h, x), Gc.And(La.Boarded(h, x), Gc.And(La.Echoed(h, x), Gc.And(N.Lane.link(C.St.bs(x), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))),
    Gc.And(M.Fits(La.Here.d(h), La.Here.two(h), M.Turn.w(La.Here.t(h)), C.St.bs(x)), M.Ready(La.Here.l(h), La.Here.two(h), C.St.bs(x))))))))),
    Hp.Ex(Me.St, y => Gc.And({La.Does(La.Kept.code(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(N.Within.far(Some{La.Here.j(h)}, La.Here.t(h), La.Here.l(h), La.Here.w0(h), La.Here.a(h), N.Now(La.Here.l(h), La.Here.two(h), C.St.bs(y))), Gc.And(We.Near(La.Here.most(h), La.Here.j(h)), La.Since(h, C.St.bs(y)))))))

# WHAT THE LANE READS. Open
def Reads.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.leaves{} : La.Way} -> Seen(h, x) -> Hp.Ex(Reads, r => Reads.right(r, La.Here.l(h), C.St.vs(x), C.St.bs(x)))

# the lane has turns: it works for an offer, and it heard what it waited for
def Turned(+h: La.Here, +y: Me.St) -> Data:
  Gc.And(La.Either.lane(La.Here.l(h), Empty, N.Lane.link(C.St.bs(y), La.Here.two(h), La.Here.l(h), 17, 1)), S.Yes(La.Is(La.Heard.exp(), La.Here.n(h), y)))

# the lane has the epoch of this dispatch, and no wrong jump behind it. q: it has turns, and when it saves now with the word 17 as it was, the state is the one in which it leaves still (Resumes of ./lanes_lane.bend). Without turns the state at y is Saved
def Now(q: Bool, +h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  match q:
    case True{}:
      Gc.And(Gc.And(N.Lane.link(C.St.bs(y), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))), Gc.And(La.Sound(La.Here.n(h), y), Turned(h, y))), Gc.And(La.Known(h, y), La.Stays(La.Lo.code(La.Here.l(h)), La.Here.n(h), y))) &
        Sigma<&2, &1, Me.St, x => {La.Does(La.Left.code(), La.Here.n(h), y) == Some{x} : Maybe<&2, Me.St>} & At.After(False{}, h, wc, u0, C.St.bs(x))>
    case False{}:
      Gc.And(N.Lane.link(C.St.bs(y), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))), Gc.And(La.Sound(La.Here.n(h), y), Unit)) & At.Saved(True{}, h, wc, u0, y)

# The same for a way in which a lane with turns is at work: the state at y is Saved
# a lane that has turns has work, but for the first lane on the way back to its own place
def Begun(+q: Bool, +h: La.Here, +y: Me.St) -> Data:
  Bool.pick(Data, q, Gc.Alt(La.Busy(h, y), La.Var(y, G.Stage(), 11)), Unit)

def Goes.now(+q: Bool, +h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Gc.And(N.Lane.link(C.St.bs(y), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))), Gc.And(La.Sound(La.Here.n(h), y), Begun(q, h, y))) & At.Saved(Bool.not(q), h, wc, u0, y)

# THE STATE RIGHT AFTER THE PASS. Open
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wz.Cells() -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.leaves{} : La.Way} -> N.Means(La.Here.t(h), La.Here.a(h)) -> Wz.Decides(wc, h, x, u) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))

# What the runs give
# ------------------

def Rows() -> L.Sets():
  [L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}, L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Flat(), 0}, L.Known{G.Fail(), 0}, L.Known{G.Wish(), 0}]

# with turns: all that Knows and Watches ask, but for what the lane is
def Good(+n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Gc.And({Me.Code.run(Pa.Pass(), n, 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(L.Has.all(Rows(), ys), Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)),
    Gc.And({T.Code(G.Top(), n, ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Gc.And(L.Room(ys), Gc.And({U32.is_eq(n, 0) == False{} : Bool}, Ag.Still(G.Group.slice(La.Phase.code()), n, ys, cs)))))))))

def Good.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Good(Gr.U(Lane(i)), vs, bs)

def good.from(i: Lp.Words, j: Lg.Tops, +vs: Xs(), +bs: Mm.Buffers, h: Lg.Found(i, j, vs, bs), d: Lg.Done(i, 2, 0, vs, bs)) -> Good.of(i, vs, bs):
  match i j h d:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Lg.Tops{+a, +o0, +o1, +wa, +ph} Tuple{Tuple{+en, Tuple{_, +ne}}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ru, _}}}}}}, _}, _}} Tuple{+ys, Tuple{+cs, Tuple{+go, Tuple{Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+h6, Tuple{+h7, _}}}}}}}}}}}}}}}}}}}}, Tuple{+lt, Tuple{+tp, Tuple{+ln, Tuple{+sp, _}}}}}}}}:
      (ys, (cs, ((go, ru), ((h1, (h2, (h3, (h4, (h5, (h6, (h7, Unit{}))))))), (lt, (tp, (Lp.many(vs, ys, en, ln), (ne, sp))))))))

def good(+i: Lp.Words, +j: Lg.Tops, +vs: Xs(), +bs: Mm.Buffers, +h: Lg.Found(i, j, vs, bs)) -> Good.of(i, vs, bs):
  good.from(i, j, vs, bs, h, Lg.passes(i, j, 2, 0, vs, bs, h, Lg.arrays(i, j)))

# without turns
def Rest(+n: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Bt.Vars.has(vs, Ma.Run(), 1), Lp.Rests(n, vs, bs))

def rest.from(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lp.Found(i, vs, bs), d: Lp.Rest.of(i, vs, bs)) -> Rest(Gr.U(Lane(i)), vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ru, _}}}}}}, _}}:
      (ru, d)

def rest(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +h: Lp.Found(i, vs, bs)) -> Rest(Gr.U(Lane(i)), vs, bs):
  rest.from(i, vs, bs, h, Lp.rests(i, vs, bs, h))

def wait.from(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Lw.Found(i, vs, bs), d: Lw.Rest.of(i, vs, bs)) -> Rest(Gr.U(Lane(i)), vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ru, _}}}}}}, _}}:
      (ru, d)

def wait(+i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, +h: Lw.Found(i, vs, bs)) -> Rest(Gr.U(Lane(i)), vs, bs):
  wait.from(i, vs, bs, h, Lw.rests(i, vs, bs, h))

# The law
# -------

def some(m: Maybe<&2, U32>, h: L.Yes(Maybe.is_some(&2, U32, m))) -> Hp.Ex(U32, a => {m == Some{a} : Maybe<&2, U32>}):
  match m:
    case None{}:
      K.ff(Hp.Ex(U32, a => {None{} == Some{a} : Maybe<&2, U32>}), h)
    case Some{+a}:
      (a, {==})

def self.var(+ys: Xs(), +cs: Mm.Buffers, +i: U32, h: Hp.Ex(U32, a => {Me.At(U32, ys, i, 0) == Some{a} : Maybe<&2, U32>})) -> La.Same.var(Me.St{ys, cs}, Me.St{ys, cs}, i):
  (+a, +e) = h
  (a, (e, e))

def same(+ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +i: U32, +o: L.Yes(L.Ok(i))) -> La.Same.var(Me.St{ys, cs}, Me.St{ys, cs}, i):
  self.var(ys, cs, i, some(Me.At(U32, ys, i, 0), L.there(ys, i, r, o)))

# right after Top the lane watches what its entries say
def watches(+n: U32, +ys: Xs(), +cs: Mm.Buffers, +r: L.Room(ys), +tp: {T.Code(G.Top(), n, ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}) -> La.Watches(n, Me.St{ys, cs}):
  (0n, (Me.St{ys, cs}, ({==}, (tp, (same(ys, cs, r, G.Ent(), {==}), (same(ys, cs, r, G.Fc(), {==}), (same(ys, cs, r, G.Watch(), {==}), same(ys, cs, r, G.Phase(), {==}))))))))

def wants(l: Nat, +two: Nat, +y: Me.St, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}, +hw: La.Var(y, G.Wish(), 0), +hf: La.Var(y, G.Flat(), 0)) -> La.Wants(l, two, y):
  match l:
    case 0n:
      K.ft(La.Wants(0n, two, y), ne)
    case 1n+(+k):
      (hw, hf)

def stops(l: Nat, +e: U32, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}) -> La.Stops(l, e):
  match l:
    case 0n:
      K.ft(La.Stops(0n, e), ne)
    case 1n+(+k):
      Unit{}

def alone(l: Nat, +two: Nat, +cs: Mm.Buffers, +ne: {U32.is_eq(Gr.U(l), 0) == False{} : Bool}) -> La.Alone(l, two, cs):
  match l:
    case 0n:
      K.ft(La.Alone(0n, two, cs), ne)
    case 1n+(+k):
      Unit{}

def learns(+y: Me.St, h: Gc.Alt(La.Var(y, G.Late.var(), 0), La.Var(y, G.Late.var(), 1))) -> La.Learns(y):
  match h:
    case Inl{+a}:
      Inl{a}
    case Inr{+a}:
      Inr{Inl{a}}

def works(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +tp: {T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, +r: L.Room(ys), +ne: {U32.is_eq(La.Here.n(h), 0) == False{} : Bool}, +sp: Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs),
    +wc: Wz.Cells(), +u0: Mm.Buffers, s: Now(True{}, h, Me.St{ys, cs}, wc, u0)) -> At.Resumed(h, wc, u0, Me.St{ys, cs}):
  match a s:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, _}}}}}}} Tuple{Tuple{Tuple{+ep, Tuple{+so, Tuple{+sv, +hd}}}, Tuple{+kn, +lo}}, more}:
      +y = {Me.St{ys, cs} : Me.St}
      ((sv, (hd, (h3, (h4, ((kn, (lo, (wants(La.Here.l(h), La.Here.two(h), y, ne, h7, h5), (h6, (h1, (h2, (learns(y, lt), (ep, (sp, (stops(La.Here.l(h), La.Turn.e(La.Here.t(h)), ne), (so, alone(La.Here.l(h), La.Here.two(h), cs, ne)))))))))))), watches(La.Here.n(h), ys, cs, r, tp)))))), more)

def runs(+ys: Xs(), h: L.Has.all(Rows(), ys)) -> Bt.Vars.has(ys, Ma.Run(), 1):
  (_, (_, (_, (a, _)))) = h
  a

def go.works(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), g: Good(La.Here.n(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, Tuple{+tp, Tuple{+r, Tuple{+ne, +sp}}}}}}}}:
      At.resumed(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), works(h, ys, cs, a, lt, tp, r, ne, sp, wc, C.St.bs(u), after(Me.St{ys, cs})(go)(True{})(runs(ys, a))))

def busy(+h: La.Here, +y: Me.St, +st: Bt.Vars.has(C.St.vs(y), G.Stage(), 0), w: Begun(True{}, h, y)) -> La.Busy(h, y):
  match w:
    case Inl{a}:
      a
    case Inr{a}:
      K.ft(La.Busy(h, y), Equal.cong(Maybe<&2, U32>, Bool, m => U32.is_eq(Maybe.default(&2, U32, m, 1), 0), Some{0}, Some{11}, Equal.trans(Maybe<&2, U32>, Some{0}, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{11}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{0}, st), a)))

def works.on(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +tp: {T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, +r: L.Room(ys), +ne: {U32.is_eq(La.Here.n(h), 0) == False{} : Bool}, +sp: Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs),
    +wc: Wz.Cells(), +u0: Mm.Buffers, s: Goes.now(True{}, h, Me.St{ys, cs}, wc, u0)) -> At.Worked(h, wc, u0, Me.St{ys, cs}):
  match a s:
    case Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, _}}}}}}} Tuple{Tuple{+ep, Tuple{+so, be}}, Tuple{Tuple{+kn, +lo}, more}}:
      +y = {Me.St{ys, cs} : Me.St}
      ((h3, (h4, ((kn, (lo, (wants(La.Here.l(h), La.Here.two(h), y, ne, h7, h5), (h6, (h1, (h2, (learns(y, lt), (ep, (sp, (stops(La.Here.l(h), La.Turn.e(La.Here.t(h)), ne), (so, alone(La.Here.l(h), La.Here.two(h), cs, ne)))))))))))), (watches(La.Here.n(h), ys, cs, r, tp), busy(h, y, h3, be))))), ((kn, lo), more))

def go.on(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), g: Good(La.Here.n(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Goes.now(q, h, y, wc, C.St.bs(u))) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, Tuple{+tp, Tuple{+r, Tuple{+ne, +sp}}}}}}}}:
      At.worked(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), works.on(h, ys, cs, a, lt, tp, r, ne, sp, wc, C.St.bs(u), after(Me.St{ys, cs})(go)(True{})(runs(ys, a))))

def saved(+h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u: Me.St, s: Now(False{}, h, y, wc, C.St.bs(u))) -> At.Saved(True{}, h, wc, C.St.bs(u), y):
  (_, a) = s
  a

def go.rests(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), g: Rest(La.Here.n(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> La.Var(y, Ma.Run(), 0) -> At.Saved(True{}, h, wc, C.St.bs(u), y)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ru, Tuple{+ys, Tuple{+cs, Tuple{+go, +r0}}}}:
      At.stopped(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), r0, after(Me.St{ys, cs})(go)(r0))

def pick(r: Reads, +h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), w: Reads.right(r, La.Here.l(h), vs, bs), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match r w:
    case Reads.waits{+i} Tuple{+e, +f}:
      go.rests(h, vs, bs, u, wc, (%e : Rest(Gr.U(_), vs, bs); wait(i, vs, bs, f)), y => e0 => v => saved(h, y, wc, u, after(y)(e0)(False{})(v)))
    case Reads.rests{+i} Tuple{+e, +f}:
      go.rests(h, vs, bs, u, wc, (%e : Rest(Gr.U(_), vs, bs); rest(i, vs, bs, f)), y => e0 => v => saved(h, y, wc, u, after(y)(e0)(False{})(v)))
    case Reads.works{+i, +j} Tuple{+e, +f}:
      go.works(h, vs, bs, u, wc, (%e : Good(Gr.U(_), vs, bs); good(i, j, vs, bs, f)), after)

def found(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), w: Hp.Ex(Reads, r => Reads.right(r, La.Here.l(h), vs, bs)), after: @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match w:
    case Tuple{+r, +a}:
      pick(r, h, vs, bs, u, wc, a, after)

# Decides is a state and the meaning of the tasks. Only the state is data: it is read twice
def Both(+h: La.Here, +x: Me.St) -> Type:
  Seen(h, x) & La.Decides(h, x)

def both(+h: La.Here, +x: Me.St, d: La.Decides(h, x)) -> Both(h, x):
  match d:
    case Tuple{+a, Tuple{+y, Tuple{+e, Tuple{m, +w}}}}:
      ((a, (y, (e, w))), (a, (y, (e, (m, w)))))

# the same for some cells. u: what the lane has saved
def seen(+h: La.Here, +x: Me.St, +u: Me.St, +wc: Wz.Cells(), +d: Wz.Decides(wc, h, x, u)) -> Seen(h, x):
  (r, (k, (m, (ne, si)))) = d
  (r, (u, (k, (Wz.within(wc, Some{La.Here.j(h)}, La.Here.t(h), La.Here.l(h), La.Here.w0(h), La.Here.a(h), N.Now(La.Here.l(h), La.Here.two(h), C.St.bs(u)), m), (ne, si)))))

def go(reads: Reads.law(), after: After.law(), +h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.leaves{} : La.Way}, me: N.Means(La.Here.t(h), La.Here.a(h)), +d: Wz.Decides(wc, h, x, u)) -> Wz.Decided(h, x, u, wc):
  match x e d:
    case Me.St{+vs, +bs} +e +d:
      found(h, vs, bs, u, wc, reads(h)(Me.St{vs, bs})(le)(e)(seen(h, Me.St{vs, bs}, u, wc, d)), after(h)(Me.St{vs, bs})(u)(wc)(right)(le)(e)(me)(d))

# LEMMA: Way.at of this way, from what the lane reads and the state after it
def leaves(reads: Reads.law(), after: After.law()) -> Wz.Way.at(La.Way.leaves{}):
  +h => +x => +u => +wc => right => +le => +e => me => +d => go(reads, after, h, x, u, wc, right, le, e, me, d)

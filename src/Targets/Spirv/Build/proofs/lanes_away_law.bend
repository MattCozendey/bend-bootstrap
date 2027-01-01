import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_after_at.bend as At
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_stay_ways.bend as Wz

# The first lane decides, away from its place
# ===========================================
#
# Decide.law(Way.away{}) of ./lanes_lane.bend, from two premises, as ./lanes_enter_decides.bend: how the pass runs (Runs.law), and that the state is right after it (After.law). The pass lands in one of three ways: the lane has turns
# at the work of an offer (Turns), it is done for this dispatch (Ll.Rest), or it begins the way back to its place (Home). handover/away-table.txt says when.

def Xs() -> Data:
  List<&2, U32>

# The landings
# ------------

# what holds with turns, on both ways. An offer or the way back leaves the lane no call, no second turn and no failure
def Rows(+stage: U32) -> L.Sets():
  [L.Known{G.Stage(), stage}, L.Known{Ma.Run(), 1}, L.Known{G.Fail(), 0}, L.Known{G.Goes(), 0}, L.Known{G.Again(), 0}]

# the pass runs and ends in ys and cs, with turns. The lane is not to learn its entries: it did offer
def Ran(+h: La.Here, +stage: U32, +vs: Xs(), +bs: Mm.Buffers, +ys: Xs(), +cs: Mm.Buffers) -> Data:
  Gc.And(Gc.And({Me.Code.run(Pa.Pass(), La.Here.n(h), 0, 0, vs, bs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(L.Has.all(Rows(stage), ys),
    Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}))))

# the lane works. Top did run, so Phase is as Phase.code gives it
def Turns(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Ran(h, 0, vs, bs, ys, cs), Gc.And({T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, Gc.And(L.Room(ys), Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs))))))

# the lane goes back. Nothing is said of Phase: only Top sets it, and it does not run on this way
def Home(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Ran(h, 11, vs, bs, ys, cs), Gc.And({La.Here.l(h) == 0n : Nat}, Bt.Vars.has(ys, G.CH(), 0)))))

# The premises
# ------------

# HOW THE PASS RUNS. Open
def Runs.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.away{} : La.Way} -> Ll.Seen(h, x) ->
    Gc.Alt(Turns(h, C.St.vs(x), C.St.bs(x)), Gc.Alt(Ll.Rest(La.Here.n(h), C.St.vs(x), C.St.bs(x)), Home(h, C.St.vs(x), C.St.bs(x))))

# what only the first lane shows, and only with turns: a stop has an epoch left, and it has nothing left to say
def Turning(+q: Bool, +h: La.Here, +y: Me.St) -> Data:
  Bool.pick(Data, q, Gc.And(La.Stops(La.Here.l(h), La.Turn.e(La.Here.t(h))), La.Alone(La.Here.l(h), La.Here.two(h), C.St.bs(y))), Unit)

def Now(+q: Bool, +h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u0: Mm.Buffers) -> Type:
  Turning(q, h, y) & Ll.Goes.now(q, h, y, wc, u0)

# THE STATE RIGHT AFTER THE PASS. Open. q: the lane has turns, at the work or on the way back
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> @+u: Me.St -> @+wc: Wz.Cells() -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.away{} : La.Way} -> N.Means(La.Here.t(h), La.Here.a(h)) -> Wz.Decides(wc, h, x, u) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))

# The law
# -------

def After(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells()) -> Type:
  @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y, wc, C.St.bs(u))

def works(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(0), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +wa: La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}),
    +tp: {T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, +r: L.Room(ys), +sp: Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs), +wc: Wz.Cells(), +u0: Mm.Buffers, s: Now(True{}, h, Me.St{ys, cs}, wc, u0)) -> At.Worked(h, wc, u0, Me.St{ys, cs}):
  match a s:
    case Tuple{+st, Tuple{+ru, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}} Tuple{Tuple{+st1, +al}, Tuple{Tuple{+ep, Tuple{+so, be}}, Tuple{Tuple{+kn, +lo}, more}}}:
      ((st, (ru, ((kn, (lo, (wa, (fa, (go, (ag, (Ll.learns(Me.St{ys, cs}, lt), (ep, (sp, (st1, (so, al))))))))))), (Ll.watches(La.Here.n(h), ys, cs, r, tp), Ll.busy(h, Me.St{ys, cs}, st, be))))), ((kn, lo), more))

def backs(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(11), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +wa: La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}),
    +l0: {La.Here.l(h) == 0n : Nat}, +ch: Bt.Vars.has(ys, G.CH(), 0), +wc: Wz.Cells(), +u0: Mm.Buffers, s: Now(True{}, h, Me.St{ys, cs}, wc, u0)) -> At.Homed(h, wc, u0, Me.St{ys, cs}):
  match a s:
    case Tuple{+st, Tuple{+ru, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}} Tuple{Tuple{+st1, +al}, Tuple{Tuple{+ep, Tuple{+so, _}}, Tuple{Tuple{+kn, +lo}, more}}}:
      ((l0, (st, (ch, (ru, (kn, (lo, (wa, (fa, (go, (ag, (Ll.learns(Me.St{ys, cs}, lt), (ep, (st1, (so, al)))))))))))))), ((kn, lo), more))

def run.of(+stage: U32, +ys: Xs(), a: L.Has.all(Rows(stage), ys)) -> Bt.Vars.has(ys, Ma.Run(), 1):
  (_, (ru, _)) = a
  ru

def go.turns(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), g: Turns(h, vs, bs), after: After(h, vs, bs, u, wc)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, +wa}}}, Tuple{+tp, Tuple{+r, +sp}}}}}:
      At.worked(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), works(h, ys, cs, a, lt, wa, tp, r, sp, wc, C.St.bs(u), after(Me.St{ys, cs})(go)(True{})(run.of(0, ys, a))))

def go.home(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), g: Home(h, vs, bs), after: After(h, vs, bs, u, wc)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, +wa}}}, Tuple{+l0, +ch}}}}:
      At.homed(h, Me.St{vs, bs}, u, wc, Me.St{ys, cs}, ((1, (ru, {==})), go), backs(h, ys, cs, a, lt, wa, l0, ch, wc, C.St.bs(u), after(Me.St{ys, cs})(go)(True{})(run.of(11, ys, a))))

def now.of(+q: Bool, +h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u: Me.St, s: Now(q, h, y, wc, C.St.bs(u))) -> Ll.Goes.now(q, h, y, wc, C.St.bs(u)):
  match s:
    case Tuple{_, a}:
      a

def saved(+h: La.Here, +y: Me.St, +wc: Wz.Cells(), +u: Me.St, s: Ll.Goes.now(False{}, h, y, wc, C.St.bs(u))) -> At.Saved(True{}, h, wc, C.St.bs(u), y):
  (_, a) = s
  a

def pick(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), w: Gc.Alt(Turns(h, vs, bs), Gc.Alt(Ll.Rest(La.Here.n(h), vs, bs), Home(h, vs, bs))), after: After(h, vs, bs, u, wc)) -> Wz.Decided(h, Me.St{vs, bs}, u, wc):
  match w:
    case Inl{g}:
      go.turns(h, vs, bs, u, wc, g, after)
    case Inr{Inl{g}}:
      Ll.go.rests(h, vs, bs, u, wc, g, y => e => v => saved(h, y, wc, u, now.of(False{}, h, y, wc, u, after(y)(e)(False{})(v))))
    case Inr{Inr{g}}:
      go.home(h, vs, bs, u, wc, g, after)

def go(runs: Runs.law(), after: After.law(), +h: La.Here, x: Me.St, +u: Me.St, +wc: Wz.Cells(), right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.away{} : La.Way}, me: N.Means(La.Here.t(h), La.Here.a(h)), +d: Wz.Decides(wc, h, x, u)) -> Wz.Decided(h, x, u, wc):
  match x e d:
    case Me.St{+vs, +bs} +e +d:
      pick(h, vs, bs, u, wc, runs(h)(Me.St{vs, bs})(le)(e)(Ll.seen(h, Me.St{vs, bs}, u, wc, d)), after(h)(Me.St{vs, bs})(u)(wc)(right)(le)(e)(me)(d))

# LEMMA: Way.at of this way, from how the pass runs and the state after it
def away(runs: Runs.law(), after: After.law()) -> Wz.Way.at(La.Way.away{}):
  +h => +x => +u => +wc => right => +le => +e => me => +d => go(runs, after, h, x, u, wc, right, le, e, me, d)

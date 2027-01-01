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
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M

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
    Gc.And(Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), Gc.And(La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}), Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs)))))

# the lane works
def Turns(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, cs => Gc.And(Ran(h, 0, vs, bs, ys, cs), Gc.And({T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, L.Room(ys)))))

# the lane goes back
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

def Now(+q: Bool, +h: La.Here, +y: Me.St) -> Type:
  Turning(q, h, y) & Ll.Goes.now(q, h, y)

# THE STATE RIGHT AFTER THE PASS. Open. q: the lane has turns, at the work or on the way back
def After.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> M.Right(La.Here.t(h)) -> Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.away{} : La.Way} -> La.Decides(h, x) -> @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y)

# The law
# -------

def After(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers) -> Type:
  @+y: Me.St -> {La.Run(Pa.Pass(), La.Here.n(h), Me.St{vs, bs}) == Some{y} : Maybe<&2, Me.St>} -> @+q: Bool -> La.Var(y, Ma.Run(), Me.Bit(q)) -> Now(q, h, y)

def works(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(0), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +wa: La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}),
    +tp: {T.Code(G.Top(), La.Here.n(h), ys, cs) == Some{Me.St{ys, cs}} : Maybe<&2, Me.St>}, +r: L.Room(ys), +sp: Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs), s: Now(True{}, h, Me.St{ys, cs})) -> La.Works(h, Me.St{ys, cs}):
  match a s:
    case Tuple{+st, Tuple{+ru, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}} Tuple{Tuple{+st1, +al}, Tuple{Tuple{+ep, Tuple{+so, be}}, Tuple{Tuple{+kn, +lo}, more}}}:
      ((st, (ru, ((kn, (lo, (wa, (fa, (go, (ag, (Ll.learns(Me.St{ys, cs}, lt), (ep, (sp, (st1, (so, al))))))))))), (Ll.watches(La.Here.n(h), ys, cs, r, tp), Ll.busy(h, Me.St{ys, cs}, st, be))))), ((kn, lo), more))

def backs(+h: La.Here, +ys: Xs(), +cs: Mm.Buffers, +a: L.Has.all(Rows(11), ys), +lt: Gc.Alt(Bt.Vars.has(ys, G.Late.var(), 0), Bt.Vars.has(ys, G.Late.var(), 1)), +wa: La.Wants(La.Here.l(h), La.Here.two(h), Me.St{ys, cs}),
    +l0: {La.Here.l(h) == 0n : Nat}, +ch: Bt.Vars.has(ys, G.CH(), 0), +sp: Ag.Still(G.Group.slice(La.Phase.code()), La.Here.n(h), ys, cs), s: Now(True{}, h, Me.St{ys, cs})) -> La.Backs(h, Me.St{ys, cs}):
  match a s:
    case Tuple{+st, Tuple{+ru, Tuple{+fa, Tuple{+go, Tuple{+ag, _}}}}} Tuple{Tuple{+st1, +al}, Tuple{Tuple{+ep, Tuple{+so, _}}, Tuple{Tuple{+kn, +lo}, more}}}:
      ((l0, (st, (ch, (ru, (kn, (lo, (wa, (fa, (go, (ag, (Ll.learns(Me.St{ys, cs}, lt), (ep, (sp, (st1, (so, al))))))))))))))), ((kn, lo), more))

def run.of(+stage: U32, +ys: Xs(), a: L.Has.all(Rows(stage), ys)) -> Bt.Vars.has(ys, Ma.Run(), 1):
  (_, (ru, _)) = a
  ru

def go.turns(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, g: Turns(h, vs, bs), after: After(h, vs, bs)) -> La.Decided(h, Me.St{vs, bs}):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, Tuple{+wa, +sp}}}}, Tuple{+tp, +r}}}}:
      (Me.St{ys, cs}, (((1, (ru, {==})), go), Inl{Inl{works(h, ys, cs, a, lt, wa, tp, r, sp, after(Me.St{ys, cs})(go)(True{})(run.of(0, ys, a)))}}))

def go.home(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, g: Home(h, vs, bs), after: After(h, vs, bs)) -> La.Decided(h, Me.St{vs, bs}):
  match g:
    case Tuple{+ys, Tuple{+cs, Tuple{Tuple{Tuple{+go, +ru}, Tuple{+a, Tuple{+lt, Tuple{+wa, +sp}}}}, Tuple{+l0, +ch}}}}:
      (Me.St{ys, cs}, (((1, (ru, {==})), go), Inr{Inl{backs(h, ys, cs, a, lt, wa, l0, ch, sp, after(Me.St{ys, cs})(go)(True{})(run.of(11, ys, a)))}}))

def now.of(+q: Bool, +h: La.Here, +y: Me.St, s: Now(q, h, y)) -> Ll.Goes.now(q, h, y):
  match s:
    case Tuple{_, a}:
      a

def saved(+h: La.Here, +y: Me.St, s: Ll.Goes.now(False{}, h, y)) -> La.Saved(True{}, h, y):
  (_, a) = s
  a

def pick(+h: La.Here, +vs: Xs(), +bs: Mm.Buffers, w: Gc.Alt(Turns(h, vs, bs), Gc.Alt(Ll.Rest(La.Here.n(h), vs, bs), Home(h, vs, bs))), after: After(h, vs, bs)) -> La.Decided(h, Me.St{vs, bs}):
  match w:
    case Inl{g}:
      go.turns(h, vs, bs, g, after)
    case Inr{Inl{g}}:
      Ll.go.rests(h, vs, bs, g, y => e => v => saved(h, y, now.of(False{}, h, y, after(y)(e)(False{})(v))))
    case Inr{Inr{g}}:
      go.home(h, vs, bs, g, after)

def go(runs: Runs.law(), after: After.law(), +h: La.Here, x: Me.St, right: M.Right(La.Here.t(h)), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +e: {La.Way.of(h, x) == La.Way.away{} : La.Way}, b: Ll.Both(h, x)) -> La.Decided(h, x):
  match x e b:
    case Me.St{+vs, +bs} +e Tuple{s, d}:
      pick(h, vs, bs, runs(h)(Me.St{vs, bs})(le)(e)(s), after(h)(Me.St{vs, bs})(right)(le)(e)(d))

# LEMMA: Decide.law of this way, from how the pass runs and the state after it
def away(runs: Runs.law(), after: After.law()) -> La.Decide.law(La.Way.away{}):
  +h => +x => right => +le => +e => d => go(runs, after, h, x, right, le, e, Ll.both(h, x, d))

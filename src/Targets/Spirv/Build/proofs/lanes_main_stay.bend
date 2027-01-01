# A dispatch keeps what the lanes stand for, with one law in place of two
# ========================================================================
#
# lanes_main_proof.bend takes from the lanes alone that they never race (M.Apart.law) and that each ends (M.Alone.law), all from the buffers of the start. But the laws of a lane speak of the buffers that the lanes before it left. Lane.law says
# that the lanes end one after the other. So only one thing is needed besides it, Stay.law: in that order each lane stays in what one deal of the start gives it. Then ../../Machine/proofs/together_seq.bend gives both.
#
# What Stay.law asks of a lane: a cell that an earlier lane shows in this dispatch is in the part of that lane in the deal of the start. So a later lane must not touch it: it reaches only what its own task and the records of the other bank
# name, and these are from the time before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together_writes.bend as Wr
import ../../Machine/proofs/host/settle.bend as Se
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_goal.bend as Tg
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/together_seq.bend as Sq
import ./lanes_main_proof.bend as Mp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The law
# -------

def Then(m: Maybe<&2, Me.St>, Q: Me.St -> Data) -> Data:
  match m:
    case Some{+x}:
      Q(x)
    case None{}:
      Unit

# the lanes from l on, w of them, one after the other from the buffers u: each stays in what the deal gives it, as long as the lanes before it ended
def Stays(w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  match w:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Zo.Inside(T.Touched(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), u), D.Zones(l, ds)), Then(M.Run(d, l, u), x => Stays(p, 1n+l, d, ds, T.St.buffers(x))))

# LAW, open. The state before the first lane has a deal of all words, in which no two parts meet, and all n lanes stay in it. Nobody writes the word 1 of control, which names the module that the host runs next
def Stay.law() -> Type:
  @+t: N.Turn -> @+d: M.Disp -> @+w0: Nat -> @+a: S.All -> @+bs: Mm.Buffers -> M.Fits(d, M.Turn.two(t), M.Turn.w(t), bs) -> M.Answered(M.Turn.two(t), bs) -> N.Within(t, 0n, w0, a, bs) ->
    Sigma<&2, &2, D.Deals(), ds => Gc.And(Yes(D.Deals.fine(ds)), Gc.And(Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1), Stays(M.Disp.n(d), 0n, d, ds, bs)))>

# One after the other
# -------------------

def Seq(+w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers) -> Data:
  Sq.Seq(w, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, u)

def Next(+p: Nat, +l: Nat, +d: M.Disp, m: Maybe<&2, Me.St>) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Me.St, Mm.Buffers, m, x => Mp.Runs(p, 1n+l, d, T.St.buffers(x)))

def seq.if(m: Maybe<&2, Me.St>, +p: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +z: Mm.Buffers, i: Zo.Inside(T.Touched(G.Group.shader(), M.Vars(d), M.Disp.k(d), Gr.U(l), u), D.Zones(l, ds)), e: {M.Run(d, l, u) == m : Maybe<&2, Me.St>},
  h: {Next(p, l, d, m) == Some{z} : Maybe<&2, Mm.Buffers>}, y: Then(m, x => Stays(p, 1n+l, d, ds, T.St.buffers(x))), go: @+v: Mm.Buffers -> {Mp.Runs(p, 1n+l, d, v) == Some{z} : Maybe<&2, Mm.Buffers>} -> Stays(p, 1n+l, d, ds, v) -> Seq(p, 1n+l, d, ds, v)) -> Seq(1n+p, l, d, ds, u):
  match m e h y:
    case Some{+x} g r s:
      (x, (g, (i, go(T.St.buffers(x))(r)(s))))
    case None{} _ r _:
      K.none.some(Mm.Buffers, Seq(1n+p, l, d, ds, u), z, r)

# LEMMA: lanes that stay in the deal, and come to the end, end and stay in it
def seq(w: Nat, +l: Nat, +d: M.Disp, +ds: D.Deals(), +u: Mm.Buffers, +z: Mm.Buffers, r: {Mp.Runs(w, l, d, u) == Some{z} : Maybe<&2, Mm.Buffers>}, s: Stays(w, l, d, ds, u)) -> Seq(w, l, d, ds, u):
  match w r s:
    case 0n _ _:
      Unit{}
    case 1n++p e Tuple{i, y}:
      seq.if(M.Run(d, l, u), p, l, d, ds, u, z, i, {==}, e, y, v => r2 => s2 => seq(p, 1n+l, d, ds, v, z, r2, s2))

# What M1 asks
# ------------

# as Mp.stands, with the fact that each lane ends alone
def stands(n: Nat, +l: Nat, ls: Od.Lanes(), +d: M.Disp, +c: Ln.Code, +r: Nat, +bs: Mm.Buffers, a: Sq.Alone(n, l, G.Group.shader(), M.Vars(d), M.Disp.k(d), bs), m: M.Module.go(n, l, ls, d, c, r, bs)) -> Mp.Stands(n, l, ls, d, c, r, bs):
  match n ls a m:
    case 0n Nil{} _ _:
      (Unit{}, Unit{})
    case 0n Con{+x, +rest} _ z:
      Empty.absurd(Mp.Stands(0n, l, Con{x, rest}, d, c, r, bs), z)
    case 1n++p Nil{} _ z:
      Empty.absurd(Mp.Stands(1n+p, l, Nil{}, d, c, r, bs), z)
    case 1n++p Con{+x, +rest} Tuple{one, more} Tuple{go, Tuple{alone, ms}}:
      Mp.stands.more(p, l, x, rest, d, c, r, bs, go(one), alone, stands(p, 1n+l, rest, d, c, r, bs, more, ms))

# The law of a dispatch
# ---------------------

# the laws of the parts, as often as they are used
def Laws(+t: N.Turn, +d: M.Disp) -> Type:
  M.Open.law() & M.Lane.laws(M.Turn.w(t), t, d) & M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))) & Stay.law() & M.Close.law()

# the word 1 is as before
def Module(+u: Mm.Buffers, +bs: Mm.Buffers) -> Data:
  {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}

# the lanes end in u one after the other too, and u has no marks
def Ended(+d: M.Disp, +cs: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Tl.Clean(u), {Mp.Runs(M.Disp.n(d), 0n, d, cs) == Some{u} : Maybe<&2, Mm.Buffers>})

# as Mp.Kept, and the word 1 stays
def Kept(+t: N.Turn, +d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>) -> Type:
  Sigma<Mm.Buffers, u => (Od.Done(Nat.mul(M.Disp.n(d), r), c, u, Ds.Run.on{ls, Mm.Buffers.settle(bs)}, order) & (Sigma<U32, e => N.State(M.Turn.next(t, e), u)> & N.Question.now(u, M.Turn.two(t)))) & Gc.And(Module(u, Mm.Buffers.settle(bs)), Ended(d, Mm.Buffers.settle(bs), u))>

def closed(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), g: Mp.Goal(G.Group.shader(), M.Vars(d), M.Disp.k(d), c, r, M.Disp.n(d), ls, Mm.Buffers.settle(bs), order),
  +v: Mm.Buffers, k: {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{v} : Maybe<&2, Mm.Buffers>}, mid: N.Mid(t, M.Turn.w(t), w0, v), one: Module(v, Mm.Buffers.settle(bs))) -> Kept(t, d, bs, ls, c, r, order):
  match g:
    case Tuple{+u, Tuple{+cl, Tuple{+e, done}}}:
      +q : {v == u : Mm.Buffers} = Mp.one.end(v, u, Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)), k, e)
      (u, ((done, Mp.ended(t, w0, u, cl, close, w1, (%q : N.Mid(t, M.Turn.w(t), w0, _); mid))), ((%q : Module(_, Mm.Buffers.settle(bs)); one), (cl, e))))

def opened.of(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, close: M.Close.law(), +w1: Gc.Le(1n, M.Turn.w(t)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), x: Mp.Ends(M.Disp.n(d), 0n, t, d, w0, Mm.Buffers.settle(bs)),
  s: Sigma<&2, &2, D.Deals(), ds => Gc.And(Yes(D.Deals.fine(ds)), Gc.And(Sq.Nobody(M.Disp.n(d), 0n, ds, 0, 1), Stays(M.Disp.n(d), 0n, d, ds, Mm.Buffers.settle(bs))))>) -> Kept(t, d, bs, ls, c, r, order):
  match x s:
    case Tuple{+v, Tuple{+k, mid}} Tuple{+ds, Tuple{+fine, Tuple{no, y}}}:
      +cs = Mm.Buffers.settle(bs)
      +n = M.Disp.n(d)
      +q : Seq(n, 0n, d, ds, cs) = seq(n, 0n, d, ds, cs, v, k, y)
      closed(t, d, w0, bs, ls, c, r, order, close, w1,
        Mp.ordered(d, bs, ls, c, r, order, stands(n, 0n, ls, d, c, r, cs, Sq.alone(n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, fine, q), m), Sq.apart(n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, fine, q)), v, k, mid,
        Sq.still(n, 0n, G.Group.shader(), M.Vars(d), M.Disp.k(d), ds, cs, v, 0, 1, q, no, k))

def opened(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, lane: M.Lane.laws(M.Turn.w(t), t, d), rests: M.Rest.laws(Nat.sub(M.Disp.n(d), M.Turn.w(t))), stay: Stay.law(), close: M.Close.law(),
  +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs)), x: N.Mid(t, 0n, w0, Mm.Buffers.settle(bs))) -> Kept(t, d, bs, ls, c, r, order):
  match x:
    case (+a, (means, +h)):
      opened.of(t, d, w0, bs, ls, c, r, order, close, Mp.fits.one(d, M.Turn.two(t), M.Turn.w(t), Mm.Buffers.settle(bs), f), m, Mp.all.lanes(t, d, w0, Mm.Buffers.settle(bs), lane, rests, f, y, (a, (means, h))), stay(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(f)(y)(h))

# LAW: a dispatch keeps the state and the word 1, from the laws of its parts
def dispatch(+t: N.Turn, +d: M.Disp, +w0: Nat, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, laws: Laws(t, d), +o: Gc.Le(1n, w0), st: N.State(M.Turn.last(t, w0), bs), +f: Mp.Fits(t, d, Mm.Buffers.settle(bs)), +y: M.Answered(M.Turn.two(t), Mm.Buffers.settle(bs)), m: M.Starts(d, ls, c, r, Mm.Buffers.settle(bs))) ->
  Kept(t, d, bs, ls, c, r, order):
  match laws st:
    case Tuple{open, Tuple{lane, Tuple{rests, Tuple{stay, close}}}} Tuple{+a, Tuple{means, +h}}:
      opened(t, d, w0, bs, ls, c, r, order, lane, rests, stay, close, f, y, m, open(t)(d)(w0)(a)(Mm.Buffers.settle(bs))(o)(f)(y)(Mp.means.last(t, w0, a, means))(h))

def x1.of(+t: N.Turn, +d: M.Disp, +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +r: Nat, +order: List<&2, Nat>, h: Kept(t, d, bs, ls, c, r, order)) -> Mp.Kept(t, d, bs, ls, c, r, order):
  match h:
    case (+u, (x, _)):
      (u, x)

# the same as the law X1 says it, without M.Apart.law and M.Alone.law
def x1(laws: @+t: N.Turn -> @+d: M.Disp -> Laws(t, d)) -> M.X1.law():
  t => d => w0 => bs => ls => c => r => order => o => st => f => y => m => x1.of(t, d, bs, ls, c, r, order, dispatch(t, d, w0, bs, ls, c, r, order, laws(t)(d), o, st, f, y, m))

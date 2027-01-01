# X2: a dispatch of many lanes, in the whole run
# ==============================================
#
# LAW works: Works.law of ./lanes_x2_laws.bend, from the laws of the lanes (Turns.law) and Memory.law there. `down` of ./lanes_dispatch_down.bend gives the state after the dispatch, and `leads` of ./lanes_turn_leads.bend that fewer dispatches are left. A turn of Flow that never ends has no number, so nothing is said of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/group.bend as Sl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We
import ./lanes_rank.bend as Rk
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_stay_one.bend as So
import ./lanes_stay_dispatch.bend as Sd
import ./lanes_over.bend as La
import ./lanes_open.bend as Op
import ./lanes_far_plain.bend as Fp
import ./lanes_plain_far.bend as Pf
import ./lanes_epoch_top.bend as Et
import ./lanes_first_saves.bend as Fs
import ./lanes_solo_kept.bend as Sk
import ./lanes_close.bend as Cl
import ./lanes_turn_leads.bend as Tl
import ./lanes_most_over.bend as Ov
import ./lanes_dispatch_down.bend as Dd
import ./lanes_sized_kept.bend as Kt
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L

# THE LAWS OF THE LANES, for each dispatch of the run. Of: the deal of the words among the lanes
def Turns.law(-Of: So.Rel()) -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> L.Legal(z, s) -> Sd.Laws(X.Turn.of(z, s, r, e, w), d, Of)

# The words for the host
# ----------------------

def word.four(+z: X.Fixed, +u: Mm.Buffers, h: X.Sized(z, u)) -> Hp.Ex(U32, n => S.Control.is(u, 4, n)):
  match h:
    case Tuple{Tuple{+n, Tuple{+s, Tuple{_, +le}}}, _}:
      +a = {Nat.mul(N.Lanes.most(), Sl.Slice.size(X.Fixed.two(z))) : Nat}
      Fs.in.read(u, 4, Sk.there(u, n, 4, {==}, s, K.le.trans(5n, N.Lanes.most(), U32.to_nat(n), {==}, K.le.trans(N.Lanes.most(), Nat.add(a, N.Lanes.most()), U32.to_nat(n), K.le.right(a, N.Lanes.most()), le))))

def five.not(+u: Mm.Buffers, +q: U32, +x: U32, +e: {q == 5 : U32}, +a: S.Control.is(u, 0, q), +b: S.Control.is(u, 0, x), +n: {U32.is_eq(x, 5) == False{} : Bool}) -> Empty:
  +y = {K.some.inj(U32, q, x, (%a : {_ == Some{x} : Maybe<&2, U32>}; b)) : {q == x : U32}}
  K.ft(Empty, (%n : {True{} == _ : Bool}; %y : {True{} == U32.is_eq(_, 5) : Bool}; %Equal.sym(U32, q, 5, e) : {True{} == U32.is_eq(_, 5) : Bool}; {==}))

def five(free: Bool, +u: Mm.Buffers, +q: U32, +e: {q == 5 : U32}, +a: S.Control.is(u, 0, q), h: L.Quiet(free, Some{u})) -> {free == False{} : Bool}:
  match h:
    case Inl{+f}:
      f
    case Inr{Tuple{+x, Tuple{+b, +n}}}:
      Empty.absurd({free == False{} : Bool}, five.not(u, q, x, e, a, b, n))

def asked.by(+z: X.Fixed, +s: Fl.Step, +u: Mm.Buffers, +q: U32, +a: S.Control.is(u, 0, q), +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}), h: Gc.Alt({q == 0 : U32}, Gc.Alt({q == 4 : U32}, Gc.Alt({q == 5 : U32}, Gc.And({q == 6 : U32}, N.Stuck(X.Fixed.g(z), s)))))) -> X.Asked.by(z, s, q):
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{Inl{+e}}:
      Inr{Inl{e}}
    case Inr{Inr{Inl{+e}}}:
      Inr{Inr{Inl{Tuple{e, five(X.Run.free(X.Fixed.run(z)), u, q, e, a, y)}}}}
    case Inr{Inr{Inr{+e}}}:
      Inr{Inr{Inr{e}}}

# The state after it
# ------------------

# the turn goes on, or it is at its last call
def After(+z: X.Fixed, +t: N.Turn, +u: Mm.Buffers, +c2: Maybe<&2, Nat>) -> Type:
  L.Over(t, u) | X.Work(False{}, z, t, u, c2) & X.Asked(z, X.Turn.s(t), u)

def over(+z: X.Fixed, +t: N.Turn, +a: S.All, +u: Mm.Buffers, +c2: Maybe<&2, Nat>, +v: Fl.Val, +e: {a == N.Alone(Ss.Call.done{v}, None{}) : S.All}, m: N.Means(t, a), +w: N.Works.now(t, a, u), +l: N.Loaded(t, u), +q: N.Question.now(u, N.Turn.two(t))) -> After(z, t, u, c2):
  Inl{Tuple{v, Tuple{(%e : N.Means(t, _); m), Tuple{(%e : N.Works.now(t, _, u); w), Tuple{l, q}}}}}

def after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: N.Far, +a: S.All, +u: Mm.Buffers, +c2: Maybe<&2, Nat>, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, m: N.Means(X.Turn.of(z, s, r, e, w), a), +sz: X.Sized(z, u), +qn: N.Question.now(u, X.Fixed.two(z)), +rk: X.Ranked(c2, z, X.Turn.of(z, s, r, e, w), a, u),
  +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}), +bt: N.Between.far(Some{i}, X.Turn.of(z, s, r, e, w), a, u), h: N.Between.far(Some{i}, X.Turn.of(z, s, r, e, w), a, u)) -> After(z, X.Turn.of(z, s, r, e, w), u, c2):
  match h:
    case Tuple{+x, Tuple{+l, Inl{Tuple{+q, Tuple{+cq, +by}}}}}:
      +t = {X.Turn.of(z, s, r, e, w) : N.Turn}
      +eu = {Equal.sym(Mm.Buffers, Mm.Buffers.settle(u), u, cl) : {u == Mm.Buffers.settle(u) : Mm.Buffers}}
      +b0 = {Tuple{Fp.between(Some{i}, t, a, u, x), Tuple{l, Inl{Tuple{q, Tuple{cq, by}}}}} : N.Between(t, a, u)}
      Inr{Tuple{Tuple{a, Tuple{m, Tuple{(%eu : Gc.And(N.Between(t, a, _), X.Ranked(c2, z, t, a, _)); Tuple{b0, rk}), Unit{}}}}, Tuple{qn, Tuple{word.four(z, u, sz), Tuple{q, Tuple{cq, asked.by(z, s, u, q, cq, y, by)}}}}}}
    case Tuple{Inl{+x}, Tuple{+l, Inr{Tuple{Tuple{+v, +ev}, _}}}}:
      +t = {X.Turn.of(z, s, r, e, w) : N.Turn}
      over(z, t, a, u, c2, v, ev, m, Fp.works(Some{i}, t, a, u, x), l, qn)
    case Tuple{Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+mode, _}}}}}, _}}, Tuple{_, Inr{+la}}}:
      Empty.absurd(After(z, X.Turn.of(z, s, r, e, w), u, c2), La.stops.not(X.Fixed.two(z), a, u, mode, la))

# The count
# ---------

# before the dispatch: j is how far the first lane is, and most bounds the turns of its call
def Count(c: Maybe<&2, Nat>, +t: N.Turn, +most: Nat, +a: S.All, +j: N.Far, +bs: Mm.Buffers) -> Data:
  match c:
    case None{}:
      Unit
    case Some{+n}:
      Gc.And({most == Mc.Calls(Tn.big()) : Nat}, Rk.Rank(t, We.Top(most), a, We.Left(most, j), bs, n))

def Fell(+c: Maybe<&2, Nat>, +z: X.Fixed, +t: N.Turn, +a: S.All, +u: Mm.Buffers) -> Data:
  Hp.Ex(Maybe<&2, Nat>, c2 => Gc.And(X.Fewer(c, c2), X.Ranked(c2, z, t, a, u)))

def fell.some(+n: Nat, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +i: N.Far, +u: Mm.Buffers, +e0: U32, +bt: N.Between.far(Some{i}, X.Turn.of(z, s, r, e, w), a, u), +ne: We.Near(Mc.Calls(Tn.big()), i), h: Rk.Leads(True{}, X.Turn.of(z, s, r, e0, w), We.Top(Mc.Calls(Tn.big())), a, We.Left(Mc.Calls(Tn.big()), i), u, n)) -> Fell(Some{n}, z, X.Turn.of(z, s, r, e, w), a, u):
  match h:
    case Tuple{+m, Tuple{+le, +rk}}:
      Tuple{Some{m}, Tuple{le, Tuple{i, Tuple{bt, Tuple{ne, Rk.turned(X.Fixed.g(z), X.Fixed.x(z), s, r, e0, w, X.Fixed.x(z), r, e, w, We.Top(Mc.Calls(Tn.big())), a, We.Left(Mc.Calls(Tn.big()), i), u, m, rk)}}}}}

def fell(c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +u: Mm.Buffers, +e2: U32, +i: N.Far, +a1: S.All, +sm: Sw.Small(X.Fixed.two(z)), co: Count(c, X.Turn.of(z, s, r, e, w), most, a0, j, bs), h: Dd.Parts(X.Turn.of(z, s, r, e, w), most, a0, j, bs, u, e2, i, a1)) -> Fell(c, z, X.Turn.of(z, s, r, e2, w), a1, u):
  match c co h:
    case None{} _ _:
      Tuple{None{}, Tuple{Unit{}, Unit{}}}
    case Some{+n} Tuple{+em, +rk} Tuple{Tuple{+bt, Tuple{+ne, _}}, Tuple{+a, Tuple{+b, Tuple{Tuple{+gr, +fr}, Tuple{+mv, +ro}}}}}:
      +t = {X.Turn.of(z, s, r, e, w) : N.Turn}
      +ld = {Tl.leads(t, We.Top(most), most, a0, a, j, bs, b, i, u, a1, e2, n, sm, K.le.refl(We.Top(most)), ne, rk, gr, fr, mv, ro) : Rk.Leads(True{}, t, We.Top(most), a1, We.Left(most, i), u, n)}
      fell.some(n, z, s, r, e2, w, a1, i, u, e, bt, (%em : We.Near(_, i); ne), (%em : Rk.Leads(True{}, t, We.Top(_), a1, We.Left(_, i), u, n); ld))

# The law
# -------

# what stays in the whole run
def Stays(+z: X.Fixed, +w: Nat, +d: M.Disp, +bs: Mm.Buffers) -> Data:
  Gc.And(M.Fits(d, X.Fixed.two(z), w, bs), Gc.And(L.Kept(z, bs), L.Quiet(X.Run.free(X.Fixed.run(z)), Mp.Runs(M.Disp.n(d), 0n, d, bs))))

def left.of(+z: X.Fixed, +t: N.Turn, +c: Maybe<&2, Nat>, +c2: Maybe<&2, Nat>, +u: Mm.Buffers, +f: X.Fewer(c, c2), +sz: X.Sized(z, u), +ct: S.Control.is(u, 1, 1), h: After(z, t, u, c2)) -> L.Left(z, t, c, u):
  Tuple{c2, Tuple{h, Tuple{f, Tuple{sz, ct}}}}

def left(+z: X.Fixed, +s: Fl.Step, +r: U32, +e2: U32, +w: Nat, +c: Maybe<&2, Nat>, +u: Mm.Buffers, +a1: S.All, +i: N.Far, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, m: N.Means(X.Turn.of(z, s, r, e2, w), a1), +bt: N.Between.far(Some{i}, X.Turn.of(z, s, r, e2, w), a1, u), +qn: N.Question.now(u, X.Fixed.two(z)), +kp: L.Kept(z, u), +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}),
  h: Fell(c, z, X.Turn.of(z, s, r, e2, w), a1, u)) -> L.Left(z, X.Turn.of(z, s, r, e2, w), c, u):
  match kp h:
    case Tuple{+sz, +ct} Tuple{+c2, Tuple{+f, +rk}}:
      left.of(z, X.Turn.of(z, s, r, e2, w), c, c2, u, f, sz, ct, after(z, s, r, e2, w, i, a1, u, c2, cl, m, sz, qn, rk, y, bt, bt))

def few.of(+two: Nat, +b: S.All, +a1: S.All, +e2: U32, +u: Mm.Buffers, h: Cl.Rose(two, b, a1, e2, u)) -> L.Epoch.few(e2):
  match h:
    case Tuple{+l, _}:
      Et.few(e2, l)

def End(+z: X.Fixed, +s: Fl.Step, +r: U32, +w: Nat, +c: Maybe<&2, Nat>, +u: Mm.Buffers) -> Type:
  Sigma<U32, e2 => L.Epoch.few(e2) & L.Left(z, X.Turn.of(z, s, r, e2, w), c, u)>

def end.of(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +c: Maybe<&2, Nat>, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +u: Mm.Buffers, +e2: U32, +i: N.Far, +a1: S.All, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, m: N.Means(X.Turn.of(z, s, r, e, w), a1), +kp: L.Kept(z, u), +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}),
  +fe: Fell(c, z, X.Turn.of(z, s, r, e2, w), a1, u), h: Dd.Parts(X.Turn.of(z, s, r, e, w), most, a0, j, bs, u, e2, i, a1)) -> End(z, s, r, w, c, u):
  match h:
    case Tuple{Tuple{+bt, Tuple{_, +qn}}, Tuple{_, Tuple{+b, Tuple{_, Tuple{_, +ro}}}}}:
      Tuple{e2, Tuple{few.of(X.Fixed.two(z), b, a1, e2, u, ro), left(z, s, r, e2, w, c, u, a1, i, cl, m, bt, qn, kp, y, fe)}}

def kept.after(+z: X.Fixed, +d: M.Disp, +bs: Mm.Buffers, +u: Mm.Buffers, +mo: {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}, +ru: {Mp.Runs(M.Disp.n(d), 0n, d, bs) == Some{u} : Maybe<&2, Mm.Buffers>}, h: L.Kept(z, bs)) -> L.Kept(z, u):
  match h:
    case Tuple{+sz, +ct}:
      Tuple{Kt.sized(z, bs, u, Kt.keeps(M.Disp.n(d), 0n, d, bs, u, ru), sz), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 1), Me.Read(bs, 0, 1), Some{1}, mo, ct)}

# the buffers bs as the state has them at the start of the dispatch: Started of ./lanes_now.bend
def begin(+z: X.Fixed, +bs: Mm.Buffers) -> Mm.Buffers:
  N.Started(X.Fixed.two(z), bs)

def ends(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +c: Maybe<&2, Nat>, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers, +u: Mm.Buffers, +sy: Stays(z, w, d, bs), +co: Count(c, X.Turn.of(z, s, r, e, w), most, a0, j, begin(z, bs)), +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, +mo: {Me.Read(u, 0, 1) == Me.Read(bs, 0, 1) : Maybe<&2, U32>}, +ru: {Mp.Runs(M.Disp.n(d), 0n, d, bs) == Some{u} : Maybe<&2, Mm.Buffers>},
  h: Dd.After(X.Turn.of(z, s, r, e, w), most, a0, j, begin(z, bs), u)) -> End(z, s, r, w, c, u):
  match sy h:
    case Tuple{+f, Tuple{+kp, +y}} Tuple{+e2, Tuple{+a1, Tuple{+i, Tuple{m, +pa}}}}:
      end.of(z, s, r, e, w, c, most, a0, j, begin(z, bs), u, e2, i, a1, cl, m, kept.after(z, d, bs, u, mo, ru, kp), (%ru : L.Quiet(X.Run.free(X.Fixed.run(z)), _); y), fell(c, z, s, r, e, w, most, a0, j, begin(z, bs), u, e2, i, a1, Op.small.of(d, X.Fixed.two(z), w, bs, f), co, pa), pa)

def works.end(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>, +most: Nat, +a0: S.All, +j: N.Far, +sy: Stays(z, w, d, Mm.Buffers.settle(bs)), +co: Count(c, X.Turn.of(z, s, r, e, w), most, a0, j, begin(z, Mm.Buffers.settle(bs))),
  h: Dd.Down(X.Turn.of(z, s, r, e, w), d, most, a0, j, bs, ls, k, m, order)) -> L.Works.after(z, s, r, e, w, d, w0, c, bs, ls, k, m, order):
  match h:
    case Tuple{+u, Tuple{done, Tuple{Tuple{+mo, Tuple{+cl, +ru}}, x}}}:
      Tuple{u, Tuple{done, ends(z, s, r, e, w, d, c, most, a0, j, Mm.Buffers.settle(bs), u, sy, co, cl, mo, ru, x)}}

# the premises of Works.law that `down` takes, for the first lane at j
def Ready(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a0: S.All, +j: N.Far, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(X.Lanes.fine(w0), M.Answered(X.Fixed.two(z), bs)), Gc.And(Gc.And(Ov.Bound(most), We.Near(most, j)), N.Between.far(Some{j}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, begin(z, bs))))

def whole.one(+z: X.Fixed, +bs: Mm.Buffers, h: L.Kept(z, bs)) -> M.Whole(bs, 1):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+w1, _}, _}}}, _}:
      w1

def go(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +most: Nat, -Of: So.Rel(), +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>, +a0: S.All, +j: N.Far, laws: Sd.Laws(X.Turn.of(z, s, r, e, w), d, Of), sts: M.Starts(d, ls, k, m, Mm.Buffers.settle(bs)), means: N.Means(X.Turn.of(z, s, r, e, w), a0), +sy: Stays(z, w, d, Mm.Buffers.settle(bs)),
  h: Ready(z, s, r, e, w, d, w0, most, a0, j, Mm.Buffers.settle(bs))) -> Dd.Down(X.Turn.of(z, s, r, e, w), d, most, a0, j, bs, ls, k, m, order):
  match sy h:
    case Tuple{+f, Tuple{+kp, _}} Tuple{Tuple{Tuple{+o, _}, +y}, Tuple{Tuple{+bo, +ne}, +bt}}:
      Dd.down(X.Turn.of(z, s, r, e, w), d, w0, most, Of, a0, j, bs, ls, k, m, order, laws, o, f, whole.one(z, Mm.Buffers.settle(bs), kp), y, sts, bo, ne, means, bt)

# where the first lane is, and the count there
def Found(+c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a0: S.All, +bs: Mm.Buffers) -> Data:
  Hp.Ex(Nat, most => Hp.Ex(N.Far, j => Gc.And(Gc.And(Gc.And(Ov.Bound(most), We.Near(most, j)), N.Between.far(Some{j}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs)), Count(c, X.Turn.of(z, s, r, e, w), most, a0, j, bs))))

def found.near(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a0: S.All, +bs: Mm.Buffers, +j: N.Far, +bt: N.Between.far(Some{j}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs), h: Hp.Ex(Nat, most => Gc.And(Ov.Bound(most), We.Near(most, j)))) -> Found(None{}, z, s, r, e, w, w0, a0, bs):
  match h:
    case Tuple{+most, +nb}:
      (most, (j, ((nb, bt), Unit{})))

def found.none(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a0: S.All, +bs: Mm.Buffers, h: Hp.Ex(N.Far, f => N.Between.far(Some{f}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs))) -> Found(None{}, z, s, r, e, w, w0, a0, bs):
  match h:
    case Tuple{+j, +bt}:
      found.near(z, s, r, e, w, w0, a0, bs, j, bt, Ov.for.each(Tn.big(), j))

def found(c: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +a0: S.All, +bs: Mm.Buffers, +bt: N.Between(M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs), rk: X.Ranked(c, z, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs)) -> Found(c, z, s, r, e, w, w0, a0, bs):
  match c rk:
    case None{} _:
      found.none(z, s, r, e, w, w0, a0, bs, Pf.some(M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0, bs, bt))
    case Some{+n} Tuple{+j, Tuple{+bf, Tuple{+ne, +ra}}}:
      Tuple{Mc.Calls(Tn.big()), Tuple{j, Tuple{Tuple{(Mc.bounds(Tn.big()), ne), bf}, Tuple{{==}, Rk.turned(X.Fixed.g(z), X.Fixed.x(z), s, N.Other(r), e, w0, X.Fixed.x(z), r, e, w, We.Top(Mc.Calls(Tn.big())), a0, We.Left(Mc.Calls(Tn.big()), j), bs, n, ra)}}}}

def works.at(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>, -Of: So.Rel(), +a0: S.All, laws: Sd.Laws(X.Turn.of(z, s, r, e, w), d, Of), sts: M.Starts(d, ls, k, m, Mm.Buffers.settle(bs)), means: N.Means(X.Turn.of(z, s, r, e, w), a0), +sy: Stays(z, w, d, Mm.Buffers.settle(bs)),
  +ra: Gc.And(X.Lanes.fine(w0), M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs))), h: Found(c, z, s, r, e, w, w0, a0, begin(z, Mm.Buffers.settle(bs)))) -> L.Works.after(z, s, r, e, w, d, w0, c, bs, ls, k, m, order):
  match h:
    case Tuple{+most, Tuple{+j, Tuple{+nb, +co}}}:
      works.end(z, s, r, e, w, d, w0, c, bs, ls, k, m, order, most, a0, j, sy, co, go(z, s, r, e, w, d, w0, most, Of, bs, ls, k, m, order, a0, j, laws, sts, means, sy, Tuple{ra, nb}))

def Told(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, a0 => N.Means(X.Turn.of(z, s, r, e, w), a0) & Gc.And(Stays(z, w, d, bs), Found(c, z, s, r, e, w, w0, a0, begin(z, bs)))>

def told.of(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +a0: S.All, +f: M.Fits(d, X.Fixed.two(z), w, bs), +kp: L.Kept(z, bs), +fo: Found(c, z, s, r, e, w, w0, a0, begin(z, bs)), h: N.Means(M.Turn.last(X.Turn.of(z, s, r, e, w), w0), a0) & L.Quiet(X.Run.free(X.Fixed.run(z)), Mp.Runs(M.Disp.n(d), 0n, d, bs))) -> Told(z, s, r, e, w, d, w0, c, bs):
  match h:
    case Tuple{m, +q}:
      (a0, (m, ((f, (kp, q)), fo)))

def told(memory: L.Memory.law(), +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +lg: L.Legal(z, s), +w1: X.Lanes.fine(w0), +f: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), +y: M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs)), +kp: Gc.And(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e)), h: X.Work(True{}, z, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), bs, c)) -> Told(z, s, r, e, w, d, w0, c, Mm.Buffers.settle(bs)):
  match h:
    case Tuple{+a0, Tuple{means, Tuple{Tuple{+bt, +rk}, +hd}}}:
      +cs = {Mm.Buffers.settle(bs) : Mm.Buffers}
      told.of(z, s, r, e, w, d, w0, c, cs, a0, f, K.p2.fst(L.Kept(z, cs), L.Epoch.few(e), kp), found(c, z, s, r, e, w, w0, a0, begin(z, cs), bt, rk), memory(z)(s)(r)(e)(w)(d)(w0)(a0)(cs)(lg)(w1)(means)(Tuple{bt, hd})(f)(y)(kp))

def works.of(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +c: Maybe<&2, Nat>, +bs: Mm.Buffers, +ls: Od.Lanes(), +k: Ln.Code, +m: Nat, +order: List<&2, Nat>, -Of: So.Rel(), laws: Sd.Laws(X.Turn.of(z, s, r, e, w), d, Of), sts: M.Starts(d, ls, k, m, Mm.Buffers.settle(bs)), +ra: Gc.And(X.Lanes.fine(w0), M.Answered(X.Fixed.two(z), Mm.Buffers.settle(bs))), h: Told(z, s, r, e, w, d, w0, c, Mm.Buffers.settle(bs))) ->
  L.Works.after(z, s, r, e, w, d, w0, c, bs, ls, k, m, order):
  match h:
    case Tuple{+a0, Tuple{means, Tuple{+sy, +fo}}}:
      works.at(z, s, r, e, w, d, w0, c, bs, ls, k, m, order, Of, a0, laws, sts, means, sy, ra, fo)

# LAW: Works.law of ./lanes_x2_laws.bend
def works(-Of: So.Rel(), turns: Turns.law(Of), memory: L.Memory.law()) -> L.Works.law():
  +z => +s => +r => +e => +w => +d => +w0 => +c => +bs => +ls => +k => +m => +order => +lg => +w1 => st => +f => +y => sts => +kp =>
    works.of(z, s, r, e, w, d, w0, c, bs, ls, k, m, order, Of, turns(z)(s)(r)(e)(w)(d)(lg), sts, Tuple{w1, y}, told(memory, z, s, r, e, w, d, w0, c, bs, lg, w1, f, y, kp, st))

# X2: a dispatch between two turns, in the whole run
# ==================================================
#
# LAW boots: Boots.law of ./lanes_x2_laws.bend, from the laws of the lanes (Turns.law) and Boots.memory.law below. ./lanes_boots_turn.bend gives the state after the dispatch. When the first call came in it, the rank begins there.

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
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/group.bend as G
import ../../Machine/proofs/together_law.bend as Tl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We
import ./lanes_rank.bend as Rk
import ./lanes_table.bend as T
import ./lanes_main.bend as M
import ./lanes_main_proof.bend as Mp
import ./lanes_open.bend as Op
import ./lanes_loop.bend as Lo
import ./lanes_most_turns.bend as Tn
import ./lanes_most_calls.bend as Mc
import ./lanes_dispatch_down.bend as Dd
import ./lanes_sized_kept.bend as Kt
import ./lanes_boots.bend as Br
import ./lanes_boots_question.bend as Bq
import ./lanes_boots_turn.bend as Tu
import ./lanes_x2.bend as X
import ./lanes_x2_laws.bend as L
import ./lanes_x2_code.bend as Co
import ./lanes_x2_down.bend as Do

# THE LAWS OF THE LANES, for each dispatch of the run
def Turns.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> L.Legal(z, s) -> Tu.Laws(X.Turn.of(z, s, r, e, w), d)

# the first call came, and the dispatch that left u is over
def Came.now(+t: N.Turn, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, e2 => Hp.Ex(S.All, a1 => Hp.Ex(N.Far, i => N.Between.far(Some{i}, M.Turn.next(t, e2), a1, u))))

def Boots.memory.goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +xs: X.Bs(), +bs: Mm.Buffers) -> Type:
  L.Legal(z, s) -> X.Lanes.fine(w0) -> Br.Boots(True{}, k, X.Fixed.driver(z), Br.Says.has{}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs) -> M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)) -> Gc.And(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e)) ->
    Br.Boots(True{}, k, X.Fixed.driver(z), Br.Says.has{}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs) &
      (@+u: Mm.Buffers -> {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{u} : Maybe<&2, Mm.Buffers>} -> Came.now(X.Turn.of(z, s, r, e, w), u) -> L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}))

# LAW: Memory.law of ./lanes_x2_laws.bend for the dispatch in which the first call of a turn comes. With a free driver it does not end for want of memory (status 5)
def Boots.memory.law() -> Type:
  @+z: X.Fixed -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+w: Nat -> @+d: M.Disp -> @+w0: Nat -> @+k: Nat -> @+xs: X.Bs() -> @+bs: Mm.Buffers -> Boots.memory.goes(z, s, r, e, w, d, w0, k, xs, bs)

# What the start says
# -------------------

def epoch(+two: Nat, +e: U32, +v: Mm.Buffers, h: Br.Root.quiet(two, e, v)) -> S.Link.is(v, two, G.At.epoch(), e):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{+l, _}}}, _}}:
      l

# a road of no steps is none, and the word of the epoch has room for one more
def start.at(+p: Nat, +d: Br.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +fw: L.Epoch.few(e), h: Br.Boots(True{}, 1n+p, d, o, N.Turn{g, q, s, r, e, w}, xs, bs)) ->
  K.P2(Lo.Le(1n, 1n+p), M.Few(N.Prog.two(g), Mm.Buffers.settle(bs))) & Br.Boots(True{}, 1n+p, d, o, N.Turn{g, q, s, r, e, w}, xs, bs):
  match h:
    case Tuple{Tuple{+v, Tuple{+z, Tuple{Tuple{+vw, Tuple{+sa, Tuple{+qu, +me}}}, now}}}, Tuple{Tuple{Tuple{+ft, +le}, +ot}, +re}}:
      ((K.le.of_zero(p), (e, (Bq.link(v, Mm.Buffers.settle(bs), N.Prog.two(g), G.At.epoch(), e, ft, vw, epoch(N.Prog.two(g), e, v, qu)), fw))), ((v, (z, ((vw, (sa, (qu, me))), now))), (((ft, le), ot), re)))

def start(k: Nat, +d: Br.Driver, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +fw: L.Epoch.few(e), h: Br.Boots(True{}, k, d, o, N.Turn{g, q, s, r, e, w}, xs, bs)) ->
  K.P2(Lo.Le(1n, k), M.Few(N.Prog.two(g), Mm.Buffers.settle(bs))) & Br.Boots(True{}, k, d, o, N.Turn{g, q, s, r, e, w}, xs, bs):
  match k h:
    case 0n Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}, _}:
      Empty.absurd(K.P2(Lo.Le(1n, 0n), M.Few(N.Prog.two(g), Mm.Buffers.settle(bs))) & Br.Boots(True{}, 0n, d, o, N.Turn{g, q, s, r, e, w}, xs, bs), x)
    case 1n++p h:
      start.at(p, d, g, q, s, r, e, w, o, xs, bs, fw, h)

# The count
# ---------

def rank.more(+t: N.Turn, +turns: Nat, +a: S.All, +r: Nat, +bs: Mm.Buffers, +n: Nat, h: Rk.Rank(t, turns, a, r, bs, n)) -> Rk.Rank(t, turns, a, r, bs, 1n+n):
  match h:
    case Tuple{+most, Tuple{+o, Tuple{+ta, Tuple{+b, Tuple{+l, +le}}}}}:
      (most, (o, (ta, (b, (l, K.le.succ(Rk.Number(t, turns, a, most, o, T.Sum(ta), r, bs), n, le))))))

def count(q: Maybe<&2, Nat>, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +most: Nat, +em: {most == Mc.Calls(Tn.big()) : Nat}, +c: Ss.Call, +j: Nat, +la: Bool, +us: Mm.Buffers, +co: Tu.Comes(X.Turn.of(z, s, r, e, w), c), en: L.Ends(q, z, s)) -> Do.Count(L.Start(q, z), X.Turn.of(z, s, r, e, w), most, N.Alone(c, None{}), N.Far.on{False{}, j, la}, us):
  match q co en:
    case None{} _ _:
      Unit{}
    case Some{+b} Tuple{+n, +at} Tuple{+v, +h}:
      +x = {Rk.begins(X.Fixed.g(z), X.Fixed.x(z), s, r, e, w, We.Top(most), b, v, c, None{}, n, We.Left(most, N.Far.on{False{}, j, la}), us, We.near.on(False{}, most, j, la), h, at) : Rk.Rank(X.Turn.of(z, s, r, e, w), We.Top(most), N.Alone(c, None{}), We.Left(most, N.Far.on{False{}, j, la}), us, Rk.Cap(b, We.Top(most)))}
      (em, rank.more(X.Turn.of(z, s, r, e, w), We.Top(most), N.Alone(c, None{}), We.Left(most, N.Far.on{False{}, j, la}), us, X.Cap(X.Fixed.size(z), b),
        (%em : Rk.Rank(X.Turn.of(z, s, r, e, w), We.Top(most), N.Alone(c, None{}), We.Left(most, N.Far.on{False{}, j, la}), us, Rk.Cap(b, We.Top(_))); x)))

# After it
# --------

def begun.at(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +q: Maybe<&2, Nat>, +most: Nat, +a0: S.All, +j: N.Far, +us: Mm.Buffers, +u: Mm.Buffers, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, +sm: Sw.Small(X.Fixed.two(z)), +kp: L.Kept(z, u), +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}), +co: Do.Count(L.Start(q, z), X.Turn.of(z, s, r, e, w), most, a0, j, us),
  h: Dd.After(X.Turn.of(z, s, r, e, w), most, a0, j, us, u)) -> Do.End(z, s, r, w, L.Start(q, z), u):
  match h:
    case Tuple{+e2, Tuple{+a1, Tuple{+i, Tuple{m, +pa}}}}:
      Do.end.of(z, s, r, e, w, L.Start(q, z), most, a0, j, us, u, e2, i, a1, cl, m, kp, y, Do.fell(L.Start(q, z), z, s, r, e, w, most, a0, j, us, u, e2, i, a1, sm, co, pa), pa)

def begun(+h: Hp.Ex(Nat, t => Tn.Big(t)), +em: {Mc.Calls(h) == Mc.Calls(Tn.big()) : Nat}, +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +u: Mm.Buffers, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, +sm: Sw.Small(X.Fixed.two(z)), +kp: L.Kept(z, u), +y: L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}), g: Tu.Gone(h, X.Turn.of(z, s, r, e, w), u)) -> L.Begun(z, s, r, w, u):
  match g:
    case Tuple{+c, Tuple{+j, Tuple{+la, Tuple{+us, Tuple{af, +co}}}}}:
      +q => +en => begun.at(z, s, r, e, w, q, Mc.Calls(h), N.Alone(c, None{}), N.Far.on{False{}, j, la}, us, u, cl, sm, kp, y, count(q, z, s, r, e, w, Mc.Calls(h), em, c, j, la, us, co, en), af)

def came(+h: Hp.Ex(Nat, t => Tn.Big(t)), +t: N.Turn, +u: Mm.Buffers, g: Tu.Gone(h, t, u)) -> Came.now(t, u) & Tu.Gone(h, t, u):
  match g:
    case Tuple{+c, Tuple{+j, Tuple{+la, Tuple{+us, Tuple{Tuple{+e2, Tuple{+a1, Tuple{+i, Tuple{means, Tuple{Tuple{+bt, +ne}, +rs}}}}}, +co}}}}}:
      ((e2, (a1, (i, bt))), (c, (j, (la, (us, ((e2, (a1, (i, (means, ((bt, ne), rs))))), co))))))

# a premise that only holds when the request is there
def Memo(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +bs: Mm.Buffers, +o: Br.Says) -> Type:
  @+u: Mm.Buffers -> {o == Br.Says.has{} : Br.Says} -> {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{u} : Maybe<&2, Mm.Buffers>} -> Came.now(X.Turn.of(z, s, r, e, w), u) -> L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u})

def Is.has(o: Br.Says) -> Bool:
  match o:
    case Br.Says.has{}:
      True{}
    case _:
      False{}

def not.has(-G: Data, +o: Br.Says, +n: {Is.has(o) == False{} : Bool}, +h: {o == Br.Says.has{} : Br.Says}) -> G:
  K.ft(G, (%n : {True{} == _ : Bool}; %Equal.sym(Br.Says, o, Br.Says.has{}, h) : {True{} == Is.has(_) : Bool}; {==}))

def memo.has(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +bs: Mm.Buffers, -B: Type,
  h: B & (@+u: Mm.Buffers -> {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{u} : Maybe<&2, Mm.Buffers>} -> Came.now(X.Turn.of(z, s, r, e, w), u) -> L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}))) -> B & Memo(z, s, r, e, w, d, bs, Br.Says.has{}):
  match h:
    case Tuple{b, f}:
      (b, +u => _ => +ru => +cm => f(u)(ru)(cm))

def memo.not(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +bs: Mm.Buffers, +o: Br.Says, +n: {Is.has(o) == False{} : Bool}) -> Memo(z, s, r, e, w, d, bs, o):
  +u => +eo => _ => _ => not.has(L.Quiet(X.Run.free(X.Fixed.run(z)), Some{u}), o, n, eo)

def memo(memory: Boots.memory.law(), +z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +lg: L.Legal(z, s), +w1: X.Lanes.fine(w0), +f: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), +kp: Gc.And(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e)), h: Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs)) ->
  Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs) & Memo(z, s, r, e, w, d, bs, o):
  match o h:
    case Br.Says.has{} h:
      memo.has(z, s, r, e, w, d, bs, Br.Boots(True{}, k, X.Fixed.driver(z), Br.Says.has{}, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs), memory(z)(s)(r)(e)(w)(d)(w0)(k)(xs)(bs)(lg)(w1)(h)(f)(kp))
    case Br.Says.wants{} h:
      (h, memo.not(z, s, r, e, w, d, bs, Br.Says.wants{}, {==}))
    case Br.Says.gives{+y} h:
      (h, memo.not(z, s, r, e, w, d, bs, Br.Says.gives{y}, {==}))

# The law
# -------

def coded(+z: X.Fixed, +v: Mm.Buffers, h: L.Kept(z, v)) -> X.Coded(z, v):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +c}}}}, _}:
      c

def came.end(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +o: Br.Says, +bs: Mm.Buffers, +u: Mm.Buffers, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, +ru: {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{u} : Maybe<&2, Mm.Buffers>}, +sm: Sw.Small(X.Fixed.two(z)), +kp: L.Kept(z, u), +eo: {o == Br.Says.has{} : Br.Says}, mem: Memo(z, s, r, e, w, d, bs, o),
  h: Came.now(X.Turn.of(z, s, r, e, w), u) & Tu.Gone(Tn.big(), X.Turn.of(z, s, r, e, w), u)) -> L.Begun(z, s, r, w, u):
  match h:
    case Tuple{+cm, g}:
      begun(Tn.big(), {==}, z, s, r, e, w, u, cl, sm, kp, mem(u)(eo)(ru)(cm), g)

def Now(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +u: Mm.Buffers) -> Type:
  Sigma<Nat, j => Lo.Le(1n+j, k) & Br.Boots(False{}, j, X.Fixed.driver(z), o, X.Turn.of(z, s, r, e, w), xs, u)> | {o == Br.Says.has{} : Br.Says} & L.Begun(z, s, r, w, u)

def now(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +u: Mm.Buffers, +cl: {Mm.Buffers.settle(u) == u : Mm.Buffers}, +ru: {Mp.Runs(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs)) == Some{u} : Maybe<&2, Mm.Buffers>}, +sm: Sw.Small(X.Fixed.two(z)), +kp: L.Kept(z, u), mem: Memo(z, s, r, e, w, d, bs, o),
  h: Tu.Goal.gives(X.Turn.of(z, s, r, e, w), k, X.Fixed.driver(z), o, xs, u)) -> Now(z, s, r, e, w, k, o, xs, u):
  match h:
    case Inl{Tuple{+j, Tuple{+lt, b}}}:
      Inl{(j, (K.lt.le(j, k, lt), b))}
    case Inr{Tuple{+eo, Tuple{g, _}}}:
      Inr{(eo, came.end(z, s, r, e, w, d, o, bs, u, cl, ru, sm, kp, eo, mem, came(Tn.big(), X.Turn.of(z, s, r, e, w), u, g)))}

def after(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>, +lk: Lo.Le(1n, k), +sm: Sw.Small(X.Fixed.two(z)), +kp: L.Kept(z, Mm.Buffers.settle(bs)), mem: Memo(z, s, r, e, w, d, bs, o),
  h: Tu.Kept(X.Turn.of(z, s, r, e, w), d, k, X.Fixed.driver(z), o, xs, bs, ls, c, m, order)) -> L.Boots.after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order):
  match kp h:
    case Tuple{+sz, +ct} Tuple{+u, Tuple{done, Tuple{_, Tuple{+mo, Tuple{Tuple{+cl, +ru}, Tuple{_, x}}}}}}:
      +k2 = {(Kt.sized(z, Mm.Buffers.settle(bs), u, Kt.keeps(M.Disp.n(d), 0n, d, Mm.Buffers.settle(bs), u, ru), sz), Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 1), Me.Read(bs, 0, 1), Some{1}, mo, (%Tl.read(bs, 0, 1) : {_ == Some{1} : Maybe<&2, U32>}; ct))) : L.Kept(z, u)}
      (u, (done, ((lk, k2), now(z, s, r, e, w, d, k, o, xs, bs, u, cl, ru, sm, k2, mem, x))))

def goes.on(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>, laws: Tu.Laws(X.Turn.of(z, s, r, e, w), d), +lg: L.Legal(z, s), +w1: X.Lanes.fine(w0), +f: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), sts: M.Starts(d, ls, c, m, Mm.Buffers.settle(bs)), +kp: L.Kept(z, Mm.Buffers.settle(bs)), +lk: Lo.Le(1n, k), +few: M.Few(X.Fixed.two(z), Mm.Buffers.settle(bs)),
  h: Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs) & Memo(z, s, r, e, w, d, bs, o)) -> L.Boots.after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order):
  match lg w1 h:
    case Tuple{+fi, _} Tuple{+wa, _} Tuple{b, mem}:
      after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order, lk, Op.small.of(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs), f), kp, mem,
        Tu.goes(X.Turn.of(z, s, r, e, w), d, laws)(w0)(k)(X.Fixed.driver(z))(o)(xs)(bs)(ls)(c)(m)(order)(wa)(b)(few)(Co.there(z, Mm.Buffers.settle(bs), fi, coded(z, Mm.Buffers.settle(bs), kp)))(f)(sts))

def goes(+z: X.Fixed, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: M.Disp, +w0: Nat, +k: Nat, +o: Br.Says, +xs: X.Bs(), +bs: Mm.Buffers, +ls: Od.Lanes(), +c: Ln.Code, +m: Nat, +order: List<&2, Nat>, laws: Tu.Laws(X.Turn.of(z, s, r, e, w), d), memory: Boots.memory.law(), +lg: L.Legal(z, s), +w1: X.Lanes.fine(w0), +f: M.Fits(d, X.Fixed.two(z), w, Mm.Buffers.settle(bs)), sts: M.Starts(d, ls, c, m, Mm.Buffers.settle(bs)), +kp: L.Kept(z, Mm.Buffers.settle(bs)), +fw: L.Epoch.few(e),
  h: K.P2(Lo.Le(1n, k), M.Few(X.Fixed.two(z), Mm.Buffers.settle(bs))) & Br.Boots(True{}, k, X.Fixed.driver(z), o, M.Turn.last(X.Turn.of(z, s, r, e, w), w0), xs, bs)) -> L.Boots.after(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order):
  match h:
    case Tuple{Tuple{+lk, +few}, b}:
      goes.on(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order, laws, lg, w1, f, sts, kp, lk, few, memo(memory, z, s, r, e, w, d, w0, k, o, xs, bs, lg, w1, f, (kp, fw), b))

# LAW: Boots.law of ./lanes_x2_laws.bend
def boots(turns: Turns.law(), memory: Boots.memory.law()) -> L.Boots.law():
  +z => +s => +r => +e => +w => +d => +w0 => +k => +o => +xs => +bs => +ls => +c => +m => +order => +lg => +w1 => b => +f => sts => +kp =>
    goes(z, s, r, e, w, d, w0, k, o, xs, bs, ls, c, m, order, turns(z)(s)(r)(e)(w)(d)(lg), memory, lg, w1, f, sts, K.p2.fst(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e), kp), K.p2.snd(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e), kp),
      start(k, X.Fixed.driver(z), X.Fixed.g(z), X.Fixed.x(z), s, N.Other(r), e, w0, o, xs, bs, K.p2.snd(L.Kept(z, Mm.Buffers.settle(bs)), L.Epoch.few(e), kp), b))

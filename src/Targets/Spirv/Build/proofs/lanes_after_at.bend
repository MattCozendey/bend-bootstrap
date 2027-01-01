# The state after the pass in which a lane decides, with its cells named
# ======================================================================
#
# Way.at of ./lanes_stay_ways.bend asks how the cells and the tasks behind the pass belong to those before it. After says the state for that: as L.After.open of ./lanes_lane.bend, and beside it some cells v, with Moved and Tasked. wc: the cells before the pass, and u0: its buffers.
# LEMMAS works, stopped, backs, resumes: the pass lands in one of four ways, and then Decided holds.
# LEMMAS gives, leaves: the tasks when the lane gives offers away, and when it gives its own task away too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_boots.bend as Bo
import ./lanes_decide_rests.bend as Dr
import ./lanes_give.bend as Gv
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_grows.bend as Gs9
import ./lanes_stay_kind.bend as Ki
import ./lanes_stay_ways.bend as Wy
import ./lanes_turned.bend as T
import ./lanes_went.bend as We

def Ts() -> Data:
  List<&2, S.Task>

# The state
# ---------

def Is(+moved: Bool, +h: L.Here, +b: S.All, +i: N.Far, +w: Mm.Buffers) -> Data:
  Gc.And(I.Opened(h, i, b, w), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), w), Gc.And(Bo.Sizes(L.Here.bs(h), w), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(moved, L.Here.l(h), i)), I.Went(moved, h, b, i, w)))))

def Cells(+h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +b: S.All, +i: N.Far, +w: Mm.Buffers) -> Data:
  Hp.Ex(Wy.Cells(), v => Gc.And(Gc.And(Ki.With(v, h, i, b, w), Wy.Moved(wc, v, h, u0)), Wy.Tasked(wc, L.Here.l(h), N.All.tasks(L.Here.a(h)), N.All.tasks(b))))

def After(+moved: Bool, +h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +w: Mm.Buffers) -> Type:
  Sigma<&2, &1, S.All, b => Sigma<&2, &1, N.Far, i => N.Means(L.Here.t(h), b) & Gc.And(Is(moved, h, b, i, w), Cells(h, wc, u0, b, i, w))>>

# as L.Saved
def Saved(+moved: Bool, +h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +y: Me.St) -> Type:
  Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)) & Sigma<&2, &1, Me.St, z => {L.Does(L.Save.code(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>} & After(moved, h, wc, u0, C.St.bs(z))>

def Left(+h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +y: Me.St) -> Type:
  Sigma<&2, &1, Me.St, z => {L.Does(L.Left.code(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>} & After(False{}, h, wc, u0, C.St.bs(z))>

# The landings
# ------------

def lands(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, me: N.Means(L.Here.t(h), b), +p: L.Pass(L.Here.n(h), x, y), c: Cells(h, wc, C.St.bs(u), b, i, C.St.bs(z)), +e: Wy.Lands(h, y, z, b, i)) -> Wy.Decided(h, x, u, wc):
  match c:
    case Tuple{+v, Tuple{+k, +t}}:
      (y, (z, (b, (i, (me, (p, (v, (k, (t, e)))))))))

def new(+moved: Bool, +h: L.Here, +y: Me.St, +z: Me.St, +b: S.All, +i: N.Far, +kn: Gc.And(L.Known(h, y), L.Stays(L.Lo.code(L.Here.l(h)), L.Here.n(h), y)), +sv: {L.Does(L.Save.code(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>}, +io: Is(moved, h, b, i, C.St.bs(z))) -> I.New(moved, h, y, z, b, i):
  (kn, (sv, io))

def works(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), +k: I.Works(h, y), s: Saved(False{}, h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match s:
    case Tuple{+kn, Tuple{+z, Tuple{+sv, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+io, +c}}}}}}}:
      lands(h, x, u, wc, y, z, b, i, me, p, c, Inl{(k, new(False{}, h, y, z, b, i, kn, sv, io))})

def stopped(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), +k: L.Stopped(L.Here.n(h), y), s: Saved(True{}, h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match s:
    case Tuple{+kn, Tuple{+z, Tuple{+sv, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+io, +c}}}}}}}:
      lands(h, x, u, wc, y, z, b, i, me, p, c, Inr{Inl{(k, new(True{}, h, y, z, b, i, kn, sv, io))}})

def backs(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), +k: Wy.Backs(h, y), s: Saved(False{}, h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match s:
    case Tuple{+kn, Tuple{+z, Tuple{+sv, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+io, +c}}}}}}}:
      lands(h, x, u, wc, y, z, b, i, me, p, c, Inr{Inr{Inl{(k, new(False{}, h, y, z, b, i, kn, sv, io))}}})

def resumes(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), +k: Wy.Resumes(h, y), s: Left(h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match s:
    case Tuple{+z, Tuple{+sv, Tuple{+b, Tuple{+i, Tuple{me, Tuple{+io, +c}}}}}}:
      lands(h, x, u, wc, y, z, b, i, me, p, c, Inr{Inr{Inr{(k, (sv, io))}}})

# The tasks
# ---------

def wider(us: Ts(), +l: Nat, +t: S.Task, +ts: Ts(), h: Wy.Handed(us, l, ts)) -> Wy.Handed(us, l, Con{t, ts}):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Inl{a}, r}:
      (Inl{Inr{a}}, wider(rest, l, t, ts, r))
    case Con{+x, +rest} Tuple{Inr{a}, r}:
      (Inr{Inr{a}}, wider(rest, l, t, ts, r))

# one task
def One(+l: Nat, +t: S.Task, +x: S.Task) -> Data:
  Gc.Alt({t == x : S.Task}, Gc.Alt(Gc.And(Wy.Mine(Tl.Task.hand(t), l), Gc.And(Wy.Mine(Tl.Task.hand(x), l), Wy.Again(t, x))), Wy.Gave(t, l, x)))

def put(+l: Nat, +t: S.Task, +x: S.Task, +ts: Ts(), +us: Ts(), o: One(l, t, x), h: Wy.Handed(us, l, ts)) -> Wy.Handed(Con{x, us}, l, Con{t, ts}):
  match o:
    case Inl{e}:
      (Inl{Inl{e}}, wider(us, l, t, ts, h))
    case Inr{a}:
      (Inr{Inl{a}}, wider(us, l, t, ts, h))

def give.if(b: Bool, +l: Nat, +n: Nat, +own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: List<&2, S.Entry>, +e: {Nat.is_eq(k, l) == b : Bool}) -> One(l, S.Task{own, S.Hand.runs{k}, p, es}, S.Task{own, S.Hand.runs{k}, p, Gv.Give.if(b, n, es)}):
  match b e:
    case False{} _:
      Inl{{==}}
    case True{} +e:
      +q = {K.eq.nat(k, l, e) : {k == l : Nat}}
      Inr{Inl{(q, (q, ({==}, Inl{Gv.if.ids(True{}, n, es)})))}}

def give.one(+l: Nat, +n: Nat, t: S.Task) -> One(l, t, Gv.Task.give(l, n, t)):
  match t:
    case S.Task{+own, S.Hand.runs{+k}, +p, +es}:
      give.if(Nat.is_eq(k, l), l, n, own, k, p, es, {==})
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es}:
      Inl{{==}}
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      Inl{{==}}
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      Inl{{==}}

def leave.if(b: Bool, +l: Nat, +own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: List<&2, S.Entry>, +e: {Nat.is_eq(l, k) == b : Bool}) -> One(l, S.Task{own, S.Hand.leaves{k}, p, es}, S.Task{own, T.Hand.if(b, k), p, es}):
  match b e:
    case False{} _:
      Inl{{==}}
    case True{} +e:
      Inr{Inr{(Equal.cong(Nat, S.Hand, z => S.Hand.leaves{z}, k, l, Equal.sym(Nat, l, k, K.eq.nat(l, k, e))), {==})}}

def leave.one(+l: Nat, +n: Nat, t: S.Task) -> One(l, t, T.Task(l, Gv.Task.give(l, n, t))):
  match t:
    case S.Task{+own, S.Hand.runs{+k}, +p, +es}:
      give.if(Nat.is_eq(k, l), l, n, own, k, p, es, {==})
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es}:
      leave.if(Nat.is_eq(l, k), l, own, k, p, es, {==})
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      Inl{{==}}
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      Inl{{==}}

def give.all(ts: Ts(), +l: Nat, +n: Nat) -> Wy.Handed(Gv.Tasks.give(l, n, ts), l, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      put(l, t, Gv.Task.give(l, n, t), rest, Gv.Tasks.give(l, n, rest), give.one(l, n, t), give.all(rest, l, n))

def leave.all(ts: Ts(), +l: Nat, +n: Nat) -> Wy.Handed(T.Tasks(l, Gv.Tasks.give(l, n, ts)), l, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      put(l, t, T.Task(l, Gv.Task.give(l, n, t)), rest, T.Tasks(l, Gv.Tasks.give(l, n, rest)), leave.one(l, n, t), leave.all(rest, l, n))

# LEMMA
def gives(a: S.All, +cs: S.Cells, +l: Nat, +n: Nat) -> Wy.Tasked(Some{cs}, l, N.All.tasks(a), N.All.tasks(Gv.All.give(l, n, a))):
  match a:
    case S.All{+ts, _, _}:
      give.all(ts, l, n)

# LEMMA
def leaves(a: S.All, +cs: S.Cells, +l: Nat, +n: Nat) -> Wy.Tasked(Some{cs}, l, N.All.tasks(a), N.All.tasks(T.All(l, Gv.All.give(l, n, a)))):
  match a:
    case S.All{+ts, _, _}:
      leave.all(ts, l, n)

# The cells
# ---------

# LEMMA. Nothing is taken and nothing is shown. rs: the records that it wrote
def moved(+h: L.Here, +u0: Mm.Buffers, +cs: S.Cells, +ds: S.Cells, +rs: Re.Recs(), +st: Re.Cells.step(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), rs, Nil{}, cs, ds), +sh: {Se.Cells.shown(ds) == Se.Cells.shown(cs) : List<&2, Gc.Spot>}, +gr: Ki.Grows(h, cs, ds)) -> Wy.Moved(Some{cs}, Some{ds}, h, u0):
  (Inl{(rs, (Nil{}, (st, (Inl{{==}}, gr))))}, sh)

# LEMMA. The same cells
def same(+h: L.Here, +u0: Mm.Buffers, +cs: S.Cells, e: Dr.Cells(Ki.Prog(h), cs, u0)) -> Wy.Moved(Some{cs}, Some{cs}, h, u0):
  match e:
    case Tuple{+f, Tuple{_, Tuple{+o, +w}}}:
      moved(h, u0, cs, cs, Nil{}, Dr.cells(N.Prog.layout(Ki.Prog(h)), L.Here.l(h), cs, f, o, w), {==}, Gs9.grows.same(h, cs))

# The landings, when what the lane has comes with the state
# ---------------------------------------------------------

def Worked(+h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +y: Me.St) -> Type:
  I.Works(h, y) & Saved(False{}, h, wc, u0, y)

def Homed(+h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +y: Me.St) -> Type:
  Wy.Backs(h, y) & Saved(False{}, h, wc, u0, y)

def Resumed(+h: L.Here, +wc: Wy.Cells(), +u0: Mm.Buffers, +y: Me.St) -> Type:
  Wy.Resumes(h, y) & Left(h, wc, u0, y)

def worked(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), w: Worked(h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match w:
    case Tuple{+k, s}:
      works(h, x, u, wc, y, p, k, s)

def homed(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), w: Homed(h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match w:
    case Tuple{+k, s}:
      backs(h, x, u, wc, y, p, k, s)

def resumed(+h: L.Here, +x: Me.St, +u: Me.St, +wc: Wy.Cells(), +y: Me.St, +p: L.Pass(L.Here.n(h), x, y), w: Resumed(h, wc, C.St.bs(u), y)) -> Wy.Decided(h, x, u, wc):
  match w:
    case Tuple{+k, s}:
      resumes(h, x, u, wc, y, p, k, s)

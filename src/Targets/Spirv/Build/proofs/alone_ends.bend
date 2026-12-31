# The last call of a turn, for a lane that runs alone
# ===================================================
#
# As done_spec.bend of ../../../../Compiler/Select/proofs. FACT ends: Rt.done ends the turn as Flow does. After a request the lane waits for the next turn (Waits). Where memory is counted, there is always room for the bytes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/lane_real.bend as Lr
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_linked.bend as Sk
import ../../../../Compiler/Select/proofs/sim_begin.bend as Sb
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ../../../../Compiler/Select/proofs/own/own_done_ends.bend as DeN
import ../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../Compiler/Select/proofs/own/last_runs.bend as Las
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ./lane_far.bend as Fa
import ./lanes_block.bend as Bl
import ./alone_here.bend as He
import ./alone_tight.bend as Ti
import ./alone_enter.bend as Ea
import ./alone_law.bend as Al
import ./alone_spec.bend as As
import ./alone_last.bend as La
import ./alone_room.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ./lane_funs.bend as Lf


def Words() -> Data:
  List<&2, Nt.Wd>

# Between two turns
# -----------------

# the lane from the memory m and the engine g on, with the watched frames at w
def Lane(+q: R.Places, +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +st: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q))) -> Ls.Lane():
  La.Lane(q, Nil{}, w, m, g, low, st, Unit{})

# the heap h waits for the next turn, whose function has the tree t. m and g: some memory and engine that the lane had, where no frame was watched
def Waits(z: As.Lone, +h: Ss.Here, +t: Gc.Tree) -> Data:
  match z:
    case As.Lone{Ss.Fix{+y, +lq, +max, +st, +ps}, +q, +us, +w}:
      Hp.Ex(Words(), m => Hp.Ex(Hp.Eng, g => Hp.Ex(Gc.Le(Nu.n24(), w), low => Hp.Ex(Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), at =>
        Gc.And(Gc.And(Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), Lq.Marks(m, w, 0n, 0n)), Gc.And(Ls.Here.live(Lane(q, w, m, g, low, at), Ss.Fix{y, lq, max, st, ps}, h), DsN.Here.next(Ls.deep(Lane(q, w, m, g, low, at)), h, t)))))))

# as Ds.Ended
def Ended(+z: As.Lone, t: Fs.Turn, +r: Nt.Res) -> Data:
  match t:
    case Fs.Turn.halt{+out}:
      Hp.Ex(Nt.State, s => Gc.And({r == Nt.Res.ret{Nt.Status.ok(), s} : Nt.Res}, {Nt.State.read(s) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}))
    case Fs.Turn.ask{+req, +k}:
      Hp.Ex(Ss.Here, h => Gc.And({r == Nt.Res.ret{Nt.Status.more(), As.state(z, h)} : Nt.Res}, Gc.And({Nt.State.read(As.state(z, h)) == Some{req} : Maybe<&2, List<&2, Word(8n)>>},
        Gc.And(Waits(z, h, Re.Tree.of(k)), Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{}))))))
    case Fs.Turn.none{}:
      Hp.Ex(Nt.State, s => {r == Nt.Res.ret{Nt.Status.none(), s} : Nt.Res})
    case _:
      Empty

def Lone.w(z: As.Lone) -> Nat:
  match z:
    case As.Lone{_, _, _, +w}:
      w

# what does not change, and the words below the watched frames
def Fine(+z: As.Lone) -> Data:
  Gc.And(As.fine(z), Gc.Le(Nu.n24(), Lone.w(z)))

# The end of a turn
# -----------------

def wide.eq(+q: R.Places, +us: Words(), +w: Nat, +l: Ls.Lane(), h: Ss.Here) -> {R.State.wide(SsQ.Here.state(Ls.own(l), h), us) == Bl.Lane.state(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h) : Nt.State}:
  match h:
    case Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, +g, _, _}:
      {==}

def read.wide(s: Nt.State, +us: Words()) -> {Nt.State.read(R.State.wide(s, us)) == Nt.State.read(s) : Maybe<&2, List<&2, Word(8n)>>}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def live.bare(+l: Ls.Lane(), +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, h: Ss.Here, live: Ls.Here.live(l, Las.Bare(lq, y, max), h)) -> Ls.Here.live(l, Ss.Fix{y, lq, max, st, ps}, h):
  match h live:
    case Ss.Here{+m, +r, +g, +new, +old} v:
      v

def asks.of(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), +mk: Lq.Marks(m, w, 0n, 0n),
  +req: List<&2, Word(8n)>, +k: Fl.Val, +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, +h: Ss.Here, +a: {r == Nt.Res.ret{Nt.Status.more(), SsQ.Here.state(Ls.own(Lane(q, w, m, g, low, at)), h)} : Nt.Res}, b: {Nt.State.read(SsQ.Here.state(Ls.own(Lane(q, w, m, g, low, at)), h)) == Some{req} : Maybe<&2, List<&2, Word(8n)>>},
  live: Ls.Here.live(Lane(q, w, m, g, low, at), Ss.Fix{y, lq, max, st, ps}, h), nx: DsN.Here.next(Ls.deep(Lane(q, w, m, g, low, at)), h, Re.Tree.of(k)), good: Ss.T(Fl.Val.is_term(k) && Re.Val.is_good(k, Re.Place.value{}))) -> Ended(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, Fs.Turn.ask{req, k}, r0):
  +l = Lane(q, w, m, g, low, at)
  +s = SsQ.Here.state(Ls.own(l), h)
  +t = Bl.Lane.state(Bl.Where{q, us, Nil{}, w, 0n, None{}}, h)
  +we = {wide.eq(q, us, w, l, h) : {R.State.wide(s, us) == t : Nt.State}}
  (h, (Equal.trans(Nt.Res, r0, R.Res.wide(r, us), Nt.Res.ret{Nt.Status.more(), t}, e, (%Equal.sym(Nt.Res, r, Nt.Res.ret{Nt.Status.more(), s}, a) : {R.Res.wide(_, us) == Nt.Res.ret{Nt.Status.more(), t} : Nt.Res}; Equal.cong(Nt.State, Nt.Res, x => Nt.Res.ret{Nt.Status.more(), x}, R.State.wide(s, us), t, we))),
    ((%we : {Nt.State.read(_) == Some{req} : Maybe<&2, List<&2, Word(8n)>>}; Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(R.State.wide(s, us)), Nt.State.read(s), Some{req}, read.wide(s, us), b)),
      ((m, (g, (low, (at, ((place, mk), (live, nx)))))), good))))

def ret.wide(+w: Nt.Wd, +s: Nt.State, +us: Words(), +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, a: {r == Nt.Res.ret{w, s} : Nt.Res}) -> {r0 == Nt.Res.ret{w, R.State.wide(s, us)} : Nt.Res}:
  Equal.trans(Nt.Res, r0, R.Res.wide(r, us), Nt.Res.ret{w, R.State.wide(s, us)}, e, Equal.cong(Nt.Res, Nt.Res, x => R.Res.wide(x, us), r, Nt.Res.ret{w, s}, a))

def turn.of(t: Fs.Turn, +y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), +mk: Lq.Marks(m, w, 0n, 0n),
  +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, h: DsN.Ended(Lane(q, w, m, g, low, at), Las.Bare(lq, y, max), t, r)) -> Ended(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, t, r0):
  match t h:
    case Fs.Turn.halt{+out} Tuple{+s, Tuple{+a, b}}:
      (R.State.wide(s, us), (ret.wide(Nt.Status.ok(), s, us, r0, r, e, a), Equal.trans(Maybe<&2, List<&2, Word(8n)>>, Nt.State.read(R.State.wide(s, us)), Nt.State.read(s), Some{out}, read.wide(s, us), b)))
    case Fs.Turn.ask{+req, +k} Tuple{+h1, Tuple{+a, Tuple{b, Tuple{live, Tuple{nx, good}}}}}:
      asks.of(y, lq, max, st, ps, q, us, w, m, g, low, at, place, mk, req, k, r0, r, e, h1, a, b, live.bare(Lane(q, w, m, g, low, at), y, lq, max, st, ps, h1, live), nx, good)
    case Fs.Turn.none{} Tuple{+s, +a}:
      (R.State.wide(s, us), ret.wide(Nt.Status.none(), s, us, r0, r, e, a))
    case Fs.Turn.wrong{} h0:
      Empty.absurd(Ended(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, Fs.Turn.wrong{}, r0), h0)
    case Fs.Turn.more{} h0:
      Empty.absurd(Ended(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, Fs.Turn.more{}, r0), h0)

def Goal(+z: As.Lone, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Ds.Done.steps(As.max(z), v), n, r), Gc.Alt(Ds.Ends.full(As.fixed(z), r), Ended(z, Fs.Val.turn(v), r)))

def goal.of(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), +mk: Lq.Marks(m, w, 0n, 0n),
  +v: Fl.Val, +n: Nat, +r0: Nt.Res, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, h: DeN.Goal(Lane(q, w, m, g, low, at), Las.Bare(lq, y, max), v, n, r)) -> Goal(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, v, n, r0):
  match h:
    case Inl{Tuple{+a, lt}}:
      Inl{(Equal.trans(Nt.Res, r0, R.Res.wide(r, us), Nt.Res.more{}, e, Equal.cong(Nt.Res, Nt.Res, x => R.Res.wide(x, us), r, Nt.Res.more{}, a)), lt)}
    case Inr{Inl{Tuple{Tuple{+s, +a}, no}}}:
      Inr{Inl{((R.State.wide(s, us), ret.wide(Nt.Status.memory(), s, us, r0, r, e, a)), no)}}
    case Inr{Inr{t}}:
      Inr{Inr{turn.of(Fs.Val.turn(v), y, lq, max, st, ps, q, us, w, m, g, low, at, place, mk, r0, r, e, t)}}

def goal.pa(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), +mk: Lq.Marks(m, w, 0n, 0n), +v: Fl.Val, +n: Nat, +r0: Nt.Res,
  +at: Gc.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), pa: Unit, +r: Nt.Res, +e: {r0 == R.Res.wide(r, us) : Nt.Res}, h: DeN.Goal(La.Lane(q, Nil{}, w, m, g, low, at, pa), Las.Bare(lq, y, max), v, n, r)) -> Goal(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, v, n, r0):
  match pa h:
    case Unit{} goal:
      goal.of(y, lq, max, st, ps, q, us, w, m, g, low, at, place, mk, v, n, r0, r, e, goal)

def goal.last(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +m: Words(), +g: Hp.Eng, +low: Gc.Le(Nu.n24(), w), +place: Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), +mk: Lq.Marks(m, w, 0n, 0n), +v: Fl.Val, +n: Nat, +r0: Nt.Res,
  h: La.Ended(lq, y, max, q, us, Nil{}, w, m, g, v, n, low, r0)) -> Goal(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, v, n, r0):
  (+at, (pa, (+r, (+e, goal)))) = h
  goal.pa(y, lq, max, st, ps, q, us, w, m, g, low, place, mk, v, n, r0, at, pa, r, e, goal)

def goal.eq(-z: As.Lone, -v: Fl.Val, -n: Nat, -r: Nt.Res, -r2: Nt.Res, e: {r == r2 : Nt.Res}, g: Goal(z, v, n, r2)) -> Goal(z, v, n, r):
  %Equal.sym(Nt.Res, r, r2, e) : Goal(z, v, n, _)
  g

def linked(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>) -> Gc.Funs.in(W.Funs(y), Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})):
  %Equal.sym(List<&2, Nt.Fun>, W.Funs(y), Rl.Runtime.funs(y), Lr.runtime(y)) : Gc.Funs.in(_, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps}))
  Sk.whole(Rl.Runtime.funs(y), st, ps, {==})

def words.of(lq: Gc.Lim, +v: Fl.Val, +room: Nat, as: Ea.Counted(lq, 0n, Ss.Call.trees(Ss.Call.done{v}), Gc.Tree.nil{}, room)) -> Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))):
  match lq as:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, _} Tuple{Tuple{le, _}, _}:
      +rest = Gc.Tree.words(Gc.Tree.con{Re.Frames.tree(Nil{}), Gc.Tree.nil{}})
      K.le.trans(Gc.Tree.words(Re.Tree.of(v)), Nat.add(Gc.Tree.words(Re.Tree.of(v)), rest), l, K.le.add(Gc.Tree.words(Re.Tree.of(v)), rest), le)

def need(+lq: Gc.Lim, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: R.Places, +r: Gc.Regs, +g: Hp.Eng, +m: Words(), +max: Nat, +em: {Hp.Eng.max(g) == max : Nat}, +v: Fl.Val, few: Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))), li: He.Limits(lq, y, m, r, g), +ro: Gc.Regs.room(r, 0n), +end: {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +eng: En.Engine(g)) -> Ls.Need.of(y, lq, max, Ls.Free.of(q, r, y), Gc.Tree.words(Re.Tree.of(v))):
  (gr, bo) = li
  %em : Ls.Need.of(y, lq, _, Ls.Free.of(q, r, y), Gc.Tree.words(Re.Tree.of(v)))
  Lo.need(lq, y, fine, q, r, Hp.Eng.max(g), Hp.Eng.oks(g), Gc.Tree.words(Re.Tree.of(v)), few, gr, bo, ro, (%Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end) : Gc.Le(_, Nat.mul(Hp.Eng.max(g), Nt.Page.words())); Fa.mul.le(Hp.Eng.pages(g), Hp.Eng.max(g), Nt.Page.words(), He.engine.le(g, eng))))

def seen.marks(+w: Nat, +m: Words(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, ys: Gc.Tree, +ds: List<&2, A.Blk>, rep: A.Rep(ds, Gc.Tree.nil{}, ys), h: He.Seen(Nil{}, w, 0n, m, new, old, ys)) -> Lq.Marks(m, w, 0n, 0n):
  match ys rep h:
    case Gc.Tree.nil{} _ Tuple{_, Tuple{mk, _}}:
      mk
    case Gc.Tree.con{_, _} no _:
      Empty.absurd(Lq.Marks(m, w, 0n, 0n), no)
    case Gc.Tree.leaf{_} no _:
      Empty.absurd(Lq.Marks(m, w, 0n, 0n), no)
    case Gc.Tree.cell{_, _, _} no _:
      Empty.absurd(Lq.Marks(m, w, 0n, 0n), no)

def marks(+w: Nat, +m: Words(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, h: Ah.Stand(z => He.Seen(Nil{}, w, 0n, m, new, old, z), m, Gc.Tree.nil{})) -> Lq.Marks(m, w, 0n, 0n):
  match h:
    case Inl{Tuple{_, Tuple{mk, _}}}:
      mk
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{rep, s}}}}}:
      seen.marks(w, m, new, old, ys, ds, rep, s)

def parts.place(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: List<&2, Gc.Spot>, +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) -> Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)):
  (place, _) = side
  place

def parts(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: List<&2, Gc.Spot>, +w: Nat, +x: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, None{}, m, r, g, new, old, zs)) -> Gc.And(Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, En.Engine(g)), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Gc.Regs.room(r, 0n), He.Limits(lq, y, m, r, g)))):
  (_, (_, (_, ((end, (eng, _)), (_, (em, (_, (ro, li)))))))) = side
  ((end, eng), (em, (ro, li)))

def side.need(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +low: Gc.Le(Nu.n24(), w), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +side: He.Side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}), +ws: Words(), +al: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, Nil{}, ws), +few: Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))), +n: Nat, parts: Gc.And(Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, En.Engine(g)), Gc.And({Hp.Eng.max(g) == max : Nat}, Gc.And(Gc.Regs.room(r, 0n), He.Limits(lq, y, m, r, g))))) -> Ls.Need.of(y, lq, max, Ls.Free.of(q, r, y), Gc.Tree.words(Re.Tree.of(v))):
  ((+end, +eng), (+em, (+ro, +li))) = parts
  need(lq, y, fine, q, r, g, m, max, em, v, few, li, ro, end, eng)

def side.marks(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +low: Gc.Le(Nu.n24(), w), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +side: He.Side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}), +ws: Words(), +al: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, Nil{}, ws), +few: Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))), +n: Nat) -> Gc.And(Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), Lq.Marks(m, w, 0n, 0n)):
  (parts.place(lq, y, max, q, us, Nil{}, w, 0n, m, r, g, new, old, Gc.Tree.nil{}, side), marks(w, m, new, old, Ti.side.seen(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}, side)))

def side.last(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +low: Gc.Le(Nu.n24(), w), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +side: He.Side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}), +ws: Words(), +al: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, Nil{}, ws), +few: Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))), +n: Nat) -> La.Ended(lq, y, max, q, us, Nil{}, w, m, g, v, n, low, Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, Lm.St(m, r, g, us), Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps}))):
  La.ends(lq, y, fine, wide, max, q, us, Nil{}, w, 0n, m, r, g, new, old, Gc.Tree.nil{}, low, side, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps}), linked(y, st, ps), n, v, good, side.need(y, lq, max, st, ps, q, us, w, fine, wide, low, v, good, m, r, g, new, old, side, ws, al, few, n, parts(lq, y, max, q, us, Nil{}, w, 0n, m, r, g, new, old, Gc.Tree.nil{}, side)), ws, al)

def side.end(+y: Rt.Layout, +lq: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, +fine: Gc.Layout.fine(y), +wide: Rv.Wide(y), +low: Gc.Le(Nu.n24(), w), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +side: He.Side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}), +ws: Words(), +al: Bl.Sees.each(Re.Pair.trees(Re.Tree.of(v), Re.Frames.tree(Nil{})), m, new, old, Nil{}, ws), +few: Lm.Within(lq, Gc.Tree.words(Re.Tree.of(v))), +n: Nat) ->
  Goal(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, v, n, Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, Lm.St(m, r, g, us), Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps}))):
  +pm = {side.marks(y, lq, max, st, ps, q, us, w, fine, wide, low, v, good, m, r, g, new, old, side, ws, al, few, n) : Gc.And(Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), Lq.Marks(m, w, 0n, 0n))}
  goal.last(y, lq, max, st, ps, q, us, w, m, g, low, L.fst(Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), Lq.Marks(m, w, 0n, 0n), pm), L.snd(Lc.Place(y, q, lq, Nil{}, us, w, Lg.Most(g)), Lq.Marks(m, w, 0n, 0n), pm), v, n, Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, Lm.St(m, r, g, us), Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})), side.last(y, lq, max, st, ps, q, us, w, fine, wide, low, v, good, m, r, g, new, old, side, ws, al, few, n))

def run.eq(+y: Rt.Layout, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{0n}} : Maybe<&2, Nt.Fn>}, +n: Nat, ws: Words(), +m: Words(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +z1: Gc.Tree, +z2: Gc.Tree, +s: Nt.State, al: Bl.Sees.each(Re.Pair.trees(z1, z2), m, new, old, Nil{}, ws)) ->
  {Ss.Go.run(n, o, ws, s, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})) == Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, s, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})) : Nt.Res}:
  match ws al:
    case Nil{} e:
      match e:
    case Con{_, Nil{}} Tuple{_, e}:
      match e:
    case Con{_, Con{_, Con{_, _}}} Tuple{_, Tuple{_, e}}:
      match e:
    case Con{+u, Con{+v0, Nil{}}} _:
      +fs = Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})
      Sb.go.run.of(o, n, Nt.Fn.rt{Sl.Rt.done()}, names, 2n, Rl.Ins.at(D.Fun.body(Rt.Fun.done(y)), y), [u, v0], s, fs, Fu.find(W.Funs(y), Sl.Rt.done(), Rl.Fun.of(Rt.Fun.done(y), y), fs, linked(y, st, ps), {==}), {==})

def fine.ends(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +q: R.Places, +us: Words(), +w: Nat, fi: As.fine(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w})) -> Gc.And(Gc.Layout.fine(y), Rv.Wide(y)):
  (f, ((wi, _), _)) = fi
  (Al.fine.layout(lq, y, max, st, ps, f), wi)

# FACT ends
def ends(z: As.Lone, fi: Fine(z), +v: Fl.Val, +good: Ss.T(Ss.Call.is_good(Ss.Call.done{v})), h: Ss.Here, ti: As.tight(z, h), +ws: Words(), +al: As.all(z, h, Ss.Call.trees(Ss.Call.done{v}), ws), as: As.asks(z, Ss.Call.done{v}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(Ss.Call.done{v})} : Maybe<&2, Nt.Fn>}, +n: Nat) -> Goal(z, v, n, Ss.Go.run(n, o, ws, As.state(z, h), As.fs(z))):
  match z fi h ti al as:
    case As.Lone{Ss.Fix{+y, +lq, +max, +st, +ps}, +q, +us, +w} Tuple{+f1, +low} Ss.Here{+m, +r, +g, +new, +old} +t +a +c:
      +fw = {fine.ends(lq, y, max, st, ps, q, us, w, f1) : Gc.And(Gc.Layout.fine(y), Rv.Wide(y))}
      +s = Lm.St(m, r, g, us)
      goal.eq(As.Lone{Ss.Fix{y, lq, max, st, ps}, q, us, w}, v, n, Ss.Go.run(n, o, ws, s, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})), Gc.Fn.run(n, Nt.Fn.rt{0n}, ws, s, Bl.Lane.fs(Ss.Fix{y, Gc.Lim.none{}, 0n, st, ps})),
        run.eq(y, st, ps, o, names, n, ws, m, new, old, Re.Tree.of(v), Re.Frames.tree(Nil{}), s, a),
        side.end(y, lq, max, st, ps, q, us, w, L.fst(Gc.Layout.fine(y), Rv.Wide(y), fw), L.snd(Gc.Layout.fine(y), Rv.Wide(y), fw), low, v, good, m, r, g, new, old,
          Ti.side(lq, y, max, q, us, Nil{}, w, 0n, None{}, m, r, g, new, old, Gc.Tree.nil{}, st, ps, t, Unit{}, {==}), ws, a, words.of(lq, v, Ss.Call.room(Lf.Blocks(st, ps), Ss.Call.done{v}), c), n))

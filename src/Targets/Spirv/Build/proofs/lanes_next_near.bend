# No block of a lane is wrong when the program is right
# =====================================================
#
# LEMMA none: Mt.Near(x, a), the first case of Next.law, Meets.law and He.At, is refuted by N.Means at the call of a, V.Right of ./lanes_live.bend, and Low: the last entry of the task, and so the own offer, is below the call. So the lane is not at the
# enter of its offer (there a wrong step can be right: a hole that is evaluated at the end of a quiet block)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_below.bend as Kf
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ./wrong_near.bend as Wn
import ./lanes_state.bend as T
import ./lanes_now.bend as N
import ./lanes_all.bend as S
import ./lanes_block.bend as Bl
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_gets.bend as I
import ./lanes_blank.bend as Bk
import ./lanes_offer_real.bend as Of
import ./lanes_live.bend as V
import ./lanes_wrong_above.bend as Wa
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_proof.bend as Jo
import ./lanes_next_way.bend as Nw
import ./lanes_next_on.bend as No
import ./lanes_next_means.bend as Me2
import ./lanes_meets.bend as Mt
import ./lanes_there_hop.bend as Tp

# The own offer is below the call, or the call gives no value, or it is wrong at once
def Off(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +d: Ss.Call) -> Data:
  Gc.Alt(Gc.Le(T.Own.depth(own), E.Len(Bl.Call.below(d))), Gc.Alt({Mt.Takes(d) == False{} : Bool}, {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}))

# the enter of the offer
# ----------------------

def enter.takes(o: T.Offer, +fs: P.Fs()) -> {Mt.Takes(T.Offer.enter(o, fs)) == True{} : Bool}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def enter.below(o: T.Offer, +fs: P.Fs()) -> {Bl.Call.below(T.Offer.enter(o, fs)) == fs : P.Fs()}:
  match o:
    case T.Offer{Fl.Frame{_, _}, _}:
      {==}

def find.not(k: Nat, t: Fl.Step, +bs: T.Blocks(), +hs: Nc.Holes(), +b: Nc.Beside, e: {t == Fl.Step.wrong{} : Fl.Step}, h: {Nc.Beside.find(k, bs, t, hs) == Some{b} : Maybe<&2, Nc.Beside>}) -> Empty:
  match k t:
    case +k0 Fl.Step.next{+u}:
      Wa.No(Empty, Fl.Step.next{u}, {==}, e)
    case 0n Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Empty, b, h)
    case 1n+_ Fl.Step.wrong{}:
      K.none.some(Nc.Beside, Empty, b, h)
    case +k0 Fl.Step.done{+v}:
      Wa.No(Empty, Fl.Step.done{v}, {==}, e)
    case +k0 Fl.Step.stuck{}:
      Wa.No(Empty, Fl.Step.stuck{}, {==}, e)

def enter.lost(+f: Fl.Frame, +b: Nc.Beside, +bs: T.Blocks(), c: T.Offer.comes(bs, T.Offer{f, b}), l: I.Lost(bs, Fl.Val.opq{}, f)) -> Empty:
  (+k, h) = c
  find.not(k, Fl.Step.ret(bs, Fl.Val.opq{}, [f]), bs, [0n], b, l, h)

def enter.took(+f: Fl.Frame, +b: Nc.Beside, +bs: T.Blocks(), +fs: P.Fs(), c: T.Offer.comes(bs, T.Offer{f, b}), e: {Fl.Step.ret(bs, Fl.Val.opq{}, Con{f, fs}) == Fl.Step.wrong{} : Fl.Step}, z: I.Took(bs, Fl.Val.opq{}, f)) -> Empty:
  match z:
    case Inl{l}:
      enter.lost(f, b, bs, c, l)
    case Inr{Tuple{+d, +t}}:
      Wa.No(Empty, Fl.Step.next{Fl.State{d, Fl.Val.con{Fl.Val.opq{}, I.env(f)}, fs}}, {==}, (%I.takes.all(bs, Fl.Val.opq{}, f, d, fs, t) : {_ == Fl.Step.wrong{} : Fl.Step}; e))

def enter.right(o: T.Offer, +bs: T.Blocks(), +fs: P.Fs(), c: T.Offer.comes(bs, o), e: {Ss.Call.step(bs, T.Offer.enter(o, fs)) == Fl.Step.wrong{} : Fl.Step}) -> Empty:
  match o:
    case T.Offer{+f, +b}:
      enter.took(f, b, bs, fs, c, (%C.give.step(bs, Fl.Val.opq{}, Con{f, fs}) : {_ == Fl.Step.wrong{} : Fl.Step}; e), I.takes.or(bs, Fl.Val.opq{}, f))

def enter.not(+bs: T.Blocks(), +id: Nat, +o: T.Offer, +fs: P.Fs(), c: T.Offer.comes(bs, o), t: Off(Some{T.Own{id, o, fs}}, bs, T.Offer.enter(o, fs))) -> Empty:
  match t:
    case Inl{l}:
      E.no.longer(Empty, E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(fs), E.beside.len(T.Offer.beside(o), fs), (%enter.below(o, fs) : Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(_)); l)))
    case Inr{Inl{z}}:
      K.ft(Empty, (%enter.takes(o, fs) : {_ == False{} : Bool}; z))
    case Inr{Inr{w}}:
      enter.right(o, bs, fs, c, w)

# the call beside
# ---------------

def zero.not(-G: Type, i: Nat, t: Fl.Step, +bs: T.Blocks(), +v: Fl.State, +n: {Tp.Is.next(t) == False{} : Bool}, q: {Fl.State.run(i, bs, t) == Fl.Step.next{v} : Fl.Step}) -> G:
  match i t:
    case _ Fl.Step.next{_}:
      K.ft(G, n)
    case 0n Fl.Step.wrong{}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.wrong{}, Fl.Step.next{v}, q))
    case 0n Fl.Step.stuck{}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.stuck{}, Fl.Step.next{v}, q))
    case 0n Fl.Step.done{+x}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.done{x}, Fl.Step.next{v}, q))
    case 1n+_ Fl.Step.wrong{}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.wrong{}, Fl.Step.next{v}, q))
    case 1n+_ Fl.Step.stuck{}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.stuck{}, Fl.Step.next{v}, q))
    case 1n+_ Fl.Step.done{+x}:
      K.ff(G, Equal.cong(Fl.Step, Bool, r => Tp.Is.next(r), Fl.Step.done{x}, Fl.Step.next{v}, q))

def zero(i: Nat, t: Fl.Step, +bs: T.Blocks(), +v: Fl.State, +gs: P.Fs(), +q: {Fl.State.run(i, bs, t) == Fl.Step.next{v} : Fl.Step}, o: P.Over(Ss.Step.frames(t), gs)) -> Ss.Above(0n, bs, t, gs):
  match t o:
    case Fl.Step.next{Fl.State{+c, +e, +fs}} o:
      o
    case Fl.Step.wrong{} _:
      zero.not(Ss.Above(0n, bs, Fl.Step.wrong{}, gs), i, Fl.Step.wrong{}, bs, v, {==}, q)
    case Fl.Step.done{+x} _:
      zero.not(Ss.Above(0n, bs, Fl.Step.done{x}, gs), i, Fl.Step.done{x}, bs, v, {==}, q)
    case Fl.Step.stuck{} _:
      zero.not(Ss.Above(0n, bs, Fl.Step.stuck{}, gs), i, Fl.Step.stuck{}, bs, v, {==}, q)

def frames.below(+own: Maybe<&2, T.Own>, +bs: T.Blocks(), +d: Ss.Call, +gs: P.Fs(), +o: P.Over(T.Call.frames(d), gs), +w: {E.Len(gs) == T.Own.depth(own) : Nat}, t: Gc.Alt(Gc.Le(T.Own.depth(own), E.Len(Bl.Call.below(d))), {Mt.Takes(d) == False{} : Bool})) -> P.Over(Bl.Call.below(d), gs):
  match t:
    case Inl{l}:
      No.part(d, gs, o, (%Equal.sym(Nat, E.Len(gs), T.Own.depth(own), w) : Gc.Le(_, E.Len(Bl.Call.below(d))); l))
    case Inr{z}:
      %Equal.sym(P.Fs(), Bl.Call.below(d), T.Call.frames(d), Nw.whole(d, z)) : P.Over(_, gs)
      o

def path.up(+x: Ss.Fix, +d: Ss.Call, +gs: P.Fs(), +ke: Kf.Keeps(Ss.Fix.bs(x), d), +o: P.Over(Bl.Call.below(d), gs),
  h: Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Gc.And(Ss.Path(i, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d), s), {Fl.State.step(Ss.Fix.bs(x), s) == Fl.Step.wrong{} : Fl.Step}))), +r: Fl.Step, u: T.Comes.above(Ss.Fix.bs(x), r, Ss.Call.step(Ss.Fix.bs(x), d), gs)) -> T.Comes.above(Ss.Fix.bs(x), r, Fl.Step.wrong{}, gs):
  (+i, (+s, (+p, +e))) = h
  +bs = Ss.Fix.bs(x)
  +q = {B.path.run(i, bs, Ss.Call.step(bs, d), s, p) : {Fl.State.run(i, bs, Ss.Call.step(bs, d)) == Fl.Step.next{s} : Fl.Step}}
  +z = {zero(i, Ss.Call.step(bs, d), bs, s, gs, q, E.over.trans(Ss.Step.frames(Ss.Call.step(bs, d)), Bl.Call.below(d), gs, No.keeps.over(bs, d, ke), o)) : Ss.Above(0n, bs, Ss.Call.step(bs, d), gs)}
  B.chain(bs, r, Ss.Call.step(bs, d), Fl.Step.wrong{}, gs, u, z,
    (1n+i, (Wa.run.more(i, bs, Ss.Call.step(bs, d), s, Fl.Step.wrong{}, q, e), (%Equal.sym(Nat, Nat.sub(i, 0n), i, B.sub.zero(i)) : Ss.Above(_, bs, Ss.Call.step(bs, d), gs); B.path.down(Ss.Call.step(bs, d), i, bs, s, gs, p, z)))))

def up(+x: Ss.Fix, +own: Maybe<&2, T.Own>, +d: Ss.Call, +gs: P.Fs(), +o: P.Over(T.Call.frames(d), gs), +w: {E.Len(gs) == T.Own.depth(own) : Nat}, +r: Fl.Step, t: Off(own, Ss.Fix.bs(x), d), k: Wn.Block(x, d), u: T.Comes.above(Ss.Fix.bs(x), r, Ss.Call.step(Ss.Fix.bs(x), d), gs)) ->
  T.Comes.above(Ss.Fix.bs(x), r, Fl.Step.wrong{}, gs):
  match t k:
    case Inr{Inr{e}} _:
      %e : T.Comes.above(Ss.Fix.bs(x), r, _, gs)
      u
    case Inl{_} Inl{e}:
      %e : T.Comes.above(Ss.Fix.bs(x), r, _, gs)
      u
    case Inr{Inl{_}} Inl{e}:
      %e : T.Comes.above(Ss.Fix.bs(x), r, _, gs)
      u
    case Inl{l} Inr{Tuple{+ke, +g}}:
      path.up(x, d, gs, ke, frames.below(own, Ss.Fix.bs(x), d, gs, o, w, Inl{l}), Wn.block.wrong(x, d, (ke, g)), r, u)
    case Inr{Inl{z}} Inr{Tuple{+ke, +g}}:
      path.up(x, d, gs, ke, frames.below(own, Ss.Fix.bs(x), d, gs, o, w, Inr{z}), Wn.block.wrong(x, d, (ke, g)), r, u)

# The task
# --------

def own.some(+x: Ss.Fix, +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +d: Ss.Call, +w: V.Waited(Ss.Fix.bs(x), s, T.Offer.frame(o)), +t: Off(Some{T.Own{id, o, fs}}, Ss.Fix.bs(x), d), +k: Wn.Block(x, d), r: V.Right(Ss.Fix.bs(x), s), +c: T.Offer.comes(Ss.Fix.bs(x), o),
  e: Either<{T.Point.call{d} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(Ss.Fix.bs(x), T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(Ss.Fix.bs(x), d), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> Empty:
  match e:
    case Inl{q}:
      enter.not(Ss.Fix.bs(x), id, o, fs, c, (%Bk.point.eq(d, T.Offer.enter(o, fs), q) : Off(Some{T.Own{id, o, fs}}, Ss.Fix.bs(x), _); t))
    case Inr{Tuple{u, n}}:
      Wa.right(Ss.Fix.bs(x), s, o, fs, Of.waited.real(Ss.Fix.bs(x), s, o, c, w), r,
        up(x, Some{T.Own{id, o, fs}}, d, Nc.Beside.frames(T.Offer.beside(o), fs), B.on.over(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), fs), n), {==}, T.Beside.go(T.Offer.beside(o), fs), t, k, u))

def own.works(+x: Ss.Fix, +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +d: Ss.Call, +w: V.Waited(Ss.Fix.bs(x), s, T.Offer.frame(o)), +t: Off(Some{T.Own{id, o, fs}}, Ss.Fix.bs(x), d), +k: Wn.Block(x, d), r: V.Right(Ss.Fix.bs(x), s), e: Bk.Works(Ss.Fix.bs(x), o, fs, T.Point.call{d})) -> Empty:
  (+c, z) = e
  own.some(x, s, id, o, fs, d, w, t, k, r, c, z)

def never.at(+bs: T.Blocks(), +s: Fl.Step, n: V.Never(bs, s), h: T.Comes(bs, s, Fl.Step.wrong{})) -> Empty:
  (+i, e) = h
  n(i)(e)

def never(+x: Ss.Fix, +s: Fl.Step, +t: Fl.Step, r: V.Right(Ss.Fix.bs(x), s), c: T.Comes(Ss.Fix.bs(x), s, t), w: Ss.Ends.wrong(x, t)) -> Empty:
  (n, _) = r
  (+j, q) = w
  never.at(Ss.Fix.bs(x), s, n, Cc.chain(Ss.Fix.bs(x), s, t, Fl.Step.wrong{}, c, (j, q)))

def task(own: Maybe<&2, T.Own>, +x: Ss.Fix, +s: Fl.Step, +d: Ss.Call, +st: Gc.Le(T.Own.depth(own), E.Len(T.Call.frames(d))), +t: Off(own, Ss.Fix.bs(x), d), +k: Wn.Block(x, d), r: V.Right(Ss.Fix.bs(x), s), +w: Of.Own.real(Ss.Fix.bs(x), s, own), c: T.Task.comes(Ss.Fix.bs(x), s, own, T.Point.call{d})) -> Empty:
  match own:
    case None{}:
      never(x, s, Ss.Call.step(Ss.Fix.bs(x), d), r, c, Wn.block.ends(x, d, k))
    case Some{T.Own{+id, +o, +fs}}:
      own.works(x, s, id, o, fs, d, w, t, k, r, Bk.works(Ss.Fix.bs(x), o, fs, T.Point.call{d}, +q => Bk.short(Ss.Fix.bs(x), o, fs, T.Point.call{d}, st, q), c))

def grows(es: J.Entries(), +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(es, bs, s, p, n)) -> Gc.Le(n, N.Entries.deep(es, n)):
  match es:
    case Nil{}:
      K.le.refl(n)
    case Con{+e, +rest}:
      (a, (_, c)) = h
      K.le.trans(n, T.Entry.depth(e), N.Entries.deep(rest, T.Entry.depth(e)), K.le.trans(n, E.Len(T.Entry.under(e)), T.Entry.depth(e), a, E.le.pred(E.Len(T.Entry.under(e)), T.Entry.depth(e), E.under.depth(e))), grows(rest, T.Entry.depth(e), bs, s, p, c))

def off(+own: Maybe<&2, T.Own>, +es: J.Entries(), +bs: T.Blocks(), +d: Ss.Call, +g: Gc.Le(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own))), t: Gc.Alt(Me2.Low(own, es, Bl.Call.below(d)), Gc.Alt({Mt.Takes(d) == False{} : Bool}, {Ss.Call.step(bs, d) == Fl.Step.wrong{} : Fl.Step}))) -> Off(own, bs, d):
  match t:
    case Inl{l}:
      Inl{K.le.trans(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own)), E.Len(Bl.Call.below(d)), g, l)}
    case Inr{z}:
      Inr{z}

def ok(+x: Ss.Fix, +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +d: Ss.Call, +es: J.Entries(), +st: Gc.Le(N.Entries.deep(es, T.Own.depth(own)), E.Len(T.Call.frames(d))), t: Gc.Alt(Me2.Low(own, es, Bl.Call.below(d)), Gc.Alt({Mt.Takes(d) == False{} : Bool}, {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step})), +k: Wn.Block(x, d), r: V.Right(Ss.Fix.bs(x), s),
  o: Jo.Ok(Ss.Fix.bs(x), s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es})) -> Empty:
  ((c, (_, f)), (+w, _)) = o
  +bs = Ss.Fix.bs(x)
  +g = {grows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{d}, f) : Gc.Le(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own)))}
  task(own, x, s, d, K.le.trans(T.Own.depth(own), N.Entries.deep(es, T.Own.depth(own)), E.Len(T.Call.frames(d)), g, st), off(own, es, bs, d, g, t), k, r, w, c)

def opened(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +t: T.Task, +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Jo.Open(bs, s, xs, t, ys, ss, ck)) -> Jo.Ok(bs, s, t):
  (o, _) = h
  o

def means(+x: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +d: Ss.Call, +es: J.Entries(), +st: Gc.Le(N.Entries.deep(es, T.Own.depth(own)), E.Len(T.Call.frames(d))),
  +t: Gc.Alt(Me2.Low(own, es, Bl.Call.below(d)), Gc.Alt({Mt.Takes(d) == False{} : Bool}, {Ss.Call.step(Ss.Fix.bs(x), d) == Fl.Step.wrong{} : Fl.Step})), +k: Wn.Block(x, d), r: V.Right(Ss.Fix.bs(x), s), m: J.Means(Ss.Fix.bs(x), s, Me2.All(xs, ys, ss, ck, own, l, d, es))) -> Empty:
  ok(x, s, own, l, d, es, st, t, k, r, opened(Ss.Fix.bs(x), s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck, Jo.open(Ss.Fix.bs(x), s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck, m)))

def near(n: Nat, +x: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +a: Mt.Pose, +d: Mt.Pose, +es: J.Entries(), +rt: J.Rt.there(Ss.Fix.bs(x)), +lo: Me2.Low(own, es, Bl.Call.below(Mt.Pose.call(a))), b: Mt.Blocks(n, Ss.Fix.bs(x), a, d), t: Mt.Near.last(n, x, d),
  +k: Wn.Block(x, Mt.Pose.call(d)), r: V.Right(Ss.Fix.bs(x), s), m: J.Means(Ss.Fix.bs(x), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(a), es))) -> Empty:
  match n b t:
    case 0n +e _:
      +lo2 = {(%e : Me2.Low(own, es, Bl.Call.below(Mt.Pose.call(_))); lo) : Me2.Low(own, es, Bl.Call.below(Mt.Pose.call(d)))}
      means(x, s, xs, ys, ss, ck, own, l, Mt.Pose.call(d), es, K.le.trans(N.Entries.deep(es, T.Own.depth(own)), E.Len(Bl.Call.below(Mt.Pose.call(d))), E.Len(T.Call.frames(Mt.Pose.call(d))), lo2, E.over.len(T.Call.frames(Mt.Pose.call(d)), Bl.Call.below(Mt.Pose.call(d)), No.below.over(Mt.Pose.call(d)))), Inl{lo2}, k, r,
        (%e : J.Means(Ss.Fix.bs(x), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(_), es)); m))
    case 1n+(+p) _ Inl{z}:
      K.ft(Empty, Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+p, Equal.sym(Nat, 1n+p, 0n, z)))
    case 1n+(+p) +b Inr{+t}:
      means(x, s, xs, ys, ss, ck, own, l, Mt.Pose.call(d), es, K.le.trans(N.Entries.deep(es, T.Own.depth(own)), E.Len(Bl.Call.below(Mt.Pose.call(a))), E.Len(T.Call.frames(Mt.Pose.call(d))), lo, E.over.len(T.Call.frames(Mt.Pose.call(d)), Bl.Call.below(Mt.Pose.call(a)), No.blocks(p, Ss.Fix.bs(x), a, d, Bl.Call.below(Mt.Pose.call(a)), b, E.over.refl(Bl.Call.below(Mt.Pose.call(a)))))), Inr{t}, k, r,
        Me2.blocks(p, Ss.Fix.bs(x), s, xs, ys, ss, ck, own, l, a, d, es, rt, Tp.wrong(x, Mt.Pose.call(d), k), b, lo, m))

# LEMMA
def none(+x: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +a: Mt.Pose, +es: J.Entries(), +rt: J.Rt.there(Ss.Fix.bs(x)), +lo: Me2.Low(own, es, Bl.Call.below(Mt.Pose.call(a))), h: Mt.Near(x, a), r: V.Right(Ss.Fix.bs(x), s),
  m: J.Means(Ss.Fix.bs(x), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(a), es))) -> Empty:
  (+n, (+d, (b, (t, +k)))) = h
  near(n, x, s, xs, ys, ss, ck, own, l, a, d, es, rt, lo, b, t, k, r, m)

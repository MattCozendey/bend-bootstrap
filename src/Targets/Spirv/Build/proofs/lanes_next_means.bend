# lanes_next_means.bend: what the lanes do is what the program does, also at the next call
#
# LEMMA means: N.Means goes from the call of the pose a to that of b, over the blocks between them, when the last entry of the task is below the first call

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/sim_below.bend as Kf
import ./lanes_state.bend as T
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_all.bend as S
import ./lanes_tasks_entries.bend as E
import ./lanes_jump_tasks.bend as J
import ./lanes_jump_proof.bend as Jo
import ./lanes_next_way.bend as Nw
import ./lanes_next_on.bend as No
import ./lanes_meets.bend as Me
import ./path_ways.bend as Pw
import ./lanes_there_hop.bend as Tp

# the tasks, with the one of the lane at the call c
def All(+xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +es: J.Entries()) -> T.All:
  T.All{S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}, ys), ss, ck}

def Low(+own: Maybe<&2, T.Own>, +es: J.Entries(), +fs: P.Fs()) -> Data:
  Gc.Le(N.Entries.deep(es, T.Own.depth(own)), No.Len(fs))

# the call gives its value to a frame that is above the last entry, or it gives it to none
def pasts(c: Ss.Call, +bs: T.Blocks(), +own: Maybe<&2, T.Own>, +es: J.Entries(), +k: P.Over(Ss.Step.frames(Ss.Call.step(bs, c)), Bl.Call.below(c)), +l: Low(own, es, Bl.Call.below(c))) -> J.Runs.past(bs, own, c, es, Nil{}):
  match c k l:
    case Ss.Call.done{+v} k _:
      Inl{K.le.of_zero(No.Len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.done{v}))))}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.con{+a, +vs}, +fs} _ l:
      Inr{Inl{l}}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.lab{+kk}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.lab{kk}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.rfl{}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.rfl{}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.opq{}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.opq{}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.tup{+q, +a, +b}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.tup{q, a, b}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.ctor{+kk, +ys}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.ctor{kk, ys}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nat{+n}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nat{n}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.u32{+x}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.u32{x}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.word{+n, +w}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.word{n, w}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.odd{+kk}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.odd{kk}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.fun{+h, +ys}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.fun{h, ys}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.exp{+h, +ys}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.exp{h, ys}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.nil{}, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nil{}, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.run{}, vs, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.fun{d}, vs, fs})), fs, k)}
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.block{f, Fl.Way.exp{}, vs, fs})), fs, k)}
    case Ss.Call.eval{+v, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.eval{v, fs})), fs, k)}
    case Ss.Call.apply{+t, +f, +y, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.apply{t, f, y, fs})), fs, k)}
    case Ss.Call.call{+t, +q, +f, +y, +fs} k _:
      Inl{E.over.len(Ss.Step.frames(Ss.Call.step(bs, Ss.Call.call{t, q, f, y, fs})), fs, k)}

def hop(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), +rt: J.Rt.there(bs), +g: T.Call.suits(bs, d), h: Me.Hop(bs, c, d), +lo: Low(own, es, Bl.Call.below(c)),
  m: J.Means(bs, s, All(xs, ys, ss, ck, own, l, c, es))) -> J.Means(bs, s, All(xs, ys, ss, ck, own, l, d, es)):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{+g0, +k}}}}:
      +go = Me.goes.plain(Pw.Call.away(c), bs, i, u, Ss.Call.step(bs, c), d, g0)
      +e = {Equal.sym(J.Entries(), List.append(&2, T.Entry, es, Nil{}), es, K.app.nil(T.Entry, es)) : {es == List.append(&2, T.Entry, es, Nil{}) : J.Entries()}}
      Jo.runs(bs, s, xs, ys, ss, ck, own, l, c, d, i, u, es, Nil{}, Jo.open(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, Nil{})}, ys, ss, ck, (%e : J.Means(bs, s, All(xs, ys, ss, ck, own, l, c, _)); m)), (go, (g, pasts(c, bs, own, es, No.keeps.over(bs, c, k), lo))))
    case Inr{Tuple{a, t}}:
      Jo.passes(bs, s, xs, ys, ss, ck, own, l, c, d, es, Jo.open(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}, ys, ss, ck, m), (a, (t, (g, rt))))

def first(+k: Nat, +bs: T.Blocks(), +d: Me.Pose, +b: Me.Pose, h: Me.Blocks(1n+k, bs, d, b)) -> T.There(bs, Me.Pose.call(d)):
  (+f, ((p, _), _)) = h
  Tp.hop(bs, Me.Pose.call(d), Me.Pose.call(f), p)

def blocks(n: Nat, +bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +a: Me.Pose, +b: Me.Pose, +es: J.Entries(), +rt: J.Rt.there(bs), +th: T.There(bs, Me.Pose.call(b)), h: Me.Blocks(1n+n, bs, a, b), +lo: Low(own, es, Bl.Call.below(Me.Pose.call(a))),
  m: J.Means(bs, s, All(xs, ys, ss, ck, own, l, Me.Pose.call(a), es))) -> J.Means(bs, s, All(xs, ys, ss, ck, own, l, Me.Pose.call(b), es)):
  match n h:
    case 0n Tuple{+d, Tuple{Tuple{p, _}, Tuple{+g, +e}}}:
      %e : J.Means(bs, s, All(xs, ys, ss, ck, own, l, Me.Pose.call(_), es))
      hop(bs, s, xs, ys, ss, ck, own, l, Me.Pose.call(a), Me.Pose.call(d), es, rt, (g, (%Equal.sym(Me.Pose, d, b, e) : T.There(bs, Me.Pose.call(_)); th)), p, lo, m)
    case 1n+(+k) Tuple{+d, Tuple{Tuple{p, Tuple{_, Inl{z}}}, _}}:
      K.ft(J.Means(bs, s, All(xs, ys, ss, ck, own, l, Me.Pose.call(b), es)), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, z)))
    case 1n+(+k) Tuple{+d, Tuple{Tuple{+p, Tuple{_, Inr{+z}}}, Tuple{+g, +r}}}:
      blocks(k, bs, s, xs, ys, ss, ck, own, l, d, b, es, rt, th, r, (%Equal.sym(P.Fs(), Bl.Call.below(Me.Pose.call(d)), T.Call.frames(Me.Pose.call(d)), Nw.whole(Me.Pose.call(d), z)) : Low(own, es, _);
        K.le.trans(N.Entries.deep(es, T.Own.depth(own)), No.Len(Bl.Call.below(Me.Pose.call(a))), No.Len(T.Call.frames(Me.Pose.call(d))), lo, E.over.len(T.Call.frames(Me.Pose.call(d)), Bl.Call.below(Me.Pose.call(a)), No.hop(bs, Me.Pose.call(a), Me.Pose.call(d), Bl.Call.below(Me.Pose.call(a)), p, E.over.refl(Bl.Call.below(Me.Pose.call(a))))))),
        hop(bs, s, xs, ys, ss, ck, own, l, Me.Pose.call(a), Me.Pose.call(d), es, rt, (g, first(k, bs, d, b, r)), p, lo, m))

def Blocks(t: N.Turn) -> T.Blocks():
  match t:
    case N.Turn{g, _, _, _, _, _}:
      N.Prog.blocks(g)

def means(t: N.Turn, +n: Nat, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +a: Me.Pose, +b: Me.Pose, +es: J.Entries(), +rt: J.Rt.there(Blocks(t)), +th: T.There(Blocks(t), Me.Pose.call(b)), h: Me.Blocks(1n+n, Blocks(t), a, b), +lo: Low(own, es, Bl.Call.below(Me.Pose.call(a))),
  m: N.Means(t, All(xs, ys, ss, ck, own, l, Me.Pose.call(a), es))) -> N.Means(t, All(xs, ys, ss, ck, own, l, Me.Pose.call(b), es)):
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      blocks(n, N.Prog.blocks(g), s, xs, ys, ss, ck, own, l, a, b, es, rt, th, h, lo, m)

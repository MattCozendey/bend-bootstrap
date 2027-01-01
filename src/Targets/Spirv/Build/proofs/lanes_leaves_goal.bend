import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_all.bend as A
import ./lanes_jump_tasks.bend as Jt
import ./lanes_leaves_makes.bend as Mk
import ./lanes_leaves_near.bend as Nr
import ./lanes_leaves_tasks.bend as Lt
import ./lanes_live.bend as Lv
import ./lanes_meets.bend as Mt
import ./lanes_next_means.bend as Me2
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# What the program does when a lane leaves, over all blocks up to the next call
# =============================================================================
#
# LEMMA goal: the lane stands at the call a, which gives the value x to the frame of its last offer, and it comes to the call e by some blocks (Blocks of ./lanes_meets.bend). Then its task may wait for the value of the offer, and the call beside makes the
# call e (Made of ./lanes_leaves_makes.bend). Inside is a premise: the first block is one run of Flow in which no other call begins (Hops of ./lanes_leaves_tasks.bend). Hop of ./lanes_meets.bend does not say it.

def Inside(+bs: S.Blocks(), +c: Ss.Call) -> Type:
  @+d: Ss.Call -> Mt.Hop(bs, c, d) -> Lt.Hops(bs, c, d)

def Goal(+bs: S.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +ys: A.Tasks(), +ss: Jt.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +as: Lt.Es(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +x: Fl.Val, +e: Ss.Call) -> Type:
  Sigma<&2, &1, Nc.Beside, r => Jt.Becomes(bs, s, xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys, ss, ck) & Mk.Made(bs, r, fs, e) &
    Hp.Ex(Nat, n => {Nc.Frame.beside(n, bs, [0n], S.Offer.frame(o), x) == Some{r} : Maybe<&2, Nc.Beside>}) & Jt.Hand.away(own, A.Tasks.at(xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys))>

def from(+n: Nat, +bs: S.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +ys: A.Tasks(), +ss: Jt.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +as: Lt.Es(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +x: Fl.Val, +d: Mt.Pose, +e: Mt.Pose, +w: {Mk.Wide(Mt.Pose.call(e)) == False{} : Bool}, +z: Gc.Alt({n == 0n : Nat}, {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), +rs: Mt.Blocks(n, bs, d, e),
  h: Sigma<&2, &1, Nc.Beside, r => Jt.Becomes(bs, s, xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys, ss, ck) & N.Makes(bs, r, fs, Mt.Pose.call(d)) &
    Hp.Ex(Nat, n => {Nc.Frame.beside(n, bs, [0n], S.Offer.frame(o), x) == Some{r} : Maybe<&2, Nc.Beside>}) & Jt.Hand.away(own, A.Tasks.at(xs, S.Task{own, Jt.Hand.waits(own, l), S.Point.waits{id, o, r, fs}, as}, ys))>) -> Goal(bs, s, xs, ys, ss, ck, own, l, as, id, o, fs, x, Mt.Pose.call(e)):
  (+r, (b, (+m, (k, aw)))) = h
  (r, (b, (Mk.last(bs, r, fs, Mt.Pose.call(e), Mk.blocks(n, bs, r, fs, d, e, Mk.begins(bs, r, fs, Mt.Pose.call(d), m), z, rs), w), (k, aw))))

# LEMMA
def goal(+n: Nat, +bs: S.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +ys: A.Tasks(), +ss: Jt.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +as: Lt.Es(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: S.Frames(), +x: Fl.Val, +a: Mt.Pose, +e: Mt.Pose, +q: {Mt.Pose.call(a) == Nr.Enter(g, vs, x, fs) : Ss.Call}, r: Lv.Right(bs, s),
  me: Jt.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Nr.Enter(g, vs, x, fs), Nr.Snoc(as, Nr.Last(id, g, vs, b, fs)))), +oc: S.Offer.comes(bs, S.Offer{Fl.Frame{g, vs}, b}), one: Inside(bs, Nr.Enter(g, vs, x, fs)), +th: S.There(bs, Mt.Pose.call(e)), +w: {Mk.Wide(Mt.Pose.call(e)) == False{} : Bool}, h: Mt.Blocks(1n+n, bs, a, e)) ->
  Goal(bs, s, xs, ys, ss, ck, own, l, as, id, S.Offer{Fl.Frame{g, vs}, b}, fs, x, Mt.Pose.call(e)):
  match h:
    case Tuple{+d, Tuple{Tuple{+p, Tuple{_, +z}}, Tuple{+go, +rs}}}:
      from(n, bs, s, xs, ys, ss, ck, own, l, as, id, S.Offer{Fl.Frame{g, vs}, b}, fs, x, d, e, w, z, rs,
        Lt.waits(bs, s, xs, ys, ss, ck, own, l, as, id, S.Offer{Fl.Frame{g, vs}, b}, fs, x, Mt.Pose.call(d), r, me, oc, (go, Nr.there.on(n, bs, d, e, th, rs)), one(Mt.Pose.call(d))((%q : Mt.Hop(bs, _, Mt.Pose.call(d)); p))))

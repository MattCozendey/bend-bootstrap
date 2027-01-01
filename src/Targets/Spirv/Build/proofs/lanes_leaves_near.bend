import Base
import ../../../../Compiler/Native/impl.bend as Nt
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
import ./path_ways.bend as Pw
import ./lanes_there_hop.bend as Tp
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./lanes_next_near.bend as Ne

# No block of a lane is wrong that enters the frame of its last offer
# ===================================================================
#
# LEMMA none of ./lanes_next_near.bend asks that the last entry is below the call (Low). When the lane enters the frame of its last offer, this is not so, and Leave, Park and Beside are there. LEMMA none here: the offer is given, so its entry may
# go away with the call (Pop, the kind runs of ./lanes_jump_tasks.bend), and the entry before it is below the call. LEMMA next: and the next call is good for the program, without the last entry.

def Enter(+g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +fs: P.Fs()) -> Ss.Call:
  Ss.Call.block{g, Fl.Way.frame{}, Fl.Val.con{x, vs}, fs}

def Last(+id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +fs: P.Fs()) -> T.Entry:
  T.Entry{id, T.Offer{Fl.Frame{g, vs}, b}, T.Phase.given{}, fs}

def Snoc(+as: J.Entries(), +z: T.Entry) -> J.Entries():
  List.append(&2, T.Entry, as, [z])

# The entries before the last one are below it
def deep(as: J.Entries(), +z: T.Entry, +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(Snoc(as, z), bs, s, p, n)) -> Gc.Le(N.Entries.deep(as, n), E.Len(T.Entry.under(z))):
  match as h:
    case Nil{} Tuple{a, _}:
      a
    case Con{+e, +rest} Tuple{_, Tuple{_, r}}:
      deep(rest, z, T.Entry.depth(e), bs, s, p, r)

def low(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +as: J.Entries(), +z: T.Entry, k: Jo.Ok(bs, s, T.Task{own, h, p, Snoc(as, z)})) -> Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Entry.under(z))):
  ((_, (_, f)), _) = k
  deep(as, z, T.Own.depth(own), bs, T.Task.start(bs, s, own), p, f)

# and so is the own work
def own.deep(as: J.Entries(), +z: T.Entry, +n: Nat, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, h: T.Entries.fine(Snoc(as, z), bs, s, p, n)) -> Gc.Le(n, E.Len(T.Entry.under(z))):
  match as h:
    case Nil{} Tuple{a, _}:
      a
    case Con{+e, +rest} Tuple{a, Tuple{_, r}}:
      K.le.trans(n, T.Entry.depth(e), E.Len(T.Entry.under(z)), K.le.trans(n, E.Len(T.Entry.under(e)), T.Entry.depth(e), a, E.le.pred(E.Len(T.Entry.under(e)), T.Entry.depth(e), E.under.depth(e))), own.deep(rest, z, T.Entry.depth(e), bs, s, p, r))

# The first hop
# -------------

def is_end(t: Th.Then) -> Bool:
  match t:
    case Th.Then.none{}:
      False{}
    case _:
      True{}

def is_block(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, _, _, _}:
      False{}
    case _:
      True{}

def over.not(-G: Type, +g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +fs: P.Fs(), +d: Ss.Call, h: Th.Goes.over(Enter(g, vs, x, fs), d)) -> G:
  match h:
    case Inl{e}:
      K.ff(G, Equal.cong(Th.Then, Bool, r => is_end(r), Th.Call.then(Enter(g, vs, x, fs)), Th.Then.pass{d}, e))
    case Inr{Tuple{+k, Tuple{+ws, Tuple{+gs, Tuple{e, _}}}}}:
      K.ff(G, Equal.cong(Ss.Call, Bool, r => is_block(r), Enter(g, vs, x, fs), Ss.Call.eval{Fl.Val.ctor{k, ws}, gs}, e))

# LEMMA: the entry of the offer goes away
def pop(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +d: Ss.Call, +su: T.Call.suits(bs, d), h: Mt.Hop(bs, Enter(g, vs, x, fs), d),
  m: J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Enter(g, vs, x, fs), Snoc(as, Last(id, g, vs, b, fs))))) -> J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, d, as)):
  match h:
    case Inl{Tuple{+i, Tuple{+u, Tuple{+g0, _}}}}:
      +go = Mt.goes.plain(Pw.Call.away(Enter(g, vs, x, fs)), bs, i, u, Ss.Call.step(bs, Enter(g, vs, x, fs)), d, g0)
      Jo.runs(bs, s, xs, ys, ss, ck, own, l, Enter(g, vs, x, fs), d, i, u, as, [Last(id, g, vs, b, fs)], Jo.open(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Enter(g, vs, x, fs)}, Snoc(as, Last(id, g, vs, b, fs))}, ys, ss, ck, m), (go, (su, Inr{Inr{{==}}})))
    case Inr{Tuple{_, o}}:
      over.not(J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, d, as)), g, vs, x, fs, d, o)

def low.of(+bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +as: J.Entries(), +z: T.Entry, m: J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, c, Snoc(as, z)))) -> Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Entry.under(z))):
  low(bs, s, own, T.Hand.runs{l}, T.Point.call{c}, as, z, Ne.opened(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, Snoc(as, z)}, ys, ss, ck, Jo.open(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, Snoc(as, z)}, ys, ss, ck, m)))

# The case where the lane enters the offer and the block is wrong at once
# ----------------------------------------------------------------------

def zero(+x0: Ss.Fix, +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +k: Wn.Block(x0, Enter(g, vs, x, fs)), r: V.Right(Ss.Fix.bs(x0), s),
  o: Jo.Ok(Ss.Fix.bs(x0), s, T.Task{own, T.Hand.runs{l}, T.Point.call{Enter(g, vs, x, fs)}, Snoc(as, Last(id, g, vs, b, fs))})) -> Empty:
  ((c, (_, f)), (+w, _)) = o
  +bs = Ss.Fix.bs(x0)
  +dp = {own.deep(as, Last(id, g, vs, b, fs), T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{Enter(g, vs, x, fs)}, f) : Gc.Le(T.Own.depth(own), E.Len(fs))}
  Ne.task(own, x0, s, Enter(g, vs, x, fs), K.le.trans(T.Own.depth(own), E.Len(fs), 1n+E.Len(fs), dp, E.le.pred(E.Len(fs), 1n+E.Len(fs), K.le.refl(1n+E.Len(fs)))), Inl{dp}, k, r, w, c)

# the frames below the call stay
def under(+bs: T.Blocks(), +g: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +fs: P.Fs(), +d: Ss.Call, h: Mt.Hop(bs, Enter(g, vs, x, fs), d)) -> Gc.Le(E.Len(fs), E.Len(T.Call.frames(d))):
  E.over.len(T.Call.frames(d), fs, No.hop(bs, Enter(g, vs, x, fs), d, fs, h, E.over.refl(fs)))

def takes.low(+own: Maybe<&2, T.Own>, +as: J.Entries(), +d: Ss.Call, +z: {Mt.Takes(d) == False{} : Bool}, h: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Call.frames(d)))) -> Me2.Low(own, as, Bl.Call.below(d)):
  %Equal.sym(P.Fs(), Bl.Call.below(d), T.Call.frames(d), Nw.whole(d, z)) : Me2.Low(own, as, _)
  h

# d: the call behind the first hop
def rest(k: Nat, +x0: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +d: Mt.Pose, +e: Mt.Pose, +rt: J.Rt.there(Ss.Fix.bs(x0)), +st: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Call.frames(Mt.Pose.call(d)))),
  a: Gc.Alt({k == 0n : Nat}, {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), b: Mt.Blocks(k, Ss.Fix.bs(x0), d, e), t: Mt.Near.last(1n+k, x0, e), +w: Wn.Block(x0, Mt.Pose.call(e)), r: V.Right(Ss.Fix.bs(x0), s), m: J.Means(Ss.Fix.bs(x0), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(d), as))) -> Empty:
  match k a b t:
    case +k0 _ _ Inl{z}:
      K.ft(Empty, Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+k0, Equal.sym(Nat, 1n+k0, 0n, z)))
    case 0n _ +q Inr{+t}:
      Ne.means(x0, s, xs, ys, ss, ck, own, l, Mt.Pose.call(e), as, (%q : Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Call.frames(Mt.Pose.call(_)))); st), Inr{t}, w, r, (%q : J.Means(Ss.Fix.bs(x0), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(_), as)); m))
    case 1n+(+j) Inl{z} _ Inr{_}:
      K.ft(Empty, Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+j, Equal.sym(Nat, 1n+j, 0n, z)))
    case 1n+(+j) Inr{+z} +q Inr{+t}:
      Ne.near(1n+j, x0, s, xs, ys, ss, ck, own, l, d, e, as, rt, takes.low(own, as, Mt.Pose.call(d), z, st), q, Inr{t}, w, r, m)

def there.on(k: Nat, +bs: T.Blocks(), +d: Mt.Pose, +e: Mt.Pose, +th: T.There(bs, Mt.Pose.call(e)), b: Mt.Blocks(k, bs, d, e)) -> T.There(bs, Mt.Pose.call(d)):
  match k b:
    case 0n +q:
      %Equal.sym(Mt.Pose, d, e, q) : T.There(bs, Mt.Pose.call(_))
      th
    case 1n+(+j) b:
      Me2.first(j, bs, d, e, b)

def goes.on(n: Nat, +x0: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +a: Mt.Pose, +e: Mt.Pose, +q: {Mt.Pose.call(a) == Enter(g, vs, x, fs) : Ss.Call}, +rt: J.Rt.there(Ss.Fix.bs(x0)), +lo: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(fs)),
  h: Mt.Blocks(n, Ss.Fix.bs(x0), a, e), t: Mt.Near.last(n, x0, e), +w: Wn.Block(x0, Mt.Pose.call(e)), r: V.Right(Ss.Fix.bs(x0), s), m: J.Means(Ss.Fix.bs(x0), s, Me2.All(xs, ys, ss, ck, own, l, Enter(g, vs, x, fs), Snoc(as, Last(id, g, vs, b, fs))))) -> Empty:
  match n h t:
    case 0n +f _:
      zero(x0, s, own, l, as, id, g, vs, b, x, fs, (%q : Wn.Block(x0, _); (%Equal.sym(Mt.Pose, a, e, f) : Wn.Block(x0, Mt.Pose.call(_)); w)), r,
        Ne.opened(Ss.Fix.bs(x0), s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Enter(g, vs, x, fs)}, Snoc(as, Last(id, g, vs, b, fs))}, ys, ss, ck, Jo.open(Ss.Fix.bs(x0), s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Enter(g, vs, x, fs)}, Snoc(as, Last(id, g, vs, b, fs))}, ys, ss, ck, m)))
    case 1n+(+k) Tuple{+d, Tuple{Tuple{+p, Tuple{_, +z}}, Tuple{+go, +rs}}} +t:
      +p2 = {(%q : Mt.Hop(Ss.Fix.bs(x0), _, Mt.Pose.call(d)); p) : Mt.Hop(Ss.Fix.bs(x0), Enter(g, vs, x, fs), Mt.Pose.call(d))}
      rest(k, x0, s, xs, ys, ss, ck, own, l, as, d, e, rt, K.le.trans(N.Entries.deep(as, T.Own.depth(own)), E.Len(fs), E.Len(T.Call.frames(Mt.Pose.call(d))), lo, under(Ss.Fix.bs(x0), g, vs, x, fs, Mt.Pose.call(d), p2)), z, rs, t, w, r,
        pop(Ss.Fix.bs(x0), s, xs, ys, ss, ck, own, l, as, id, g, vs, b, x, fs, Mt.Pose.call(d), (go, there.on(k, Ss.Fix.bs(x0), d, e, Tp.wrong(x0, Mt.Pose.call(e), w), rs)), p2, m))

# LEMMA
def none(+x0: Ss.Fix, +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +a: Mt.Pose, +q: {Mt.Pose.call(a) == Enter(g, vs, x, fs) : Ss.Call}, +rt: J.Rt.there(Ss.Fix.bs(x0)), +lo: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(fs)),
  h: Mt.Near(x0, a), r: V.Right(Ss.Fix.bs(x0), s), m: J.Means(Ss.Fix.bs(x0), s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(a), Snoc(as, Last(id, g, vs, b, fs))))) -> Empty:
  (+n, (+d, (b2, (t, +w)))) = h
  goes.on(n, x0, s, xs, ys, ss, ck, own, l, as, id, g, vs, b, x, fs, a, d, q, rt, lo, b2, t, w, r, (%q : J.Means(Ss.Fix.bs(x0), s, Me2.All(xs, ys, ss, ck, own, l, _, Snoc(as, Last(id, g, vs, b, fs)))); m))

def more(k: Nat, +bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +d: Mt.Pose, +e: Mt.Pose, +rt: J.Rt.there(bs), +th: T.There(bs, Mt.Pose.call(e)), +st: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(T.Call.frames(Mt.Pose.call(d)))),
  a: Gc.Alt({k == 0n : Nat}, {Mt.Takes(Mt.Pose.call(d)) == False{} : Bool}), b: Mt.Blocks(k, bs, d, e), m: J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(d), as))) -> J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(e), as)):
  match k a b:
    case 0n _ +q:
      %q : J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(_), as))
      m
    case 1n+(+j) Inl{z} _:
      K.ft(J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(e), as)), Equal.cong(Nat, Bool, y => Nat.is_eq(y, 0n), 0n, 1n+j, Equal.sym(Nat, 1n+j, 0n, z)))
    case 1n+(+j) Inr{+z} +q:
      Me2.blocks(j, bs, s, xs, ys, ss, ck, own, l, d, e, as, rt, th, q, takes.low(own, as, Mt.Pose.call(d), z, st), m)

# LEMMA. e: the next call of the lane
def next(+n: Nat, +bs: T.Blocks(), +s: Fl.Step, +xs: S.Tasks(), +ys: S.Tasks(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, T.Own>, +l: Nat, +as: J.Entries(), +id: Nat, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +a: Mt.Pose, +e: Mt.Pose, +q: {Mt.Pose.call(a) == Enter(g, vs, x, fs) : Ss.Call}, +rt: J.Rt.there(bs), +lo: Gc.Le(N.Entries.deep(as, T.Own.depth(own)), E.Len(fs)),
  +th: T.There(bs, Mt.Pose.call(e)), h: Mt.Blocks(1n+n, bs, a, e), m: J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(a), Snoc(as, Last(id, g, vs, b, fs))))) -> J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, Mt.Pose.call(e), as)):
  match h:
    case Tuple{+d, Tuple{Tuple{+p, Tuple{_, +z}}, Tuple{+go, +rs}}}:
      +p2 = {(%q : Mt.Hop(bs, _, Mt.Pose.call(d)); p) : Mt.Hop(bs, Enter(g, vs, x, fs), Mt.Pose.call(d))}
      more(n, bs, s, xs, ys, ss, ck, own, l, as, d, e, rt, th, K.le.trans(N.Entries.deep(as, T.Own.depth(own)), E.Len(fs), E.Len(T.Call.frames(Mt.Pose.call(d))), lo, under(bs, g, vs, x, fs, Mt.Pose.call(d), p2)), z, rs,
        pop(bs, s, xs, ys, ss, ck, own, l, as, id, g, vs, b, x, fs, Mt.Pose.call(d), (go, there.on(n, bs, d, e, th, rs)), p2, (%q : J.Means(bs, s, Me2.All(xs, ys, ss, ck, own, l, _, Snoc(as, Last(id, g, vs, b, fs)))); m)))

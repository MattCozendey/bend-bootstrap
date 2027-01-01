# The watched frames from a call to the next, over more blocks than one
# =====================================================================
#
# lanes_next_watch.bend goes over one block. Blocks of lanes_meets.bend may be more, as the walk of the state goes over each call by a jump that is not sure. LEMMA below: at the first call the word 21 is 0, so the call gives no value to
# a watched frame (Call.spares of lanes_now.bend), and each of them waits below it. LEMMA way: then each watched word is in the chain of the frames of the last call. The calls between give no value to a frame.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_turns.bend as Tu
import ./lanes_meets.bend as Me
import ./lanes_says.bend as Sy
import ./lanes_next_watch.bend as Nw
import ./lanes_stands_watch.bend as Sw
import ./lanes_past.bend as Pa
import ./lanes_jump_fine.bend as F
import ./lanes_tasks_entries.bend as E

def Lists() -> Data:
  List<&2, S.Frames()>

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# The order of the watched frames
# -------------------------------

# none has fewer frames than the one before it. k: how many the one before the first has
def Rise(xs: Lists(), +k: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+fs, rest}:
      Gc.And(Gc.Le(k, Len(fs)), Rise(rest, Len(fs)))

def rise.last(xs: Lists(), +k: Nat, h: Rise(xs, k)) -> Gc.Le(k, Pa.Last(xs, k)):
  match xs h:
    case Nil{} _:
      K.le.refl(k)
    case Con{+fs, +rest} Tuple{+a, b}:
      K.le.trans(k, Len(fs), Pa.Last(rest, Len(fs)), a, rise.last(rest, Len(fs), b))

def rise.below(xs: Lists(), +k: Nat, +b: Nat, h: Rise(xs, k), +l: Gc.Le(Pa.Last(xs, k), b)) -> Nw.Below(xs, b):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{_, +r}:
      (K.le.trans(Len(fs), Pa.Last(rest, Len(fs)), b, rise.last(rest, Len(fs), r), l), rise.below(rest, Len(fs), b, r, l))

def rise.noted(xs: List<&2, S.Noted>, +k: Nat, h: Pa.Up(xs, k)) -> Rise(S.Watched.noted(xs), k):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{S.Noted{+f, +fs}, +rest} Tuple{+a, b}:
      (K.le.trans(k, Len(fs), 1n+Len(fs), a, K.le.succ(Len(fs), Len(fs), K.le.refl(Len(fs)))), rise.noted(rest, 1n+Len(fs), b))

def rise.entries(es: List<&2, S.Entry>, +n: Nat, +js: S.Frames(), +rest: Lists(), h: F.Nest(es, n, js), r: Rise(rest, N.Entries.deep(es, n))) -> Rise(S.Watched.entries(es, rest), n):
  match es h r:
    case Nil{} _ r:
      r
    case Con{+e, +more} Tuple{+a, Tuple{_, g}} r:
      (K.le.trans(n, Len(S.Entry.under(e)), Len(S.Entry.watch(e)), a, %Equal.sym(Nat, Len(S.Entry.watch(e)), S.Entry.depth(e), F.watch.len(e)) : Gc.Le(Len(S.Entry.under(e)), _); E.le.pred(Len(S.Entry.under(e)), S.Entry.depth(e), E.under.depth(e))),
        %Equal.sym(Nat, Len(S.Entry.watch(e)), S.Entry.depth(e), F.watch.len(e)) : Rise(S.Watched.entries(more, rest), _); rise.entries(more, S.Entry.depth(e), js, rest, g, r))

def rise.own(own: Maybe<&2, S.Own>, +rest: Lists(), r: Rise(rest, S.Own.depth(own))) -> Rise(S.Watched.own(own, False{}, rest), 0n):
  match own r:
    case None{} r:
      r
    case Some{S.Own{+i, S.Offer{+f, +b}, +fs}} r:
      (K.le.of_zero(S.Own.depth(Some{S.Own{i, S.Offer{f, b}, fs}})), r)

# LEMMA
def rise(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>, +c: Ss.Call, +js: S.Frames(), h: F.Nest(es, S.Own.depth(own), js), f: N.Noted.fine(xs, c, N.Entries.deep(es, S.Own.depth(own)))) -> Rise(Pa.Watched(own, es, xs), 0n):
  rise.own(own, S.Watched.entries(es, S.Watched.noted(xs)), rise.entries(es, S.Own.depth(own), js, S.Watched.noted(xs), h, rise.noted(xs, N.Entries.deep(es, S.Own.depth(own)), Pa.up.of(xs, c, N.Entries.deep(es, S.Own.depth(own)), f))))

# At the first call
# -----------------

def spares.go(xs: Lists(), +x: S.Frames(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), h: N.Call.spares(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}, N.Frames.last(xs, Some{x}))) -> Gc.Le(Pa.Last(xs, Len(x)), Len(fs)):
  match xs h:
    case Nil{} h:
      h
    case Con{+y, +rest} h:
      spares.go(rest, y, f, vs, fs, h)

def spares.last(xs: Lists(), +f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), h: N.Call.spares(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}, N.Frames.last(xs, None{}))) -> Gc.Le(Pa.Last(xs, 0n), Len(fs)):
  match xs h:
    case Nil{} _:
      K.le.of_zero(Len(fs))
    case Con{+y, +rest} h:
      spares.go(rest, y, f, vs, fs, h)

# the frames below a call that gives no value to a frame are all its frames
def whole(c: Ss.Call, t: {Me.Takes(c) == False{} : Bool}) -> {Bl.Call.below(c) == S.Call.frames(c) : S.Frames()}:
  match c t:
    case Ss.Call.done{+v} _:
      {==}
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs} t:
      K.ft({Bl.Call.below(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}) == S.Call.frames(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}) : S.Frames()}, t)
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs} _:
      {==}
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs} _:
      {==}
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs} _:
      {==}
    case Ss.Call.eval{+v, +fs} _:
      {==}
    case Ss.Call.apply{+t, +f, +y, +fs} _:
      {==}
    case Ss.Call.call{+t, +q, +f, +y, +fs} _:
      {==}

def spared(c: Ss.Call, +xs: Lists(), h: N.Call.spares(c, N.Frames.last(xs, None{})), l: Gc.Le(Pa.Last(xs, 0n), Len(S.Call.frames(c)))) -> Gc.Le(Pa.Last(xs, 0n), Len(Bl.Call.below(c))):
  match c h:
    case Ss.Call.done{+v} _:
      l
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs} h:
      spares.last(xs, f, vs, fs, h)
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs} _:
      l
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs} _:
      l
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs} _:
      l
    case Ss.Call.eval{+v, +fs} _:
      l
    case Ss.Call.apply{+t, +f, +y, +fs} _:
      l
    case Ss.Call.call{+t, +q, +f, +y, +fs} _:
      l

# LEMMA. each watched frame waits below the call c, when c spares the last one
def below(+xs: Lists(), +c: Ss.Call, +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, +w: Nt.Wd, r: Rise(xs, 0n), h: N.Call.spares(c, N.Frames.last(xs, None{})), at: N.Watched.at(xs, m, y, shown, a, w, Len(S.Call.frames(c)))) -> Nw.Below(xs, Len(Bl.Call.below(c))):
  rise.below(xs, 0n, Len(Bl.Call.below(c)), r, spared(c, xs, h, Pa.some.le(xs, m, y, shown, a, w, Len(S.Call.frames(c)), at)))

# Along the way
# -------------

def below.points(xs: Lists(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, +n: Nat, h: Nw.Points(xs, m, a, w, n)) -> Nw.Below(xs, n):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{l, _}, r}:
      (l, below.points(rest, m, 1n+a, w, n, r))

# one block
def hop(+xs: Lists(), +ws0: Nat, +i: Nat, +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +d: Ss.Call, +w2: Nt.Wd, +n: Bl.Words(), +g: {Ss.Call.is_good(c) == True{} : Bool}, l: Nw.Below(xs, Len(Bl.Call.below(c))), +k: Gc.Le(List.length(&2, S.Frames(), xs), i), s: Me.Cells.moved(ws0, i, c, w, m, d, w2, n),
  p: Nw.Points(xs, m, 1n+ws0, w, Len(S.Call.frames(c)))) -> Nw.Points(xs, n, 1n+ws0, w2, Len(S.Call.frames(d))):
  match s:
    case Tuple{Tuple{+ss, Tuple{+bd, Tuple{+h, +e}}}, _}:
      Nw.go(xs, i, 1n+ws0, Len(Bl.Call.below(c)), Len(S.Call.frames(d)), ss, m, n, Bl.Call.under(c, m, w), w2, bd, e, k, h, Nw.under(c, xs, m, 1n+ws0, w, l, p, g))

# the watched frames xs of the lane at this pose: their words, and their trees
def Posed(+xs: Lists(), a: Me.Pose) -> Data:
  match a:
    case Me.Pose{+c, +w, +m, +s, +zs}:
      Gc.And({zs == Sw.Trees(xs) : Gc.Tree}, Gc.And({Ss.Call.is_good(c) == True{} : Bool}, Nw.Points(xs, m, 1n+Me.Space.list(s), w, Len(S.Call.frames(c)))))

def Lows(+xs: Lists(), a: Me.Pose) -> Data:
  Nw.Below(xs, Len(Bl.Call.below(Me.Pose.call(a))))

def count.trees(xs: Lists()) -> {Gc.Tree.count(Sw.Trees(xs)) == List.length(&2, S.Frames(), xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+fs, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(Sw.Trees(rest)), List.length(&2, S.Frames(), rest), count.trees(rest))

def like.list(s: S.Space, s2: S.Space, h: Tu.Space.like(s, s2)) -> {Me.Space.list(s2) == Me.Space.list(s) : Nat}:
  match s s2 h:
    case S.Space{+a, +b, +c, +d, +e, +f} S.Space{+a2, +b2, +c2, +d2, +e2, +f2} Tuple{_, Tuple{_, Tuple{g, _}}}:
      Equal.cong(Nat, Nat, n => Nat.sub(n, S.Watch.words()), c2, c, g)

def posed.hop(+xs: Lists(), a: Me.Pose, b: Me.Pose, l: Lows(xs, a), p: Posed(xs, a), s: Me.Stays(a, b), +g: {Ss.Call.is_good(Me.Pose.call(b)) == True{} : Bool}) -> Posed(xs, b):
  match a b l p s:
    case Me.Pose{+c, +w, +m, +s1, +zs} Me.Pose{+d, +w2, +n, +s2, +ys} l Tuple{+e, Tuple{+gc, +p}} Tuple{+k, Tuple{+y, v}}:
      (Equal.trans(Gc.Tree, ys, zs, Sw.Trees(xs), y, e), (g,
        %Equal.sym(Nat, Me.Space.list(s2), Me.Space.list(s1), like.list(s1, s2, k)) : Nw.Points(xs, n, 1n+_, w2, Len(S.Call.frames(d)))
        hop(xs, Me.Space.list(s1), Gc.Tree.count(zs), c, w, m, d, w2, n, gc, l, (%Equal.sym(Gc.Tree, zs, Sw.Trees(xs), e) : Gc.Le(List.length(&2, S.Frames(), xs), Gc.Tree.count(_)); %Equal.sym(Nat, Gc.Tree.count(Sw.Trees(xs)), List.length(&2, S.Frames(), xs), count.trees(xs)) : Gc.Le(List.length(&2, S.Frames(), xs), _); K.le.refl(List.length(&2, S.Frames(), xs))), v, p)))

# a call that gives no value to a frame spares them all
def lows.of(+xs: Lists(), a: Me.Pose, t: {Me.Takes(Me.Pose.call(a)) == False{} : Bool}, p: Posed(xs, a)) -> Lows(xs, a):
  match a t p:
    case Me.Pose{+c, +w, +m, +s, +zs} t Tuple{_, Tuple{_, p}}:
      %Equal.sym(S.Frames(), Bl.Call.below(c), S.Call.frames(c), whole(c, t)) : Nw.Below(xs, Len(_))
      below.points(xs, m, 1n+Me.Space.list(s), w, Len(S.Call.frames(c)), p)

def Rests(+k: Nat, +xs: Lists(), +d: Me.Pose) -> Data:
  Gc.Alt({k == 0n : Nat}, Lows(xs, d))

def rests(+k: Nat, +xs: Lists(), +d: Me.Pose, o: Gc.Alt({k == 0n : Nat}, {Me.Takes(Me.Pose.call(d)) == False{} : Bool}), p: Posed(xs, d)) -> Rests(k, xs, d):
  match o:
    case Inl{e}:
      Inl{e}
    case Inr{t}:
      Inr{lows.of(xs, d, t, p)}

# LEMMA
def way(n: Nat, +xs: Lists(), +bs: S.Blocks(), +a: Me.Pose, +b: Me.Pose, l: Rests(n, xs, a), +p: Posed(xs, a), h: Me.Blocks(n, bs, a, b)) -> Posed(xs, b):
  match n l h:
    case 0n _ e:
      %e : Posed(xs, _)
      p
    case 1n+(+k) Inl{e} _:
      K.zero.succ(Posed(xs, b), k, Equal.sym(Nat, 1n+k, 0n, e))
    case 1n+(+k) Inr{l} Tuple{+d, Tuple{Tuple{_, Tuple{s, o}}, Tuple{+g, r}}}:
      +q = {posed.hop(xs, a, d, l, p, s, g) : Posed(xs, d)}
      way(k, xs, bs, d, b, rests(k, xs, d, o, q), q, r)

# The state of the watched frames at the last call
# ------------------------------------------------

# the watched words begin behind the word that counts them
def Listed(+s: S.Space) -> Data:
  {1n+Me.Space.list(s) == S.Space.watch(s, 0n) : Nat}

def Base(s: S.Space) -> Nat:
  match s:
    case S.Space{_, _, base, _, _, _}:
      base

def listed.go(b: Nat, k: Nat, h: Gc.Le(1n+k, b)) -> {1n+Nat.sub(b, 1n+k) == Nat.add(Nat.sub(b, k), 0n) : Nat}:
  match b k h:
    case 0n +k h:
      K.ff({1n == Nat.add(Nat.sub(0n, k), 0n) : Nat}, h)
    case 1n+(+b) 0n _:
      %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : {1n+_ == 1n+Nat.add(b, 0n) : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, b, Nat.add(b, 0n), Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)))
    case 1n+(+b) 1n+(+k) h:
      listed.go(b, k, h)

def listed(s: S.Space, h: Gc.Le(S.Watch.words(), Base(s))) -> Listed(s):
  match s h:
    case S.Space{+a, +b, +c, +d, +e, +f} h:
      listed.go(c, 959n, h)

def likes(s: S.Space, t: S.Space, u: S.Space, h: Tu.Space.like(s, t), k: Tu.Space.like(t, u)) -> Tu.Space.like(s, u):
  match s t u h k:
    case S.Space{+a, +b, +c, +d, +e, +f} S.Space{+a2, +b2, +c2, +d2, +e2, +f2} S.Space{+a3, +b3, +c3, +d3, +e3, +f3} Tuple{h1, Tuple{h2, Tuple{h3, h4}}} Tuple{k1, Tuple{k2, Tuple{k3, k4}}}:
      (Equal.trans(Nat, a3, a2, a, k1, h1), (Equal.trans(Nat, b3, b2, b, k2, h2), (Equal.trans(Nat, c3, c2, c, k3, h3), Equal.trans(Nat, d3, d2, d, k4, h4))))

def like.refl(s: S.Space) -> Tu.Space.like(s, s):
  match s:
    case S.Space{+a, +b, +c, +d, +e, +f}:
      ({==}, ({==}, ({==}, {==})))

def Liked(a: Me.Pose, b: Me.Pose) -> Data:
  match a b:
    case Me.Pose{_, _, _, +s, _} Me.Pose{_, _, _, +t, _}:
      Tu.Space.like(s, t)

def liked.hop(a: Me.Pose, d: Me.Pose, b: Me.Pose, s: Me.Stays(a, d), h: Liked(d, b)) -> Liked(a, b):
  match a d b s h:
    case Me.Pose{+c1, +w1, +m1, +s1, +z1} Me.Pose{+c2, +w2, +m2, +s2, +z2} Me.Pose{+c3, +w3, +m3, +s3, +z3} Tuple{s, _} h:
      likes(s1, s2, s3, s, h)

def liked.refl(a: Me.Pose) -> Liked(a, a):
  match a:
    case Me.Pose{+c, +w, +m, +s, +z}:
      like.refl(s)

# LEMMA. the lane keeps its places over the whole way
def liked(n: Nat, +bs: S.Blocks(), +a: Me.Pose, +b: Me.Pose, h: Me.Blocks(n, bs, a, b)) -> Liked(a, b):
  match n h:
    case 0n e:
      %e : Liked(a, _)
      liked.refl(a)
    case 1n+(+k) Tuple{+d, Tuple{Tuple{_, Tuple{s, _}}, Tuple{_, r}}}:
      liked.hop(a, d, b, s, liked(k, bs, d, b, r))

def holds(xs: Lists(), +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, h: Sy.Watch.holds(Sw.Trees(xs), m, y, shown, a)) -> S.Watched.at(xs, m, y, shown, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, r}:
      (x, holds(rest, m, y, shown, 1n+a, r))

# LEMMA. The clause of the state for the watched frames, at the call of the pose
def watched(+xs: Lists(), +c: Ss.Call, +w: Nt.Wd, +m: Bl.Words(), +s: S.Space, +zs: Gc.Tree, +shown: Bl.Spots(), e: Listed(s), p: Posed(xs, Me.Pose{c, w, m, s, zs}), h: Sy.Watch.holds(zs, m, S.Space.lay(s), shown, S.Space.watch(s, 0n))) -> N.Watched.at(xs, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Len(S.Call.frames(c))):
  match p:
    case Tuple{z, Tuple{_, p}}:
      Nw.both(xs, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), w, Len(S.Call.frames(c)), holds(xs, m, S.Space.lay(s), shown, S.Space.watch(s, 0n), (%z : Sy.Watch.holds(_, m, S.Space.lay(s), shown, S.Space.watch(s, 0n)); h)), (%e : Nw.Points(xs, m, _, w, Len(S.Call.frames(c))); p))

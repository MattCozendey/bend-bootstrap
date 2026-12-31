# The frames that a lane watches are the same cells at the next call
# ==================================================================
#
# The state says of each watched word that it is the very word of the frames below the call (N.Watched.at), and not only that it has the same tree. A jump comes from the call c to the call d: Block.law says that the watched words
# moved as the frames did which waited below c (Same.cells of ./lanes_block.bend). So each watched word is again in the chain of the frames of d.
#
#   Points      the half of N.Watched.at that speaks of the words. The other half, what they hold, is S.Watched.at
#   next        from Points at c to Points at d. No watched frame may have got its value by c: such a frame is gone at d, and its entry with it (Below)
#   watched     so N.Watched.at at d, from S.Watched.at there

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl

def Lists() -> Data:
  List<&2, S.Frames()>

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def Points(xs: Lists(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, +n: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+fs, rest}:
      Gc.And(Gc.And(Gc.Le(Len(fs), n), {Nt.Mem.get(m, a) == N.Frame.down(Nat.sub(n, Len(fs)), m, w) : Nt.Wd}), Points(rest, m, 1n+a, w, n))

# each of the frames xs waits among the last b ones
def Below(xs: Lists(), +b: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+fs, rest}:
      Gc.And(Gc.Le(Len(fs), b), Below(rest, b))

# The two halves
# --------------

def points.of(xs: Lists(), +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, y, shown, a, w, n)) -> Points(xs, m, a, w, n):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{_, Tuple{l, e}}, r}:
      ((l, e), points.of(rest, m, y, shown, 1n+a, w, n, r))

def holds.of(xs: Lists(), +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, y, shown, a, w, n)) -> S.Watched.at(xs, m, y, shown, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{x, _}, r}:
      (x, holds.of(rest, m, y, shown, 1n+a, w, n, r))

def both(xs: Lists(), +m: Bl.Words(), +y: S.Lay, +shown: Bl.Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: S.Watched.at(xs, m, y, shown, a), p: Points(xs, m, a, w, n)) -> N.Watched.at(xs, m, y, shown, a, w, n):
  match xs h p:
    case Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, r} Tuple{Tuple{l, e}, q}:
      ((x, (l, e)), both(rest, m, y, shown, 1n+a, w, n, r, q))

# more of them
def Add(xs: Lists(), +a: Nat) -> Nat:
  match xs:
    case Nil{}:
      a
    case Con{_, rest}:
      Add(rest, 1n+a)

def points.app(xs: Lists(), +ys: Lists(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, +n: Nat, h: Points(xs, m, a, w, n), g: Points(ys, m, Add(xs, a), w, n)) -> Points(List.append(&2, S.Frames(), xs, ys), m, a, w, n):
  match xs h:
    case Nil{} _:
      g
    case Con{+fs, +rest} Tuple{x, r}:
      (x, points.app(rest, ys, m, 1n+a, w, n, r, g))

# The chain
# ---------

def down.add(i: Nat, +j: Nat, +m: Bl.Words(), +w: Nt.Wd) -> {N.Frame.down(j, m, N.Frame.down(i, m, w)) == N.Frame.down(Nat.add(i, j), m, w) : Nt.Wd}:
  match i:
    case 0n:
      {==}
    case 1n+(+p):
      down.add(p, j, m, N.Frame.next(m, w))

def sub.sub(k: Nat, b: Nat, d: Nat, h: Gc.Le(k, b), +g: Gc.Le(b, d)) -> {Nat.add(Nat.sub(d, b), Nat.sub(b, k)) == Nat.sub(d, k) : Nat}:
  match k b d h:
    case 0n +b0 +d0 _:
      %Equal.sym(Nat, Nat.sub(b0, 0n), b0, K.sub.zero(b0)) : {Nat.add(Nat.sub(d0, b0), _) == Nat.sub(d0, 0n) : Nat}
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : {Nat.add(Nat.sub(d0, b0), b0) == _ : Nat}
      Equal.trans(Nat, Nat.add(Nat.sub(d0, b0), b0), Nat.add(b0, Nat.sub(d0, b0)), d0, K.add.comm(Nat.sub(d0, b0), b0), K.le.sub(b0, d0, g))
    case 1n+(+x) 0n +d0 h:
      K.ff({Nat.add(Nat.sub(d0, 0n), Nat.sub(0n, 1n+x)) == Nat.sub(d0, 1n+x) : Nat}, h)
    case 1n+(+x) 1n+(+y) 0n _:
      K.ff({Nat.add(Nat.sub(0n, 1n+y), Nat.sub(1n+y, 1n+x)) == Nat.sub(0n, 1n+x) : Nat}, g)
    case 1n+(+x) 1n+(+y) 1n+(+z) h:
      sub.sub(x, y, z, h, g)

def At(ws: Bl.Words(), j: Nat) -> Nt.Wd:
  match ws j:
    case Nil{} _:
      Nt.Wd.none{}
    case Con{w, _} 0n:
      w
    case Con{_, rest} 1n+p:
      At(rest, p)

def downs.at(b: Nat, j: Nat, +m: Bl.Words(), +w: Nt.Wd, h: Gc.Le(j, b)) -> {At(Bl.Downs(b, m, w), j) == N.Frame.down(j, m, w) : Nt.Wd}:
  match b j h:
    case 0n 0n _:
      {==}
    case 0n 1n+(+p) h:
      K.ff({At(Bl.Downs(0n, m, w), 1n+p) == N.Frame.down(1n+p, m, w) : Nt.Wd}, h)
    case 1n+_ 0n _:
      {==}
    case 1n+(+q) 1n+(+p) h:
      downs.at(q, p, m, N.Frame.next(m, w), h)

def moved.at(b: Nat, j: Nat, +ss: Gw.Steps(), +m: Bl.Words(), +w: Nt.Wd, h: Gc.Le(j, b)) -> {At(Bl.Moved(ss, Bl.Downs(b, m, w)), j) == Gw.Steps.word(ss, N.Frame.down(j, m, w)) : Nt.Wd}:
  match b j h:
    case 0n 0n _:
      {==}
    case 0n 1n+(+p) h:
      K.ff({At(Bl.Moved(ss, Bl.Downs(0n, m, w)), 1n+p) == Gw.Steps.word(ss, N.Frame.down(1n+p, m, w)) : Nt.Wd}, h)
    case 1n+_ 0n _:
      {==}
    case 1n+(+q) 1n+(+p) h:
      moved.at(q, p, ss, m, N.Frame.next(m, w), h)

def Rest(ws: Bl.Words()) -> Bl.Words():
  match ws:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# From c to d
# -----------

# w: the word of the first frame that waited at c, v: that of the same frame at d
def one(+k: Nat, +b: Nat, +d: Nat, +ss: Gw.Steps(), +m: Bl.Words(), +n: Bl.Words(), +w: Nt.Wd, +w2: Nt.Wd, +kb: Gc.Le(k, b), +bd: Gc.Le(b, d), +e: {Bl.Downs(b, n, N.Frame.down(Nat.sub(d, b), n, w2)) == Bl.Moved(ss, Bl.Downs(b, m, w)) : Bl.Words()}) ->
  {Gw.Steps.word(ss, N.Frame.down(Nat.sub(b, k), m, w)) == N.Frame.down(Nat.sub(d, k), n, w2) : Nt.Wd}:
  +j = Nat.sub(b, k)
  +v = N.Frame.down(Nat.sub(d, b), n, w2)
  +jb = {K.sub.le(b, k) : Gc.Le(j, b)}
  %sub.sub(k, b, d, kb, bd) : {Gw.Steps.word(ss, N.Frame.down(j, m, w)) == N.Frame.down(_, n, w2) : Nt.Wd}
  Equal.trans(Nt.Wd, Gw.Steps.word(ss, N.Frame.down(j, m, w)), At(Bl.Moved(ss, Bl.Downs(b, m, w)), j), N.Frame.down(Nat.add(Nat.sub(d, b), j), n, w2), Equal.sym(Nt.Wd, At(Bl.Moved(ss, Bl.Downs(b, m, w)), j), Gw.Steps.word(ss, N.Frame.down(j, m, w)), moved.at(b, j, ss, m, w, jb)),
    Equal.trans(Nt.Wd, At(Bl.Moved(ss, Bl.Downs(b, m, w)), j), At(Bl.Downs(b, n, v), j), N.Frame.down(Nat.add(Nat.sub(d, b), j), n, w2), Equal.cong(Bl.Words(), Nt.Wd, z => At(z, j), Bl.Moved(ss, Bl.Downs(b, m, w)), Bl.Downs(b, n, v), Equal.sym(Bl.Words(), Bl.Downs(b, n, v), Bl.Moved(ss, Bl.Downs(b, m, w)), e)),
      Equal.trans(Nt.Wd, At(Bl.Downs(b, n, v), j), N.Frame.down(j, n, v), N.Frame.down(Nat.add(Nat.sub(d, b), j), n, w2), downs.at(b, j, n, v, jb), down.add(Nat.sub(d, b), j, n, w2))))

def go(xs: Lists(), i: Nat, +a: Nat, +b: Nat, +d: Nat, +ss: Gw.Steps(), +m: Bl.Words(), +n: Bl.Words(), +w: Nt.Wd, +w2: Nt.Wd, +bd: Gc.Le(b, d), +e: {Bl.Downs(b, n, N.Frame.down(Nat.sub(d, b), n, w2)) == Bl.Moved(ss, Bl.Downs(b, m, w)) : Bl.Words()},
  l: Gc.Le(List.length(&2, S.Frames(), xs), i), +h: {Hp.Mem.words(i, n, a) == Bl.Moved(ss, Hp.Mem.words(i, m, a)) : Bl.Words()}, p: Points(xs, m, a, w, b)) -> Points(xs, n, a, w2, d):
  match xs i l p:
    case Nil{} _ _ _:
      Unit{}
    case Con{+fs, +rest} 0n l _:
      K.ff(Points(Con{fs, rest}, n, a, w2, d), l)
    case Con{+fs, +rest} 1n+(+q) l Tuple{Tuple{+kb, +eq}, r}:
      ((K.le.trans(Len(fs), b, d, kb, bd), Equal.trans(Nt.Wd, Nt.Mem.get(n, a), Gw.Steps.word(ss, Nt.Mem.get(m, a)), N.Frame.down(Nat.sub(d, Len(fs)), n, w2), Equal.cong(Bl.Words(), Nt.Wd, z => At(z, 0n), Hp.Mem.words(1n+q, n, a), Bl.Moved(ss, Hp.Mem.words(1n+q, m, a)), h),
          (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(Nat.sub(b, Len(fs)), m, w), eq) : {Gw.Steps.word(ss, _) == N.Frame.down(Nat.sub(d, Len(fs)), n, w2) : Nt.Wd}; one(Len(fs), b, d, ss, m, n, w, w2, kb, bd, e)))),
        go(rest, q, 1n+a, b, d, ss, m, n, w, w2, bd, e, l, Equal.cong(Bl.Words(), Bl.Words(), z => Rest(z), Hp.Mem.words(1n+q, n, a), Bl.Moved(ss, Hp.Mem.words(1n+q, m, a)), h), r))

# The frames of the call c
# ------------------------

def over(k: Nat, b: Nat, h: Gc.Le(k, b)) -> {Nat.sub(1n+b, k) == 1n+Nat.sub(b, k) : Nat}:
  match k b h:
    case 0n +q _:
      %Equal.sym(Nat, Nat.sub(q, 0n), q, K.sub.zero(q)) : {1n+q == 1n+_ : Nat}
      {==}
    case 1n+(+p) 0n h:
      K.ff({Nat.sub(1n, 1n+p) == 1n+Nat.sub(0n, 1n+p) : Nat}, h)
    case 1n+(+p) 1n+(+q) h:
      over(p, q, h)

def more(xs: Lists(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, +b: Nat, l: Below(xs, b), p: Points(xs, m, a, w, 1n+b)) -> Points(xs, m, a, N.Frame.next(m, w), b):
  match xs l p:
    case Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Tuple{+k, r} Tuple{Tuple{_, e}, q}:
      ((k, (%over(Len(fs), b, k) : {Nt.Mem.get(m, a) == N.Frame.down(_, m, w) : Nt.Wd}; e)), more(rest, m, 1n+a, w, b, r, q))

def framed(vs: Fl.Val, +xs: Lists(), +f: Nt.Fn, +fs: S.Frames(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, l: Below(xs, Len(fs)), p: Points(xs, m, a, w, Len(S.Call.frames(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}))), g: {Ss.Way.suits(Fl.Way.frame{}, vs) == True{} : Bool}) ->
  Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, vs, fs}, m, w), Len(fs)):
  match vs p g:
    case Fl.Val.con{+x, +y} p _:
      more(xs, m, a, w, Len(fs), l, p)
    case Fl.Val.lab{+z0} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.lab{z0}, fs}, m, w), Len(fs)), g)
    case Fl.Val.rfl{} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.rfl{}, fs}, m, w), Len(fs)), g)
    case Fl.Val.opq{} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.opq{}, fs}, m, w), Len(fs)), g)
    case Fl.Val.tup{+z0, +z1, +z2} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.tup{z0, z1, z2}, fs}, m, w), Len(fs)), g)
    case Fl.Val.ctor{+z0, +z1} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.ctor{z0, z1}, fs}, m, w), Len(fs)), g)
    case Fl.Val.nat{+z0} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nat{z0}, fs}, m, w), Len(fs)), g)
    case Fl.Val.u32{+z0} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.u32{z0}, fs}, m, w), Len(fs)), g)
    case Fl.Val.word{+z0, +z1} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.word{z0, z1}, fs}, m, w), Len(fs)), g)
    case Fl.Val.odd{+z0} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.odd{z0}, fs}, m, w), Len(fs)), g)
    case Fl.Val.fun{+z0, +z1} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.fun{z0, z1}, fs}, m, w), Len(fs)), g)
    case Fl.Val.exp{+z0, +z1} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.exp{z0, z1}, fs}, m, w), Len(fs)), g)
    case Fl.Val.nil{} _ g:
      K.ff(Points(xs, m, a, Bl.Call.under(Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.nil{}, fs}, m, w), Len(fs)), g)

def under(c: Ss.Call, +xs: Lists(), +m: Bl.Words(), +a: Nat, +w: Nt.Wd, l: Below(xs, Len(Bl.Call.below(c))), p: Points(xs, m, a, w, Len(S.Call.frames(c))), +g: {Ss.Call.is_good(c) == True{} : Bool}) -> Points(xs, m, a, Bl.Call.under(c, m, w), Len(Bl.Call.below(c))):
  match c:
    case Ss.Call.done{+v}:
      p
    case Ss.Call.block{+f, Fl.Way.frame{}, +vs, +fs}:
      framed(vs, xs, f, fs, m, a, w, l, p, K.and.l(Ss.Way.suits(Fl.Way.frame{}, vs), Re.Val.is_good(vs, Re.Place.held{}), K.and.l(Ss.Way.suits(Fl.Way.frame{}, vs) && Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), g)))
    case Ss.Call.block{+f, Fl.Way.run{}, +vs, +fs}:
      p
    case Ss.Call.block{+f, Fl.Way.exp{}, +vs, +fs}:
      p
    case Ss.Call.block{+f, Fl.Way.fun{+d}, +vs, +fs}:
      p
    case Ss.Call.eval{+v, +fs}:
      p
    case Ss.Call.apply{+t, +f, +y, +fs}:
      p
    case Ss.Call.call{+t, +q, +f, +y, +fs}:
      p

# LEMMA. ws0: the word before the watched ones, i: how many of them the run keeps
def next(+xs: Lists(), +ws0: Nat, +i: Nat, +c: Ss.Call, +ws: Bl.Words(), +m: Bl.Words(), +d: Ss.Call, +us: Bl.Words(), +n: Bl.Words(), +g: {Ss.Call.is_good(c) == True{} : Bool}, l: Below(xs, Len(Bl.Call.below(c))), +k: Gc.Le(List.length(&2, S.Frames(), xs), i),
  s: Bl.Same.cells(ws0, i, c, ws, m, d, us, n), p: Points(xs, m, 1n+ws0, N.Call.word(c, ws), Len(S.Call.frames(c)))) -> Points(xs, n, 1n+ws0, N.Call.word(d, us), Len(S.Call.frames(d))):
  match s:
    case Tuple{+ss, Tuple{+bd, Tuple{+h, +e}}}:
      go(xs, i, 1n+ws0, Len(Bl.Call.below(c)), Len(S.Call.frames(d)), ss, m, n, Bl.Call.under(c, m, N.Call.word(c, ws)), N.Call.word(d, us), bd, e, k, h, under(c, xs, m, 1n+ws0, N.Call.word(c, ws), l, p, g))

# LEMMA. new: what the watched words hold at d. It is of the memory of now, and the jump shows it (J.Tracks of ./lanes_jumps.bend)
def watched(+xs: Lists(), +ws0: Nat, +i: Nat, +c: Ss.Call, +ws: Bl.Words(), +m: Bl.Words(), +d: Ss.Call, +us: Bl.Words(), +n: Bl.Words(), +y: S.Lay, +ks: Bl.Spots(), +y2: S.Lay, +ks2: Bl.Spots(), +g: {Ss.Call.is_good(c) == True{} : Bool}, l: Below(xs, Len(Bl.Call.below(c))),
  +k: Gc.Le(List.length(&2, S.Frames(), xs), i), s: Bl.Same.cells(ws0, i, c, ws, m, d, us, n), old: N.Watched.at(xs, m, y, ks, 1n+ws0, N.Call.word(c, ws), Len(S.Call.frames(c))), new: S.Watched.at(xs, n, y2, ks2, 1n+ws0)) -> N.Watched.at(xs, n, y2, ks2, 1n+ws0, N.Call.word(d, us), Len(S.Call.frames(d))):
  both(xs, n, y2, ks2, 1n+ws0, N.Call.word(d, us), Len(S.Call.frames(d)), new, next(xs, ws0, i, c, ws, m, d, us, n, g, l, k, s, points.of(xs, m, y, ks, 1n+ws0, N.Call.word(c, ws), Len(S.Call.frames(c)), old)))

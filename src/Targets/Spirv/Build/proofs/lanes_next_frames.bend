# The frames of the next call, from its word on
# =============================================
#
# lanes_chain.bend goes from a frame to the one below it. LEMMA down: so each part of the frames of a call is held by the word that N.Frame.down finds, and this is the same word in a memory that has the same cells. LEMMA word: the word of
# a call holds its frames.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_chain.bend as Ch
import ./lane_cells.bend as Ce

def Len(fs: S.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

def Joint(+us: S.Frames(), +gs: S.Frames()) -> S.Frames():
  List.append(&2, Fl.Frame, us, gs)

# the cells of the lay y are the same in m and k
def Sames(+m: H.Mem(), +k: H.Mem(), y: S.Lay) -> Data:
  match y:
    case S.Lay{+new, +old}:
      Gc.And(Hp.Spots.same(new, m, k), Hp.Spots.same(old, m, k))

def same.word(+a: Nat, +n: Nat, +m: H.Mem(), +k: H.Mem(), +ps: H.Spots(), +two: Gc.Le(2n, n), +s: Hp.Spots.same(ps, m, k), h: Gc.Spots.has(ps, a, n)) -> {Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}:
  match n two:
    case 0n two:
      K.ff({Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}, two)
    case 1n+0n two:
      K.ff({Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}, two)
    case 1n+(1n+(+c)) _:
      Kp.words.first(1n+c, m, k, 1n+a, K.le.of_zero(c), Kp.words.rest(1n+c, m, k, a, Kp.same.at(ps, m, k, a, 2n+c, s, h)))

def placed(+a: Nat, +n: Nat, +m: H.Mem(), +k: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +two: Gc.Le(2n, n), q: Sames(m, k, S.Lay{new, old}), +ss: Hp.Spots.same(shown, m, k), h: Ch.Placed(new, old, shown, a, n)) -> {Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}:
  match q h:
    case Tuple{s, _} Inl{h}:
      same.word(a, n, m, k, new, two, s, h)
    case Tuple{_, s} Inr{Inl{h}}:
      same.word(a, n, m, k, old, two, s, h)
    case _ Inr{Inr{h}}:
      same.word(a, n, m, k, shown, two, ss, h)

# the word below the first frame
def Below(+m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +fs: S.Frames(), +w: Nt.Wd) -> Data:
  Gc.And({N.Frame.next(k, w) == N.Frame.next(m, w) : Nt.Wd}, S.Holds(m, y, shown, Re.Frames.tree(fs), N.Frame.next(m, w)))

def below.of(y: S.Lay, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +fs: S.Frames(), +w: Nt.Wd, q: Sames(m, k, y), +ss: Hp.Spots.same(shown, m, k), h: Ch.Next(Re.Frames.tree(fs), m, y, shown, w)) -> Below(m, k, y, shown, fs, w):
  match y q h:
    case S.Lay{+new, +old} q Tuple{+a, Tuple{+o, Tuple{+n, Tuple{+e, Tuple{Tuple{_, +two}, Tuple{p, x}}}}}}:
      %Equal.sym(Nt.Wd, w, Ch.Frame.ptr(a, o), e) : Below(m, k, S.Lay{new, old}, shown, fs, _)
      (placed(a, n, m, k, new, old, shown, two, q, ss, p), x)

def below(+f: Fl.Frame, +fs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +q: Sames(m, k, y), +ss: Hp.Spots.same(shown, m, k), h: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w)) -> Below(m, k, y, shown, fs, w):
  below.of(y, m, k, shown, fs, w, q, ss, Ch.next(f, fs, m, y, shown, w, h))

def Down(+i: Nat, +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +gs: S.Frames(), +w: Nt.Wd) -> Data:
  Gc.And({N.Frame.down(i, k, w) == N.Frame.down(i, m, w) : Nt.Wd}, S.Holds(m, y, shown, Re.Frames.tree(gs), N.Frame.down(i, m, w)))

def down.on(+i: Nat, +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +gs: S.Frames(), +w: Nt.Wd, +e: {N.Frame.next(k, w) == N.Frame.next(m, w) : Nt.Wd}, h: Down(i, m, k, y, shown, gs, N.Frame.next(m, w))) -> Down(1n+i, m, k, y, shown, gs, w):
  match h:
    case Tuple{d, x}:
      ((%Equal.sym(Nt.Wd, N.Frame.next(k, w), N.Frame.next(m, w), e) : {N.Frame.down(i, k, _) == N.Frame.down(i, m, N.Frame.next(m, w)) : Nt.Wd}; d), x)

def Going(+us: S.Frames(), +gs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots()) -> Type:
  @+w: Nt.Wd -> S.Holds(m, y, shown, Re.Frames.tree(Joint(us, gs)), w) -> Down(Len(us), m, k, y, shown, gs, w)

def going(+us: S.Frames(), +gs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: Below(m, k, y, shown, Joint(us, gs), w), ih: Going(us, gs, m, k, y, shown)) -> Down(1n+Len(us), m, k, y, shown, gs, w):
  match h:
    case Tuple{+e, x}:
      down.on(Len(us), m, k, y, shown, gs, w, e, ih(N.Frame.next(m, w))(x))

# after the frames us
def down.go(us: S.Frames(), +gs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +q: Sames(m, k, y), +ss: Hp.Spots.same(shown, m, k), h: S.Holds(m, y, shown, Re.Frames.tree(Joint(us, gs)), w)) -> Down(Len(us), m, k, y, shown, gs, w):
  match us h:
    case Nil{} h:
      ({==}, h)
    case Con{+f, +rest} h:
      going(rest, gs, m, k, y, shown, w, below(f, Joint(rest, gs), m, k, y, shown, w, q, ss, h), +w2 => x => down.go(rest, gs, m, k, y, shown, w2, q, ss, x))

def len.app(us: S.Frames(), +gs: S.Frames()) -> {Len(Joint(us, gs)) == Nat.add(Len(us), Len(gs)) : Nat}:
  match us:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(Joint(rest, gs)), Nat.add(Len(rest), Len(gs)), len.app(rest, gs))

def sub.app(+us: S.Frames(), +gs: S.Frames()) -> {Nat.sub(Len(Joint(us, gs)), Len(gs)) == Len(us) : Nat}:
  %Equal.sym(Nat, Len(Joint(us, gs)), Nat.add(Len(us), Len(gs)), len.app(us, gs)) : {Nat.sub(_, Len(gs)) == Len(us) : Nat}
  %K.add.comm(Len(gs), Len(us)) : {Nat.sub(_, Len(gs)) == Len(us) : Nat}
  K.sub.add(Len(gs), Len(us))

# LEMMA. gs: the last ones of the frames js, which w holds
def down(+js: S.Frames(), +gs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +q: Sames(m, k, y), +ss: Hp.Spots.same(shown, m, k), on: N.On(js, gs), +h: S.Holds(m, y, shown, Re.Frames.tree(js), w)) -> Down(Nat.sub(Len(js), Len(gs)), m, k, y, shown, gs, w):
  match on:
    case Tuple{+us, +e}:
      %Equal.sym(S.Frames(), js, Joint(us, gs), e) : Down(Nat.sub(Len(_), Len(gs)), m, k, y, shown, gs, w)
      %Equal.sym(Nat, Nat.sub(Len(Joint(us, gs)), Len(gs)), Len(us), sub.app(us, gs)) : Down(_, m, k, y, shown, gs, w)
      down.go(us, gs, m, k, y, shown, w, q, ss, (%e : S.Holds(m, y, shown, Re.Frames.tree(_), w); h))

def still.on(+p: Nat, +fs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, h: Below(m, k, y, shown, fs, w), ih: @+w2: Nt.Wd -> S.Holds(m, y, shown, Re.Frames.tree(fs), w2) -> {N.Frame.down(p, k, w2) == N.Frame.down(p, m, w2) : Nt.Wd}) ->
  {N.Frame.down(1n+p, k, w) == N.Frame.down(1n+p, m, w) : Nt.Wd}:
  match h:
    case Tuple{+e, x}:
      %Equal.sym(Nt.Wd, N.Frame.next(k, w), N.Frame.next(m, w), e) : {N.Frame.down(p, k, _) == N.Frame.down(p, m, N.Frame.next(m, w)) : Nt.Wd}
      ih(N.Frame.next(m, w))(x)

# LEMMA. no more than all the frames down, the word is the same
def still(i: Nat, fs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, +q: Sames(m, k, y), +ss: Hp.Spots.same(shown, m, k), +le: Gc.Le(i, Len(fs)), h: S.Holds(m, y, shown, Re.Frames.tree(fs), w)) -> {N.Frame.down(i, k, w) == N.Frame.down(i, m, w) : Nt.Wd}:
  match i fs le h:
    case 0n _ _ _:
      {==}
    case 1n+(+p) Nil{} le _:
      K.ff({N.Frame.down(1n+p, k, w) == N.Frame.down(1n+p, m, w) : Nt.Wd}, le)
    case 1n+(+p) Con{+f, +rest} +le h:
      still.on(p, rest, m, k, y, shown, w, below(f, rest, m, k, y, shown, w, q, ss, h), +w2 => x => still(p, rest, m, k, y, shown, w2, q, ss, le, x))

# The word of a call
# ------------------

def count(zs: Gc.Tree, ws: H.Mem(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), h: S.Holds.all(m, y, shown, zs, ws)) -> {List.length(&2, Nt.Wd, ws) == Gc.Tree.count(zs) : Nat}:
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nt.Wd, more), Gc.Tree.count(rest), count(rest, more, m, y, shown, b))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Con{_, _} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Con{_, _} e:
      match e:

def at(xs: Gc.Tree, ws: H.Mem(), +z: Gc.Tree, +more: Gc.Tree, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), h: S.Holds.all(m, y, shown, Re.Trees.append(xs, Gc.Tree.con{z, more}), ws)) -> S.Holds(m, y, shown, z, Ce.At(xs, ws)):
  match xs ws h:
    case Gc.Tree.con{+x, +rest} Con{+w, +ws2} Tuple{_, b}:
      at(rest, ws2, z, more, m, y, shown, b)
    case Gc.Tree.nil{} Con{+w, _} Tuple{a, _}:
      a
    case Gc.Tree.leaf{_} Con{+w, _} Tuple{a, _}:
      a
    case Gc.Tree.cell{_, _, _} Con{+w, _} Tuple{a, _}:
      a
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.nil{} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} Nil{} e:
      match e:
    case Gc.Tree.cell{_, _, _} Nil{} e:
      match e:

# LEMMA
def word(+c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +ws: H.Mem(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +h: S.Holds.all(m, y, shown, Ss.Call.trees(c), ws)) -> S.Holds(m, y, shown, Re.Frames.tree(S.Call.frames(c)), N.Call.word(c, ws)):
  +h1 = {(%Ce.all.eq(c, good) : S.Holds.all(m, y, shown, _, ws); h) : S.Holds.all(m, y, shown, Ce.All(c), ws)}
  %Equal.sym(Nt.Wd, N.Call.word(c, ws), Ce.At(Ce.Xs(c), ws), Ce.word.at(c, ws, count(Ce.All(c), ws, m, y, shown, h1))) : S.Holds(m, y, shown, Re.Frames.tree(S.Call.frames(c)), _)
  at(Ce.Xs(c), ws, Re.Frames.tree(S.Call.frames(c)), Ce.Tail(Ce.Flag(c)), m, y, shown, h1)

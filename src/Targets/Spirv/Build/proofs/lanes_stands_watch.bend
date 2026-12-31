# The watched frames of a lane, as one list of trees
# ===================================================
#
# N.Watched.at says of each word of the list that it holds the frames that it is for: with or without arrays, by itself. Bl.Lane.tight asks for one list of trees ys that all these words hold, and which is that of the frames but for the
# arrays, of one directory. LEMMA watched. The arrays of a memory have one directory (Ah.dir.of.same), so the words can be taken together.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lane_called.bend as Lc

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Trees(xs: List<&2, S.Frames()>) -> Gc.Tree:
  match xs:
    case Nil{}:
      Gc.Tree.nil{}
    case Con{fs, rest}:
      Gc.Tree.con{Re.Frames.tree(fs), Trees(rest)}

# the words from a on hold the trees ys, which are zs but for the arrays
def Seen(+zs: Gc.Tree, +n: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And({Gc.Tree.count(ys) == n : Nat}, Gc.And(Bl.Stands(zs, ys, m), Sh.Sees.list(ys, m, new, old, ks, a))))

def At(+x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Ah.Stand.of(Sh.Sees.at(x, m, new, old, ks, Gc.At.word{w}), z => Sh.Sees.at(z, m, new, old, ks, Gc.At.word{w}), m, x)

def stands.same(+x: Gc.Tree, +zs: Gc.Tree, +ys: Gc.Tree, +m: Words(), h: Bl.Stands(zs, ys, m)) -> Bl.Stands(Gc.Tree.con{x, zs}, Gc.Tree.con{x, ys}, m):
  match h:
    case Inl{e}:
      Inl{Equal.cong(Gc.Tree, Gc.Tree, t => Gc.Tree.con{x, t}, zs, ys, e)}
    case Inr{(+ds, (d, r))}:
      Inr{(ds, (d, (Ah.rep.refl(ds, x), r)))}

def stands.rep(+x: Gc.Tree, +y: Gc.Tree, +zs: Gc.Tree, +ys: Gc.Tree, +m: Words(), +ds: List<&2, A.Blk>, +d: Ah.Dir.of(m, ds), r: A.Rep(ds, x, y), h: Bl.Stands(zs, ys, m)) -> Bl.Stands(Gc.Tree.con{x, zs}, Gc.Tree.con{y, ys}, m):
  match h:
    case Inl{e}:
      Inr{(ds, (d, (r, (%e : A.Rep(ds, zs, _); Ah.rep.refl(ds, zs)))))}
    case Inr{(+es, (+d2, r2))}:
      Inr{(ds, (d, (r, (%Equal.sym(List<&2, A.Blk>, ds, es, Ah.dir.of.same(m, ds, es, d, d2)) : A.Rep(_, zs, ys); r2))))}

def seen.con(+x: Gc.Tree, +zs: Gc.Tree, +n: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: At(x, m, new, old, ks, Nt.Mem.get(m, a)), t: Seen(zs, n, m, new, old, ks, 1n+a)) -> Seen(Gc.Tree.con{x, zs}, 1n+n, m, new, old, ks, a):
  match h t:
    case Inl{g} Tuple{+ys, Tuple{+e, Tuple{sd, se}}}:
      (Gc.Tree.con{x, ys}, (Equal.cong(Nat, Nat, k => 1n+k, Gc.Tree.count(ys), n, e), (stands.same(x, zs, ys, m, sd), (g, se))))
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, g}}}}} Tuple{+ys, Tuple{+e, Tuple{sd, se}}}:
      (Gc.Tree.con{y, ys}, (Equal.cong(Nat, Nat, k => 1n+k, Gc.Tree.count(ys), n, e), (stands.rep(x, y, zs, ys, m, ds, d, r, sd), (g, se))))

# LEMMA
def watched(xs: List<&2, S.Frames()>, +m: Words(), +new: Spots(), +old: Spots(), +shown: Spots(), +qs: Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, S.Lay{new, old}, shown, a, w, n)) -> Seen(Trees(xs), List.length(&2, S.Frames(), xs), m, new, old, Lc.Wide(shown, qs), a):
  match xs h:
    case Nil{} _:
      (Gc.Tree.nil{}, ({==}, (Inl{{==}}, Unit{})))
    case Con{+fs, +rest} Tuple{Tuple{g, _}, t}:
      seen.con(Re.Frames.tree(fs), Trees(rest), List.length(&2, S.Frames(), rest), m, new, old, Lc.Wide(shown, qs), a, Lc.word(Re.Frames.tree(fs), m, new, old, shown, qs, Nt.Mem.get(m, a), g), watched(rest, m, new, old, shown, qs, 1n+a, w, n, t))

# How many they are
# -----------------

def Len(xs: List<&2, S.Frames()>) -> Nat:
  List.length(&2, S.Frames(), xs)

def count.own(own: Maybe<&2, S.Own>, b: Bool, +rest: List<&2, S.Frames()>) -> {Len(S.Watched.own(own, b, rest)) == Nat.add(S.Own.count(own), Len(rest)) : Nat}:
  match own b:
    case None{} _:
      {==}
    case Some{S.Own{_, S.Offer{_, _}, _}} True{}:
      {==}
    case Some{S.Own{_, S.Offer{_, _}, _}} False{}:
      {==}

def count.entries(es: List<&2, S.Entry>, +rest: List<&2, S.Frames()>) -> {Len(S.Watched.entries(es, rest)) == Nat.add(List.length(&2, S.Entry, es), Len(rest)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{_, +more}:
      Equal.cong(Nat, Nat, k => 1n+k, Len(S.Watched.entries(more, rest)), Nat.add(List.length(&2, S.Entry, more), Len(rest)), count.entries(more, rest))

def count.noted(xs: List<&2, S.Noted>) -> {Len(S.Watched.noted(xs)) == List.length(&2, S.Noted, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, +rest}:
      Equal.cong(Nat, Nat, k => 1n+k, Len(S.Watched.noted(rest)), List.length(&2, S.Noted, rest), count.noted(rest))

# LEMMA
def count(+own: Maybe<&2, S.Own>, +b: Bool, +es: List<&2, S.Entry>, +xs: List<&2, S.Noted>) -> {Len(S.Watched.own(own, b, S.Watched.entries(es, S.Watched.noted(xs)))) == N.Task.count(own, es, xs) : Nat}:
  +o = S.Own.count(own)
  +n = List.length(&2, S.Entry, es)
  +k = List.length(&2, S.Noted, xs)
  +t = S.Watched.noted(xs)
  %Equal.sym(Nat, Nat.add(Nat.add(o, n), k), Nat.add(o, Nat.add(n, k)), K.add.assoc(o, n, k)) : {Len(S.Watched.own(own, b, S.Watched.entries(es, t))) == _ : Nat}
  %count.noted(xs) : {Len(S.Watched.own(own, b, S.Watched.entries(es, t))) == Nat.add(o, Nat.add(n, _)) : Nat}
  %count.entries(es, t) : {Len(S.Watched.own(own, b, S.Watched.entries(es, t))) == Nat.add(o, _) : Nat}
  count.own(own, b, S.Watched.entries(es, t))

# Each of the trees is that of a frame, as ./lanes_block.bend asks it
def Frames.only(zs: Gc.Tree) -> Data:
  match zs:
    case Gc.Tree.nil{}:
      Unit
    case Gc.Tree.con{Gc.Tree.cell{t, _, _}, rest}:
      Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, Frames.only(rest))
    case _:
      Empty

def frames.only(xs: List<&2, S.Frames()>) -> Frames.only(Trees(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Nil{}, +rest}:
      ({==}, frames.only(rest))
    case Con{Con{Fl.Frame{_, _}, _}, +rest}:
      ({==}, frames.only(rest))

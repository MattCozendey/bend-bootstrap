# What is shown stays, in another memory
# ======================================
#
# For ./lanes_rest.bend: n is the memory m after others have written, with the same words in the shown cells and the bottom frame. LEMMA shown: a word that was the same tree for all still is. LEMMA down: the way down a
# chain of frames is the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N

def Lay.none() -> S.Lay:
  S.Lay{Nil{}, Nil{}}

# the bottom frame is the same
def Low(+m: H.Mem(), +n: H.Mem()) -> Data:
  {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : List<&2, Nt.Wd>}

def keeps(+m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), same: Hp.Spots.same(shown, m, n), low: Low(m, n), more: Hp.Spots.more(shown, shown2)) -> H.Keeps(m, Lay.none(), shown, n, Lay.none(), shown2):
  ((Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), low)))), (same, more))

# LEMMA. e: the word itself is the same
def shown(+m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +shown2: H.Spots(), +z: Gc.Tree, +a: Nat, same: Hp.Spots.same(shown, m, n), low: Low(m, n), more: Hp.Spots.more(shown, shown2), +e: {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}, h: S.Holds.shown(m, shown, z, a)) ->
  S.Holds.shown(n, shown2, z, a):
  match h:
    case Tuple{+no, p}:
      %Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), e) : Gc.And({Gc.Wd.is_arr(_) == False{} : Bool}, S.Holds(n, Lay.none(), shown2, z, _))
      (no, Inl{H.keep.plain(m, Lay.none(), shown, n, Lay.none(), shown2, z, Nt.Mem.get(m, a), keeps(m, n, shown, shown2, same, low, more), H.shown.plain(m, shown, z, Nt.Mem.get(m, a), no, p))})

# Down the frames
# ---------------

def Held(+fs: S.Frames(), +m: H.Mem(), +shown: H.Spots(), +w: Nt.Wd) -> Data:
  S.Holds.at(Rl.Frames.tree(fs), m, Nil{}, Nil{}, shown, Gc.At.word{w})

def no.leaf(fs: S.Frames(), +v: Gc.Tree, +m: H.Mem(), +a: Nat, h: Gc.Holds.leaves(Gc.Tree.con{Rl.Frames.tree(fs), v}, m, a)) -> Empty:
  match fs h:
    case Nil{} h:
      h
    case Con{Fl.Frame{_, _}, _} h:
      h

# the frame below: the same word in both, and it holds the frames below
def Below(+fs: S.Frames(), +m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +w: Nt.Wd) -> Data:
  Gc.And({N.Frame.next(n, w) == N.Frame.next(m, w) : Nt.Wd}, Held(fs, m, shown, N.Frame.next(m, w)))

def below(+f: Nt.Fn, +vs: Fl.Val, +fs: S.Frames(), +m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +w: Nt.Wd, +same: Hp.Spots.same(shown, m, n),
  h: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Rl.Frames.tree(fs), Rl.Val.tree(vs, True{})}}, m, Nil{}, Nil{}, shown, w)) -> Below(fs, m, n, shown, w):
  match h:
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inl{Tuple{no, _}}}}}}}:
      match no:
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inl{Tuple{no, _}}}}}}}}:
      match no:
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inr{Inl{Tuple{+has, Tuple{_, Tuple{_, Tuple{t, _}}}}}}}}}}}}:
      +k = Gc.Tree.count(Rl.Val.tree(vs, True{}))
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Below(fs, m, n, shown, _)
      (Kp.words.first(1n+k, m, n, 1n+a, K.le.of_zero(k), Kp.words.rest(1n+k, m, n, a, Kp.same.at(shown, m, n, a, 2n+k, same, has))), t)
    case Tuple{+a, Tuple{+o, Tuple{+e, Tuple{_, Tuple{_, Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, t}}}}}}}}}}}}}:
      Empty.absurd(Below(fs, m, n, shown, w), no.leaf(fs, Rl.Val.tree(vs, True{}), m, 1n+a, t))

def down.on(+i: Nat, +m: H.Mem(), +n: H.Mem(), +w: Nt.Wd, +fs: S.Frames(), +shown: H.Spots(), h: Below(fs, m, n, shown, w), next: @+x: Nt.Wd -> Held(fs, m, shown, x) -> {N.Frame.down(i, n, x) == N.Frame.down(i, m, x) : Nt.Wd}) ->
  {N.Frame.down(i, n, N.Frame.next(n, w)) == N.Frame.down(i, m, N.Frame.next(m, w)) : Nt.Wd}:
  match h:
    case Tuple{+e, r}:
      %Equal.sym(Nt.Wd, N.Frame.next(n, w), N.Frame.next(m, w), e) : {N.Frame.down(i, n, _) == N.Frame.down(i, m, N.Frame.next(m, w)) : Nt.Wd}
      next(N.Frame.next(m, w))(r)

# LEMMA
def down(i: Nat, fs: S.Frames(), +m: H.Mem(), +n: H.Mem(), +shown: H.Spots(), +w: Nt.Wd, +same: Hp.Spots.same(shown, m, n), le: Gc.Le(i, List.length(&2, Fl.Frame, fs)), h: Held(fs, m, shown, w)) -> {N.Frame.down(i, n, w) == N.Frame.down(i, m, w) : Nt.Wd}:
  match i fs le h:
    case 0n _ _ _:
      {==}
    case 1n++p Nil{} le _:
      K.ff({N.Frame.down(1n+p, n, w) == N.Frame.down(1n+p, m, w) : Nt.Wd}, le)
    case 1n++p Con{Fl.Frame{+f, +vs}, +rest} +le h:
      down.on(p, m, n, w, rest, shown, below(f, vs, rest, m, n, shown, w, same, H.points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Rl.Frames.tree(rest), Rl.Val.tree(vs, True{})}}, m, Nil{}, Nil{}, shown, w, h)),
        +x => r => down(p, rest, m, n, shown, x, same, le, r))

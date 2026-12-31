import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/refs.bend as Rf
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa

# A pointer is copied
# ===================
#
# A lane that goes on in place of another one (Adopt of ../../Machine/group.bend) reads pointers to frames from a place that everybody can read, and writes them where it watches its own frames. The words then hold the
# same trees for this lane.

def Froms() -> Data:
  List<&2, Nat>

# the word at each place of ps holds the frames of xs, for everybody
def Shown.at(xs: List<&2, S.Frames()>, ps: Froms(), +m: H.Mem(), +shown: H.Spots()) -> Data:
  match xs ps:
    case Nil{} Nil{}:
      Unit
    case Con{+fs, rest} Con{+p, more}:
      Gc.And(S.Holds.shown(m, shown, Re.Frames.tree(fs), p), Shown.at(rest, more, m, shown))
    case Nil{} Con{_, _}:
      Empty
    case Con{_, _} Nil{}:
      Empty

# the writes: these words, from the place b on
def Copies(ps: Froms(), +m: H.Mem(), +b: Nat) -> List<&2, S.Put>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{S.Put{b, Nt.Mem.get(m, p)}, Copies(rest, m, 1n+b)}

# n has them there
def Gets(ps: Froms(), +m: H.Mem(), +n: H.Mem(), +b: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And({Nt.Mem.get(n, b) == Nt.Mem.get(m, p) : Nt.Wd}, Gets(rest, m, n, 1n+b))

# no write is to a word before the first one
def misses(ps: Froms(), +m: H.Mem(), +b: Nat, +c: Nat, +h: Gc.Le(1n+c, b)) -> Wa.Miss(Copies(ps, m, b), c):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Wa.ne.above(c, b, h), misses(rest, m, 1n+b, c, K.le.succ(1n+c, b, h)))

# LEMMA: each write stays
def gets(ps: Froms(), +m: H.Mem(), +m1: H.Mem(), +b: Nat) -> Gets(ps, m, S.Puts.on(Copies(ps, m, b), m1), b):
  match ps:
    case Nil{}:
      Unit{}
    case Con{+p, +rest}:
      +x = Nt.Mem.get(m, p)
      +m2 = {Nt.Wds.set(m1, b, x) : H.Mem()}
      (Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(Copies(rest, m, 1n+b), m2), b), Nt.Mem.get(m2, b), x, Wa.get.other(Copies(rest, m, 1n+b), m2, b, misses(rest, m, 1n+b, b, K.le.refl(1n+b))), M.get.same(m1, b, x)),
        gets(rest, m, m2, 1n+b))

# LAW: THE COPIES HOLD THE SAME TREES, in any memory that keeps what is shown
def copied(xs: List<&2, S.Frames()>, ps: Froms(), +m: H.Mem(), +n: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), +b: Nat, +k: H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown), g: Gets(ps, m, n, b), h: Shown.at(xs, ps, m, shown)) -> S.Watched.at(xs, n, S.Lay{new, old}, shown, b):
  match xs ps g h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Con{+p, +more} Tuple{+e, es} Tuple{(+no, +hp), hs}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, b), Nt.Mem.get(m, p), e) : S.Holds(n, S.Lay{new, old}, shown, Re.Frames.tree(fs), _);
        Inl{H.keep.plain(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown, Re.Frames.tree(fs), Nt.Mem.get(m, p), k, H.shown.plain(m, shown, Re.Frames.tree(fs), Nt.Mem.get(m, p), no, hp))}),
        copied(rest, more, m, n, new, old, shown, 1n+b, k, es, hs))
    case Nil{} Con{_, _} _ x:
      Empty.absurd(S.Watched.at(Nil{}, n, S.Lay{new, old}, shown, b), x)
    case Con{+fs, +rest} Nil{} _ x:
      Empty.absurd(S.Watched.at(Con{fs, rest}, n, S.Lay{new, old}, shown, b), x)

def end.nil(ps: H.Spots()) -> {List.append(&2, Gc.Spot, ps, Nil{}) == ps : H.Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(H.Spots(), H.Spots(), z => Con{x, z}, List.append(&2, Gc.Spot, rest, Nil{}), rest, end.nil(rest))

def nil.more(+ps: H.Spots()) -> Hp.Spots.more(Nil{}, ps):
  (ps, Equal.sym(H.Spots(), List.append(&2, Gc.Spot, ps, Nil{}), ps, end.nil(ps)))

# a memory that keeps what the lane has keeps what is shown
def bare(+m: H.Mem(), +n: H.Mem(), +new: H.Spots(), +old: H.Spots(), +shown: H.Spots(), k: H.Keeps(m, S.Lay{new, old}, shown, n, S.Lay{new, old}, shown)) -> H.Keeps(m, S.Lay{Nil{}, Nil{}}, shown, n, S.Lay{new, old}, shown):
  match k:
    case ((_, (_, (_, (_, +e)))), +more):
      ((Unit{}, (Unit{}, (nil.more(new), (nil.more(old), e)))), more)

# the writes are where the lane watches frames: b is the word before the first of them
def inside(ps: Froms(), +m: H.Mem(), +b: Nat, +i: Nat, +h: Gc.Le(Nat.add(List.length(&2, Nat, ps), i), 959n)) -> S.Puts.in(Copies(ps, m, 1n+Nat.add(i, b)), [Gc.Spot{b, 960n}]):
  match ps:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (Inl{(Li.le([b, i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), Li.le([b, i, List.length(&2, Nat, rest)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}, Li.E.k{959n}}], Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{960n}, Li.E.v{0n}}, (h, Unit{}), {==}))},
        inside(rest, m, b, 1n+i, (%Equal.sym(Nat, Nat.add(List.length(&2, Nat, rest), 1n+i), 1n+Nat.add(List.length(&2, Nat, rest), i), K.add.succ(List.length(&2, Nat, rest), i)) : Gc.Le(_, 959n); h)))

def sub.none(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def in.area(+ps: Froms(), +m: H.Mem(), +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +few: Gc.Le(List.length(&2, Nat, ps), 959n)) -> S.Puts.in(Copies(ps, m, 1n+b), Wa.Area(S.Space{start, lim, Nat.add(960n, b), old, r, y})):
  %Equal.sym(Nat, Nat.sub(b, 0n), b, sub.none(b)) : S.Puts.in(Copies(ps, m, 1n+b), [Gc.Spot{_, S.Watch.words()}])
  inside(ps, m, b, 0n, (%Equal.sym(Nat, Nat.add(List.length(&2, Nat, ps), 0n), List.length(&2, Nat, ps), K.add.zero(List.length(&2, Nat, ps))) : Gc.Le(_, 959n); few))

# LAW: a lane that copies the words from ps on to its watched words watches these frames. The base of its memory is the word 960 + b
def watches(+l: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +lane: Nat, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +new: H.Spots(), +olds: H.Spots(), +xs: List<&2, S.Frames()>, +ps: Froms(),
    +e: A.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{new, olds}}), +fine: S.Cells.fine(l, S.Cells{m, shown, notes, ss}), +few: Gc.Le(List.length(&2, Nat, ps), 959n), h: Shown.at(xs, ps, m, shown)) ->
    S.Watched.at(xs, S.Puts.on(Copies(ps, m, 1n+b), m), S.Lay{new, olds}, shown, 1n+b):
  +vs = {Copies(ps, m, 1n+b) : List<&2, S.Put>}
  copied(xs, ps, m, S.Puts.on(vs, m), new, olds, shown, 1n+b,
    bare(m, S.Puts.on(vs, m), new, olds, shown, Wa.keeps(l, m, shown, notes, ss, lane, S.Space{start, lim, Nat.add(960n, b), old, r, S.Lay{new, olds}}, e, fine, vs, in.area(ps, m, start, lim, b, old, r, S.Lay{new, olds}, few))),
    gets(ps, m, m, 1n+b), h)

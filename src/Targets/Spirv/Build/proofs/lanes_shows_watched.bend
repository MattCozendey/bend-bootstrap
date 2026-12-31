# lanes: what a lane watches stays when it shows
# ==============================================
#
# The lane keeps the words of the frames that its offers wait for, and each must be the very word in the chain of frames of the call (N.Watched.at). The records are behind all its cells, so no word of the chain is new
# (down), and then all cells are shown where they are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_shows_holds.bend as Sh

# The chain of frames
# -------------------

# the cells in reach are the same in m and k
def Sames(+m: H.Mem(), +k: H.Mem(), +new: H.Spots(), +old: H.Spots()) -> Data:
  Gc.And(Hp.Spots.same(new, m, k), Hp.Spots.same(old, m, k))

# the word below the first frame is the same in both, and holds the other frames
def Below(+m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +rest: S.Frames(), +a: Nat) -> Data:
  Hp.Ex(H.Spots(), new => Hp.Ex(H.Spots(), old => Gc.And(Sames(m, k, new, old), Gc.And({Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}, S.Holds.at(Re.Frames.tree(rest), m, new, old, shown, Gc.At.word{Nt.Mem.get(m, 1n+a)})))))

def Cell(+f: Nt.Fn, +vs: Fl.Val, +rest: S.Frames()) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}

# the second word of a cell with two words or more
def second(+c: Nat, +m: H.Mem(), +k: H.Mem(), +a: Nat, s: {Hp.Mem.words(2n+c, k, a) == Hp.Mem.words(2n+c, m, a) : H.Mem()}) -> {Nt.Mem.get(k, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}:
  Kp.words.first(1n+c, m, k, 1n+a, K.le.of_zero(c), Kp.words.rest(1n+c, m, k, a, s))

def list(+f: Nt.Fn, +vs: Fl.Val, +rest: S.Frames(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +new: H.Spots(), +old: H.Spots(), +a: Nat, +q: Sames(m, k, new, old), s: {Hp.Mem.words(Gc.Tree.count(Cell(f, vs, rest)), k, a) == Hp.Mem.words(Gc.Tree.count(Cell(f, vs, rest)), m, a) : H.Mem()},
  h: S.Holds.at(Cell(f, vs, rest), m, new, old, shown, Gc.At.list{a})) -> Below(m, k, shown, rest, a):
  (_, (b, _)) = h
  (new, (old, (q, (second(Gc.Tree.count(Re.Val.tree(vs, True{})), m, k, a, s), b))))

def nobody(+f: Nt.Fn, +vs: Fl.Val, rest: S.Frames(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +a: Nat, h: Gc.Holds.leaves(Cell(f, vs, rest), m, a)) -> Below(m, k, shown, rest, a):
  match rest h:
    case Nil{} Tuple{_, Tuple{_, e}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Tuple{_, Tuple{_, e}}:
      match e:

def step(+f: Nt.Fn, +vs: Fl.Val, +rest: S.Frames(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +new: H.Spots(), +old: H.Spots(), +a: Nat, q: Sames(m, k, new, old), +ss: Hp.Spots.same(shown, m, k), h: H.Where(Nt.Cell.frame{}, Cell(f, vs, rest), m, new, old, shown, a)) -> Below(m, k, shown, rest, a):
  (+sn, +so) = q
  match h:
    case Inl{Tuple{+has, kids}}:
      list(f, vs, rest, m, k, shown, new, old, a, (sn, so), Kp.same.at(new, m, k, a, Gc.Tree.count(Cell(f, vs, rest)), sn, has), kids)
    case Inr{Inl{Tuple{+has, kids}}}:
      list(f, vs, rest, m, k, shown, Nil{}, Gc.Spots.gen(old, a), a, (Unit{}, Kp.same.gen(old, a, m, k, so)), Kp.same.at(old, m, k, a, Gc.Tree.count(Cell(f, vs, rest)), so, has), kids)
    case Inr{Inr{Inl{Tuple{+has, Tuple{_, kids}}}}}:
      list(f, vs, rest, m, k, shown, Nil{}, Nil{}, a, (Unit{}, Unit{}), Kp.same.at(shown, m, k, a, Gc.Tree.count(Cell(f, vs, rest)), ss, has), kids)
    case Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, lv}}}}}}:
      nobody(f, vs, rest, m, k, shown, a, lv)

def Down(+i: Nat, +m: H.Mem(), +k: H.Mem(), +w: Nt.Wd) -> Data:
  {N.Frame.down(i, k, w) == N.Frame.down(i, m, w) : Nt.Wd}

def next(+i: Nat, +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +rest: S.Frames(), +a: Nat, +o: Bool, h: Below(m, k, shown, rest, a),
  ih: @+new: H.Spots() -> @+old: H.Spots() -> Sames(m, k, new, old) -> @+w: Nt.Wd -> S.Holds.at(Re.Frames.tree(rest), m, new, old, shown, Gc.At.word{w}) -> Down(i, m, k, w)) -> Down(1n+i, m, k, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}):
  (+new, (+old, (q, (+e, b)))) = h
  %Equal.sym(Nt.Wd, Nt.Mem.get(k, 1n+a), Nt.Mem.get(m, 1n+a), e) : {N.Frame.down(i, k, _) == N.Frame.down(i, m, Nt.Mem.get(m, 1n+a)) : Nt.Wd}
  ih(new, old, q, Nt.Mem.get(m, 1n+a), b)

def frame(+i: Nat, +f: Nt.Fn, +vs: Fl.Val, +rest: S.Frames(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +new: H.Spots(), +old: H.Spots(), +w: Nt.Wd, q: Sames(m, k, new, old), +ss: Hp.Spots.same(shown, m, k), h: H.Points(Nt.Cell.frame{}, False{}, Cell(f, vs, rest), m, new, old, shown, w),
  ih: @+new: H.Spots() -> @+old: H.Spots() -> Sames(m, k, new, old) -> @+w: Nt.Wd -> S.Holds.at(Re.Frames.tree(rest), m, new, old, shown, Gc.At.word{w}) -> Down(i, m, k, w)) -> Down(1n+i, m, k, w):
  (+a, (+o, (+e, (_, (_, wh))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}, e) : Down(1n+i, m, k, _)
  next(i, m, k, shown, rest, a, o, step(f, vs, rest, m, k, shown, new, old, a, q, ss, wh), ih)

# LEMMA: the chain of the frames fs from w on is the same in k
def down(i: Nat, fs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +new: H.Spots(), +old: H.Spots(), +w: Nt.Wd, q: Sames(m, k, new, old), +ss: Hp.Spots.same(shown, m, k), +le: Gc.Le(i, List.length(&2, Fl.Frame, fs)),
  h: S.Holds.at(Re.Frames.tree(fs), m, new, old, shown, Gc.At.word{w})) -> Down(i, m, k, w):
  match i fs:
    case 0n _:
      {==}
    case 1n+(+p) Nil{}:
      K.ff(Down(1n+p, m, k, w), le)
    case 1n+(+p) Con{Fl.Frame{+f, +vs}, +rest}:
      frame(p, f, vs, rest, m, k, shown, new, old, w, q, ss, H.points(Nt.Cell.frame{}, False{}, Cell(f, vs, rest), m, new, old, shown, w, h),
        +new2 => +old2 => q2 => +w2 => h2 => down(p, rest, m, k, shown, new2, old2, w2, q2, ss, le, h2))

# The watched frames
# ------------------

def Spots.of(+m: H.Mem(), +k: H.Mem(), y: S.Lay) -> Data:
  match y:
    case S.Lay{new, old}:
      Sames(m, k, new, old)

def keeps.same(+m: H.Mem(), +k: H.Mem(), y: S.Lay, +shown: H.Spots(), +shown2: H.Spots(), y2: S.Lay, h: H.Keeps(m, y, shown, k, y2, shown2)) -> Gc.And(Spots.of(m, k, y), Hp.Spots.same(shown, m, k)):
  match y y2 h:
    case S.Lay{_, _} S.Lay{_, _} Tuple{Tuple{sn, Tuple{so, _}}, Tuple{ss, _}}:
      ((sn, so), ss)

def chain(+i: Nat, +fs: S.Frames(), +m: H.Mem(), +k: H.Mem(), y: S.Lay, +shown: H.Spots(), +w: Nt.Wd, q: Spots.of(m, k, y), +ss: Hp.Spots.same(shown, m, k), +le: Gc.Le(i, List.length(&2, Fl.Frame, fs)), h: H.Plain(m, y, shown, Re.Frames.tree(fs), w)) -> Down(i, m, k, w):
  match y:
    case S.Lay{+new, +old}:
      down(i, fs, m, k, shown, new, old, w, q, ss, le, h)

# no word of the list of frames is new
def Same.words(n: Nat, +m: H.Mem(), +k: H.Mem(), +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({Nt.Mem.get(k, a) == Nt.Mem.get(m, a) : Nt.Wd}, Same.words(p, m, k, 1n+a))

# LAW. gs: the frames of the call, which w holds. What the lane watched it still watches, with its cells shown
def watched(xs: List<&2, S.Frames()>, +gs: S.Frames(), +m: H.Mem(), +k: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, +w: Nt.Wd, +keeps: H.Keeps(m, y, shown, k, y, shown), +g: Ah.Grows(m, k), +fm: H.Flat.none(m), +fk: H.Flat.none(k), +hw: S.Holds(m, y, shown, Re.Frames.tree(gs), w),
  +ws: Same.words(List.length(&2, S.Frames(), xs), m, k, a), h: N.Watched.at(xs, m, y, shown, a, w, List.length(&2, Fl.Frame, gs))) -> N.Watched.at(xs, k, Sh.none(), H.Show.of(y, shown), a, w, List.length(&2, Fl.Frame, gs)):
  match xs ws h:
    case Nil{} _ _:
      Unit{}
    case Con{+fs, +rest} Tuple{+ea, more} Tuple{Tuple{x, Tuple{+le, +e}}, hs}:
      +n = List.length(&2, Fl.Frame, gs)
      +i = Nat.sub(n, List.length(&2, Fl.Frame, fs))
      +ks = keeps.same(m, k, y, shown, shown, y, keeps)
      +d = {chain(i, gs, m, k, y, shown, w, K.p2.fst(Spots.of(m, k, y), Hp.Spots.same(shown, m, k), ks), K.p2.snd(Spots.of(m, k, y), Hp.Spots.same(shown, m, k), ks), K.sub.le(n, List.length(&2, Fl.Frame, fs)), H.plain(m, y, shown, Re.Frames.tree(gs), w, fm, hw)) : Down(i, m, k, w)}
      (((%Equal.sym(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), ea) : S.Holds(k, Sh.none(), H.Show.of(y, shown), Re.Frames.tree(fs), _); H.show(k, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a), fk, Rp.frames(fs), H.keep(m, y, shown, k, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a), keeps, g, x))),
        (le, Equal.trans(Nt.Wd, Nt.Mem.get(k, a), Nt.Mem.get(m, a), N.Frame.down(i, k, w), ea, Equal.trans(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(i, m, w), N.Frame.down(i, k, w), e, Equal.sym(Nt.Wd, N.Frame.down(i, k, w), N.Frame.down(i, m, w), d))))),
        watched(rest, gs, m, k, y, shown, 1n+a, w, keeps, g, fm, fk, hw, more, hs))

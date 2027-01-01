# The first word of a frame that a lane holds
# ===========================================
#
# of: a word that holds the frame f on the frames fs points to a cell of the lane, a shown one or the bottom frame, and the first word of that is the header of f. No array stands for a frame or for its header.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_frame.bend as Fr
import ./lanes_chain.bend as Ch

def Mem() -> Data:
  H.Mem()

def Spots() -> Data:
  H.Spots()

def Placed(+new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Ch.Placed(new, old, shown, a, n), {a == Rt.Bottom.frame() : Nat})

def Sized(+m: Mem(), +a: Nat, +n: Nat) -> Data:
  Gc.And({Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, Gc.Le(1n, n))

# w points to a frame whose first word is h
def Head(+h: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Hp.Ex(Nat, n => Gc.And({w == Ch.Frame.ptr(a, o) : Nt.Wd}, Gc.And(Sized(m, a, n), Gc.And(Placed(new, old, shown, a, n), {Nt.Mem.get(m, a) == h : Nt.Wd}))))))

def leaf.is(+h: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +ys: Gc.Tree, +a: Nat, x: S.Holds.at(Gc.Tree.con{Gc.Tree.leaf{h}, ys}, m, new, old, shown, Gc.At.list{a})) -> {Nt.Mem.get(m, a) == h : Nt.Wd}:
  ((e, _), _) = x
  Equal.sym(Nt.Wd, h, Nt.Mem.get(m, a), e)

def points(+h: Nt.Wd, +ys: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, x: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{h}, ys}, m, new, old, shown, w)) -> Head(h, m, new, old, shown, w):
  (+a, (+o, (e, (+z, (+l, wh))))) = x
  match wh:
    case Inl{(has, t)}:
      (a, (o, (Gc.Tree.count(Gc.Tree.con{Gc.Tree.leaf{h}, ys}), (e, ((z, l), (Inl{Inl{has}}, leaf.is(h, m, new, old, shown, ys, a, t)))))))
    case Inr{Inl{(has, t)}}:
      (a, (o, (Gc.Tree.count(Gc.Tree.con{Gc.Tree.leaf{h}, ys}), (e, ((z, l), (Inl{Inr{Inl{has}}}, leaf.is(h, m, Nil{}, Gc.Spots.gen(old, a), shown, ys, a, t)))))))
    case Inr{Inr{Inl{(has, (_, t))}}}:
      (a, (o, (Gc.Tree.count(Gc.Tree.con{Gc.Tree.leaf{h}, ys}), (e, ((z, l), (Inl{Inr{Inr{has}}}, leaf.is(h, m, Nil{}, Nil{}, shown, ys, a, t)))))))
    case Inr{Inr{Inr{(_, (q, (_, (t, _))))}}}:
      (a, (o, (Gc.Tree.count(Gc.Tree.con{Gc.Tree.leaf{h}, ys}), (e, ((z, l), (Inr{q}, Equal.sym(Nt.Wd, h, Nt.Mem.get(m, a), t)))))))

def kids(ys: Gc.Tree, +h: Nt.Wd, +xs: Gc.Tree, +ds: List<&2, As.Blk>, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.con{Gc.Tree.leaf{h}, xs}, ys), x: H.Points(Nt.Cell.frame{}, False{}, ys, m, new, old, shown, w)) -> Head(h, m, new, old, shown, w):
  match ys r x:
    case Gc.Tree.con{Gc.Tree.leaf{+v}, +rest} Tuple{e, _} x0:
      points(h, rest, m, new, old, shown, w, (%Equal.sym(Nt.Wd, h, v, e) : H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{_}, rest}, m, new, old, shown, w); x0))
    case Gc.Tree.con{Gc.Tree.nil{}, +rest} Tuple{e, _} _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)
    case Gc.Tree.con{Gc.Tree.con{_, _}, +rest} Tuple{e, _} _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)
    case Gc.Tree.con{Gc.Tree.cell{_, _, _}, +rest} Tuple{e, _} _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)
    case Gc.Tree.nil{} e _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)
    case Gc.Tree.leaf{_} e _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)
    case Gc.Tree.cell{_, _, _} e _:
      Empty.absurd(Head(h, m, new, old, shown, w), e)

def top(y: Gc.Tree, +h: Nt.Wd, +xs: Gc.Tree, +ds: List<&2, As.Blk>, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, r: As.Rep(ds, Ch.Frame.cell(Gc.Tree.con{Gc.Tree.leaf{h}, xs}), y), x: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) -> Head(h, m, new, old, shown, w):
  match y r x:
    case Gc.Tree.cell{+t, +d, +ys} Tuple{et, Tuple{ed, r1}} x0:
      kids(ys, h, xs, ds, m, new, old, shown, w, r1, Ch.cell.same(t, d, ys, m, new, old, shown, w, et, ed, x0))
    case Gc.Tree.leaf{+v} r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{h}, xs}, _ => Head(h, m, new, old, shown, w), v, r0,
        +a => +s => +k => +u => r1 => Fr.arr.no(Head(h, m, new, old, shown, w), ds, a, s, k, Gc.Tree.con{Gc.Tree.leaf{h}, xs}, r1))
    case Gc.Tree.nil{} r0 _:
      Empty.absurd(Head(h, m, new, old, shown, w), r0)
    case Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Head(h, m, new, old, shown, w), r0)

def cell(+h: Nt.Wd, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, x: S.Holds(m, S.Lay{new, old}, shown, Ch.Frame.cell(Gc.Tree.con{Gc.Tree.leaf{h}, xs}), w)) -> Head(h, m, new, old, shown, w):
  match x:
    case Inl{x0}:
      points(h, xs, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{h}, xs}, m, new, old, shown, w, x0))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}:
      top(y, h, xs, ds, m, new, old, shown, w, r, p)

def Hdr(f: Fl.Frame) -> Nt.Wd:
  match f:
    case Fl.Frame{+g, +vs}:
      Nt.Wd.hdr{2n+Fl.Val.length(vs), g}

# LEMMA
def of(f: Fl.Frame, +fs: S.Frames(), +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, x: S.Holds(m, S.Lay{new, old}, shown, Re.Frames.tree(Con{f, fs}), w)) -> Head(Hdr(f), m, new, old, shown, w):
  match f:
    case Fl.Frame{+g, +vs}:
      cell(Nt.Wd.hdr{2n+Fl.Val.length(vs), g}, Gc.Tree.con{Re.Frames.tree(fs), Re.Val.tree(vs, True{})}, m, new, old, shown, w, x)

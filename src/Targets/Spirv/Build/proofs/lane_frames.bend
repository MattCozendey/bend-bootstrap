# The frames that waited are the same cells
# =========================================
#
# FACT start: the words of a call hold their trees with the mark of lane_marked.bend, which says at which word the frames are that wait while its function runs. FACT end: with the mark, the frames of the next call come to this word. FACT kept: the
# words of these frames stay while the cells stay. FACT went: a collection moves them all in one way. No value has a frame in it (value).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ../../../../Compiler/Runtime/proofs/lane_marked_own.bend as Mw
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Blks() -> Data:
  List<&2, A.Blk>

def Fms() -> Data:
  List<&2, Fl.Frame>

# Trees without a frame
# ---------------------

def Free(z: Gc.Tree) -> Data:
  match z:
    case Gc.Tree.cell{t, _, xs}:
      Gc.And({Mk.is_frame(t) == False{} : Bool}, Free(xs))
    case Gc.Tree.con{x, rest}:
      Gc.And(Free(x), Free(rest))
    case _:
      Unit

def free.list(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, hx: Free(x), hy: Free(y)) -> Free(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      hx
    case Fl.Val.lab{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.rfl{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.opq{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.tup{_, _, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.ctor{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.nat{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.u32{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.word{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.odd{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.fun{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.exp{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.con{_, _}:
      ({==}, (hx, (hy, Unit{})))

def free.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: Free(xs)) -> Free(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      ({==}, h)

def free.held(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +no: {Mk.is_frame(t) == False{} : Bool}, h: Free(xs)) -> Free(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      (no, (Unit{}, h))

# LAW: the tree of a value
def value(v: Fl.Val, +in: Bool) -> Free(Re.Val.tree(v, in)):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      (value(a, False{}), value(b, True{}))
    case Fl.Val.nil{} True{}:
      Unit{}
    case Fl.Val.con{+a, +b} False{}:
      free.list(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), value(a, False{}), value(b, False{}))
    case Fl.Val.nil{} False{}:
      Unit{}
    case Fl.Val.tup{_, +a, +b} +in0:
      ({==}, (value(a, False{}), (value(b, False{}), Unit{})))
    case Fl.Val.ctor{+k, +vs} +in0:
      free.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), value(vs, True{}))
    case Fl.Val.fun{+f, +vs} +in0:
      free.held(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.exp{+f, +vs} +in0:
      free.held(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.lab{_} _:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{U32{_}} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}

# a tree that stands for such a tree has no frame either
def free.rep(+ds: Blks(), z: Gc.Tree, y: Gc.Tree, r: A.Rep(ds, z, y), h: Free(z)) -> Free(y):
  match z y r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _ _:
      Unit{}
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} _ _:
      Unit{}
    case Gc.Tree.con{+x, +xs} Gc.Tree.con{+y1, +ys} Tuple{a, b} Tuple{p, q}:
      (free.rep(ds, x, y1, a, p), free.rep(ds, xs, ys, b, q))
    case Gc.Tree.cell{+t, _, +xs} Gc.Tree.cell{+u, _, +ys} Tuple{+a, Tuple{_, b}} Tuple{p, q}:
      ((%a : {Mk.is_frame(_) == False{} : Bool}; p), free.rep(ds, xs, ys, b, q))
    case Gc.Tree.nil{} Gc.Tree.con{_, _} e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.leaf{_} e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.nil{} e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} e _:
      match e:

# and no mark
def free.at(y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), p: Gc.At, h: Free(y)) -> Mk.At(y, dp, wb, m, p):
  match y p h:
    case Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.leaf{_} _ _:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_} _:
      Unit{}
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+x, +xs} Gc.At.list{+a} Tuple{p1, q}:
      (free.at(x, dp, wb, m, Gc.At.word{Nt.Mem.get(m, a)}, p1), free.at(xs, dp, wb, m, Gc.At.list{1n+a}, q))
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} Tuple{+p1, q}:
      ((%Equal.sym(Bool, Mk.is_frame(t), False{}, p1) : Mk.If(Nat.is_eq(1n+dp, Mk.More(_, Mk.Depth(xs))), w, wb); Unit{}), free.at(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)}, q))

# A chain of frames
# -----------------

# y is a frame with n others below it, and there is no other frame in it
def Chain(n: Nat, y: Gc.Tree) -> Data:
  match n y:
    case 0n Gc.Tree.cell{t, _, Gc.Tree.con{h, Gc.Tree.con{k, rest}}}:
      Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, Gc.And(Free(h), Gc.And(Free(k), Free(rest))))
    case 1n+p Gc.Tree.cell{t, _, Gc.Tree.con{h, Gc.Tree.con{k, rest}}}:
      Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, Gc.And(Free(h), Gc.And(Chain(p, k), Free(rest))))
    case _ _:
      Empty

def frame.not(-X: Data, +ds: Blks(), +d: Bool, +xs: Gc.Tree, +w: Nt.Wd, r: A.Rep(ds, Gc.Tree.cell{Nt.Cell.frame{}, d, xs}, Gc.Tree.leaf{w})) -> X:
  Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, d, xs, _ => X, w, r, +a => +s => +k => +u => h => Ah.solid.no(X, Nt.Cell.frame{}, k, {==}, Ah.arr.kind(ds, a, s, k, Nt.Cell.frame{}, d, xs, h)))

# the frames fs as they are in memory
def chain.rep(fs: Fms(), +ds: Blks(), y: Gc.Tree, r: A.Rep(ds, Re.Frames.tree(fs), y)) -> Chain(List.length(&2, Fl.Frame, fs), y):
  match fs y r:
    case Nil{} Gc.Tree.cell{+u, _, Gc.Tree.con{+h, Gc.Tree.con{+k, +rest}}} Tuple{+a, Tuple{_, Tuple{b, Tuple{c, d}}}}:
      (Equal.sym(Nt.Cell, Nt.Cell.frame{}, u, a), (free.rep(ds, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, h, b, Unit{}), (free.rep(ds, Gc.Tree.leaf{Nt.Wd.none{}}, k, c, Unit{}), free.rep(ds, Gc.Tree.nil{}, rest, d, Unit{}))))
    case Con{Fl.Frame{+f, +vs}, +gs} Gc.Tree.cell{+u, _, Gc.Tree.con{+h, Gc.Tree.con{+k, +rest}}} Tuple{+a, Tuple{_, Tuple{b, Tuple{c, d}}}}:
      (Equal.sym(Nt.Cell, Nt.Cell.frame{}, u, a), (free.rep(ds, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, h, b, Unit{}), (chain.rep(gs, ds, k, c), free.rep(ds, Re.Val.tree(vs, True{}), rest, d, value(vs, True{})))))
    case Nil{} Gc.Tree.leaf{+w} e:
      frame.not(Chain(0n, Gc.Tree.leaf{w}), ds, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, w, e)
    case Con{Fl.Frame{+f, +vs}, +gs} Gc.Tree.leaf{+w} e:
      frame.not(Chain(1n+List.length(&2, Fl.Frame, gs), Gc.Tree.leaf{w}), ds, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(gs), Re.Val.tree(vs, True{})}}, w, e)
    case Nil{} Gc.Tree.nil{} e:
      match e:
    case Nil{} Gc.Tree.con{_, _} e:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.nil{}} Tuple{_, Tuple{_, e}}:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} Tuple{_, Tuple{_, e}}:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} Tuple{_, Tuple{_, e}}:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:
    case Nil{} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.nil{} e:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.con{_, _} e:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.nil{}} Tuple{_, Tuple{_, e}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} Tuple{_, Tuple{_, e}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} Tuple{_, Tuple{_, e}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:
    case Con{Fl.Frame{_, _}, _} Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} Tuple{_, Tuple{_, Tuple{_, e}}}:
      match e:

def free.depth(k: Gc.Tree, h: Free(k)) -> {Mk.Depth(k) == 0n : Nat}:
  match k h:
    case Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.leaf{_} _:
      {==}
    case Gc.Tree.cell{+t, _, +xs} Tuple{+a, _}:
      %Equal.sym(Bool, Mk.is_frame(t), False{}, a) : {Mk.More(_, Mk.Depth(xs)) == 0n : Nat}
      {==}
    case Gc.Tree.con{_, Gc.Tree.con{+j, _}} Tuple{_, Tuple{a, _}}:
      free.depth(j, a)
    case Gc.Tree.con{_, Gc.Tree.nil{}} _:
      {==}
    case Gc.Tree.con{_, Gc.Tree.leaf{_}} _:
      {==}
    case Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} _:
      {==}

# with n others below it a frame has the depth 1 + n
def depth(n: Nat, y: Gc.Tree, h: Chain(n, y)) -> {Mk.Depth(y) == 1n+n : Nat}:
  match n y h:
    case 0n Gc.Tree.cell{+t, _, Gc.Tree.con{_, Gc.Tree.con{+k, _}}} Tuple{+a, Tuple{_, Tuple{+c, _}}}:
      %Equal.sym(Nt.Cell, t, Nt.Cell.frame{}, a) : {Mk.More(Mk.is_frame(_), Mk.Depth(k)) == 1n : Nat}
      Equal.cong(Nat, Nat, m => 1n+m, Mk.Depth(k), 0n, free.depth(k, c))
    case 1n+(+p) Gc.Tree.cell{+t, _, Gc.Tree.con{_, Gc.Tree.con{+k, _}}} Tuple{+a, Tuple{_, Tuple{c, _}}}:
      %Equal.sym(Nt.Cell, t, Nt.Cell.frame{}, a) : {Mk.More(Mk.is_frame(_), Mk.Depth(k)) == 2n+p : Nat}
      Equal.cong(Nat, Nat, m => 1n+m, Mk.Depth(k), 1n+p, depth(p, k, c))
    case 0n Gc.Tree.nil{} e:
      match e:
    case 0n Gc.Tree.leaf{_} e:
      match e:
    case 0n Gc.Tree.con{_, _} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:
    case 1n+_ Gc.Tree.nil{} e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:

def far(n: Nat, dp: Nat, lt: Gc.Le(1n+n, dp)) -> {Nat.is_eq(dp, n) == False{} : Bool}:
  match n dp lt:
    case 0n 1n+_ _:
      {==}
    case 1n+(+p) 1n+(+q) l:
      far(p, q, l)
    case 0n 0n e:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, e)
    case 1n+(+p) 0n e:
      K.ff({Nat.is_eq(0n, 1n+p) == False{} : Bool}, e)

def local.no(+n: Nat, +y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Chain(n, y), +lt: Gc.Le(1n+n, dp)) -> Mk.If(Nat.is_eq(1n+dp, Mk.Depth(y)), w, wb):
  %Equal.sym(Nat, Mk.Depth(y), 1n+n, depth(n, y, h)) : Mk.If(Nat.is_eq(1n+dp, _), w, wb)
  %Equal.sym(Bool, Nat.is_eq(dp, n), False{}, far(n, dp, lt)) : Mk.If(_, w, wb)
  Unit{}

# the frames below the first one have less depth than dp
def shallow(n: Nat, y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +w: Nt.Wd, +h: Chain(n, y), +lt: Gc.Le(1n+n, dp)) -> Mk.At(y, dp, wb, m, Gc.At.word{w}):
  match n y h:
    case 0n Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{+e, Tuple{+fa, Tuple{+fk, +fr}}}:
      (local.no(0n, Gc.Tree.cell{t, d, Gc.Tree.con{a, Gc.Tree.con{k, rest}}}, dp, wb, w, (e, (fa, (fk, fr))), lt), (free.at(a, dp, wb, m, Gc.At.word{Nt.Mem.get(m, Sm.ptr.adr(w))}, fa), (free.at(k, dp, wb, m, Gc.At.word{Nt.Mem.get(m, 1n+Sm.ptr.adr(w))}, fk), free.at(rest, dp, wb, m, Gc.At.list{2n+Sm.ptr.adr(w)}, fr))))
    case 1n+(+p) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{+e, Tuple{+fa, Tuple{+fk, +fr}}}:
      (local.no(1n+p, Gc.Tree.cell{t, d, Gc.Tree.con{a, Gc.Tree.con{k, rest}}}, dp, wb, w, (e, (fa, (fk, fr))), lt), (free.at(a, dp, wb, m, Gc.At.word{Nt.Mem.get(m, Sm.ptr.adr(w))}, fa), (shallow(p, k, dp, wb, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), fk, K.le.trans(1n+p, 2n+p, dp, K.le.succ(p, p, K.le.refl(p)), lt)), free.at(rest, dp, wb, m, Gc.At.list{2n+Sm.ptr.adr(w)}, fr))))
    case 0n Gc.Tree.nil{} e:
      match e:
    case 0n Gc.Tree.leaf{_} e:
      match e:
    case 0n Gc.Tree.con{_, _} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:
    case 1n+_ Gc.Tree.nil{} e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:

# From one frame to the next
# --------------------------

# the word of the frame below the one of w points to the tree k, in some cells that stay from m to n
def Below(+k: Gc.Tree, +m: Words(), +ks: Spots(), +n: Words(), +w: Nt.Wd) -> Data:
  Hp.Ex(Spots(), new1 => Hp.Ex(Spots(), old1 => Hp.Ex(Spots(), new2 => Hp.Ex(Spots(), old2 => Gc.And(Hp.Keeps(m, new1, old1, n, new2, old2), Gc.And(Sh.Sees.at(k, m, new1, old1, ks, Gc.At.word{N.Frame.next(m, w)}),
    Gc.And({N.Frame.next(m, w) == Nt.Mem.get(m, 1n+Sm.ptr.adr(w)) : Nt.Wd}, {N.Frame.next(n, w) == N.Frame.next(m, w) : Nt.Wd})))))))

def second(+c: Nat, +m: Words(), +n: Words(), +a: Nat, h: {Hp.Mem.words(2n+c, n, a) == Hp.Mem.words(2n+c, m, a) : Words()}) -> {Nt.Mem.get(n, 1n+a) == Nt.Mem.get(m, 1n+a) : Nt.Wd}:
  Kp.words.first(1n+c, m, n, 1n+a, K.le.of_zero(c), Kp.words.rest(1n+c, m, n, a, h))

def no.leaves(h: Gc.Tree, k: Gc.Tree, -X: Data, +rest: Gc.Tree, +m: Words(), +a: Nat, e: {is_cell(k) == True{} : Bool}, l: Gc.Holds.leaves(Gc.Tree.con{h, Gc.Tree.con{k, rest}}, m, a)) -> X:
  match h k e l:
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} _ Tuple{_, Tuple{_, f}}:
      match f:
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} f _:
      K.ff(X, f)
    case Gc.Tree.leaf{_} Gc.Tree.nil{} f _:
      K.ff(X, f)
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} f _:
      K.ff(X, f)
    case Gc.Tree.nil{} _ _ f:
      match f:
    case Gc.Tree.con{_, _} _ _ f:
      match f:
    case Gc.Tree.cell{_, _, _} _ _ f:
      match f:

def is_cell(k: Gc.Tree) -> Bool:
  match k:
    case Gc.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

def is.cell(p: Nat, k: Gc.Tree, c: Chain(p, k)) -> {is_cell(k) == True{} : Bool}:
  match p k c:
    case 0n Gc.Tree.cell{_, _, _} _:
      {==}
    case 0n Gc.Tree.nil{} e:
      match e:
    case 0n Gc.Tree.leaf{_} e:
      match e:
    case 0n Gc.Tree.con{_, _} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, _} _:
      {==}
    case 1n+_ Gc.Tree.nil{} e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} e:
      match e:

def chain.leaves(+p: Nat, +k: Gc.Tree, -X: Data, +h: Gc.Tree, +rest: Gc.Tree, +m: Words(), +a: Nat, c: Chain(p, k), l: Gc.Holds.leaves(Gc.Tree.con{h, Gc.Tree.con{k, rest}}, m, a)) -> X:
  no.leaves(h, k, X, rest, m, a, is.cell(p, k, c), l)

def below.at(+t: Nt.Cell, +d: Bool, +p: Nat, +h: Gc.Tree, +k: Gc.Tree, +rest: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +a: Nat, +o: Bool,
  wh: Sh.Where(t, Gc.Tree.con{h, Gc.Tree.con{k, rest}}, m, new, old, ks, a), +c: Chain(p, k)) -> Below(k, m, ks, n, Nt.Wd.ptr{t, d, a, o}):
  match keeps wh:
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inl{Tuple{+has, Tuple{_, Tuple{+sees, _}}}}:
      (new, (old, (new2, (old2, ((sn, (so, (mn, (mo, sb)))), (sees, ({==}, second(Gc.Tree.count(rest), m, n, a, Kp.same.at(new, m, n, a, 2n+Gc.Tree.count(rest), sn, has)))))))))
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inr{Inl{Tuple{+has, Tuple{_, Tuple{+sees, _}}}}}:
      (Nil{}, (Gc.Spots.gen(old, a), (Nil{}, (Gc.Spots.gen(old2, a), ((Unit{}, (Kp.same.gen(old, a, m, n, so), (Kp.more.refl(Nil{}), (Kp.more.gen(old, old2, mo, a), sb)))), (sees, ({==}, second(Gc.Tree.count(rest), m, n, a, Kp.same.at(old, m, n, a, 2n+Gc.Tree.count(rest), so, has)))))))))
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inr{Inr{Inl{Tuple{+has, Tuple{_, Tuple{_, Tuple{+sees, _}}}}}}}:
      (Nil{}, (Nil{}, (Nil{}, (Nil{}, ((Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), sb)))), (sees, ({==}, second(Gc.Tree.count(rest), m, n, a, Kp.same.at(ks, m, n, a, 2n+Gc.Tree.count(rest), ss, has)))))))))
    case _ Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, lv}}}}}}:
      chain.leaves(p, k, Below(k, m, ks, n, Nt.Wd.ptr{t, d, a, o}), h, rest, m, a, c, lv)

def below.of(+t: Nt.Cell, +d: Bool, +p: Nat, +h: Gc.Tree, +k: Gc.Tree, +rest: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd,
  of: Sh.Cell.of(t, d, Gc.Tree.con{h, Gc.Tree.con{k, rest}}, m, new, old, ks, w), +c: Chain(p, k)) -> Below(k, m, ks, n, w):
  (+a, (+o, (+e, (_, (_, wh))))) = of
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Below(k, m, ks, n, _)
  below.at(t, d, p, h, k, rest, m, new, old, ks, n, new2, old2, keeps, ss, a, o, wh, c)

# LEMMA
def below(+t: Nt.Cell, +d: Bool, +p: Nat, +h: Gc.Tree, +k: Gc.Tree, +rest: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd,
  s: Sh.Sees.at(Gc.Tree.cell{t, d, Gc.Tree.con{h, Gc.Tree.con{k, rest}}}, m, new, old, ks, Gc.At.word{w}), +c: Chain(p, k)) -> Below(k, m, ks, n, w):
  below.of(t, d, p, h, k, rest, m, new, old, ks, n, new2, old2, keeps, ss, w, Sh.cell.inv(t, d, Gc.Tree.con{h, Gc.Tree.con{k, rest}}, m, new, old, ks, w, s), c)

def kept.next(+p: Nat, +k: Gc.Tree, +m: Words(), +ks: Spots(), +n: Words(), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, b: Below(k, m, ks, n, w), +c: Chain(p, k),
  ih: @+new3: Spots() -> @+old3: Spots() -> @+new4: Spots() -> @+old4: Spots() -> @+k0: Hp.Keeps(m, new3, old3, n, new4, old4) -> Sh.Sees.at(k, m, new3, old3, ks, Gc.At.word{N.Frame.next(m, w)}) -> {Bl.Downs(p, n, N.Frame.next(m, w)) == Bl.Downs(p, m, N.Frame.next(m, w)) : Words()}) ->
  {Bl.Downs(1n+p, n, w) == Bl.Downs(1n+p, m, w) : Words()}:
  (+new3, (+old3, (+new4, (+old4, (+k0, (s1, (_, +en))))))) = b
  %Equal.sym(Nt.Wd, N.Frame.next(n, w), N.Frame.next(m, w), en) : {Con{w, Bl.Downs(p, n, _)} == Bl.Downs(1n+p, m, w) : Words()}
  Equal.cong(Words(), Words(), ws => Con{w, ws}, Bl.Downs(p, n, N.Frame.next(m, w)), Bl.Downs(p, m, N.Frame.next(m, w)), ih(new3)(old3)(new4)(old4)(k0)(s1))

# FACT kept: the words of the frames from w on stay while the cells do
def kept(n0: Nat, y: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), h: Chain(n0, y)) ->
  {Bl.Downs(n0, n, w) == Bl.Downs(n0, m, w) : Words()}:
  match n0 y s h:
    case 0n _ _ _:
      {==}
    case 1n+(+p) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} s0 Tuple{_, Tuple{_, Tuple{+c, _}}}:
      kept.next(p, k, m, ks, n, ss, w, below(t, d, p, a, k, rest, m, new, old, ks, n, new2, old2, keeps, ss, w, s0, c), c,
        +new3 => +old3 => +new4 => +old4 => k0 => s1 => kept(p, k, m, new3, old3, ks, n, new4, old4, k0, ss, N.Frame.next(m, w), s1, c))
    case 1n+_ Gc.Tree.nil{} _ e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} _ e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} _ e:
      match e:

# The mark
# --------

def Kids(y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +w: Nt.Wd) -> Data:
  match y:
    case Gc.Tree.cell{_, _, xs}:
      Mk.At(xs, dp, wb, m, Gc.At.list{Sm.ptr.adr(w)})
    case _:
      Unit

# the frames below y, when it has at most dp others below it, have no mark
def kids(n: Nat, y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +w: Nt.Wd, h: Chain(n, y), +le: Gc.Le(n, dp)) -> Kids(y, dp, wb, m, w):
  match n y h:
    case 0n Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{_, Tuple{+fa, Tuple{+fk, +fr}}}:
      (free.at(a, dp, wb, m, Gc.At.word{Nt.Mem.get(m, Sm.ptr.adr(w))}, fa), (free.at(k, dp, wb, m, Gc.At.word{Nt.Mem.get(m, 1n+Sm.ptr.adr(w))}, fk), free.at(rest, dp, wb, m, Gc.At.list{2n+Sm.ptr.adr(w)}, fr)))
    case 1n+(+p) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{_, Tuple{+fa, Tuple{+fk, +fr}}}:
      (free.at(a, dp, wb, m, Gc.At.word{Nt.Mem.get(m, Sm.ptr.adr(w))}, fa), (shallow(p, k, dp, wb, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), fk, le), free.at(rest, dp, wb, m, Gc.At.list{2n+Sm.ptr.adr(w)}, fr)))
    case 0n Gc.Tree.nil{} e:
      match e:
    case 0n Gc.Tree.leaf{_} e:
      match e:
    case 0n Gc.Tree.con{_, _} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:
    case 1n+_ Gc.Tree.nil{} e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e:
      match e:

def here(b: Bool, +w: Nt.Wd) -> Mk.If(b, w, w):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def mark.here(y: Gc.Tree, +dp: Nat, +m: Words(), +w: Nt.Wd, h: Kids(y, dp, w, m, w)) -> Mk.At(y, dp, w, m, Gc.At.word{w}):
  match y h:
    case Gc.Tree.cell{+t, +d, +xs} k:
      (here(Nat.is_eq(1n+dp, Mk.Depth(Gc.Tree.cell{t, d, xs})), w), k)
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.leaf{_} _:
      Unit{}
    case Gc.Tree.con{_, _} _:
      Unit{}

def refl(+m: Words(), +new: Spots(), +old: Spots()) -> Hp.Keeps(m, new, old, m, new, old):
  Hp.keeps.refl(m, new, old)

def low.eq(+i: Nat, +dp: Nat) -> {Nat.is_eq(1n+dp, 2n+Nat.add(i, dp)) == False{} : Bool}:
  K.lt.ne(dp, 1n+Nat.add(i, dp), K.le.lt(dp, 1n+Nat.add(i, dp), L.le.up(i, dp)))

def above(+i: Nat, +y: Gc.Tree, +dp: Nat, +w: Nt.Wd, +wb: Nt.Wd, h: Chain(1n+Nat.add(i, dp), y)) -> Mk.If(Nat.is_eq(1n+dp, Mk.Depth(y)), w, wb):
  %Equal.sym(Nat, Mk.Depth(y), 2n+Nat.add(i, dp), depth(1n+Nat.add(i, dp), y, h)) : Mk.If(Nat.is_eq(1n+dp, _), w, wb)
  %Equal.sym(Bool, Nat.is_eq(1n+dp, 2n+Nat.add(i, dp)), False{}, low.eq(i, dp)) : Mk.If(_, w, wb)
  Unit{}

def start.next(+i: Nat, +t: Nt.Cell, +d: Bool, +a: Gc.Tree, +k: Gc.Tree, +rest: Gc.Tree, +dp: Nat, +m: Words(), +ks: Spots(), +w: Nt.Wd, +e: {t == Nt.Cell.frame{} : Nt.Cell}, +fa: Free(a), +fk: Chain(Nat.add(i, dp), k), +fr: Free(rest), b: Below(k, m, ks, m, w),
  ih: @+new3: Spots() -> @+old3: Spots() -> Sh.Sees.at(k, m, new3, old3, ks, Gc.At.word{N.Frame.next(m, w)}) -> Mk.At(k, dp, N.Frame.down(i, m, N.Frame.next(m, w)), m, Gc.At.word{N.Frame.next(m, w)})) ->
  Mk.At(Gc.Tree.cell{t, d, Gc.Tree.con{a, Gc.Tree.con{k, rest}}}, dp, N.Frame.down(i, m, N.Frame.next(m, w)), m, Gc.At.word{w}):
  (+new3, (+old3, (_, (_, (_, (s1, (+en, _))))))) = b
  +wb = N.Frame.down(i, m, N.Frame.next(m, w))
  (above(i, Gc.Tree.cell{t, d, Gc.Tree.con{a, Gc.Tree.con{k, rest}}}, dp, w, wb, (e, (fa, (fk, fr)))), (free.at(a, dp, wb, m, Gc.At.word{Nt.Mem.get(m, Sm.ptr.adr(w))}, fa),
    ((%en : Mk.At(k, dp, wb, m, Gc.At.word{_}); ih(new3)(old3)(s1)), free.at(rest, dp, wb, m, Gc.At.list{2n+Sm.ptr.adr(w)}, fr))))

# FACT start: the frame with dp others below it is at the word that the chain from w on comes to after j frames
def start(j: Nat, y: Gc.Tree, +dp: Nat, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), h: Chain(Nat.add(j, dp), y)) -> Mk.At(y, dp, N.Frame.down(j, m, w), m, Gc.At.word{w}):
  match j y s h:
    case 0n +y0 _ h0:
      mark.here(y0, dp, m, w, kids(dp, y0, dp, w, m, w, h0, K.le.refl(dp)))
    case 1n+(+i) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} s0 Tuple{+e, Tuple{+fa, Tuple{+fk, +fr}}}:
      start.next(i, t, d, a, k, rest, dp, m, ks, w, e, fa, fk, fr, below(t, d, Nat.add(i, dp), a, k, rest, m, new, old, ks, m, new, old, refl(m, new, old), Kp.same.refl(ks, m), w, s0, fk),
        +new3 => +old3 => s1 => start(i, k, dp, m, new3, old3, ks, N.Frame.next(m, w), s1, fk))
    case 1n+_ Gc.Tree.nil{} _ e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} _ e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} _ e:
      match e:

def end.true(b: Bool, +w: Nt.Wd, +wb: Nt.Wd, e: {b == True{} : Bool}, h: Mk.If(b, w, wb)) -> {w == wb : Nt.Wd}:
  match b:
    case True{}:
      h
    case False{}:
      K.ff({w == wb : Nt.Wd}, e)

def end.if(+n: Nat, +dp: Nat, +w: Nt.Wd, +wb: Nt.Wd, e: {n == 1n+dp : Nat}, h: Mk.If(Nat.is_eq(1n+dp, n), w, wb)) -> {w == wb : Nt.Wd}:
  end.true(Nat.is_eq(1n+dp, n), w, wb, (%Equal.sym(Nat, n, 1n+dp, e) : {Nat.is_eq(1n+dp, _) == True{} : Bool}; K.eq.refl(dp)), h)

def chain.cell(+dp: Nat, +y: Gc.Tree, -X: Data, h: Chain(dp, y), e: {is_cell(y) == False{} : Bool}) -> X:
  K.ff(X, Equal.trans(Bool, False{}, is_cell(y), True{}, Equal.sym(Bool, is_cell(y), False{}, e), is.cell(dp, y, h)))

def end.here(+dp: Nat, y: Gc.Tree, +wb: Nt.Wd, +m: Words(), +w: Nt.Wd, +h: Chain(dp, y), k: Mk.At(y, dp, wb, m, Gc.At.word{w})) -> {w == wb : Nt.Wd}:
  match y k:
    case Gc.Tree.cell{+t, +d, +xs} Tuple{l, _}:
      end.if(Mk.Depth(Gc.Tree.cell{t, d, xs}), dp, w, wb, depth(dp, Gc.Tree.cell{t, d, xs}, h), l)
    case Gc.Tree.nil{} _:
      chain.cell(dp, Gc.Tree.nil{}, {w == wb : Nt.Wd}, h, {==})
    case Gc.Tree.leaf{+v} _:
      chain.cell(dp, Gc.Tree.leaf{v}, {w == wb : Nt.Wd}, h, {==})
    case Gc.Tree.con{+x, +xs} _:
      chain.cell(dp, Gc.Tree.con{x, xs}, {w == wb : Nt.Wd}, h, {==})

def end.next(+i: Nat, +k: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +ks: Spots(), +w: Nt.Wd, k1: Mk.At(k, dp, wb, m, Gc.At.word{Nt.Mem.get(m, 1n+Sm.ptr.adr(w))}), b: Below(k, m, ks, m, w),
  ih: @+new3: Spots() -> @+old3: Spots() -> Sh.Sees.at(k, m, new3, old3, ks, Gc.At.word{N.Frame.next(m, w)}) -> Mk.At(k, dp, wb, m, Gc.At.word{N.Frame.next(m, w)}) -> {N.Frame.down(i, m, N.Frame.next(m, w)) == wb : Nt.Wd}) -> {N.Frame.down(i, m, N.Frame.next(m, w)) == wb : Nt.Wd}:
  (+new3, (+old3, (_, (_, (_, (s1, (+en, _))))))) = b
  ih(new3)(old3)(s1)((%Equal.sym(Nt.Wd, N.Frame.next(m, w), Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), en) : Mk.At(k, dp, wb, m, Gc.At.word{_}); k1))

# FACT end: a chain with the mark comes to the word of the mark
def end(j: Nat, y: Gc.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), h: Chain(Nat.add(j, dp), y), k: Mk.At(y, dp, wb, m, Gc.At.word{w})) -> {N.Frame.down(j, m, w) == wb : Nt.Wd}:
  match j y s h k:
    case 0n +y0 _ h0 k0:
      end.here(dp, y0, wb, m, w, h0, k0)
    case 1n+(+i) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} s0 Tuple{_, Tuple{_, Tuple{+fk, _}}} Tuple{_, Tuple{_, Tuple{k1, _}}}:
      end.next(i, k, dp, wb, m, ks, w, k1, below(t, d, Nat.add(i, dp), a, k, rest, m, new, old, ks, m, new, old, refl(m, new, old), Kp.same.refl(ks, m), w, s0, fk),
        +new3 => +old3 => s1 => k2 => end(i, k, dp, wb, m, new3, old3, ks, N.Frame.next(m, w), s1, fk, k2))
    case 1n+_ Gc.Tree.nil{} _ e _:
      match e:
    case 1n+_ Gc.Tree.leaf{_} _ e _:
      match e:
    case 1n+_ Gc.Tree.con{_, _} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} _ e _:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} _ e _:
      match e:

# A collection
# ------------

# as Bl.Downs, by the addresses
def Adrs(n: Nat, +m: Words(), +w: Nt.Wd) -> Words():
  match n:
    case 0n:
      [w]
    case 1n+p:
      Con{w, Adrs(p, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w)))}

def adrs.next(+p: Nat, +k: Gc.Tree, +m: Words(), +ks: Spots(), +w: Nt.Wd, b: Below(k, m, ks, m, w), ih: @+new3: Spots() -> @+old3: Spots() -> Sh.Sees.at(k, m, new3, old3, ks, Gc.At.word{N.Frame.next(m, w)}) -> {Bl.Downs(p, m, N.Frame.next(m, w)) == Adrs(p, m, N.Frame.next(m, w)) : Words()}) ->
  {Bl.Downs(1n+p, m, w) == Adrs(1n+p, m, w) : Words()}:
  (+new3, (+old3, (_, (_, (_, (s1, (+en, _))))))) = b
  Equal.cong(Words(), Words(), ws => Con{w, ws}, Bl.Downs(p, m, N.Frame.next(m, w)), Adrs(p, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w))), (%en : {Bl.Downs(p, m, N.Frame.next(m, w)) == Adrs(p, m, _) : Words()}; ih(new3)(old3)(s1)))

def adrs(n0: Nat, y: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, s: Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w}), h: Chain(n0, y)) -> {Bl.Downs(n0, m, w) == Adrs(n0, m, w) : Words()}:
  match n0 y s h:
    case 0n _ _ _:
      {==}
    case 1n+(+p) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} s0 Tuple{_, Tuple{_, Tuple{+c, _}}}:
      adrs.next(p, k, m, ks, w, below(t, d, p, a, k, rest, m, new, old, ks, m, new, old, refl(m, new, old), Kp.same.refl(ks, m), w, s0, c), +new3 => +old3 => s1 => adrs(p, k, m, new3, old3, ks, N.Frame.next(m, w), s1, c))
    case 1n+_ Gc.Tree.nil{} _ e:
      match e:
    case 1n+_ Gc.Tree.leaf{_} _ e:
      match e:
    case 1n+_ Gc.Tree.con{_, _} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} _ e:
      match e:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} _ e:
      match e:

def went.con(-v: Nt.Wd, -u: Nt.Wd, -vs: Words(), -us: Words(), e: {v == u : Nt.Wd}, f: {vs == us : Words()}) -> {Con{v, vs} == Con{u, us} : Words()}:
  %e : {Con{v, vs} == Con{_, us} : Words()}
  %f : {Con{v, vs} == Con{v, _} : Words()}
  {==}

# FACT went: each frame of a chain goes where the steps say
def went(n0: Nat, y: Gc.Tree, +ss: Gw.Steps(), +m: Words(), +w: Nt.Wd, +n: Words(), +v: Nt.Wd, h: Chain(n0, y), g: Gw.Went.at(y, ss, m, Gc.At.word{w}, n, Gc.At.word{v})) -> {Adrs(n0, n, v) == Bl.Moved(ss, Adrs(n0, m, w)) : Words()}:
  match n0 y h g:
    case 0n Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} _ Tuple{+e, _}:
      %e : {[_] == [Gw.Steps.word(ss, w)] : Words()}
      {==}
    case 1n+(+p) Gc.Tree.cell{+t, +d, Gc.Tree.con{+a, Gc.Tree.con{+k, +rest}}} Tuple{_, Tuple{_, Tuple{c, _}}} Tuple{+e, Tuple{_, Tuple{g1, _}}}:
      went.con(v, Gw.Steps.word(ss, w), Adrs(p, n, Nt.Mem.get(n, 1n+Sm.ptr.adr(v))), Bl.Moved(ss, Adrs(p, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w)))), Equal.sym(Nt.Wd, Gw.Steps.word(ss, w), v, e), went(p, k, ss, m, Nt.Mem.get(m, 1n+Sm.ptr.adr(w)), n, Nt.Mem.get(n, 1n+Sm.ptr.adr(v)), c, g1))
    case 0n Gc.Tree.nil{} e _:
      match e _:
    case 0n Gc.Tree.leaf{_} e _:
      match e _:
    case 0n Gc.Tree.con{_, _} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.nil{}} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e _:
      match e _:
    case 0n Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e _:
      match e _:
    case 1n+_ Gc.Tree.nil{} e _:
      match e _:
    case 1n+_ Gc.Tree.leaf{_} e _:
      match e _:
    case 1n+_ Gc.Tree.con{_, _} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.nil{}} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.leaf{_}} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.cell{_, _, _}} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.nil{}}} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.leaf{_}}} e _:
      match e _:
    case 1n+_ Gc.Tree.cell{_, _, Gc.Tree.con{_, Gc.Tree.cell{_, _, _}}} e _:
      match e _:


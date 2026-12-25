# selection: trees without words of arrays
# =======================================
#
# Flow has no arrays, so no leaf of the tree of a value or of a stack of frames is the word of
# one. A collection may give an array another word, and arr_hold.bend asks for such trees.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/arr_kept.bend as Ak
import ./rel.bend as Re
import ./sim_spec.bend as Ss

def pure.list(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, hx: Ak.Pure(x), hy: Ak.Pure(y)) -> Ak.Pure(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      hx
    case Fl.Val.lab{_}:
      (hx, (hy, Unit{}))
    case Fl.Val.rfl{}:
      (hx, (hy, Unit{}))
    case Fl.Val.opq{}:
      (hx, (hy, Unit{}))
    case Fl.Val.tup{_, _, _}:
      (hx, (hy, Unit{}))
    case Fl.Val.ctor{_, _}:
      (hx, (hy, Unit{}))
    case Fl.Val.nat{_}:
      (hx, (hy, Unit{}))
    case Fl.Val.u32{_}:
      (hx, (hy, Unit{}))
    case Fl.Val.word{_, _}:
      (hx, (hy, Unit{}))
    case Fl.Val.odd{_}:
      (hx, (hy, Unit{}))
    case Fl.Val.fun{_, _}:
      (hx, (hy, Unit{}))
    case Fl.Val.exp{_, _}:
      (hx, (hy, Unit{}))
    case Fl.Val.con{_, _}:
      (hx, (hy, Unit{}))

def pure.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: Ak.Pure(xs)) -> Ak.Pure(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      h

def pure.held(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, +no: {Gc.Wd.is_arr(w) == False{} : Bool}, h: Ak.Pure(xs)) -> Ak.Pure(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n:
      no
    case 1n+_:
      ({==}, h)

# LAW: the tree of a value
def value(v: Fl.Val, +in: Bool) -> Ak.Pure(Re.Val.tree(v, in)):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      (value(a, False{}), value(b, True{}))
    case Fl.Val.nil{} True{}:
      Unit{}
    case Fl.Val.con{+a, +b} False{}:
      pure.list(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), value(a, False{}), value(b, False{}))
    case Fl.Val.nil{} False{}:
      {==}
    case Fl.Val.tup{_, +a, +b} +in0:
      (value(a, False{}), (value(b, False{}), Unit{}))
    case Fl.Val.ctor{+k, +vs} +in0:
      pure.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), value(vs, True{}))
    case Fl.Val.fun{+f, +vs} +in0:
      pure.held(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.exp{+f, +vs} +in0:
      pure.held(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.lab{_} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{U32{_}} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}

# LAW: the tree of a stack of frames
def frames(fs: List<&2, Fl.Frame>) -> Ak.Pure(Re.Frames.tree(fs)):
  match fs:
    case Nil{}:
      ({==}, ({==}, Unit{}))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      ({==}, (frames(rest), value(vs, True{})))

def append(xs: Gc.Tree, +ys: Gc.Tree, h: Ak.Pure(xs), g: Ak.Pure(ys)) -> Ak.Pure(Re.Trees.append(xs, ys)):
  match xs h:
    case Gc.Tree.con{+x, +rest} Tuple{a, b}:
      (a, append(rest, ys, b, g))
    case Gc.Tree.nil{} _:
      g
    case Gc.Tree.leaf{_} _:
      g
    case Gc.Tree.cell{_, _, _} _:
      g

def flag(d: Bool, +k: Gc.Tree, h: Ak.Pure(k)) -> Ak.Pure(Re.Flag.trees(d, k)):
  match d:
    case False{}:
      (h, Unit{})
    case True{}:
      (h, ({==}, Unit{}))

# LAW: the trees of the words of a block
def block(w: Fl.Way, +f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Ak.Pure(Re.Block.trees(w, f, vs, fs)):
  match w vs:
    case Fl.Way.run{} +vs0:
      append(Re.Val.tree(vs0, True{}), Gc.Tree.con{Re.Frames.tree(fs), Gc.Tree.nil{}}, value(vs0, True{}), (frames(fs), Unit{}))
    case Fl.Way.fun{+d} Fl.Val.con{+x, +cs}:
      (value(Fl.Val.fun{f, cs}, False{}), (value(x, False{}), flag(d, Re.Frames.tree(fs), frames(fs))))
    case Fl.Way.exp{} +vs0:
      (value(Fl.Val.exp{f, vs0}, False{}), (frames(fs), Unit{}))
    case Fl.Way.frame{} Fl.Val.con{+v, +hs}:
      (value(v, False{}), (frames(Con{Fl.Frame{f, hs}, fs}), Unit{}))
    case Fl.Way.fun{_} Fl.Val.lab{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.rfl{}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.opq{}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.nil{}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.nat{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.u32{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.odd{_}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Way.fun{_} Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.lab{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.rfl{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.opq{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.nil{}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.nat{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.u32{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.word{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.odd{_}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Way.frame{} Fl.Val.exp{_, _}:
      Unit{}

# LAW: the trees of the words of a call
def call(c: Ss.Call) -> Ak.Pure(Ss.Call.trees(c)):
  match c:
    case Ss.Call.done{+v}:
      (value(v, False{}), (frames(Nil{}), Unit{}))
    case Ss.Call.block{+f, +w, +vs, +fs}:
      block(w, f, vs, fs)
    case Ss.Call.eval{+v, +fs}:
      (value(v, False{}), (frames(fs), Unit{}))
    case Ss.Call.apply{_, +f, +p, +fs}:
      (value(f, False{}), (value(p, False{}), (frames(fs), Unit{})))
    case Ss.Call.call{_, +q, +f, +x, +fs}:
      ({==}, (value(f, False{}), (value(x, False{}), (frames(fs), Unit{}))))

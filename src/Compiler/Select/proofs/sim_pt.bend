# selection: from one point of a block to the next
# ================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_env.bend as Se

# Trees
# -----

def ctor.value(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> Ss.T(Sh.Is.value(Re.Ctor.tree(n, k, d, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def held.value(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: Ss.T(Gc.Wd.is_plain(w))) -> Ss.T(Sh.Is.value(Re.Held.tree(n, w, t, f, xs))):
  match n:
    case 0n:
      h
    case 1n+_:
      {==}

def list.value(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, h: Ss.T(Sh.Is.value(x))) -> Ss.T(Sh.Is.value(Re.List.tree(b, x, y))):
  match b:
    case Fl.Val.nil{}:
      h
    case Fl.Val.con{_, _}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}

# each value has a tree that one word holds
def tree.value(v: Fl.Val) -> Ss.T(Sh.Is.value(Re.Tree.of(v))):
  match v:
    case Fl.Val.con{+a, +b}:
      list.value(b, Re.Tree.of(a), Re.Tree.of(b), tree.value(a))
    case Fl.Val.ctor{+k, +vs}:
      ctor.value(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs}:
      held.value(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.exp{+f, +vs}:
      held.value(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.nil{}:
      {==}

def frames.value(fs: List<&2, Fl.Frame>) -> Ss.T(Sh.Is.value(Re.Frames.tree(fs))):
  match fs:
    case Nil{}:
      {==}
    case Con{Fl.Frame{_, _}, _}:
      {==}

# Constants
# ---------

def leaf.here(h: Ss.Here, +w: Nt.Wd, plain: Ss.T(Gc.Wd.is_plain(w))) -> Ss.Here.holds(h, Gc.Tree.leaf{w}, w):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Inl{({==}, plain)}

# a value with no cell is held by its word
def flat.holds(v: Fl.Val, +h: Ss.Here, flat: Ss.T(Fl.Val.is_flat(v))) -> Ss.Here.holds(h, Re.Tree.of(v), Sl.Wd.of(v)):
  match v:
    case Fl.Val.nil{}:
      leaf.here(h, Sl.Wd.of(Fl.Val.nil{}), {==})
    case Fl.Val.lab{+k1}:
      leaf.here(h, Sl.Wd.of(Fl.Val.lab{k1}), {==})
    case Fl.Val.rfl{}:
      leaf.here(h, Sl.Wd.of(Fl.Val.rfl{}), {==})
    case Fl.Val.opq{}:
      leaf.here(h, Sl.Wd.of(Fl.Val.opq{}), {==})
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.tup{q1, a1, b1}), Sl.Wd.of(Fl.Val.tup{q1, a1, b1})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.nil{}}:
      leaf.here(h, Nt.Wd.ctor{k1}, {==})
    case Fl.Val.ctor{+k1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.con{x1, y1}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.con{x1, y1}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.lab{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.lab{k2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.lab{k2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.rfl{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.rfl{}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.rfl{}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.opq{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.opq{}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.opq{}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.tup{q2, a2, b2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.tup{q2, a2, b2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.ctor{k2, vs2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.ctor{k2, vs2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.nat{+n2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.nat{n2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.nat{n2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.u32{+u2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.u32{u2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.u32{u2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.word{n2, w2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.word{n2, w2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.odd{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.odd{k2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.odd{k2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.fun{f2, vs2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.fun{f2, vs2}})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.ctor{k1, Fl.Val.exp{f2, vs2}}), Sl.Wd.of(Fl.Val.ctor{k1, Fl.Val.exp{f2, vs2}})), flat)
    case Fl.Val.nat{+n1}:
      leaf.here(h, Sl.Wd.of(Fl.Val.nat{n1}), {==})
    case Fl.Val.u32{U32{+w1}}:
      leaf.here(h, Nt.Wd.u32{w1}, {==})
    case Fl.Val.word{+n1, +w1}:
      leaf.here(h, Sl.Wd.of(Fl.Val.word{n1, w1}), {==})
    case Fl.Val.odd{+k1}:
      leaf.here(h, Sl.Wd.of(Fl.Val.odd{k1}), {==})
    case Fl.Val.fun{+f1, Fl.Val.nil{}}:
      leaf.here(h, Nt.Wd.fun{f1}, {==})
    case Fl.Val.fun{+f1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.con{x1, y1}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.con{x1, y1}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.lab{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.lab{k2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.lab{k2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.rfl{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.rfl{}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.rfl{}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.opq{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.opq{}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.opq{}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.tup{q2, a2, b2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.tup{q2, a2, b2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.ctor{k2, vs2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.ctor{k2, vs2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.nat{+n2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.nat{n2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.nat{n2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.u32{+u2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.u32{u2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.u32{u2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.word{n2, w2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.word{n2, w2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.odd{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.odd{k2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.odd{k2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.fun{f2, vs2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.fun{f2, vs2}})), flat)
    case Fl.Val.fun{+f1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.fun{f1, Fl.Val.exp{f2, vs2}}), Sl.Wd.of(Fl.Val.fun{f1, Fl.Val.exp{f2, vs2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.nil{}}:
      leaf.here(h, Nt.Wd.exp{f1}, {==})
    case Fl.Val.exp{+f1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.con{x1, y1}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.con{x1, y1}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.lab{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.lab{k2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.lab{k2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.rfl{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.rfl{}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.rfl{}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.opq{}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.opq{}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.opq{}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.tup{q2, a2, b2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.tup{q2, a2, b2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.ctor{k2, vs2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.ctor{k2, vs2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.nat{+n2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.nat{n2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.nat{n2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.u32{+u2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.u32{u2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.u32{u2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.word{n2, w2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.word{n2, w2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.odd{+k2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.odd{k2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.odd{k2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.fun{f2, vs2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.fun{f2, vs2}})), flat)
    case Fl.Val.exp{+f1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.exp{f1, Fl.Val.exp{f2, vs2}}), Sl.Wd.of(Fl.Val.exp{f1, Fl.Val.exp{f2, vs2}})), flat)
    case Fl.Val.con{+x1, +y1}:
      K.ff(Ss.Here.holds(h, Re.Tree.of(Fl.Val.con{x1, y1}), Sl.Wd.of(Fl.Val.con{x1, y1})), flat)

def flat.good(v: Fl.Val, flat: Ss.T(Fl.Val.is_flat(v))) -> Ss.T(Re.Val.is_good(v, Re.Place.value{})):
  match v:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.tup{q1, a1, b1}, Re.Place.value{})), flat)
    case Fl.Val.ctor{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.ctor{+k1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.con{x1, y1}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.lab{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.lab{k2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.rfl{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.rfl{}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.opq{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.opq{}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.tup{q2, a2, b2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.ctor{k2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.nat{+n2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.nat{n2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.u32{+u2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.u32{u2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.word{n2, w2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.odd{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.odd{k2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.fun{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.ctor{+k1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.ctor{k1, Fl.Val.exp{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.nat{_}:
      flat
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      flat
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.fun{+f1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.con{x1, y1}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.lab{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.lab{k2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.rfl{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.rfl{}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.opq{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.opq{}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.tup{q2, a2, b2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.ctor{k2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.nat{+n2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.nat{n2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.u32{+u2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.u32{u2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.word{n2, w2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.odd{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.odd{k2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.fun{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.fun{+f1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.fun{f1, Fl.Val.exp{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{_, Fl.Val.nil{}}:
      {==}
    case Fl.Val.exp{+f1, Fl.Val.con{+x1, +y1}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.con{x1, y1}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.lab{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.lab{k2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.rfl{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.rfl{}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.opq{}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.opq{}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.tup{+q2, +a2, +b2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.tup{q2, a2, b2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.ctor{+k2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.ctor{k2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.nat{+n2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.nat{n2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.u32{+u2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.u32{u2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.word{+n2, +w2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.word{n2, w2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.odd{+k2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.odd{k2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.fun{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.fun{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.exp{+f1, Fl.Val.exp{+f2, +vs2}}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.exp{f1, Fl.Val.exp{f2, vs2}}, Re.Place.value{})), flat)
    case Fl.Val.con{+x1, +y1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.con{x1, y1}, Re.Place.value{})), flat)

# Points
# ------

# a point in the code of a block: Select's environment env, the frame k and the number n of
# locals; the locals ls and the heap h; the values e and the frames fs of Flow
type Pt is Data:
  Pt{env: Sl.Env, k: Nt.Exp, n: Nat, ls: List<&2, Nt.Wd>, h: Ss.Here, e: Fl.Val, fs: List<&2, Fl.Frame>}

# the locals and the heap at p are those of Flow's values, and there is room for a words
def At(+x: Ss.Fix, p: Pt, +a: Nat) -> Data:
  match p:
    case Pt{+env, k, +n, +ls, +h, +e, +fs}:
      Gc.And(Ss.Here.live(x, h), Gc.And(Ss.Here.room(h, a), Gc.And({List.length(&2, Nt.Wd, ls) == n : Nat}, Gc.And(Se.Env.rel(e, env, 0n, ls, h),
        Gc.And(Se.Exp.holds(k, Re.Frames.tree(fs), ls, h), Gc.And(Ss.T(Re.Val.is_good(e, Re.Place.held{})), Ss.T(Re.Frames.are_good(fs))))))))

# one more local, and the heap i
def Pt.local(p: Pt, w: Nt.Wd, i: Ss.Here) -> Pt:
  match p:
    case Pt{env, k, n, ls, _, e, fs}:
      Pt{env, k, 1n+n, Nt.Wds.snoc(ls, w), i, e, fs}

# one more value v, which the expression x gives
def Pt.value(p: Pt, x: Nt.Exp, v: Fl.Val) -> Pt:
  match p:
    case Pt{env, k, n, ls, h, e, fs}:
      Pt{Sl.Env.snoc(env, x), k, n, ls, h, Fl.Val.snoc(e, v), fs}

# one more frame f, which the expression x gives
def Pt.frame(p: Pt, x: Nt.Exp, f: Fl.Frame) -> Pt:
  match p:
    case Pt{env, _, n, ls, h, e, fs}:
      Pt{env, x, n, ls, h, e, Con{f, fs}}

def Pt.env(p: Pt) -> Sl.Env:
  match p:
    case Pt{env, _, _, _, _, _, _}:
      env

def Pt.k(p: Pt) -> Nt.Exp:
  match p:
    case Pt{_, k, _, _, _, _, _}:
      k

def Pt.n(p: Pt) -> Nat:
  match p:
    case Pt{_, _, n, _, _, _, _}:
      n

def Pt.ls(p: Pt) -> List<&2, Nt.Wd>:
  match p:
    case Pt{_, _, _, ls, _, _, _}:
      ls

def Pt.h(p: Pt) -> Ss.Here:
  match p:
    case Pt{_, _, _, _, h, _, _}:
      h

def Pt.e(p: Pt) -> Fl.Val:
  match p:
    case Pt{_, _, _, _, _, e, _}:
      e

def Pt.fs(p: Pt) -> List<&2, Fl.Frame>:
  match p:
    case Pt{_, _, _, _, _, _, fs}:
      fs

def good.snoc(e: Fl.Val, +v: Fl.Val, +h: Ss.T(Re.Val.is_good(e, Re.Place.held{})), +g: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> Ss.T(Re.Val.is_good(Fl.Val.snoc(e, v), Re.Place.held{})):
  match e:
    case Fl.Val.nil{}:
      K.and.i(Re.Val.is_good(v, Re.Place.value{}), True{}, g, {==})
    case Fl.Val.con{+a, +b}:
      K.and.i(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(Fl.Val.snoc(b, v), Re.Place.held{}), K.and.l(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h),
        good.snoc(b, v, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h), g))
    case Fl.Val.lab{+k1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.lab{k1}, v), Re.Place.held{})), h)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.rfl{}, v), Re.Place.held{})), h)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.opq{}, v), Re.Place.held{})), h)
    case Fl.Val.tup{+q1, +a1, +b1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.tup{q1, a1, b1}, v), Re.Place.held{})), h)
    case Fl.Val.ctor{+k1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.ctor{k1, vs1}, v), Re.Place.held{})), h)
    case Fl.Val.nat{+n1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.nat{n1}, v), Re.Place.held{})), h)
    case Fl.Val.u32{+u1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.u32{u1}, v), Re.Place.held{})), h)
    case Fl.Val.word{+n1, +w1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.word{n1, w1}, v), Re.Place.held{})), h)
    case Fl.Val.odd{+k1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.odd{k1}, v), Re.Place.held{})), h)
    case Fl.Val.fun{+f1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.fun{f1, vs1}, v), Re.Place.held{})), h)
    case Fl.Val.exp{+f1, +vs1}:
      K.ff(Ss.T(Re.Val.is_good(Fl.Val.snoc(Fl.Val.exp{f1, vs1}, v), Re.Place.held{})), h)

def good.at(e: Fl.Val, i: Nat, +v: Fl.Val, +h: Ss.T(Re.Val.is_good(e, Re.Place.held{})), at: {Fl.Val.at(e, i) == Some{v} : Maybe<&2, Fl.Val>}) -> Ss.T(Re.Val.is_good(v, Re.Place.value{})):
  match e i:
    case Fl.Val.con{+a, +b} 0n:
      %K.some.inj(Fl.Val, a, v, at) : Ss.T(Re.Val.is_good(_, Re.Place.value{}))
      K.and.l(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h)
    case Fl.Val.con{+a, +b} 1n+j:
      good.at(b, j, v, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), h), at)
    case Fl.Val.nil{} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.lab{_} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.rfl{} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.opq{} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.tup{_, _, _} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.ctor{_, _} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.nat{_} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.u32{_} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.word{_, _} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.odd{_} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.fun{_, _} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)
    case Fl.Val.exp{_, _} _:
      K.none.some(Fl.Val, Ss.T(Re.Val.is_good(v, Re.Place.value{})), v, at)

def at.local(+x: Ss.Fix, +a: Nat, +b: Nat, p: Pt, at: At(x, p, Nat.add(a, b)), +w: Nt.Wd, +i: Ss.Here, live: Ss.Here.live(x, i), +after: Ss.Here.after(a, Pt.h(p), i)) -> At(x, Pt.local(p, w, i), b):
  match p at:
    case Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (Sh.room.after(a, h, i, after, b, room), ((%len : {List.length(&2, Nt.Wd, Nt.Wds.snoc(ls, w)) == 1n+_ : Nat}; Se.length.snoc(ls, w)),
        (Se.rel.next(e, env, 0n, ls, h, i, a, after, w, rel), (Se.exp.next(k, Re.Frames.tree(fs), ls, h, i, a, after, w, top), (ge, gf))))))

def at.value(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +z: Nt.Exp, +v: Fl.Val, holds: Se.Exp.holds(z, Re.Tree.of(v), Pt.ls(p), Pt.h(p)), good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))) -> At(x, Pt.value(p, z, v), a):
  match p at:
    case Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{top, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (Se.rel.more(e, env, z, v, 0n, ls, h, rel, holds), (top, (good.snoc(e, v, ge, good), gf))))))

def at.frame(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +z: Nt.Exp, +f: Nt.Fn, +vs: Fl.Val, holds: Se.Exp.holds(z, Re.Frames.tree(Con{Fl.Frame{f, vs}, Pt.fs(p)}), Pt.ls(p), Pt.h(p)),
  good: Ss.T(Re.Val.is_good(vs, Re.Place.held{}))) -> At(x, Pt.frame(p, z, Fl.Frame{f, vs}), a):
  match p at:
    case Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{live, Tuple{room, Tuple{len, Tuple{rel, Tuple{_, Tuple{ge, gf}}}}}}:
      (live, (room, (len, (rel, (holds, (ge, K.and.i(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(fs), good, gf)))))))

# the word in the newest local
def at.last(+x: Ss.Fix, +a: Nat, p: Pt, at: At(x, p, a), +w: Nt.Wd, +i: Ss.Here, +z: Gc.Tree, holds: Ss.Here.holds(i, z, w)) -> Se.Exp.holds(Nt.Exp.loc{Pt.n(p)}, z, Pt.ls(Pt.local(p, w, i)), i):
  match p at:
    case Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (w, ((%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w)), holds))

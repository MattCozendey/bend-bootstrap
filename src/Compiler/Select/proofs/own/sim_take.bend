# sim_take.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ../sim_val.bend as Sv
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_call.bend as ScQ
import ./sim_atoms.bend as SaQ
import ./sim_op.bend as SoQ

def take(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +zs: Gc.Tree, ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, all: SsQ.Here.all(own9, h, Gc.Tree.con{z, zs}, ws), go: @+w: Nt.Wd -> @+more: List<&2, Nt.Wd> -> SsQ.Here.holds(own9, h, z, w) -> SsQ.Here.all(own9, h, zs, more) -> g(Con{w, more})) -> g(ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Con{+w, +more} Tuple{a, b}:
      go(w, more, a, b)
    case Ss.Here{_, _, _, _, _} Nil{} b:
      Empty.absurd(g(Nil{}), b)

def take.end(+own9: Ow.Own, h: Ss.Here, ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, all: SsQ.Here.all(own9, h, Gc.Tree.nil{}, ws), go: g(Nil{})) -> g(ws):
  match h ws all:
    case Ss.Here{_, _, _, _, _} Nil{} _:
      go
    case Ss.Here{_, _, _, _, _} Con{+w, +more} b:
      Empty.absurd(g(Con{w, more}), b)

def two(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: SsQ.Here.all(own9, h, Re.Pair.trees(z1, z2), ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> SsQ.Here.holds(own9, h, z1, w1) -> SsQ.Here.holds(own9, h, z2, w2) -> g([w1, w2])) -> g(ws):
  take(own9, h, z1, Gc.Tree.con{z2, Gc.Tree.nil{}}, ws, g, all, +w1 => +m1 => a1 => r1 => take(own9, h, z2, Gc.Tree.nil{}, m1, m => g(Con{w1, m}), r1, +w2 => +m2 => a2 => r2 => take.end(own9, h, m2, m => g(Con{w1, Con{w2, m}}), r2, go(w1, w2, a1, a2))))

def three(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: SsQ.Here.all(own9, h, Gc.Tree.con{z1, Re.Pair.trees(z2, z3)}, ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> @+w3: Nt.Wd -> SsQ.Here.holds(own9, h, z1, w1) -> SsQ.Here.holds(own9, h, z2, w2) -> SsQ.Here.holds(own9, h, z3, w3) -> g([w1, w2, w3])) -> g(ws):
  take(own9, h, z1, Re.Pair.trees(z2, z3), ws, g, all, +w1 => +m1 => a1 => r1 => two(own9, h, z2, z3, m1, m => g(Con{w1, m}), r1, +w2 => +w3 => a2 => a3 => go(w1, w2, w3, a1, a2, a3)))

def four(+own9: Ow.Own, +h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +z3: Gc.Tree, +z4: Gc.Tree, +ws: List<&2, Nt.Wd>, -g: List<&2, Nt.Wd> -> Data, +all: SsQ.Here.all(own9, h, Gc.Tree.con{z1, Gc.Tree.con{z2, Re.Pair.trees(z3, z4)}}, ws),
  go: @+w1: Nt.Wd -> @+w2: Nt.Wd -> @+w3: Nt.Wd -> @+w4: Nt.Wd -> SsQ.Here.holds(own9, h, z1, w1) -> SsQ.Here.holds(own9, h, z2, w2) -> SsQ.Here.holds(own9, h, z3, w3) -> SsQ.Here.holds(own9, h, z4, w4) -> g([w1, w2, w3, w4])) -> g(ws):
  take(own9, h, z1, Gc.Tree.con{z2, Re.Pair.trees(z3, z4)}, ws, g, all, +w1 => +m1 => a1 => r1 => three(own9, h, z2, z3, z4, m1, m => g(Con{w1, m}), r1, +w2 => +w3 => +w4 => a2 => a3 => a4 => go(w1, w2, w3, w4, a1, a2, a3, a4)))

def word.is(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i)), +a: Sv.Ad, +e: {w == Sv.Val.word(v, a) : Nt.Wd}) -> g(w):
  %Equal.sym(Nt.Wd, w, Sv.Val.word(v, a), e) : g(_)
  go(a, (%e : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds))

def word.of(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i)), e: Hp.Ex(Sv.Ad, a => {w == Sv.Val.word(v, a) : Nt.Wd})) -> g(w):
  match e:
    case Tuple{+a, q}:
      word.is(own9, h, v, g, w, holds, go, a, q)

def word(+own9: Ow.Own, +h: Ss.Here, +v: Fl.Val, -g: Nt.Wd -> Data, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), go: @+i: Sv.Ad -> SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, i)) -> g(Sv.Val.word(v, i))) -> g(w):
  word.of(own9, h, v, g, w, holds, go, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))

def leaf(+own9: Ow.Own, +h: Ss.Here, +u: Nt.Wd, -g: Nt.Wd -> Data, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.leaf{u}, w), go: g(u)) -> g(w):
  %Equal.sym(Nt.Wd, w, u, SvQ.leaf.word(own9, h, u, w, holds)) : g(_)
  go

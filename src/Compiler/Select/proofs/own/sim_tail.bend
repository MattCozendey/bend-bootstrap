# sim_tail.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ./sim_val.bend as SvQ
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../sim_tail.bend as Me9
import ./sim_heap.bend as ShQ
import ../../impl.bend as Sl
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ./sim_env.bend as SeQ
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../sim_end.bend as Sn
import ./sim_atoms.bend as SaQ
import ./sim_op.bend as SoQ
import ./sim_pt.bend as SpQ
import ../../../Flow/proofs/view.bend as Fv
import ../../../../Shared/proofs/kit.bend as K
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ

def head.of(+own9: Ow.Own, +h: Ss.Here, +l: Maybe<&2, Nt.Wd>, +u: Nt.Wd, r: Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Gc.Tree.leaf{u}, v)))) -> {l == Some{u} : Maybe<&2, Nt.Wd>}:
  match r:
    case Tuple{+v, Tuple{e, holds}}:
      %SvQ.leaf.word(own9, h, u, v, holds) : {l == Some{_} : Maybe<&2, Nt.Wd>}
      e

def frames.head(+own9: Ow.Own, fs: List<&2, Fl.Frame>, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +k: Nt.Exp, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.State.exp(Ss.Here.state(h), k, ls) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Re.Frames.tree(fs), w)) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls) == Some{Me9.Frames.head(fs)} : Maybe<&2, Nt.Wd>}:
  match fs:
    case Nil{}:
      head.of(own9, h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}, ShQ.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Re.Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}), w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, {==}, {==}, k, ls, g))
    case Con{Fl.Frame{+f, +vs}, +rest}:
      head.of(own9, h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{k, 0n}, ls), Nt.Wd.hdr{2n+Fl.Val.length(vs), f}, ShQ.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.frame{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(vs, True{})}}, w, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, {==}, {==}, k, ls, g))

def Frame.held(+own9: Ow.Own, +pt: Sp.Pt) -> Data:
  SeQ.Evals(own9, Sp.Pt.k(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt))

def fun.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs), i))) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.fun{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      Me9.if.pick(False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.fun{f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.fun{f}, False{}, g, {==}), g)
    case 1n+(+p):
      Me9.if.pick(True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        head.of(own9, h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQ.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.fun{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.fun{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def exp.code(+own9: Ow.Own, l: Nat, +f: Nt.Fn, +xs: Gc.Tree, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.tight(own9, x, h), +ea: Nt.Exp, +ls: List<&2, Nt.Wd>, +i: Sv.Ad, +g: {Nt.State.exp(Ss.Here.state(h), ea, ls) == Some{Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i)} : Maybe<&2, Nt.Wd>},
  holds: SsQ.Here.holds(own9, h, Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), Sv.Tree.word(Re.Held.tree(l, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs), i))) -> {Nt.State.exp(Ss.Here.state(h), Sl.Exp.code(ea), ls) == Some{Me9.Held.head(l, Nt.Wd.exp{f}, f)} : Maybe<&2, Nt.Wd>}:
  match l:
    case 0n:
      Me9.if.pick(False{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.exp{f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.exp{f}, False{}, g, {==}), g)
    case 1n+(+p):
      Me9.if.pick(True{}, h, Nt.Test.ptr{}, ea, Nt.Exp.load{ea, 0n}, ea, ls, Nt.Wd.hdr{2n+p, f}, Sn.test.one(h, Nt.Test.ptr{}, ea, ls, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, True{}, g, {==}),
        head.of(own9, h, Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{ea, 0n}, ls), Nt.Wd.hdr{2n+p, f}, ShQ.load(own9, x, fine, h, ShQ.tight.live(own9, x, h, live), Nt.Cell.exp{}, {==}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs}, Nt.Wd.ptr{Nt.Cell.exp{}, False{}, Sv.Ad.a(i), Sv.Ad.u(i)}, holds, 0n, Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, {==}, {==}, ea, ls, g)))

def all.nil(+own9: Ow.Own, h: Ss.Here) -> SsQ.Here.all(own9, h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def call.all(+own9: Ow.Own, d0: Bool, +h: Ss.Here, +zf: Gc.Tree, +zx: Gc.Tree, +zk: Gc.Tree, +wf: Nt.Wd, +wx: Nt.Wd, +wk: Nt.Wd, a: SsQ.Here.holds(own9, h, zf, wf), b: SsQ.Here.holds(own9, h, zx, wx), c: SsQ.Here.holds(own9, h, zk, wk)) ->
  SsQ.Here.all(own9, h, Gc.Tree.con{zf, Gc.Tree.con{zx, Re.Flag.trees(d0, zk)}}, Me9.Call.ws(d0, wf, wx, wk)):
  match d0:
    case False{}:
      SaQ.all.con(own9, h, zf, Gc.Tree.con{zx, Gc.Tree.con{zk, Gc.Tree.nil{}}}, wf, [wx, wk], a, SaQ.all.con(own9, h, zx, Gc.Tree.con{zk, Gc.Tree.nil{}}, wx, [wk], b, SaQ.all.con(own9, h, zk, Gc.Tree.nil{}, wk, Nil{}, c, all.nil(own9, h))))
    case True{}:
      SaQ.all.con(own9, h, zf, Gc.Tree.con{zx, Re.Pair.trees(zk, Gc.Tree.leaf{Nt.Wd.nil{}})}, wf, [wx, wk, Nt.Wd.nil{}], a, SaQ.all.con(own9, h, zx, Re.Pair.trees(zk, Gc.Tree.leaf{Nt.Wd.nil{}}), wx, [wk, Nt.Wd.nil{}], b,
        SoQ.all.two(own9, h, zk, Gc.Tree.leaf{Nt.Wd.nil{}}, wk, Nt.Wd.nil{}, c, SpQ.leaf.here(own9, h, Nt.Wd.nil{}, {==}))))

def all.then.go(+own9: Ow.Own, ws: List<&2, Nt.Wd>, vs: Fl.Val, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ow.Holds.all(own9, Re.Val.tree(vs, True{}), ms, new, old, ws), +zk: Gc.Tree, +wk: Nt.Wd, +hk: Ow.Holds(own9, zk, ms, new, old, wk)) ->
  Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws, [wk])):
  match ws all:
    case Nil{} a0:
      Fv.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.held{}),
        u => Ow.Holds.all(own9, Re.Val.tree(u, True{}), ms, new, old, Nil{}) -> Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(u, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, [wk]),
        good, {==}, _ => _ => (hk, Unit{}),
        +a => +b => _ => r => Empty.absurd(Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(Fl.Val.con{a, b}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, [wk]), r))(a0)
    case Con{+w, +more} a0:
      Fv.val.list_elim(vs, u => Re.Val.is_good(u, Re.Place.held{}),
        u => Ow.Holds.all(own9, Re.Val.tree(u, True{}), ms, new, old, Con{w, more}) -> Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(u, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, Con{w, List.append(&2, Nt.Wd, more, [wk])}),
        good, {==},
        _ => r => Empty.absurd(Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(Fl.Val.nil{}, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, Con{w, List.append(&2, Nt.Wd, more, [wk])}), r),
        +a => +b => +gd => p => Me9.all.then.pair(Ow.Holds(own9, Re.Tree.of(a), ms, new, old, w), Ow.Holds.all(own9, Re.Val.tree(b, True{}), ms, new, old, more), Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(b, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, more, [wk])), p,
          r => all.then.go(own9, more, b, ms, new, old, K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), gd), r, zk, wk, hk)))(a0)

def all.then.of(+own9: Ow.Own, vs: Fl.Val, ws: List<&2, Nt.Wd>, +ms: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: Ow.Holds.all(own9, Re.Val.tree(vs, True{}), ms, new, old, ws), +zk: Gc.Tree, +wk: Nt.Wd, +hk: Ow.Holds(own9, zk, ms, new, old, wk)) ->
  Ow.Holds.all(own9, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), ms, new, old, List.append(&2, Nt.Wd, ws, [wk])):
  all.then.go(own9, ws, vs, ms, new, old, good, all, zk, wk, hk)

def all.then(+own9: Ow.Own, h: Ss.Here, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), all: SsQ.Here.all(own9, h, Re.Val.tree(vs, True{}), ws), +zk: Gc.Tree, +wk: Nt.Wd, hk: SsQ.Here.holds(own9, h, zk, wk)) ->
  SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(vs, True{}), Gc.Tree.con{zk, Gc.Tree.nil{}}), List.append(&2, Nt.Wd, ws, [wk])):
  match h:
    case Ss.Here{+ms, _, _, +new, +old}:
      all.then.of(own9, vs, ws, ms, new, old, good, all, zk, wk, hk)

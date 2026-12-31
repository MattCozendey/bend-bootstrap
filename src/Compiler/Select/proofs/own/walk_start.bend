# walk_start.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./walk_runs.bend as RnQ
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./walk_fast.bend as FaQ
import ../walk_start.bend as Me9
import ../../../../Shared/proofs/kit.bend as K
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../rel.bend as Re
import ../../../Native/impl.bend as Nt
import ./sim_entry.bend as EQ
import ../../../Flow/proofs/view.bend as Fv
import ./sim_pt.bend as SpQ
import ./sim_heap.bend as ShQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_code.bend as CQ
import ./walk_new.bend as WnQ

def next.live(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQ.Next(own9, x, h, k)) -> SsQ.Here.live(own9, x, k):
  (l, _) = a
  l

def next.after(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQ.Next(own9, x, h, k)) -> SsQ.Here.after(own9, 0n, h, k):
  (_, b) = a
  b

def Split(+own9: Ow.Own, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, r => Hp.Ex(Nt.Wd, w => Hp.Ex(List<&2, Nt.Wd>, m => K.P2({vs == Fl.Val.con{u, r} : Fl.Val}, K.P2({ws == Con{w, m} : List<&2, Nt.Wd>}, K.P2(FaQ.Has(own9, h, u, w), K.P2(Ss.T(Re.Val.is_good(r, Re.Place.held{})), K.P2({Fl.Val.length(r) == n : Nat}, SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(r, True{}), Me9.One(zk)), m))))))))))

def split.con(+own9: Ow.Own, +u: Fl.Val, +r: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(u, Re.Place.value{}) && Re.Val.is_good(r, Re.Place.held{})), len: {1n+Fl.Val.length(r) == 1n+n : Nat}, all: EQ.Head(own9, h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), Me9.One(zk)), ws)) -> Split(own9, Fl.Val.con{u, r}, ws, n, h, zk):
  match all:
    case Tuple{+w, Tuple{+m, Tuple{ew, Tuple{hw, hs}}}}:
      (u, (r, (w, (m, ({==}, (ew, ((K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), hw), (K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(r, Re.Place.held{}), good), (K.succ.inj(Fl.Val.length(r), n, len), hs)))))))))

def split(+own9: Ow.Own, vs: Fl.Val, +ws: List<&2, Nt.Wd>, +n: Nat, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 1n+n : Nat}, all: SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(vs, True{}), Me9.One(zk)), ws)) -> Split(own9, vs, ws, n, h, zk):
  Fv.val.at.f2(12n, 11n, Data, vs,
    it => Ss.T(Re.Val.is_good(it, Re.Place.held{})),
    _ => {False{} == True{} : Bool},
    it => result => @+good: result -> @len: {Fl.Val.length(it) == 1n+n : Nat} -> @all: SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(it, True{}), Me9.One(zk)), ws) -> Split(own9, it, ws, n, h, zk),
    +it => +good => len => all => K.ff(Split(own9, it, ws, n, h, zk), good), {==},
    +u => +r => +good => len => all => split.con(own9, u, r, ws, n, h, zk, good, len, EQ.head(own9, h, Re.Tree.of(u), Re.Trees.append(Re.Val.tree(r, True{}), Me9.One(zk)), ws, all)),
    +good => len => all => K.zero.succ(Split(own9, Fl.Val.nil{}, ws, n, h, zk), n, len))(good, len, all)

def Last(+own9: Ow.Own, +vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree) -> Data:
  K.P2({vs == Fl.Val.nil{} : Fl.Val}, Hp.Ex(Nt.Wd, w => K.P2({ws == [w] : List<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, zk, w))))

def last.nil(+own9: Ow.Own, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, all: EQ.Head(own9, h, zk, Gc.Tree.nil{}, ws)) -> Last(own9, Fl.Val.nil{}, ws, h, zk):
  match all:
    case Tuple{+w, Tuple{+m, Tuple{ew, Tuple{hw, hs}}}}:
      ({==}, (w, ((%EQ.end(own9, h, m, hs) : {ws == Con{w, _} : List<&2, Nt.Wd>}; ew), hw)))

def last(+own9: Ow.Own, vs: Fl.Val, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +zk: Gc.Tree, +good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), len: {Fl.Val.length(vs) == 0n : Nat}, all: SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(vs, True{}), Me9.One(zk)), ws)) -> Last(own9, vs, ws, h, zk):
  Fv.val.at.f2(11n, 12n, Data, vs,
    it => Ss.T(Re.Val.is_good(it, Re.Place.held{})),
    _ => {False{} == True{} : Bool},
    it => result => @+good: result -> @len: {Fl.Val.length(it) == 0n : Nat} -> @all: SsQ.Here.all(own9, h, Re.Trees.append(Re.Val.tree(it, True{}), Me9.One(zk)), ws) -> Last(own9, it, ws, h, zk),
    +it => +good => len => all => K.ff(Last(own9, it, ws, h, zk), good), {==},
    +good => len => all => last.nil(own9, ws, h, zk, EQ.head(own9, h, zk, Gc.Tree.nil{}, ws, all)),
    +u => +r => +good => len => all => K.zero.succ(Last(own9, Fl.Val.con{u, r}, ws, h, zk), Fl.Val.length(r), Equal.sym(Nat, 1n+Fl.Val.length(r), 0n, len)))(good, len, all)

def room.part(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +vs: Fl.Val, +c: Nat, +n: Nat, +fs: List<&2, Fl.Frame>, +a: Nat, +le: Gc.Le(a, c), at: SpQ.At(own9, x, Me9.Pt.of(n, ws, h, vs, fs), c)) -> Ss.Here.room(h, a):
  match at:
    case Tuple{_, Tuple{room, _}}:
      Me9.here.less(h, a, c, le, room)

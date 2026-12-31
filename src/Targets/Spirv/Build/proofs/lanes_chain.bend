# A word that holds frames points to the first one, and this one to the next
# =========================================================================
#
# S.Holds says that a word holds the tree of the frames fs. The first lane walks down its stack in the memory itself (Learn of ../../Machine/group.bend). LEMMAS: a frame of fs is a cell of the lane or a shown one, and its
# second word holds the frames below it. After the last one comes the bottom frame, at its own address: no other cell can hold its second word, none.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as As
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_frame.bend as Fr

def Mem() -> Data:
  H.Mem()

def Spots() -> Data:
  H.Spots()

# a cell of n words at a is one of these
def Placed(+new: Spots(), +old: Spots(), +shown: Spots(), +a: Nat, +n: Nat) -> Data:
  Gc.Alt(Gc.Spots.has(new, a, n), Gc.Alt(Gc.Spots.has(old, a, n), Gc.Spots.has(shown, a, n)))

def Frame.ptr(+a: Nat, +o: Bool) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, o}

def Sized(+m: Mem(), +a: Nat, +n: Nat) -> Data:
  Gc.And({Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, Gc.Le(2n, n))

# The trees themselves
# --------------------

# the word w points to a frame whose second word holds the tree z
def Kid(+z: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Hp.Ex(Nat, n => Gc.And({w == Frame.ptr(a, o) : Nt.Wd}, Gc.And(Sized(m, a, n), Gc.And(Placed(new, old, shown, a, n), S.Holds.at(z, m, new, old, shown, Gc.At.word{Nt.Mem.get(m, 1n+a)})))))))

def wide(+z0: Gc.Tree, +z: Gc.Tree, +more: Gc.Tree) -> Gc.Le(2n, Gc.Tree.count(Gc.Tree.con{z0, Gc.Tree.con{z, more}})):
  K.le.of_zero(Gc.Tree.count(more))

# with more cells the word holds the same
def lifted(+z: Gc.Tree, +m: Mem(), +new1: Spots(), +old1: Spots(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, +sn: Hp.Spots.same(new1, m, m), +so: Hp.Spots.same(old1, m, m), +mn: Hp.Spots.more(new1, new), +mo: Hp.Spots.more(old1, old), h: S.Holds.at(z, m, new1, old1, shown, Gc.At.word{w})) ->
  S.Holds.at(z, m, new, old, shown, Gc.At.word{w}):
  H.keep.at(z, m, new1, old1, shown, m, new, old, shown, (sn, (so, (mn, (mo, {==})))), Kp.same.refl(shown, m), Kp.more.refl(shown), Gc.At.word{w}, Unit{}, h)

def app.none(ps: Spots()) -> {List.append(&2, Gc.Spot, ps, Nil{}) == ps : Spots()}:
  match ps:
    case Nil{}:
      {==}
    case Con{+p, +rest}:
      Equal.cong(Spots(), Spots(), z => Con{p, z}, List.append(&2, Gc.Spot, rest, Nil{}), rest, app.none(rest))

def none.more(+ps: Spots()) -> Hp.Spots.more(Nil{}, ps):
  (ps, Equal.sym(Spots(), List.append(&2, Gc.Spot, ps, Nil{}), ps, app.none(ps)))

# a frame is no leaf
def no.leaves(z0: Gc.Tree, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +more: Gc.Tree, +m: Mem(), +a: Nat, -G: Data, h: Gc.Holds.leaves(Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.cell{t, d, zs}, more}}, m, a)) -> G:
  match z0 h:
    case Gc.Tree.leaf{_} Tuple{_, Tuple{_, x}}:
      Empty.absurd(G, x)
    case Gc.Tree.cell{_, _, _} x:
      Empty.absurd(G, x)
    case Gc.Tree.nil{} x:
      Empty.absurd(G, x)
    case Gc.Tree.con{_, _} x:
      Empty.absurd(G, x)

def kid.at(+t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +z0: Gc.Tree, +more: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.cell{t, d, zs}, more}}, m, new, old, shown, w)) -> Kid(Gc.Tree.cell{t, d, zs}, m, new, old, shown, w):
  (+a, (+o, (e, (+size, (_, wh))))) = h
  match wh:
    case Inl{(has, (_, (hz, _)))}:
      (a, (o, (2n+Gc.Tree.count(more), (e, ((size, wide(z0, Gc.Tree.cell{t, d, zs}, more)), (Inl{has}, hz))))))
    case Inr{Inl{(has, (_, (hz, _)))}}:
      (a, (o, (2n+Gc.Tree.count(more), (e, ((size, wide(z0, Gc.Tree.cell{t, d, zs}, more)), (Inr{Inl{has}}, lifted(Gc.Tree.cell{t, d, zs}, m, Nil{}, Gc.Spots.gen(old, a), new, old, shown, Nt.Mem.get(m, 1n+a), Unit{}, Kp.same.refl(Gc.Spots.gen(old, a), m), none.more(new), Kp.gen.more(old, a), hz)))))))
    case Inr{Inr{Inl{(has, (_, (_, (hz, _))))}}}:
      (a, (o, (2n+Gc.Tree.count(more), (e, ((size, wide(z0, Gc.Tree.cell{t, d, zs}, more)), (Inr{Inr{has}}, lifted(Gc.Tree.cell{t, d, zs}, m, Nil{}, Nil{}, new, old, shown, Nt.Mem.get(m, 1n+a), Unit{}, Unit{}, none.more(new), none.more(old), hz)))))))
    case Inr{Inr{Inr{(_, (_, (_, lv)))}}}:
      no.leaves(z0, t, d, zs, more, m, a, Kid(Gc.Tree.cell{t, d, zs}, m, new, old, shown, w), lv)

# the word w points to the bottom frame
def Ground(+w: Nt.Wd) -> Data:
  Hp.Ex(Bool, o => {w == Frame.ptr(Rt.Bottom.frame(), o) : Nt.Wd})

def no.none(-G: Data, +u: Nt.Wd, h: Gc.And({Nt.Wd.none{} == u : Nt.Wd}, {Gc.Wd.is_plain(u) == True{} : Bool})) -> G:
  (e, p) = h
  K.ff(G, (%Equal.sym(Nt.Wd, Nt.Wd.none{}, u, e) : {Gc.Wd.is_plain(_) == True{} : Bool}; p))

def ground.at(+z0: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, h: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, m, new, old, shown, w)) -> Ground(w):
  (+a, (+o, (e, (_, (_, wh))))) = h
  match wh:
    case Inl{(_, (_, (hz, _)))}:
      no.none(Ground(w), Nt.Mem.get(m, 1n+a), hz)
    case Inr{Inl{(_, (_, (hz, _)))}}:
      no.none(Ground(w), Nt.Mem.get(m, 1n+a), hz)
    case Inr{Inr{Inl{(_, (_, (_, (hz, _))))}}}:
      no.none(Ground(w), Nt.Mem.get(m, 1n+a), hz)
    case Inr{Inr{Inr{(_, (q, (_, _)))}}}:
      (o, (%q : {w == Frame.ptr(_, o) : Nt.Wd}; e))

# With flat arrays in place of parts of the tree
# ----------------------------------------------

def Frame.cell(+zs: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{Nt.Cell.frame{}, False{}, zs}

# the word w points to a frame whose second word holds the tree z in the memory m, and arrays may stand for parts of z
def Next(+z: Gc.Tree, +m: Mem(), y: S.Lay, +shown: Spots(), +w: Nt.Wd) -> Data:
  match y:
    case S.Lay{+new, +old}:
      Hp.Ex(Nat, a => Hp.Ex(Bool, o => Hp.Ex(Nat, n => Gc.And({w == Frame.ptr(a, o) : Nt.Wd}, Gc.And(Sized(m, a, n), Gc.And(Placed(new, old, shown, a, n), S.Holds(m, S.Lay{new, old}, shown, z, Nt.Mem.get(m, 1n+a))))))))

def next.plain(+z: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, h: Kid(z, m, new, old, shown, w)) -> Next(z, m, S.Lay{new, old}, shown, w):
  (a, (o, (n, (e, (s, (p, x)))))) = h
  (a, (o, (n, (e, (s, (p, Inl{x}))))))

def next.rep(+z: Gc.Tree, +y1: Gc.Tree, +ds: List<&2, As.Blk>, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, di: Ah.Dir.of(m, ds), r: As.Rep(ds, z, y1), h: Kid(y1, m, new, old, shown, w)) -> Next(z, m, S.Lay{new, old}, shown, w):
  (a, (o, (n, (e, (s, (p, x)))))) = h
  (a, (o, (n, (e, (s, (p, Inr{(ds, (di, (y1, (r, x))))}))))))

def cell.same(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, et: {Nt.Cell.frame{} == t : Nt.Cell}, ed: {False{} == d : Bool}, h: S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, shown, Gc.At.word{w})) -> H.Points(Nt.Cell.frame{}, False{}, xs, m, new, old, shown, w):
  H.points(Nt.Cell.frame{}, False{}, xs, m, new, old, shown, w, (%Equal.sym(Nt.Cell, Nt.Cell.frame{}, t, et) : S.Holds.at(Gc.Tree.cell{_, False{}, xs}, m, new, old, shown, Gc.At.word{w}); %Equal.sym(Bool, False{}, d, ed) : S.Holds.at(Gc.Tree.cell{t, _, xs}, m, new, old, shown, Gc.At.word{w}); h))

# the second word stands for the frame, and it is one itself: no array stands for a frame
def next.kid(y1: Gc.Tree, +zs: Gc.Tree, +ds: List<&2, As.Blk>, +y0: Gc.Tree, +ys: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, di: Ah.Dir.of(m, ds), +r: As.Rep(ds, Frame.cell(zs), y1), h: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{y0, Gc.Tree.con{y1, ys}}, m, new, old, shown, w)) ->
  Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w):
  match y1 di r h:
    case Gc.Tree.cell{+t, +d, +xs} di0 +r0 h0:
      next.rep(Frame.cell(zs), Gc.Tree.cell{t, d, xs}, ds, m, new, old, shown, w, di0, r0, kid.at(t, d, xs, y0, ys, m, new, old, shown, w, h0))
    case Gc.Tree.leaf{+v} _ +r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, zs, _ => Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), v, r0, +a => +s => +k => +u => r1 => Fr.arr.no(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), ds, a, s, k, zs, r1))
    case Gc.Tree.nil{} _ +r0 _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), r0)
    case Gc.Tree.con{_, _} _ +r0 _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), r0)

def next.kids(ys: Gc.Tree, +zs: Gc.Tree, +ds: List<&2, As.Blk>, +z0: Gc.Tree, +more: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, di: Ah.Dir.of(m, ds), r: As.Rep(ds, Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}, ys), h: H.Points(Nt.Cell.frame{}, False{}, ys, m, new, old, shown, w)) ->
  Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w):
  match ys di r h:
    case Gc.Tree.con{+y0, Gc.Tree.con{+y1, +rest}} di0 Tuple{_, Tuple{r1, _}} h0:
      next.kid(y1, zs, ds, y0, rest, m, new, old, shown, w, di0, r1, h0)
    case Gc.Tree.con{_, Gc.Tree.nil{}} _ Tuple{_, x} _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)
    case Gc.Tree.con{_, Gc.Tree.leaf{_}} _ Tuple{_, x} _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)
    case Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} _ Tuple{_, x} _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)
    case Gc.Tree.nil{} _ x _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)
    case Gc.Tree.leaf{_} _ x _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)
    case Gc.Tree.cell{_, _, _} _ x _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), x)

def next.top(y: Gc.Tree, +zs: Gc.Tree, +ds: List<&2, As.Blk>, +z0: Gc.Tree, +more: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, di: Ah.Dir.of(m, ds), r: As.Rep(ds, Frame.cell(Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}), y), h: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) ->
  Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w):
  match y di r h:
    case Gc.Tree.cell{+t, +d, +ys} di0 Tuple{et, Tuple{ed, r1}} h0:
      next.kids(ys, zs, ds, z0, more, m, new, old, shown, w, di0, r1, cell.same(t, d, ys, m, new, old, shown, w, et, ed, h0))
    case Gc.Tree.leaf{+v} _ r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}, _ => Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), v, r0,
        +a => +s => +k => +u => r1 => Fr.arr.no(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), ds, a, s, k, Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}, r1))
    case Gc.Tree.nil{} _ r0 _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), r0)
    case Gc.Tree.con{_, _} _ r0 _:
      Empty.absurd(Next(Frame.cell(zs), m, S.Lay{new, old}, shown, w), r0)

def next.of(+zs: Gc.Tree, +z0: Gc.Tree, +more: Gc.Tree, +m: Mem(), y: S.Lay, +shown: Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Frame.cell(Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}), w)) -> Next(Frame.cell(zs), m, y, shown, w):
  match y h:
    case S.Lay{+new, +old} Inl{x}:
      next.plain(Frame.cell(zs), m, new, old, shown, w, kid.at(Nt.Cell.frame{}, False{}, zs, z0, more, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Gc.Tree.con{z0, Gc.Tree.con{Frame.cell(zs), more}}, m, new, old, shown, w, x)))
    case S.Lay{+new, +old} Inr{Tuple{+ds, Tuple{di, Tuple{+x, Tuple{r, p}}}}}:
      next.top(x, zs, ds, z0, more, m, new, old, shown, w, di, r, p)

# LEMMA: the frame f on the frames fs
def next(+f: Fl.Frame, fs: S.Frames(), +m: Mem(), +y: S.Lay, +shown: Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Re.Frames.tree(Con{f, fs}), w)) -> Next(Re.Frames.tree(fs), m, y, shown, w):
  match f fs h:
    case Fl.Frame{+g, +vs} Nil{} h0:
      next.of(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Re.Val.tree(vs, True{}), m, y, shown, w, h0)
    case Fl.Frame{+g, +vs} Con{Fl.Frame{+k, +us}, +rest} h0:
      next.of(Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(us), k}}, Gc.Tree.con{Re.Frames.tree(rest), Re.Val.tree(us, True{})}}, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), g}}, Re.Val.tree(vs, True{}), m, y, shown, w, h0)

# The bottom
# ----------

def ground.two(y1: Gc.Tree, rest: Gc.Tree, +ds: List<&2, As.Blk>, +y0: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.leaf{Nt.Wd.none{}}, y1), z: As.Rep(ds, Gc.Tree.nil{}, rest), h: H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{y0, Gc.Tree.con{y1, rest}}, m, new, old, shown, w)) -> Ground(w):
  match y1 rest r z h:
    case Gc.Tree.leaf{+v} Gc.Tree.nil{} e _ h0:
      ground.at(y0, m, new, old, shown, w, (%Equal.sym(Nt.Wd, Nt.Wd.none{}, v, e) : H.Points(Nt.Cell.frame{}, False{}, Gc.Tree.con{y0, Gc.Tree.con{Gc.Tree.leaf{_}, Gc.Tree.nil{}}}, m, new, old, shown, w); h0))
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _ x _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} _ x _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} _ x _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.cell{_, _, _} Gc.Tree.cell{_, _, _} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.nil{} Gc.Tree.nil{} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.nil{} Gc.Tree.leaf{_} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.nil{} Gc.Tree.con{_, _} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, _} Gc.Tree.nil{} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} x _ _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, _} Gc.Tree.con{_, _} x _ _:
      Empty.absurd(Ground(w), x)

def ground.kids(ys: Gc.Tree, +ds: List<&2, As.Blk>, +z0: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, r: As.Rep(ds, Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, ys), h: H.Points(Nt.Cell.frame{}, False{}, ys, m, new, old, shown, w)) -> Ground(w):
  match ys r h:
    case Gc.Tree.con{+y0, Gc.Tree.con{+y1, +rest}} Tuple{_, Tuple{e, z}} h0:
      ground.two(y1, rest, ds, y0, m, new, old, shown, w, e, z, h0)
    case Gc.Tree.con{_, Gc.Tree.nil{}} Tuple{_, x} _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, Gc.Tree.leaf{_}} Tuple{_, x} _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.con{_, Gc.Tree.cell{_, _, _}} Tuple{_, x} _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.nil{} x _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.leaf{_} x _:
      Empty.absurd(Ground(w), x)
    case Gc.Tree.cell{_, _, _} x _:
      Empty.absurd(Ground(w), x)

def ground.top(y: Gc.Tree, +ds: List<&2, As.Blk>, +z0: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +shown: Spots(), +w: Nt.Wd, r: As.Rep(ds, Frame.cell(Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}), y), h: S.Holds.at(y, m, new, old, shown, Gc.At.word{w})) -> Ground(w):
  match y r h:
    case Gc.Tree.cell{+t, +d, +ys} Tuple{et, Tuple{ed, r1}} h0:
      ground.kids(ys, ds, z0, m, new, old, shown, w, r1, cell.same(t, d, ys, m, new, old, shown, w, et, ed, h0))
    case Gc.Tree.leaf{+v} r0 _:
      Ah.rep.cell.leaf(ds, Nt.Cell.frame{}, False{}, Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, _ => Ground(w), v, r0, +a => +s => +k => +u => r1 => Fr.arr.no(Ground(w), ds, a, s, k, Gc.Tree.con{z0, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, r1))
    case Gc.Tree.nil{} r0 _:
      Empty.absurd(Ground(w), r0)
    case Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Ground(w), r0)

# LEMMA: without a frame the word is that of the bottom frame
def ground(+m: Mem(), y: S.Lay, +shown: Spots(), +w: Nt.Wd, h: S.Holds(m, y, shown, Re.Frames.tree(Nil{}), w)) -> Ground(w):
  match y h:
    case S.Lay{+new, +old} Inl{x}:
      ground.at(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, m, new, old, shown, w, H.points(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.none{}}, Gc.Tree.nil{}}}, m, new, old, shown, w, x))
    case S.Lay{+new, +old} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}:
      ground.top(x, ds, Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, m, new, old, shown, w, r, p)

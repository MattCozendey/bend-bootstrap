# roles: what a collection leaves of a helper
# ===========================================
#
# Small facts for work_collect.bend: the frame at the bottom of the memory, the bit of one owner of a pointer, the word of Reg.next, and the
# locals of the code.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../cut.bend as Cu
import ./block_spec.bend as S
import ./talk_held.bend as Th
import ./collect_mid.bend as Cm
import ./state.bend as Sa

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# The bottom frame
# ----------------

def Bottom.hdr() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}

def Bottom.trees() -> Gc.Tree:
  Re.Pair.trees(Gc.Tree.leaf{Bottom.hdr()}, Gc.Tree.leaf{Nt.Wd.none{}})

# the memory has its two words
def Has.bottom(+m: Ws()) -> Data:
  Gc.And({Nt.Mem.get(m, 2n) == Bottom.hdr() : Nt.Wd}, {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd})

# no word of a cell in a space is none
def bottom.no(-G: Data, +m: Ws(), +new: Spots(), +old: Spots(), h: Gc.Holds.at(Bottom.trees(), m, new, old, Gc.At.list{2n})) -> G:
  (_, ((+e, +p), _)) = h
  K.ff(G, (%Equal.sym(Nt.Wd, Nt.Wd.none{}, Nt.Mem.get(m, 3n), e) : {Gc.Wd.is_plain(_) == True{} : Bool}; p))

def bottom.raw(+m: Ws(), +new: Spots(), +old: Spots(), h: Gc.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Bottom.trees()}, m, new, old, Ts.Turn.frame())) -> Has.bottom(m):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{_, l}}}}}}:
      bottom.no(Has.bottom(m), m, new, old, l)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{Inl{Tuple{_, l}}}}}}}:
      bottom.no(Has.bottom(m), m, Nil{}, Gc.Spots.gen(old, 2n), l)
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+a, Tuple{_, Tuple{+b, _}}}}}}}}}}}}:
      (Equal.sym(Nt.Wd, Bottom.hdr(), Nt.Mem.get(m, 2n), a), Equal.sym(Nt.Wd, Nt.Wd.none{}, Nt.Mem.get(m, 3n), b))

# nothing but its two words stands for them
def bottom.rep(+ds: List<&2, A.Blk>, ys: Gc.Tree, h: A.Rep(ds, Bottom.trees(), ys)) -> {ys == Bottom.trees() : Gc.Tree}:
  match ys h:
    case Gc.Tree.con{+y1, Gc.Tree.con{+y2, Gc.Tree.nil{}}} Tuple{+a, Tuple{+b, _}}:
      %Equal.sym(Gc.Tree, y1, Gc.Tree.leaf{Bottom.hdr()}, Ah.rep.leaf(ds, Bottom.hdr(), y1, a)) : {Gc.Tree.con{_, Gc.Tree.con{y2, Gc.Tree.nil{}}} == Bottom.trees() : Gc.Tree}
      %Equal.sym(Gc.Tree, y2, Gc.Tree.leaf{Nt.Wd.none{}}, Ah.rep.leaf(ds, Nt.Wd.none{}, y2, b)) : {Gc.Tree.con{Gc.Tree.leaf{Bottom.hdr()}, Gc.Tree.con{_, Gc.Tree.nil{}}} == Bottom.trees() : Gc.Tree}
      {==}
    case Gc.Tree.con{+y1, Gc.Tree.con{+y2, Gc.Tree.con{+y3, +ys3}}} Tuple{_, Tuple{_, e}}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.con{y2, Gc.Tree.con{y3, ys3}}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.con{+y1, Gc.Tree.con{+y2, Gc.Tree.leaf{+v}}} Tuple{_, Tuple{_, e}}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.con{y2, Gc.Tree.leaf{v}}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.con{+y1, Gc.Tree.con{+y2, Gc.Tree.cell{+t, +d, +zs}}} Tuple{_, Tuple{_, e}}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.con{y2, Gc.Tree.cell{t, d, zs}}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.con{+y1, Gc.Tree.nil{}} Tuple{_, e}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.nil{}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.con{+y1, Gc.Tree.leaf{+v}} Tuple{_, e}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.leaf{v}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.con{+y1, Gc.Tree.cell{+t, +d, +zs}} Tuple{_, e}:
      Empty.absurd({Gc.Tree.con{y1, Gc.Tree.cell{t, d, zs}} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.nil{} e:
      Empty.absurd({Gc.Tree.nil{} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.leaf{+v} e:
      Empty.absurd({Gc.Tree.leaf{v} == Bottom.trees() : Gc.Tree}, e)
    case Gc.Tree.cell{+t, +d, +zs} e:
      Empty.absurd({Gc.Tree.cell{t, d, zs} == Bottom.trees() : Gc.Tree}, e)

def bottom.of(+m: Ws(), +new: Spots(), +old: Spots(), h: Ah.Cell(Nt.Cell.frame{}, False{}, Bottom.trees(), m, new, old, Ts.Turn.frame())) -> Has.bottom(m):
  match h:
    case Inl{p}:
      bottom.raw(m, new, old, p)
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{r, p}}}}}:
      bottom.raw(m, new, old, (%bottom.rep(ds, ys, r) : Gc.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, _}, m, new, old, Ts.Turn.frame()); p))

def bottom.back(+n: Ws(), +new: Spots(), +old: Spots(), h: Has.bottom(n)) -> Ah.Holds(Re.Frames.tree(Nil{}), n, new, old, Ts.Turn.frame()):
  (+e0, +e1) = h
  +hdr = Bottom.hdr()
  Inl{Hk.cell.out(Nt.Cell.frame{}, False{}, Bottom.trees(), n, new, old, 2n, False{},
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, 2n), hdr, e0) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(n, 2n)) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}), ({==},
      Inr{Inr{({==}, ({==}, ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(n, 2n), hdr, e0), ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(n, 3n), Nt.Wd.none{}, e1), ({==}, Unit{})))))))}})))}

# LEMMA: it stays in any memory with the same two words, whatever cells there are
def bottom.move(+m: Ws(), +new: Spots(), +old: Spots(), +n: Ws(), +new2: Spots(), +old2: Spots(), +e2: {Nt.Mem.get(n, 2n) == Nt.Mem.get(m, 2n) : Nt.Wd}, +e3: {Nt.Mem.get(n, 3n) == Nt.Mem.get(m, 3n) : Nt.Wd}, h: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame())) ->
  Ah.Holds(Re.Frames.tree(Nil{}), n, new2, old2, Ts.Turn.frame()):
  +b = {bottom.of(m, new, old, Ah.solid(Nt.Cell.frame{}, False{}, Bottom.trees(), m, new, old, Ts.Turn.frame(), {==}, h)) : Has.bottom(m)}
  bottom.back(n, new2, old2, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 2n), Nt.Mem.get(m, 2n), Bottom.hdr(), e2, K.p2.fst({Nt.Mem.get(m, 2n) == Bottom.hdr() : Nt.Wd}, {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd}, b)),
    Equal.trans(Nt.Wd, Nt.Mem.get(n, 3n), Nt.Mem.get(m, 3n), Nt.Wd.none{}, e3, K.p2.snd({Nt.Mem.get(m, 2n) == Bottom.hdr() : Nt.Wd}, {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd}, b))))

# A pointer
# ---------

def bit.of(+xs: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +a: Nat, +u: Bool, h: Ah.Cell(Nt.Cell.frame{}, False{}, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u})) -> Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, False{}}):
  match h:
    case Inl{p}:
      Inl{p}
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{+r, p}}}}}:
      Inr{(ds, (dir, (Gc.Tree.cell{Nt.Cell.frame{}, False{}, ys}, (Ah.rep.cell(ds, Nt.Cell.frame{}, False{}, xs, ys, r), p))))}

# LEMMA: the code gives the pointer to a frame without the bit of one owner
def bit.off(+xs: Gc.Tree, +m: Ws(), +new: Spots(), +old: Spots(), +a: Nat, +u: Bool, h: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u})) -> Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, False{}}):
  bit.of(xs, m, new, old, a, u, Ah.solid(Nt.Cell.frame{}, False{}, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, {==}, h))

# The word of Reg.next
# --------------------

def u32.pure(k: U32) -> {Gc.Wd.is_arr(S.Wd.u32(k)) == False{} : Bool}:
  match k:
    case U32{_}:
      {==}

def done.pure(v: Maybe<&2, Fl.Val>) -> Ak.Pure(Sa.Done.tree(v)):
  match v:
    case Some{+u}:
      Rp.value(u, False{})
    case None{}:
      {==}

# LEMMA: the cells of the calls that are done have no array for a word
def dones.pure(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +z: Gc.Tree, h: Sa.Dones.tree(ds, vs, z)) -> Ak.Pure(z):
  match ds vs h:
    case Nil{} Nil{} +e:
      %Equal.sym(Gc.Tree, z, Gc.Tree.leaf{Nt.Wd.nil{}}, e) : Ak.Pure(_)
      {==}
    case Con{Th.Call{+t, _}, +rest} Con{+v, +more} Tuple{+y, Tuple{+n, Tuple{+e, Tuple{_, h}}}}:
      %Equal.sym(Gc.Tree, z, Sa.Kept.tree(Nt.Wd.hdr{5n, Cu.Hook.fn()}, Gc.Tree.con{y, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(Sa.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}), e) : Ak.Pure(_)
      ({==}, (dones.pure(rest, more, y, h), (u32.pure(t), (done.pure(v), (u32.pure(n), Unit{})))))
    case Nil{} Con{+v, +more} e:
      Empty.absurd(Ak.Pure(z), e)
    case Con{Th.Call{_, _}, _} Nil{} e:
      Empty.absurd(Ak.Pure(z), e)

def Nil.test(+w: Nt.Wd) -> Data:
  Hp.Ex(Bool, b => {Nt.Test.run(Nt.Test.nil{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>})

def frame.test(+w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u} : Nt.Wd}))) -> Nil.test(w):
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Nt.Cell.frame{}, False{}, a, u}, e) : Nil.test(_)
  (False{}, {==})

# LEMMA: the code can test whether a call is done
def dones.test(ds: List<&2, Th.Call>, vs: List<&2, Maybe<&2, Fl.Val>>, +z: Gc.Tree, h: Sa.Dones.tree(ds, vs, z), +m: Ws(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +hz: Ah.Holds(z, m, new, old, w)) -> Nil.test(w):
  match ds vs h:
    case Nil{} Nil{} +e:
      +l = {(%e : Ah.Holds(_, m, new, old, w); hz) : Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, new, old, w)}
      %Equal.sym(Nt.Wd, w, Nt.Wd.nil{}, Ah.holds.arr(m, new, old, Nt.Wd.nil{}, w, Ah.leaf(Nt.Wd.nil{}, m, new, old, w, l))) : Nil.test(_)
      (True{}, {==})
    case Con{Th.Call{+t, _}, _} Con{+v, _} Tuple{+y, Tuple{+n, Tuple{+e, _}}}:
      +xs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{5n, Cu.Hook.fn()}}, Gc.Tree.con{y, Gc.Tree.con{Gc.Tree.leaf{S.Wd.u32(t)}, Re.Pair.trees(Sa.Done.tree(v), Gc.Tree.leaf{S.Wd.u32(n)})}}} : Gc.Tree}
      frame.test(w, Ah.pointer(Nt.Cell.frame{}, False{}, xs, m, new, old, w, Ah.solid(Nt.Cell.frame{}, False{}, xs, m, new, old, w, {==}, (%e : Ah.Holds(_, m, new, old, w); hz))))
    case Nil{} Con{+v, +more} e:
      Empty.absurd(Nil.test(w), e)
    case Con{Th.Call{_, _}, _} Nil{} e:
      Empty.absurd(Nil.test(w), e)

# Locals
# ------

# a local stays when others come after it
def is.app(ls: Ws(), +us: Ws(), j: Nat, +w: Nt.Wd, h: Cm.Is(ls, j, w)) -> Cm.Is(Lo.app(ls, us), j, w):
  match ls j h:
    case Con{+x, _} 0n h:
      h
    case Con{_, +rest} 1n+(+p) h:
      is.app(rest, us, p, w, h)
    case Nil{} 0n h:
      K.none.some(Nt.Wd, Cm.Is(Lo.app(Nil{}, us), 0n, w), w, h)
    case Nil{} 1n+(+p) h:
      K.none.some(Nt.Wd, Cm.Is(Lo.app(Nil{}, us), 1n+p, w), w, h)

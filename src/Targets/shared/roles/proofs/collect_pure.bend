# roles: a collection of a role, for trees that arrays may stand for
# ==================================================================
#
# The lemmas of collect_role.bend and collect_start.bend with the relation of arr_hold.bend, as gc_kept.bend has them there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_olds.bend as Gw
import ../slots.bend as Ss
import ../collect.bend as Co
import ./slots_table.bend as T
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_mid.bend as Cm
import ./collect_keeps.bend as Ck
import ./collect_does.bend as Cd
import ./collect_role.bend as Cl
import ./collect_start.bend as Cs

def Ws() -> Data:
  List<&2, Nt.Wd>

# Before
# ------

def all.app(xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), ws: Ws(), +w: Nt.Wd, +us: Ws(), h: Ah.Holds.all(xs, m, new, old, ws), hz: Ah.Holds(z, m, new, old, w), hv: Ah.Holds.all(vs, m, new, old, us)) -> Ah.Holds.all(Ch.Roots(xs, z, vs), m, new, old, List.append(&2, Nt.Wd, ws, Con{w, us})):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      (hz, hv)
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{a, b}:
      (a, all.app(rest, z, vs, m, new, old, more, w, us, b, hz, hv))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} Con{_, _} e:
      match e:
    case Sp.Tree.cell{_, _, _} Nil{} e:
      match e:
    case Sp.Tree.cell{_, _, _} Con{_, _} e:
      match e:

# the parts of the trees that the memory has
def Parts(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +w: Nt.Wd, +us: Ws()) -> Data:
  Hp.Ex(Sp.Tree, xs2 => Hp.Ex(Sp.Tree, z2 => Hp.Ex(Sp.Tree, vs2 => Sp.And(A.Rep(ds, xs, xs2), Sp.And(A.Rep(ds, z, z2), Sp.And(A.Rep(ds, vs, vs2),
    Sp.And(Sp.Holds.all(xs2, m, new, old, ws), Sp.And(Sp.Holds(z2, m, new, old, w), Sp.Holds.all(vs2, m, new, old, us)))))))))

def parts.con(+x: Sp.Tree, +y: Sp.Tree, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +v: Nt.Wd, +ws: Ws(), +w: Nt.Wd, +us: Ws(), r: A.Rep(ds, x, y), h: Sp.Holds(y, m, new, old, v), g: Parts(xs, z, vs, ds, m, new, old, ws, w, us)) ->
  Parts(Sp.Tree.con{x, xs}, z, vs, ds, m, new, old, Con{v, ws}, w, us):
  (+xs2, (+z2, (+vs2, (rx, (rz, (rv, (hx, more))))))) = g
  (Sp.Tree.con{y, xs2}, (z2, (vs2, ((r, rx), (rz, (rv, ((h, hx), more)))))))

def parts(xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), ws: Ws(), +w: Nt.Wd, +us: Ws(), l: Ah.Holds.all(xs, m, new, old, ws), r: A.Rep(ds, Ch.Roots(xs, z, vs), ys), h: Sp.Holds.all(ys, m, new, old, List.append(&2, Nt.Wd, ws, Con{w, us}))) ->
  Parts(xs, z, vs, ds, m, new, old, ws, w, us):
  match xs ys ws l r h:
    case Sp.Tree.nil{} Sp.Tree.con{+z2, +vs2} Nil{} _ Tuple{rz, rv} Tuple{hz, hv}:
      (Sp.Tree.nil{}, (z2, (vs2, (Unit{}, (rz, (rv, (Unit{}, (hz, hv))))))))
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} Con{+v, +vz} Tuple{_, l1} Tuple{rx, r1} Tuple{hx, h1}:
      parts.con(x, y, rest, z, vs, ds, m, new, old, v, vz, w, us, rx, hx, parts(rest, z, vs, more, ds, m, new, old, vz, w, us, l1, r1, h1))
    case Sp.Tree.nil{} Sp.Tree.nil{} _ _ e _:
      match e:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} _ _ e _:
      match e:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} _ _ e _:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} _ _ e _:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} _ _ e _:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} _ _ e _:
      match e:
    case Sp.Tree.nil{} Sp.Tree.con{_, _} Con{_, _} e _ _:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.con{_, _} Nil{} e _ _:
      match e:
    case Sp.Tree.leaf{_} _ Nil{} e _ _:
      match e:
    case Sp.Tree.leaf{_} _ Con{_, _} e _ _:
      match e:
    case Sp.Tree.cell{_, _, _} _ Nil{} e _ _:
      match e:
    case Sp.Tree.cell{_, _, _} _ Con{_, _} e _ _:
      match e:

# for the arrays of the memory
def Split(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +max: Nat, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +w: Nt.Wd, +us: Ws()) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => Sp.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), Parts(xs, z, vs, ds, m, new, old, ws, w, us)))

def split.of(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +m: Ws(), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +w: Nt.Wd, +us: Ws(), +l: Ah.Holds.all(xs, m, new, old, ws),
  h: Ah.Holds.each(Ch.Roots(xs, z, vs), m, new, old, List.append(&2, Nt.Wd, ws, Con{w, us}))) -> Split(xs, z, vs, max, m, new, old, ws, w, us):
  match h:
    case Inl{p}:
      (ds, (flat, parts(xs, z, vs, Ch.Roots(xs, z, vs), ds, m, new, old, ws, w, us, l, Ah.rep.refl(ds, Ch.Roots(xs, z, vs)), p)))
    case Inr{Tuple{+es, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      (es, (Ah.arrays.same(m, max, most, ds, es, flat, dir), parts(xs, z, vs, ys, es, m, new, old, ws, w, us, l, rep, p)))

# LEMMA: the roots of a role as they are in the memory
def split(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +m: Ws(), flats: Ah.Flats(m, max), +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +w: Nt.Wd, +us: Ws(), +l: Ah.Holds.all(xs, m, new, old, ws), hz: Ah.Holds(z, m, new, old, w), hv: Ah.Holds.all(vs, m, new, old, us)) ->
  Split(xs, z, vs, max, m, new, old, ws, w, us):
  (+ds, +flat) = flats
  split.of(xs, z, vs, max, most, m, ds, flat, new, old, ws, w, us, l, Ah.all.each(Ch.Roots(xs, z, vs), m, new, old, List.append(&2, Nt.Wd, ws, Con{w, us}), all.app(xs, z, vs, m, new, old, ws, w, us, l, hz, hv)))

# After
# -----

# the words from a on
def list.up(+max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, max), +xs: Sp.Tree, +ys: Sp.Tree, +zs: Sp.Tree, +pure: Ak.Pure(xs), +n: Nat, +ex: {Sp.Tree.count(xs) == n : Nat}, +ez: {Sp.Tree.count(zs) == n : Nat}, r: A.Rep(ds, xs, ys), s: Ke.Sims(ys, zs, ds, es),
  +m: Ws(), +dir: Ah.Dir.of(m, es), +cs: Ch.Spots(), +a: Nat, h: Sp.Holds.list(zs, m, Nil{}, cs, a)) -> Ah.Holds.list(xs, m, Nil{}, cs, a):
  Ah.holds.words(xs, m, Nil{}, cs, a, (%Equal.sym(Nat, Sp.Tree.count(xs), n, ex) : Ah.Holds.all(xs, m, Nil{}, cs, Hp.Mem.words(_, m, a)); %ez : Ah.Holds.all(xs, m, Nil{}, cs, Hp.Mem.words(_, m, a));
    Ah.rep.all(xs, zs, es, m, Nil{}, cs, Hp.Mem.words(Sp.Tree.count(zs), m, a), dir, Ah.kept.rep(max, most, f, ds, es, xs, ys, zs, pure, flat, r, s), Hp.words.hold(zs, m, Nil{}, cs, a, h))
      : Ah.Holds.all(xs, m, Nil{}, cs, Hp.Mem.words(Sp.Tree.count(xs), m, a))))

def one.up(+max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, max), +x: Sp.Tree, +y: Sp.Tree, +z: Sp.Tree, +pure: Ak.Pure(x), r: A.Rep(ds, x, y), s: Ke.Sims(y, z, ds, es), +m: Ws(), dir: Ah.Dir.of(m, es), +cs: Ch.Spots(), +w: Nt.Wd, h: Sp.Holds(z, m, Nil{}, cs, w)) -> Ah.Holds(x, m, Nil{}, cs, w):
  Inr{(es, (dir, (z, (Ah.kept.rep(max, most, f, ds, es, x, y, z, pure, flat, r, s), h))))}

# the trees that a role has: those of the words from b on, of the word w and of the values
def Trees(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +b: Nat, +w: Nt.Wd, +v: Nat) -> Data:
  Sp.And(Ah.Holds.list(xs, m, new, old, b), Sp.And(Ah.Holds(z, m, new, old, w), Ah.Holds.list(vs, m, new, old, v)))

def Pures(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> Data:
  Sp.And(Ak.Pure(xs), Sp.And(Ak.Pure(z), Ak.Pure(vs)))

def after.up(+max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +flat: A.Flat.is(f, ds, max), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, pures: Pures(xs, z, vs), +n: Nat, +u: Nat, +ex: {Sp.Tree.count(xs) == n : Nat}, +ev: {Sp.Tree.count(vs) == u : Nat},
  +e1: {Sp.Tree.count(x1) == n : Nat}, +e2: {Sp.Tree.count(v1) == u : Nat}, rx: A.Rep(ds, xs, x1), rz: A.Rep(ds, z, z1), rv: A.Rep(ds, vs, v1), +m: Ws(), +dir: Ah.Dir.of(m, es), +cs: Ch.Spots(), +b: Nat, +w: Nt.Wd, +v: Nat, h: Ch.After(x1, z1, v1, ds, es, m, cs, b, w, v)) -> Trees(xs, z, vs, m, Nil{}, cs, b, w, v):
  (px, (pz, pv)) = pures
  (+x2, (+z2, (+v2, (+sx, (sz, (+sv, (hx, (hz, hv)))))))) = h
  (list.up(max, most, f, ds, es, flat, xs, x1, x2, px, n, ex, Equal.trans(Nat, Sp.Tree.count(x2), Sp.Tree.count(x1), n, Gw.sims.count(x1, x2, ds, es, sx), e1), rx, sx, m, dir, cs, b, hx),
    (one.up(max, most, f, ds, es, flat, z, z1, z2, pz, rz, sz, m, dir, cs, w, hz),
      list.up(max, most, f, ds, es, flat, vs, v1, v2, pv, u, ev, Equal.trans(Nat, Sp.Tree.count(v2), Sp.Tree.count(v1), u, Gw.sims.count(v1, v2, ds, es, sv), e2), rv, sv, m, dir, cs, v, hv)))

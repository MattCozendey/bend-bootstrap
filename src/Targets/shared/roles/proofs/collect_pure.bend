# roles: a collection of a role, for trees that arrays may stand for
# ==================================================================
#
# The lemmas of collect_role.bend and collect_start.bend with the relation of arr_hold.bend, as gc_kept.bend has them there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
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

# The lemmas
# ----------

def all.count(xs: Sp.Tree, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), ws: Ws(), h: Ah.Holds.all(xs, m, new, old, ws)) -> {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}:
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      {==}
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(more), Sp.Tree.count(rest), all.count(rest, m, new, old, more, b))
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

# the words ws hold the trees xs, Reg.next holds z, and the values of the slots hold vs
def Holds(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> Data:
  Sp.And(Ah.Holds.all(xs, m, new, old, ws), Sp.And(Ah.Holds(z, m, new, old, Sp.Regs.next(r)), Ah.Holds.list(vs, m, new, old, Ss.Slots.values(s))))

# collect_keeps.bend, New
def New(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat) -> Data:
  Hp.Ex(Ch.Spots(), cs => Sp.And(Sp.Regs.fit(y, Hp.Regs.keep(r, w), Nil{}, cs), Sp.And({Sp.Regs.end(Hp.Regs.keep(r, w)) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g),
    Sp.And(Ck.Rooms(y, Hp.Regs.keep(r, w), a), Sp.And(Ck.Sure(y, Hp.Regs.keep(r, w), b), Sp.And(Ah.Flats(m, Hp.Eng.max(g0)), Sp.And(Trees(xs, z, vs, m, Nil{}, cs, b, w, Ss.Slots.values(s)), Sp.And(Ck.Lows(s, m0, m), Ck.Past(y, r, Sp.Tree.count(xs), b)))))))))))

# what the memory has for the trees of a role
def Raw(+max: Nat, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ds: List<&2, A.Blk>, +f: Nt.Wd) -> Data:
  Sp.And(Sp.Le(max, U32.to_nat(Sp.Pages.most())), Sp.And(A.Flat.is(f, ds, max), Sp.And(Pures(xs, z, vs), Sp.And({Sp.Tree.count(x1) == Sp.Tree.count(xs) : Nat}, Sp.And({Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}, Sp.And(A.Rep(ds, xs, x1), Sp.And(A.Rep(ds, z, z1), A.Rep(ds, vs, v1))))))))

def new.up(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ds: List<&2, A.Blk>, +f: Nt.Wd, raw: Raw(Hp.Eng.max(g0), xs, z, vs, x1, z1, v1, ds, f), +a: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +w: Nt.Wd, +b: Nat,
  h: Ck.New(y, s, m0, g0, x1, z1, v1, ds, a, m, r, g, w, b)) -> New(y, s, m0, g0, xs, z, vs, a, m, r, g, w, b):
  (+most, (+flat, (pures, (+e1, (+e2, (rx, (rz, rv))))))) = raw
  (+cs, (+es, (fit, (pg, (ok, (gr, (room, (sp, (+fl, (after, (lows, past))))))))))) = h
  +max = Hp.Eng.max(g0)
  (cs, (fit, (pg, (ok, (gr, (room, (sp, ((es, fl), (after.up(max, most, f, ds, es, flat, xs, z, vs, x1, z1, v1, pures, Sp.Tree.count(xs), Sp.Tree.count(vs), {==}, {==}, e1, e2, rx, rz, rv, m, Ah.dir.in(m, es, max, most, fl), cs, b, w, Ss.Slots.values(s), after), (lows, (%e1 : Ck.Past(y, r, _, b); past)))))))))))

# the premises of the collector: the heap and the trees of it
def Based(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => Hp.Ex(Sp.Tree, x1 => Hp.Ex(Sp.Tree, z1 => Hp.Ex(Sp.Tree, v1 => Sp.And(Raw(Hp.Eng.max(g), xs, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at())), Sp.And(Ck.Holds(s, m, r, new, old, ws, x1, z1, v1), Ck.Arrays(m, g, x1, z1, v1, ds)))))))

def valid.app(xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ds: List<&2, A.Blk>, px: Ke.Valid(xs, ds), pz: Ke.Valid(z, ds), pv: Ke.Valid(vs, ds)) -> Ke.Valid(Ch.Roots(xs, z, vs), ds):
  match xs px:
    case Sp.Tree.con{_, +rest} Tuple{a, b}:
      (a, valid.app(rest, z, vs, ds, b, pz, pv))
    case Sp.Tree.nil{} _:
      (pz, pv)
    case Sp.Tree.leaf{_} _:
      (pz, pv)
    case Sp.Tree.cell{_, _, _} _:
      (pz, pv)

def based.of(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +most: Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())), +pures: Pures(xs, z, vs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  h: Split(xs, z, vs, Hp.Eng.max(g), m, new, old, ws, Sp.Regs.next(r), Hp.Mem.words(Sp.Tree.count(vs), m, Ss.Slots.values(s)))) -> Based(s, m, r, g, new, old, ws, xs, z, vs):
  (px, (pz, pv)) = pures
  (+ds, (+flat, (+x1, (+z1, (+v1, (+rx, (+rz, (+rv, (+hx, (hz, +hv)))))))))) = h
  +u = Sp.Tree.count(vs)
  +v = Ss.Slots.values(s)
  +us = Hp.Mem.words(u, m, v)
  +e1 = {Equal.trans(Nat, Sp.Tree.count(x1), Nv.Wds.length(ws), Sp.Tree.count(xs), Equal.sym(Nat, Nv.Wds.length(ws), Sp.Tree.count(x1), Hp.holds.count(x1, m, new, old, ws, hx)), len) : {Sp.Tree.count(x1) == Sp.Tree.count(xs) : Nat}}
  +e2 = {Equal.trans(Nat, Sp.Tree.count(v1), Nv.Wds.length(us), u, Equal.sym(Nat, Nv.Wds.length(us), Sp.Tree.count(v1), Hp.holds.count(v1, m, new, old, us, hv)), Li.len.words(u, m, v)) : {Sp.Tree.count(v1) == u : Nat}}
  (ds, (x1, (z1, (v1, ((most, (flat, (pures, (e1, (e2, (rx, (rz, rv))))))), ((hx, (hz, Hp.holds.words(v1, m, new, old, v, (%Equal.sym(Nat, Sp.Tree.count(v1), u, e2) : Sp.Holds.all(v1, m, new, old, Hp.Mem.words(_, m, v)); hv)))),
    (flat, valid.app(x1, z1, v1, ds, Ak.rep.valid(ds, xs, x1, px, rx), Ak.rep.valid(ds, z, z1, pz, rz), Ak.rep.valid(ds, vs, v1, pv, rv)))))))))

def based(+s: Ss.Slots, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +ok: En.Engine(g), pures: Pures(xs, z, vs), flats: Ah.Flats(m, Hp.Eng.max(g)), h: Holds(s, m, r, new, old, ws, xs, z, vs)) -> Based(s, m, r, g, new, old, ws, xs, z, vs):
  (+hx, (hz, hv)) = h
  +most = Ti.engine.most(g, ok)
  based.of(s, m, r, g, new, old, ws, xs, z, vs, most, pures, all.count(xs, m, new, old, ws, hx), split(xs, z, vs, Hp.Eng.max(g), most, m, flats, new, old, ws, Sp.Regs.next(r), Hp.Mem.words(Sp.Tree.count(vs), m, Ss.Slots.values(s)), hx, hz, Ah.words.hold(vs, m, new, old, Ss.Slots.values(s), hv)))

# the code c goes on with the words at b
def Goes(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +q: Nat, +fs: Cr.Fs(), +m: Ws(), +g: Hp.Eng, +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +a: Nat, +ls: Ws(), +c: Nt.Ins) -> Type:
  @+top: Nat -> @+b: Nat -> @+m3: Ws() -> @+r: Sp.Regs -> @+h: Hp.Eng -> @+w: Nt.Wd -> @+end: Nat -> Cr.Ends(h, end) -> Sp.Le(Nat.add(Sp.Tree.count(xs), b), end) -> New(y, s, m, g, xs, z, vs, a, m3, r, h, w, b) ->
    Cd.Ends(P, c, q, Nt.Wds.snoc(Cm.Ls2(Nt.Wds.snoc(ls, Nt.Wd.adr{top}), Nt.Wd.adr{b}), Nt.Wd.num{0n}), Cr.St(m3, Hp.Regs.keep(r, w), h), fs)

def few.same(+xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +e1: {Sp.Tree.count(x1) == Sp.Tree.count(xs) : Nat}, +e2: {Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}, +few: Gc.Few(Ck.Lq(), Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs)))) -> Gc.Few(Ck.Lq(), Sp.Tree.count(Ch.Roots(x1, z1, v1))):
  %Equal.sym(Nat, Sp.Tree.count(Ch.Roots(x1, z1, v1)), Cm.Size(Sp.Tree.count(x1), Sp.Tree.count(v1)), Ck.size.eq(x1, z1, v1)) : Gc.Few(Ck.Lq(), _)
  %Equal.sym(Nat, Sp.Tree.count(x1), Sp.Tree.count(xs), e1) : Gc.Few(Ck.Lq(), Cm.Size(_, Sp.Tree.count(v1)))
  %Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Gc.Few(Ck.Lq(), Cm.Size(Sp.Tree.count(xs), _))
  few

def collect.of(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs))), +small: Sp.Le(Nat.add(e, a), U32.to_nat(Ft.Ask.wide())), full: Cd.Full(P, y, g, Nt.Status.memory()), goes: Goes(P, y, s, 4n+k, fs, m, g, xs, z, vs, Nat.add(e, a), Cl.Ls(ws, a, f), c),
  +ds: List<&2, A.Blk>, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +raw: Raw(Hp.Eng.max(g), xs, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at())), +hold: Ck.Holds(s, m, r, new, old, ws, x1, z1, v1), +arr: Ck.Arrays(m, g, x1, z1, v1, ds), +e1: {Sp.Tree.count(x1) == Sp.Tree.count(xs) : Nat}, +e2: {Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}) ->
  Cd.Ends(P, Cd.Code(Sp.Tree.count(xs), s, e, c), 4n+k, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs):
  %e1 : Cd.Ends(P, Cd.Code(_, s, e, c), 4n+k, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs)
  Cl.collect.run(P, y, s, k, fs, core, m, r, g, new, old, ws, x1, z1, v1, ds, a, f, e, c, heap, hold, arr, (%Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Ck.Slots(y, s, m, _); sl), (few.same(xs, z, vs, x1, z1, v1, e1, e2, few), small), full,
    +top => +b => +m3 => +r3 => +h => +w => +end => ends => +le => new2 => goes(top, b, m3, r3, h, w, end, ends, (%e1 : Sp.Le(Nat.add(_, b), end); le), new.up(y, s, m, g, xs, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at()), raw, Nat.add(e, a), m3, r3, h, w, b, new2)))

def raw.first(-max: Nat, -xs: Sp.Tree, -z: Sp.Tree, -vs: Sp.Tree, -x1: Sp.Tree, -z1: Sp.Tree, -v1: Sp.Tree, -ds: List<&2, A.Blk>, -f: Nt.Wd, h: Raw(max, xs, z, vs, x1, z1, v1, ds, f)) -> {Sp.Tree.count(x1) == Sp.Tree.count(xs) : Nat}:
  (_, (_, (_, (e, _)))) = h
  e

def raw.last(-max: Nat, -xs: Sp.Tree, -z: Sp.Tree, -vs: Sp.Tree, -x1: Sp.Tree, -z1: Sp.Tree, -v1: Sp.Tree, -ds: List<&2, A.Blk>, -f: Nt.Wd, h: Raw(max, xs, z, vs, x1, z1, v1, ds, f)) -> {Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}:
  (_, (_, (_, (_, (e, _))))) = h
  e

def collect.based(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs))), +small: Sp.Le(Nat.add(e, a), U32.to_nat(Ft.Ask.wide())), full: Cd.Full(P, y, g, Nt.Status.memory()), goes: Goes(P, y, s, 4n+k, fs, m, g, xs, z, vs, Nat.add(e, a), Cl.Ls(ws, a, f), c),
  h: Based(s, m, r, g, new, old, ws, xs, z, vs)) -> Cd.Ends(P, Cd.Code(Sp.Tree.count(xs), s, e, c), 4n+k, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs):
  (+ds, (+x1, (+z1, (+v1, (+raw, (+hold, +arr)))))) = h
  +fw = Nt.Mem.get(m, Nt.Flat.at())
  +max = Hp.Eng.max(g)
  collect.of(P, y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, a, f, e, c, heap, sl, few, small, full, goes, ds, x1, z1, v1, raw, hold, arr, raw.first(max, xs, z, vs, x1, z1, v1, ds, fw, raw), raw.last(max, xs, z, vs, x1, z1, v1, ds, fw, raw))

# LEMMA: collect_role.bend, collect.run
def collect.run(-P: Nt.Res -> Data, +y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +ws: Ws(), +xs: Sp.Tree, +z: Sp.Tree, +vs: Sp.Tree, +a: Nat, +f: Nt.Fn, +e: Nat, +c: Nt.Ins,
  +heap: Ck.Heap(y, r, g, new, old, k), +pures: Pures(xs, z, vs), +flats: Ah.Flats(m, Hp.Eng.max(g)), +hold: Holds(s, m, r, new, old, ws, xs, z, vs), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), Cm.Size(Sp.Tree.count(xs), Sp.Tree.count(vs))), +small: Sp.Le(Nat.add(e, a), U32.to_nat(Ft.Ask.wide())),
  full: Cd.Full(P, y, g, Nt.Status.memory()), goes: Goes(P, y, s, 4n+k, fs, m, g, xs, z, vs, Nat.add(e, a), Cl.Ls(ws, a, f), c)) -> Cd.Ends(P, Cd.Code(Sp.Tree.count(xs), s, e, c), 4n+k, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs):
  collect.based(P, y, s, k, fs, core, m, r, g, new, old, ws, xs, z, vs, a, f, e, c, heap, sl, few, small, full, goes, based(s, m, r, g, new, old, ws, xs, z, vs, Cd.heap.engine(y, r, g, new, old, k, heap), pures, flats, hold))

# A row
# -----

# collect_role.bend, Row
def Row(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Ch.Spots(), cs => Sp.And(Sp.Regs.fit(y, r, Nil{}, cs), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(En.Grown(g0, g), Sp.And(Ck.Spans(r), Sp.And(Ah.Flats(m, Hp.Eng.max(g0)),
    Sp.And(Ah.Holds(z, m, Nil{}, cs, Sp.Regs.next(r)), Sp.And(Ah.Holds.list(vs, m, Nil{}, cs, Ss.Slots.values(s)), Sp.And(Ck.Lows(s, m0, m), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), hp), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(cs, hp, Nt.Byte.words(b)), Cl.Behind(y, r, b, hp)))))))))))))

def RowEnds(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +b: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Hp.Ex(Nt.State, t => Sp.And({res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, Cd.Stopped(y, g0, t))),
    Hp.Ex(Nat, hp => Hp.Ex(Ws(), m => Hp.Ex(Sp.Regs, r => Hp.Ex(Hp.Eng, g => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(m, r, g)} : Nt.Res}, Row(y, s, m0, g0, z, vs, b, hp, m, r, g)))))))

def row.trees(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +cs: Ch.Spots(), +w: Nt.Wd, -at: Nat, fit: Sp.Regs.fit(y, r, Nil{}, cs), pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ok: En.Engine(g), gr: En.Grown(g0, g), sp: Ck.Spans(r), fl: Ah.Flats(m, Hp.Eng.max(g0)),
  +ew: {Sp.Regs.next(r) == w : Nt.Wd}, lows: Ck.Lows(s, m0, m), more: Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), hp), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(cs, hp, Nt.Byte.words(b)), Cl.Behind(y, r, b, hp))), h: Trees(Sp.Tree.nil{}, z, vs, m, Nil{}, cs, at, w, Ss.Slots.values(s))) -> Row(y, s, m0, g0, z, vs, b, hp, m, r, g):
  (_, (hz, hv)) = h
  (cs, (fit, (pg, (ok, (gr, (sp, (fl, ((%Equal.sym(Nt.Wd, Sp.Regs.next(r), w, ew) : Ah.Holds(z, m, Nil{}, cs, _); hz), (hv, (lows, more))))))))))

def row.up(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ds: List<&2, A.Blk>, +f: Nt.Wd, raw: Raw(Hp.Eng.max(g0), Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, ds, f), +b: Nat, +hp: Nat, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, h: Cl.Row(y, s, m0, g0, z1, v1, ds, b, hp, m, r, g)) ->
  Row(y, s, m0, g0, z, vs, b, hp, m, r, g):
  (+most, (+flat, (pures, (e1, (+e2, (rx, (rz, rv))))))) = raw
  (+cs, (+es, (+at, (+w, (fit, (pg, (ok, (gr, (sp, (+fl, (ew, (after, (lows, more))))))))))))) = h
  +max = Hp.Eng.max(g0)
  row.trees(y, s, m0, g0, z, vs, b, hp, m, r, g, cs, w, at, fit, pg, ok, gr, sp, (es, fl), ew, lows, more,
    after.up(max, most, f, ds, es, flat, Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, pures, 0n, Sp.Tree.count(vs), {==}, {==}, e1, e2, rx, rz, rv, m, Ah.dir.in(m, es, max, most, fl), cs, at, w, Ss.Slots.values(s), after))

def ends.up(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ds: List<&2, A.Blk>, +f: Nt.Wd, raw: Raw(Hp.Eng.max(g0), Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, ds, f), +b: Nat, +res: Nt.Res, h: Cl.RowEnds(y, s, m0, g0, z1, v1, ds, b, res)) -> RowEnds(y, s, m0, g0, z, vs, b, res):
  match h:
    case Inl{stop}:
      Inl{stop}
    case Inr{Tuple{+hp, Tuple{+m, Tuple{+r, Tuple{+g, Tuple{run, row}}}}}}:
      Inr{(hp, (m, (r, (g, (run, row.up(y, s, m0, g0, z, vs, z1, v1, ds, f, raw, b, hp, m, r, g, row))))))}

def either.up(+y: Rt.Layout, +s: Ss.Slots, +m0: Ws(), +g0: Hp.Eng, +z: Sp.Tree, +vs: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ds: List<&2, A.Blk>, +f: Nt.Wd, raw: Raw(Hp.Eng.max(g0), Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, ds, f), +b: Nat, +res: Nt.Res, +r: Sp.Regs, +new: Ch.Spots(), +old: Ch.Spots(),
  h: Sp.Alt(Cs.Free(y, m0, r, g0, new, old, b, res), Cl.RowEnds(y, s, m0, g0, z1, v1, ds, b, res))) -> Sp.Alt(Cs.Free(y, m0, r, g0, new, old, b, res), RowEnds(y, s, m0, g0, z, vs, b, res)):
  match h:
    case Inl{free}:
      Inl{free}
    case Inr{late}:
      Inr{ends.up(y, s, m0, g0, z, vs, z1, v1, ds, f, raw, b, res, late)}

def nil.only(xs: Sp.Tree, +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), h: Sp.Holds.all(xs, m, new, old, Nil{})) -> {xs == Sp.Tree.nil{} : Sp.Tree}:
  match xs h:
    case Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.con{_, _} e:
      match e:
    case Sp.Tree.leaf{_} e:
      match e:
    case Sp.Tree.cell{_, _, _} e:
      match e:

def holds.first(-s: Ss.Slots, -m: Ws(), -r: Sp.Regs, -new: Ch.Spots(), -old: Ch.Spots(), -ws: Ws(), -xs: Sp.Tree, -z: Sp.Tree, -vs: Sp.Tree, h: Ck.Holds(s, m, r, new, old, ws, xs, z, vs)) -> Sp.Holds.all(xs, m, new, old, ws):
  (x, _) = h
  x

def alloc.of(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Cs.Found(fs, b0, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs)), +ds: List<&2, A.Blk>, +x1: Sp.Tree, +z1: Sp.Tree, +v1: Sp.Tree, +ex: {x1 == Sp.Tree.nil{} : Sp.Tree},
  +raw0: Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at())), +hold0: Ck.Holds(s, m, r, new, old, Nil{}, x1, z1, v1), +arr0: Ck.Arrays(m, g, x1, z1, v1, ds), +e2: {Sp.Tree.count(v1) == Sp.Tree.count(vs) : Nat}) ->
  Sp.Alt(Cs.Free(y, m, r, g, new, old, b, Cs.Alloc(6n+k, b, m, r, g, fs)), RowEnds(y, s, m, g, z, vs, b, Cs.Alloc(6n+k, b, m, r, g, fs))):
  +fw = Nt.Mem.get(m, Nt.Flat.at())
  +raw = {(%ex : Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, _, z1, v1, ds, fw); raw0) : Raw(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, Sp.Tree.nil{}, z1, v1, ds, fw)}
  +hold = {(%ex : Ck.Holds(s, m, r, new, old, Nil{}, _, z1, v1); hold0) : Ck.Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z1, v1)}
  +arr = {(%ex : Ck.Arrays(m, g, _, z1, v1, ds); arr0) : Ck.Arrays(m, g, Sp.Tree.nil{}, z1, v1, ds)}
  either.up(y, s, m, g, z, vs, z1, v1, ds, fw, raw, b, Cs.Alloc(6n+k, b, m, r, g, fs), r, new, old,
    Cs.role.run(y, s, k, fs, core, b0, found, other, m, r, g, new, old, z1, v1, ds, b, le, heap, spans, hold, arr, (%Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Ck.Slots(y, s, m, _); sl), (%Equal.sym(Nat, Sp.Tree.count(v1), Sp.Tree.count(vs), e2) : Gc.Few(Ck.Lq(), 1n+_); few)))

def alloc.based(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Cs.Found(fs, b0, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs)), h: Based(s, m, r, g, new, old, Nil{}, Sp.Tree.nil{}, z, vs)) ->
  Sp.Alt(Cs.Free(y, m, r, g, new, old, b, Cs.Alloc(6n+k, b, m, r, g, fs)), RowEnds(y, s, m, g, z, vs, b, Cs.Alloc(6n+k, b, m, r, g, fs))):
  (+ds, (+x1, (+z1, (+v1, (+raw, (+hold, +arr)))))) = h
  alloc.of(y, s, k, fs, core, b0, found, other, m, r, g, new, old, z, vs, b, le, heap, spans, sl, few, ds, x1, z1, v1, nil.only(x1, m, new, old, holds.first(s, m, r, new, old, Nil{}, x1, z1, v1, hold)), raw, hold, arr,
    raw.last(Hp.Eng.max(g), Sp.Tree.nil{}, z, vs, x1, z1, v1, ds, Nt.Mem.get(m, Nt.Flat.at()), raw))

# LEMMA: collect_start.bend, role.run
def alloc.run(+y: Rt.Layout, +s: Ss.Slots, +k: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Cs.Found(fs, b0, y), +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +vs: Sp.Tree, +b: Nat,
  +le: Cl.Ask(y, b), +heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), pures: Pures(Sp.Tree.nil{}, z, vs), flats: Ah.Flats(m, Hp.Eng.max(g)), hold: Holds(s, m, r, new, old, Nil{}, Sp.Tree.nil{}, z, vs), +sl: Ck.Slots(y, s, m, Sp.Tree.count(vs)), +few: Gc.Few(Ck.Lq(), 1n+Sp.Tree.count(vs))) ->
  Sp.Alt(Cs.Free(y, m, r, g, new, old, b, Cs.Alloc(6n+k, b, m, r, g, fs)), RowEnds(y, s, m, g, z, vs, b, Cs.Alloc(6n+k, b, m, r, g, fs))):
  alloc.based(y, s, k, fs, core, b0, found, other, m, r, g, new, old, z, vs, b, le, heap, spans, sl, few, based(s, m, r, g, new, old, Nil{}, Sp.Tree.nil{}, z, vs, Cd.heap.engine(y, r, g, new, old, k, heap), pures, flats, hold))

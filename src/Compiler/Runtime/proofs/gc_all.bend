# collector: a whole scan, from the roots to the new heap
# =======================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_marks.bend as Mk
import ./gc_soon.bend as So
import ./gc_inv.bend as In
import ./gc_look.bend as Lk
import ./gc_scan.bend as Sc
import ./gc_done.bend as Dn
import ./gc_lows.bend as Lws

# at first the scan is at the roots, and there are no new cells
def Zone.base(z: In.Zone) -> Nat:
  match z:
    case In.Zone{_, _, _, base, _, _, _, _, _, _}:
      base

def Zone.roots(z: In.Zone) -> Sp.Tree:
  match z:
    case In.Zone{_, _, _, _, _, _, _, xs, _, _}:
      xs

# the roots are there, and there is room for all cells that move
def Ready(z: In.Zone, +m: List<&2, Nt.Wd>) -> Data:
  match z:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km}:
      Sp.And(Sp.And(Lws.Low.is(m, fl), {km == m : List<&2, Nt.Wd>}), Sp.And({Nat.add(Sp.Tree.count(xs), at) == base : Nat}, Sp.And(Sp.Holds.list(xs, m, new, old, at), Sp.Le(Nat.add(Mk.Size(new), base), ens))))

# it is when there is room for the whole region
def left.start(+x: Nat, +lo: Nat, +hi: Nat, +base: Nat, +ens: Nat, +h: Sp.Le(Nat.add(x, lo), hi), +g: Sp.Le(Nat.add(Nat.sub(hi, lo), base), ens)) -> Sp.Le(Nat.add(x, base), ens):
  K.le.trans(Nat.add(x, base), Nat.add(Nat.sub(hi, lo), base), ens, L.le.right(x, Nat.sub(hi, lo), base, L.le.less(lo, x, Nat.sub(hi, lo),
    (%Equal.sym(Nat, Nat.add(lo, Nat.sub(hi, lo)), hi, K.le.sub(lo, hi, K.le.trans(lo, Nat.add(x, lo), hi, L.le.up(x, lo), h))) : Sp.Le(Nat.add(lo, x), _); %K.add.comm(x, lo) : Sp.Le(_, hi); h : Sp.Le(Nat.add(lo, x), Nat.add(lo, Nat.sub(hi, lo)))))), g)

def start(z: In.Zone, +m: List<&2, Nt.Wd>, +fine: In.Zone.fine(z), +ready: Ready(z, m)) -> In.Inv(z, In.Phase{m, m, Zone.base(z), Nil{}, In.Zone.at(z), 0n, Zone.roots(z), So.Flags.no(Sp.Tree.count(Zone.roots(z))), Zone.roots(z)}):
  match z fine ready:
    case In.Zone{+lo, +hi, +at, +base, +ens, +new, +old, +xs, +fl, +km} _ Tuple{Tuple{f, ek}, Tuple{e, Tuple{h, r}}}:
      (Mk.cells.start(new, m, Nil{}), ((Hp.keeps.refl(m, Nil{}, old), (f, (%Equal.sym(List<&2, Nt.Wd>, km, m, ek) : Hp.Keeps(_, Nil{}, old, m, Nil{}, old); Hp.keeps.refl(m, Nil{}, old) : Hp.Keeps(km, Nil{}, old, m, Nil{}, old)))), (Unit{}, (So.soon.same(xs, lo, hi, m, m, m, at, {==}), (K.le.refl(base), (K.le.trans(Nat.add(Mk.Left(new, m), base), Nat.add(Mk.Size(new), base), ens, L.le.right(Mk.Left(new, m), Mk.Size(new), base, Mk.left.size(new, m)), r),
        ({==}, (e, (e, (L.le.eq(Nat.add(Sp.Tree.count(xs), at), base, e), (h, (h, (h, (In.parts.refl(xs), (In.parts.refl(xs), (%Equal.sym(List<&2, Nt.Wd>, km, m, ek) : In.First(_, new, old, m, xs, at); (Hp.keeps.refl(m, new, old), {==})))))))))))))))))

# the whole scan: with k steps it ends with the new heap, whose words are at most those
# of the roots' trees
def All(+v: Lk.Env, +z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>) -> Data:
  Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top2 => Hp.Ex(List<&2, Sp.Spot>, ns2 => Hp.Ex(Sp.Tree, zs2 =>
    Sp.And({Sc.Scan(v, z, k, In.Zone.at(z), m, Zone.base(z)) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top2)} : Nt.Res},
      Sp.And(Dn.Heap.new(z, m2, top2, ns2, zs2), Sp.Le(top2, Nat.add(Sp.Tree.words(Zone.roots(z)), Zone.base(z)))))))))

def all.of(+v: Lk.Env, +z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>, +fine: In.Zone.fine(z), s: Sc.Scanned(v, z, Nat.add(Sp.Tree.words(Zone.roots(z)), Zone.base(z)), k, In.Zone.at(z), m, Zone.base(z))) -> All(v, z, k, m):
  (+h2, (+m2, (+top2, (+ns2, (+j2, (+zs2, (e, (inv, le)))))))) = s
  (m2, (top2, (ns2, (zs2, (e, (Dn.scan.end(z, h2, m2, top2, ns2, j2, zs2, fine, inv), le))))))

def scan.all(+k: Nat, +v: Lk.Env, +z: In.Zone, +m: List<&2, Nt.Wd>, +fv: Lk.Env.fine(v), +fine: In.Zone.fine(z), +ready: Ready(z, m), +fuel: Sc.Fuel(z, k, In.Zone.at(z), Lk.Env.end(v))) -> All(v, z, k, m):
  +xs = Zone.roots(z)
  +base = Zone.base(z)
  all.of(v, z, k, m, fine, Sc.scan.run(k, v, z, Nat.add(Sp.Tree.words(xs), base), m, m, base, Nil{}, In.Zone.at(z), 0n, xs, So.Flags.no(Sp.Tree.count(xs)), xs, fv, fine, start(z, m, fine, ready), L.le.right(So.Due(xs, So.Flags.no(Sp.Tree.count(xs))), Sp.Tree.words(xs), base, So.due.no(xs)), fuel))
